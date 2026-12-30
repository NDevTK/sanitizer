// worklist/liveness.js — SSA def-map, backwards liveness, control-relevance,
// Bourdoncle/Tarjan SCC-first reverse postorder, and eager phi baking.
//
// Strictly iterative; zero catch clauses; depends only on ir.js and domain.js.

"use strict";

const { OP } = require("../ir.js");
const D = require("../domain.js");

// Build (or reuse) the function's def map: register → instruction
// that writes it. SSA gives us the invariant that every register
// has at most one def, so this is a simple map. Cached on the
// function so we only build it once.
function buildDefs(fn) {
  if (fn._defs) return fn._defs;
  const defs = new Map();
  for (const [, block] of fn.cfg.blocks) {
    for (const instr of block.instructions) {
      if (instr.dest != null) defs.set(instr.dest, instr);
    }
  }
  fn._defs = defs;
  return defs;
}

// Compute (and cache) exact backward register liveness (`liveAfterPhis`)
// for every block in `fn.cfg`. A register `r` is in `liveAfterPhis.get(B)`
// iff `r` may be read by any instruction, terminator, branch-refinement
// def-slice, closure capture, or successor PHI reachable from `B` (after
// `B`'s own PHIs have been baked at edge-enqueue time).
//
// Strictly iterative fixed point; zero precision loss — dead registers
// cannot affect any downstream computation.
function computeBlockLiveIn(fn, defs) {
  if (fn._liveAfterPhis) return fn._liveAfterPhis;
  const cfg = fn.cfg;

  const addReg = (set, r) => {
    if (typeof r === 'string') set.add(r);
  };

  // Detect any capture `outerReg` that was NOT already defined earlier
  // in the same block as its `OP.FUNC` (e.g. hoisted function declarations
  // or legacy captures without `slotKey`). Those registers can be read
  // directly from caller `state.regs` at later CALL/NEW/GET_PROP/SET_PROP
  // sites if `c.value` was absent at `OP.FUNC` time.
  const hoistedCaptureRegs = new Set();
  for (const [, block] of cfg.blocks) {
    const seenInBlock = new Set();
    for (const instr of block.instructions) {
      if (instr.op === OP.FUNC && instr.captures) {
        for (const c of instr.captures) {
          if (!c) continue;
          if (typeof c.outerReg === 'string' && (!c.slotKey || !seenInBlock.has(c.outerReg))) {
            hoistedCaptureRegs.add(c.outerReg);
          }
          if (typeof c.finalOuterReg === 'string' && c.finalOuterReg !== c.outerReg) {
            hoistedCaptureRegs.add(c.finalOuterReg);
          }
        }
      }
      if (instr.dest != null) seenInBlock.add(instr.dest);
    }
  }

  // Pure read-only acyclic classifier/predicate helpers (e.g. `getType(x)`,
  // `isPlainObject(x)`, `isMergeableObject(x)`): keep `fn.params` live at
  // `OP.RETURN` so ternary/merge PHIs never collapse distinct `(returnVal, param)`
  // correlations (like `"object"` vs `"function"` vs `"undefined"`).
  const keepParamsAtReturn = (() => {
    if (!fn || !Array.isArray(fn.params) || fn.params.length === 0 || fn.params.length > 4) return false;
    if (cfg.blocks.size === 0 || cfg.blocks.size > 24) return false;
    let hasReturn = false;
    for (const [, blk] of cfg.blocks) {
      if (!blk) continue;
      if (blk.terminator && blk.terminator.op === OP.RETURN && typeof blk.terminator.value === 'string') {
        const rvDef = defs ? defs.get(blk.terminator.value) : null;
        if (!rvDef || rvDef.op !== OP.CONST || rvDef.value !== undefined) {
          hasReturn = true;
        }
      }
      const ins = blk.instructions;
      if (ins) {
        for (let i = 0; i < ins.length; i++) {
          const op = ins[i] && ins[i].op;
          if (op === OP.SET_PROP || op === OP.SET_INDEX || op === OP.SET_GLOBAL ||
              op === OP.DELETE_PROP || op === OP.DELETE_INDEX) {
            return false;
          }
        }
      }
    }
    if (!hasReturn) return false;
    const color = new Map();
    for (const [startBid] of cfg.blocks) {
      if (color.has(startBid)) continue;
      const stk = [[startBid, 0]];
      color.set(startBid, 1);
      while (stk.length > 0) {
        const top = stk[stk.length - 1];
        const blk = cfg.blocks.get(top[0]);
        const succs = (blk && blk.succs) || [];
        if (top[1] < succs.length) {
          const next = succs[top[1]++];
          const c = color.get(next) || 0;
          if (c === 1) return false;
          if (c === 0 && cfg.blocks.has(next)) {
            color.set(next, 1);
            stk.push([next, 0]);
          }
        } else {
          color.set(top[0], 2);
          stk.pop();
        }
      }
    }
    return true;
  })();

  const bodyUse = new Map();
  const retKeepRegs = keepParamsAtReturn ? new Map() : null;
  const bodyDef = new Map();
  const phiDefs = new Map();
  const blockPhis = new Map();   // blockId -> Array<PhiInstr>
  const branchPhiPredUses = new Map(); // predBlockId -> Set<reg> (for BRANCH short-circuit PHI slices)
  const branchPhiRefRegs = new Map();  // blockId -> Set<reg> (dead operand regs preserved across merges for refineForBranch)
  const blockSliceRoots = new Map();   // blockId -> sliceRoot reg for deferred demand-driven expansion
  const blockLbs = new Map();
  const uniqueLbs = new Set();

  for (const [bid, block] of cfg.blocks) {
    const use = new Set();
    const def = new Set();
    const pDef = new Set();
    const phis = [];
    let blkLbs = null;
    const addLiveBindingsToUse = (lb) => {
      if (!lb) return;
      if (!blkLbs) {
        blkLbs = new Set();
        blockLbs.set(bid, blkLbs);
      }
      if (!blkLbs.has(lb)) {
        blkLbs.add(lb);
        uniqueLbs.add(lb);
      }
    };

    let addedHoistedInBlock = hoistedCaptureRegs.size === 0;
    const markHoistedLive = () => {
      if (addedHoistedInBlock) return;
      addedHoistedInBlock = true;
      for (const r of hoistedCaptureRegs) {
        if (!def.has(r)) use.add(r);
      }
    };

    for (const instr of block.instructions) {
      if (instr.op === OP.PHI) {
        if (instr.dest != null) pDef.add(instr.dest);
        phis.push(instr);
        continue;
      }

      const ops = [];
      switch (instr.op) {
        case OP.YIELD:
          ops.push(instr.value);
          break;
        case OP.BIN_OP:
          ops.push(instr.left, instr.right);
          break;
        case OP.UN_OP:
          ops.push(instr.operand);
          break;
        case OP.GET_PROP:
          ops.push(instr.object, instr.superFallbackThis);
          markHoistedLive();
          break;
        case OP.GET_INDEX:
          ops.push(instr.object, instr.key, instr.superFallbackThis);
          markHoistedLive();
          break;
        case OP.SET_PROP:
          ops.push(instr.object, instr.value);
          markHoistedLive();
          break;
        case OP.SET_INDEX:
          ops.push(instr.object, instr.key, instr.value);
          markHoistedLive();
          break;
        case OP.SET_GLOBAL:
          ops.push(instr.value);
          break;
        case OP.DELETE_PROP:
          ops.push(instr.object);
          markHoistedLive();
          break;
        case OP.DELETE_INDEX:
          ops.push(instr.object, instr.key);
          markHoistedLive();
          break;
        case OP.ALLOC:
          if (instr.entries) {
            for (const e of instr.entries) {
              ops.push(e.valReg, e.keyReg, e.reg);
            }
          }
          if (instr.fields) {
            for (const pair of instr.fields) {
              if (Array.isArray(pair)) ops.push(pair[1]);
            }
          }
          if (instr.getters) {
            for (const pair of instr.getters) {
              if (Array.isArray(pair)) ops.push(pair[1]);
            }
          }
          if (instr.setters) {
            for (const pair of instr.setters) {
              if (Array.isArray(pair)) ops.push(pair[1]);
            }
          }
          if (instr.meta) {
            for (const pair of instr.meta) {
              if (Array.isArray(pair)) ops.push(pair[1]);
            }
          }
          if (instr.spreads) {
            for (const sp of instr.spreads) {
              if (typeof sp === 'string') ops.push(sp);
              else if (sp && sp.reg) ops.push(sp.reg);
            }
          }
          if (instr.computed) {
            for (const pair of instr.computed) {
              ops.push(pair.keyReg, pair.valReg);
            }
          }
          ops.push(instr.restSource);
          break;
        case OP.FUNC:
          if (instr.captures) {
            for (const c of instr.captures) {
              if (c) ops.push(c.outerReg, c.finalOuterReg);
            }
          }
          break;
        case OP.CALL:
          ops.push(instr.callee, instr.thisArg);
          if (instr.args) for (const a of instr.args) ops.push(a);
          if (instr.liveBindings) addLiveBindingsToUse(instr.liveBindings);
          markHoistedLive();
          break;
        case OP.NEW:
          ops.push(instr.ctor);
          if (instr.args) for (const a of instr.args) ops.push(a);
          if (instr.liveBindings) addLiveBindingsToUse(instr.liveBindings);
          markHoistedLive();
          break;
        case OP.GET_THIS:
          if (!instr.isNewTarget) ops.push('__this__');
          break;
        case OP.CAST:
          ops.push(instr.source, instr.catchFallbackReg);
          break;
        case OP.OPAQUE:
          ops.push(instr.catchFallbackReg, instr.savedThrowReg, instr.savedDefReg);
          break;
        default:
          break;
      }

      for (let i = 0; i < ops.length; i++) {
        const r = ops[i];
        if (typeof r === 'string' && !def.has(r)) use.add(r);
      }
      if (instr.dest != null) def.add(instr.dest);
    }

    const term = block.terminator;
    if (term) {
      let sliceRoot = null;
      if (term.op === OP.THROW) {
        if (typeof term.value === 'string' && !def.has(term.value)) use.add(term.value);
      } else if (term.op === OP.RETURN) {
        if (typeof term.value === 'string') {
          if (!def.has(term.value)) use.add(term.value);
          if (keepParamsAtReturn) {
            let rk = retKeepRegs.get(bid);
            for (let pi = 0; pi < fn.params.length; pi++) {
              const pr = fn.params[pi];
              if (typeof pr === 'string' && !def.has(pr)) {
                if (!rk) { rk = new Set(); retKeepRegs.set(bid, rk); }
                rk.add(pr);
              }
            }
          }
          const rd = defs.get(term.value);
          if (rd && (rd.op === OP.PHI || (rd.op === OP.UN_OP && rd.operator === '!') ||
              (rd.op === OP.BIN_OP && (rd.operator === '===' || rd.operator === '!==' ||
                rd.operator === '==' || rd.operator === '!=' || rd.operator === '<' ||
                rd.operator === '<=' || rd.operator === '>' || rd.operator === '>=' ||
                rd.operator === 'in' || rd.operator === 'instanceof')) ||
              (rd.op === OP.CALL && (rd.methodName === 'has' || rd.methodName === 'includes' ||
                rd.methodName === 'isArray' || rd.methodName === 'test' ||
                rd.methodName === 'hasOwn' || rd.methodName === 'hasOwnProperty')))) {
            sliceRoot = term.value;
          }
        }
        if (term.exitSlotCopies) {
          for (let ci = 0; ci < term.exitSlotCopies.length; ci++) {
            const srcR = term.exitSlotCopies[ci][1];
            if (typeof srcR === 'string' && !def.has(srcR)) use.add(srcR);
          }
        }
      } else if (term.op === OP.BRANCH && typeof term.cond === 'string') {
        sliceRoot = term.cond;
      }
      if (sliceRoot !== null) {
        blockSliceRoots.set(bid, sliceRoot);
      }
    }

    if (bid === cfg.exit && fn._exitSlotFallbackCopies) {
      for (let ci = 0; ci < fn._exitSlotFallbackCopies.length; ci++) {
        const srcR = fn._exitSlotFallbackCopies[ci][1];
        if (typeof srcR === 'string' && !def.has(srcR)) use.add(srcR);
      }
    }
    bodyUse.set(bid, use);
    bodyDef.set(bid, def);
    phiDefs.set(bid, pDef);
    blockPhis.set(bid, phis);
  }

  // Backward worklist fixed point with DEMAND-DRIVEN PHI liveness:
  // a PHI `dest = Phi((p1, v1), (p2, v2))` in successor `S` ONLY
  // marks `v_i` live-out of `p_i` when `dest` is actually in
  // `liveAfterPhis(S)`. Dead loop-header PHI cycles (e.g. function-
  // scoped `var`s declared inside an `if` inside a `for` loop and
  // never read outside the `if`) stay dead and never bloat variants.
  // Uses flat Uint32Array bitsets so large CFGs with hundreds of hoisted
  // captures converge via bitwise word ops instead of Set string iteration.
  const numLiveBlocks = cfg.blocks.size;
  const lBidList = new Array(numLiveBlocks);
  const lBidToIdx = new Map();
  let lBSeq = 0;
  for (const [bid] of cfg.blocks) {
    lBidList[lBSeq] = bid;
    lBidToIdx.set(bid, lBSeq++);
  }

  const succIndices = new Array(numLiveBlocks);
  const predIndices = new Array(numLiveBlocks);
  for (let bi = 0; bi < numLiveBlocks; bi++) {
    const bid = lBidList[bi];
    const blk = cfg.blocks.get(bid);
    const sc = blk && blk.succs;
    if (sc && sc.length > 0) {
      const sArr = [];
      for (let si = 0; si < sc.length; si++) {
        const sIdx = lBidToIdx.get(sc[si]);
        if (sIdx !== undefined) sArr.push(sIdx);
      }
      succIndices[bi] = sArr.length > 0 ? sArr : null;
    } else {
      succIndices[bi] = null;
    }
    const pr = blk && blk.preds;
    if (pr && pr.length > 0) {
      const pArr = [];
      for (let pi = 0; pi < pr.length; pi++) {
        const pIdx = lBidToIdx.get(pr[pi]);
        if (pIdx !== undefined) pArr.push(pIdx);
      }
      predIndices[bi] = pArr.length > 0 ? pArr : null;
    } else {
      predIndices[bi] = null;
    }
  }

  const solveBitsetLiveness = (includeBranchPhiUses) => {
    const regToIdx = new Map();
    const regList = [];
    const internReg = (r) => {
      let id = regToIdx.get(r);
      if (id === undefined) {
        id = regList.length;
        regToIdx.set(r, id);
        regList.push(r);
      }
      return id;
    };
    for (let bi = 0; bi < numLiveBlocks; bi++) {
      const bid = lBidList[bi];
      const u = bodyUse.get(bid);
      if (u) for (const r of u) internReg(r);
      const rk = retKeepRegs && retKeepRegs.get(bid);
      if (rk) for (const r of rk) internReg(r);
      if (includeBranchPhiUses) {
        const bu = branchPhiPredUses.get(bid);
        if (bu) for (const r of bu) internReg(r);
      }
      const phis = blockPhis.get(bid);
      if (phis) {
        for (let pi = 0; pi < phis.length; pi++) {
          const phi = phis[pi];
          if (!phi || phi.dest == null) continue;
          internReg(phi.dest);
          const incs = phi.incoming;
          if (incs) {
            for (let ii = 0; ii < incs.length; ii++) {
              const inc = incs[ii];
              if (inc && typeof inc.value === 'string') internReg(inc.value);
            }
          }
        }
      }
    }
    if (uniqueLbs.size > 0) {
      const seenLayer = new Set();
      for (const lb of uniqueLbs) {
        let cur = lb;
        while (cur && cur !== Object.prototype && !seenLayer.has(cur)) {
          seenLayer.add(cur);
          const ks = Object.keys(cur);
          for (let ki = 0; ki < ks.length; ki++) {
            const r = cur[ks[ki]];
            if (typeof r === 'string') internReg(r);
          }
          cur = Object.getPrototypeOf(cur);
        }
      }
    }

    const numRegs = regList.length;
    const words = (numRegs + 31) >>> 5;
    if (words === 0) return { words: 0, regToIdx, regList, liveBits: null, notPhiDefBits: null, edgePhis: null };

    let lbBitsMap = null;
    if (uniqueLbs.size > 0) {
      lbBitsMap = new Map();
      const getLbBits = (lb) => {
        const hit = lbBitsMap.get(lb);
        if (hit !== undefined) return hit;
        const chain = [];
        let cur = lb;
        while (cur && cur !== Object.prototype && !lbBitsMap.has(cur)) {
          chain.push(cur);
          cur = Object.getPrototypeOf(cur);
        }
        for (let ci = chain.length - 1; ci >= 0; ci--) {
          const node = chain[ci];
          const proto = Object.getPrototypeOf(node);
          const hasProto = !!(proto && proto !== Object.prototype);
          const ownKs = Object.keys(node);
          let bits = null;
          if (hasProto && lbBitsMap.has(proto)) {
            let shadows = false;
            for (let ki = 0; ki < ownKs.length; ki++) {
              if (proto[ownKs[ki]] !== undefined) { shadows = true; break; }
            }
            if (!shadows) {
              bits = lbBitsMap.get(proto).slice();
              for (let ki = 0; ki < ownKs.length; ki++) {
                const r = node[ownKs[ki]];
                if (typeof r === 'string') {
                  const rid = regToIdx.get(r);
                  if (rid !== undefined) bits[rid >>> 5] |= (1 << (rid & 31));
                }
              }
            }
          }
          if (!bits) {
            bits = new Int32Array(words);
            const seenKeys = new Set();
            let p = node;
            while (p && p !== Object.prototype) {
              const pks = Object.keys(p);
              for (let ki = 0; ki < pks.length; ki++) {
                const k = pks[ki];
                if (seenKeys.has(k)) continue;
                seenKeys.add(k);
                const r = p[k];
                if (typeof r === 'string') {
                  const rid = regToIdx.get(r);
                  if (rid !== undefined) bits[rid >>> 5] |= (1 << (rid & 31));
                }
              }
              p = Object.getPrototypeOf(p);
            }
          }
          lbBitsMap.set(node, bits);
        }
        return lbBitsMap.get(lb);
      };
      for (const lb of uniqueLbs) getLbBits(lb);
    }

    const liveBits = new Int32Array(numLiveBlocks * words);
    const notDefBits = new Int32Array(numLiveBlocks * words);
    const notPhiDefBits = new Int32Array(numLiveBlocks * words);
    notDefBits.fill(-1);
    notPhiDefBits.fill(-1);
    const edgePhis = new Array(numLiveBlocks);

    for (let bi = 0; bi < numLiveBlocks; bi++) {
      const bid = lBidList[bi];
      const base = bi * words;
      const def = bodyDef.get(bid);
      if (def) {
        for (const r of def) {
          const rid = regToIdx.get(r);
          if (rid !== undefined) notDefBits[base + (rid >>> 5)] &= ~(1 << (rid & 31));
        }
      }
      const pDef = phiDefs.get(bid);
      if (pDef) {
        for (const r of pDef) {
          const rid = regToIdx.get(r);
          if (rid !== undefined) notPhiDefBits[base + (rid >>> 5)] &= ~(1 << (rid & 31));
        }
      }
      const u = bodyUse.get(bid);
      if (u) {
        for (const r of u) {
          const rid = regToIdx.get(r);
          if (rid !== undefined) liveBits[base + (rid >>> 5)] |= (1 << (rid & 31));
        }
      }
      if (lbBitsMap) {
        const lbs = blockLbs.get(bid);
        if (lbs) {
          for (const lb of lbs) {
            const bits = lbBitsMap.get(lb);
            if (!bits) continue;
            for (let w = 0; w < words; w++) {
              liveBits[base + w] |= (bits[w] & notDefBits[base + w]);
            }
          }
        }
      }
      const rk = retKeepRegs && retKeepRegs.get(bid);
      if (rk) {
        for (const r of rk) {
          const rid = regToIdx.get(r);
          if (rid !== undefined) liveBits[base + (rid >>> 5)] |= (1 << (rid & 31));
        }
      }
      if (includeBranchPhiUses) {
        const bu = branchPhiPredUses.get(bid);
        if (bu) {
          for (const r of bu) {
            const rid = regToIdx.get(r);
            if (rid !== undefined) {
              const w = rid >>> 5;
              const mask = 1 << (rid & 31);
              if ((notDefBits[base + w] & mask) !== 0) liveBits[base + w] |= mask;
            }
          }
        }
      }
    }

    for (let bi = 0; bi < numLiveBlocks; bi++) {
      const sc = succIndices[bi];
      if (!sc) continue;
      const bid = lBidList[bi];
      for (let i = 0; i < sc.length; i++) {
        const si = sc[i];
        const sPhis = blockPhis.get(lBidList[si]);
        if (!sPhis || sPhis.length === 0) continue;
        for (let pi = 0; pi < sPhis.length; pi++) {
          const phi = sPhis[pi];
          if (!phi || phi.dest == null) continue;
          const destId = regToIdx.get(phi.dest);
          if (destId === undefined) continue;
          const incs = phi.incoming;
          if (!incs) continue;
          for (let ii = 0; ii < incs.length; ii++) {
            const inc = incs[ii];
            if (!inc || inc.pred !== bid || typeof inc.value !== 'string') continue;
            const incId = regToIdx.get(inc.value);
            if (incId === undefined) continue;
            let ep = edgePhis[bi];
            if (!ep) { ep = []; edgePhis[bi] = ep; }
            ep.push(si, destId, incId);
          }
        }
      }
    }

    const wl = new Int32Array(numLiveBlocks);
    const inWl = new Uint8Array(numLiveBlocks);
    let wlTop = 0;
    for (let bi = 0; bi < numLiveBlocks; bi++) {
      wl[wlTop++] = bi;
      inWl[bi] = 1;
    }

    while (wlTop > 0) {
      const bi = wl[--wlTop];
      inWl[bi] = 0;
      const base = bi * words;
      let grew = false;
      const sc = succIndices[bi];
      if (sc) {
        for (let i = 0; i < sc.length; i++) {
          const sBase = sc[i] * words;
          for (let w = 0; w < words; w++) {
            const add = (liveBits[sBase + w] & notPhiDefBits[sBase + w]) & notDefBits[base + w];
            const prev = liveBits[base + w];
            const next = prev | add;
            if (next !== prev) {
              liveBits[base + w] = next;
              grew = true;
            }
          }
        }
      }
      const ep = edgePhis[bi];
      if (ep) {
        for (let i = 0; i < ep.length; i += 3) {
          const sIdx = ep[i];
          const destId = ep[i + 1];
          if ((liveBits[sIdx * words + (destId >>> 5)] & (1 << (destId & 31))) === 0) continue;
          const incId = ep[i + 2];
          const iw = incId >>> 5;
          const imask = 1 << (incId & 31);
          if ((notDefBits[base + iw] & imask) === 0) continue;
          const prev = liveBits[base + iw];
          const next = prev | imask;
          if (next !== prev) {
            liveBits[base + iw] = next;
            grew = true;
          }
        }
      }
      if (grew) {
        const pr = predIndices[bi];
        if (pr) {
          for (let i = 0; i < pr.length; i++) {
            const pIdx = pr[i];
            if (!inWl[pIdx]) {
              inWl[pIdx] = 1;
              wl[wlTop++] = pIdx;
            }
          }
        }
      }
    }

    return { words, regToIdx, regList, liveBits, notPhiDefBits, edgePhis };
  };

  let finalSolved = null;
  if (blockSliceRoots.size > 0) {
    // Pass 1: pure direct liveness (real instruction/terminator uses only) so
    // `sliceRoot` expansion below skips operands of non-predicate `OP.CALL`s
    // (such as `key = sanitizeKey(rawKey)` inside `o[key]`) whose arguments
    // are dead after the branch and do not flow from a ClosureCell load.
    const direct = solveBitsetLiveness(false);
    const dWords = direct.words;
    const dLive = direct.liveBits;
    const dNotPhi = direct.notPhiDefBits;
    const dEdgePhis = direct.edgePhis;
    const dRegToIdx = direct.regToIdx;
    const callCanAffectLiveOrCell = (callInstr, isDirectLiveOut) => {
      const cSeen = new Set();
      const cStack = [];
      if (typeof callInstr.thisArg === 'string') { cSeen.add(callInstr.thisArg); cStack.push(callInstr.thisArg); }
      if (callInstr.args) {
        for (let ai = 0; ai < callInstr.args.length; ai++) {
          const a = callInstr.args[ai];
          if (typeof a === 'string' && !cSeen.has(a)) { cSeen.add(a); cStack.push(a); }
        }
      }
      while (cStack.length > 0) {
        const cr = cStack.pop();
        if (isDirectLiveOut(cr)) return true;
        const cd = defs.get(cr);
        if (!cd) continue;
        if (cd.op === OP.GET_PROP && cd.propName === 'v') return true;
        if (cd.op === OP.UN_OP) {
          if (typeof cd.operand === 'string' && !cSeen.has(cd.operand)) { cSeen.add(cd.operand); cStack.push(cd.operand); }
        } else if (cd.op === OP.BIN_OP) {
          if (typeof cd.left === 'string' && !cSeen.has(cd.left)) { cSeen.add(cd.left); cStack.push(cd.left); }
          if (typeof cd.right === 'string' && !cSeen.has(cd.right)) { cSeen.add(cd.right); cStack.push(cd.right); }
        } else if (cd.op === OP.GET_PROP) {
          if (typeof cd.object === 'string' && !cSeen.has(cd.object)) { cSeen.add(cd.object); cStack.push(cd.object); }
        } else if (cd.op === OP.GET_INDEX) {
          if (typeof cd.object === 'string' && !cSeen.has(cd.object)) { cSeen.add(cd.object); cStack.push(cd.object); }
          if (typeof cd.key === 'string' && !cSeen.has(cd.key)) { cSeen.add(cd.key); cStack.push(cd.key); }
        } else if (cd.op === OP.CALL) {
          if (typeof cd.thisArg === 'string' && !cSeen.has(cd.thisArg)) { cSeen.add(cd.thisArg); cStack.push(cd.thisArg); }
          if (cd.args) {
            for (let ai = 0; ai < cd.args.length; ai++) {
              const a = cd.args[ai];
              if (typeof a === 'string' && !cSeen.has(a)) { cSeen.add(a); cStack.push(a); }
            }
          }
        } else if (cd.op === OP.PHI && Array.isArray(cd.incoming)) {
          for (let ii = 0; ii < cd.incoming.length; ii++) {
            const iv = cd.incoming[ii] && cd.incoming[ii].value;
            if (typeof iv === 'string' && !cSeen.has(iv)) { cSeen.add(iv); cStack.push(iv); }
          }
        }
      }
      return false;
    };

    for (const [bid, sliceRoot] of blockSliceRoots) {
      const bi = lBidToIdx.get(bid);
      const use = bodyUse.get(bid);
      const def = bodyDef.get(bid);
      const rk = retKeepRegs && retKeepRegs.get(bid);
      const sc = succIndices[bi];
      const ep = dEdgePhis ? dEdgePhis[bi] : null;
      const isDirectLiveOut = (r) => {
        if (rk && rk.has(r)) return true;
        if (dWords === 0) return false;
        const rid = dRegToIdx.get(r);
        if (rid === undefined) return false;
        const w = rid >>> 5;
        const mask = 1 << (rid & 31);
        if (sc) {
          for (let i = 0; i < sc.length; i++) {
            const sBase = sc[i] * dWords;
            if ((dLive[sBase + w] & dNotPhi[sBase + w] & mask) !== 0) return true;
          }
        }
        if (ep) {
          for (let i = 0; i < ep.length; i += 3) {
            if (ep[i + 2] !== rid) continue;
            const sIdx = ep[i];
            const destId = ep[i + 1];
            if ((dLive[sIdx * dWords + (destId >>> 5)] & (1 << (destId & 31))) !== 0) return true;
          }
        }
        return false;
      };

      // Include the backward def-slice of `sliceRoot` so
      // `refineForBranch` (on BRANCH or boolean RETURN splitting) can
      // inspect operand registers even when those operands aren't directly
      // read after the terminator. Route PHI incoming operands to
      // `branchPhiPredUses[inc.pred]` so registers defined only on one
      // short-circuit branch never leak backwards into sibling branches.
      // Track `inPredExpr` (1 = predicate expression / length|protocol|origin prop,
      // 0 = value expression under GET_PROP/GET_INDEX/CALL) so dead arguments of
      // non-predicate user calls (e.g. `key = sanitizeKey(rawKey)` under `o[key]`)
      // do not inflate live sets across downstream merge blocks.
      const visited = new Map([[sliceRoot, 1]]);
      const stack = [sliceRoot, 1];
      while (stack.length > 0) {
        const inPred = stack.pop();
        const r = stack.pop();
        if (!def.has(r)) use.add(r);
        const d = defs.get(r);
        if (!d) continue;
        if (d.op === OP.PHI) {
          let refSet = branchPhiRefRegs.get(bid);
          if (!refSet) { refSet = new Set(); branchPhiRefRegs.set(bid, refSet); }
          const phiVisited = new Set([r]);
          const phiQueue = [d];
          while (phiQueue.length > 0) {
            const curPhi = phiQueue.pop();
            for (const inc of curPhi.incoming || []) {
              if (inc && inc.pred != null && typeof inc.value === 'string') {
                let ps = branchPhiPredUses.get(inc.pred);
                if (!ps) { ps = new Set(); branchPhiPredUses.set(inc.pred, ps); }
                const pVisited = new Map([[inc.value, inPred]]);
                const pStack = [inc.value, inPred];
                while (pStack.length > 0) {
                  const pInPred = pStack.pop();
                  const pr = pStack.pop();
                  ps.add(pr);
                  refSet.add(pr);
                  const pd = defs.get(pr);
                  if (!pd) continue;
                  if (pd.op === OP.PHI) {
                    if (!phiVisited.has(pr)) {
                      phiVisited.add(pr);
                      phiQueue.push(pd);
                    }
                    continue;
                  }
                  const pNext = [];
                  let pChildPred = 0;
                  if (pd.op === OP.UN_OP) {
                    pNext.push(pd.operand);
                    pChildPred = pInPred;
                  } else if (pd.op === OP.BIN_OP) {
                    pNext.push(pd.left, pd.right);
                    pChildPred = pInPred;
                  } else if (pd.op === OP.GET_PROP) {
                    pNext.push(pd.object);
                    pChildPred = (pInPred && (pd.propName === 'protocol' || pd.propName === 'origin'))
                      ? 1
                      : (pInPred && pd.propName === 'length') ? 2 : 0;
                  } else if (pd.op === OP.GET_INDEX) {
                    pNext.push(pd.object, pd.key);
                    pChildPred = 0;
                  } else if (pd.op === OP.CALL) {
                    const isLenRefinableCall = pInPred === 2 &&
                      (!pd.methodName || pd.methodName === 'keys' || pd.methodName === 'values' || pd.methodName === 'entries');
                    if (pInPred === 1 || isLenRefinableCall || callCanAffectLiveOrCell(pd, isDirectLiveOut)) {
                      pNext.push(pd.callee, pd.thisArg);
                      if (pd.args) for (const a of pd.args) pNext.push(a);
                    }
                    pChildPred = 0;
                  }
                  for (let pi = 0; pi < pNext.length; pi++) {
                    const nr = pNext[pi];
                    if (typeof nr === 'string') {
                      const prevMode = pVisited.get(nr);
                      if (prevMode === undefined || (pChildPred === 1 && prevMode !== 1) || (pChildPred === 2 && prevMode === 0)) {
                        pVisited.set(nr, pChildPred);
                        pStack.push(nr, pChildPred);
                      }
                    }
                  }
                }
              }
            }
          }
          continue;
        }
        const next = [];
        let childPred = 0;
        if (d.op === OP.UN_OP) {
          next.push(d.operand);
          childPred = inPred;
        } else if (d.op === OP.BIN_OP) {
          next.push(d.left, d.right);
          childPred = inPred;
        } else if (d.op === OP.GET_PROP) {
          next.push(d.object);
          childPred = (inPred && (d.propName === 'protocol' || d.propName === 'origin'))
            ? 1
            : (inPred && d.propName === 'length') ? 2 : 0;
        } else if (d.op === OP.GET_INDEX) {
          next.push(d.object, d.key);
          childPred = 0;
        } else if (d.op === OP.CALL) {
          const isLenRefinableCall = inPred === 2 &&
            (!d.methodName || d.methodName === 'keys' || d.methodName === 'values' || d.methodName === 'entries');
          if (inPred === 1 || isLenRefinableCall || callCanAffectLiveOrCell(d, isDirectLiveOut)) {
            next.push(d.callee, d.thisArg);
            if (d.args) for (const a of d.args) next.push(a);
          }
          childPred = 0;
        }
        for (let i = 0; i < next.length; i++) {
          const nr = next[i];
          if (typeof nr === 'string') {
            const prevMode = visited.get(nr);
            if (prevMode === undefined || (childPred === 1 && prevMode !== 1) || (childPred === 2 && prevMode === 0)) {
              visited.set(nr, childPred);
              stack.push(nr, childPred);
            }
          }
        }
      }
    }
    finalSolved = solveBitsetLiveness(true);
  } else {
    finalSolved = solveBitsetLiveness(false);
  }

  const words = finalSolved.words;
  const liveAfterPhis = new Map();
  if (words === 0) {
    for (let bi = 0; bi < numLiveBlocks; bi++) liveAfterPhis.set(lBidList[bi], new Set());
  } else {
    const liveBits = finalSolved.liveBits;
    const regList = finalSolved.regList;
    for (let bi = 0; bi < numLiveBlocks; bi++) {
      const base = bi * words;
      const set = new Set();
      for (let w = 0; w < words; w++) {
        let bits = liveBits[base + w];
        const wBase = w << 5;
        while (bits !== 0) {
          const lsb = bits & -bits;
          const bitIdx = 31 - Math.clz32(lsb);
          set.add(regList[wBase + bitIdx]);
          bits ^= lsb;
        }
      }
      liveAfterPhis.set(lBidList[bi], set);
    }
  }

  // Propagate every register `r` in `branchPhiRefRegs` across every intermediate
  // block on any path from `defBlock(r)` to its consuming BRANCH block `useBid`.
  // Without this, an intermediate merge block (e.g. the inner join block of
  // `a && b && (c || d)`) can merge variants while leaving dead branch-slice
  // register `r` unjoined from the first arriving variant, causing downstream
  // `refineStep` to read a stale single-path value and unsoundly refute a branch.
  if (branchPhiRefRegs.size > 0) {
    const defBlockOf = new Map();
    for (const [bid, dset] of bodyDef) {
      for (const r of dset) defBlockOf.set(r, bid);
    }
    for (const [bid, pset] of phiDefs) {
      for (const r of pset) defBlockOf.set(r, bid);
    }
    const numBlocks = cfg.blocks.size;
    const bidList = new Array(numBlocks);
    const bidToIdx = new Map();
    let idxSeq = 0;
    for (const [bid] of cfg.blocks) {
      bidList[idxSeq] = bid;
      bidToIdx.set(bid, idxSeq++);
    }
    const succIdx = new Array(numBlocks);
    const predIdx = new Array(numBlocks);
    const liveArr = new Array(numBlocks);
    for (let i = 0; i < numBlocks; i++) {
      const bid = bidList[i];
      const blk = cfg.blocks.get(bid);
      liveArr[i] = liveAfterPhis.get(bid) || null;
      const sc = blk && blk.succs;
      if (sc && sc.length > 0) {
        const arr = [];
        for (let j = 0; j < sc.length; j++) {
          const si = bidToIdx.get(sc[j]);
          if (si !== undefined) arr.push(si);
        }
        succIdx[i] = arr;
      } else {
        succIdx[i] = null;
      }
      const pr = blk && blk.preds;
      if (pr && pr.length > 0) {
        const arr = [];
        for (let j = 0; j < pr.length; j++) {
          const pi = bidToIdx.get(pr[j]);
          if (pi !== undefined) arr.push(pi);
        }
        predIdx[i] = arr;
      } else {
        predIdx[i] = null;
      }
    }
    const entryIdx = bidToIdx.get(cfg.entry);
    const qBuf = new Int32Array(numBlocks);
    const fwdCache = new Array(numBlocks);
    const fwdReach = (startIdx) => {
      let reach = fwdCache[startIdx];
      if (reach) return reach;
      reach = new Uint8Array(numBlocks);
      reach[startIdx] = 1;
      let qh = 0, qt = 0;
      qBuf[qt++] = startIdx;
      while (qh < qt) {
        const sc = succIdx[qBuf[qh++]];
        if (!sc) continue;
        for (let si = 0; si < sc.length; si++) {
          const nxt = sc[si];
          if (!reach[nxt]) { reach[nxt] = 1; qBuf[qt++] = nxt; }
        }
      }
      fwdCache[startIdx] = reach;
      return reach;
    };
    const reachWithoutDefCache = new Array(numBlocks);
    const doesDom = (defIdx, useIdx) => {
      if (defIdx === entryIdx || defIdx === useIdx) return true;
      let without = reachWithoutDefCache[defIdx];
      if (!without) {
        without = new Uint8Array(numBlocks);
        if (entryIdx !== undefined && entryIdx !== defIdx) {
          without[entryIdx] = 1;
          let qh = 0, qt = 0;
          qBuf[qt++] = entryIdx;
          while (qh < qt) {
            const sc = succIdx[qBuf[qh++]];
            if (!sc) continue;
            for (let si = 0; si < sc.length; si++) {
              const nxt = sc[si];
              if (nxt !== defIdx && !without[nxt]) { without[nxt] = 1; qBuf[qt++] = nxt; }
            }
          }
        }
        reachWithoutDefCache[defIdx] = without;
      }
      return !without[useIdx];
    };
    const fwdStamp = new Uint32Array(numBlocks);
    const bwdStamp = new Uint32Array(numBlocks);
    let curFwdStamp = 0;
    let curBwdStamp = 0;
    const origEntries = Array.from(branchPhiRefRegs.entries());
    for (let ei = 0; ei < origEntries.length; ei++) {
      const [useBid, refSet] = origEntries[ei];
      const useIdx = bidToIdx.get(useBid);
      if (useIdx === undefined) continue;
      // Group registers by `defIdx` so each (defIdx, useIdx) reachability runs once.
      const byDef = new Map();
      for (const r of refSet) {
        const defBid = defBlockOf.get(r) || cfg.entry;
        if (!defBid || defBid === useBid) continue;
        const defIdx = bidToIdx.get(defBid);
        if (defIdx === undefined) continue;
        let arr = byDef.get(defIdx);
        if (!arr) { arr = []; byDef.set(defIdx, arr); }
        arr.push(r);
      }
      for (const [defIdx, regs] of byDef) {
        const doms = doesDom(defIdx, useIdx);
        // Forward reachability from `defIdx`: for non-dominating defs (e.g.
        // short-circuit RHS blocks inside a loop), do not expand past `useIdx`
        // so the temporary never leaks across the enclosing loop back-edge.
        let reachMask = null;
        let reachStampVal = 0;
        if (doms) {
          reachMask = fwdReach(defIdx);
          if (!reachMask[useIdx]) continue;
        } else {
          reachStampVal = ++curFwdStamp;
          fwdStamp[defIdx] = reachStampVal;
          let qh = 0, qt = 0;
          qBuf[qt++] = defIdx;
          while (qh < qt) {
            const cur = qBuf[qh++];
            if (cur === useIdx) continue;
            const sc = succIdx[cur];
            if (!sc) continue;
            for (let si = 0; si < sc.length; si++) {
              const nxt = sc[si];
              if (fwdStamp[nxt] !== reachStampVal) {
                fwdStamp[nxt] = reachStampVal;
                qBuf[qt++] = nxt;
              }
            }
          }
          if (fwdStamp[useIdx] !== reachStampVal) continue;
        }
        // Backward reachability from `useIdx` stopping at `defIdx` (do not
        // expand `defIdx`'s predecessors, since crossing `defIdx` overwrites
        // the SSA register; inside a loop where `defIdx` dominates `useIdx`,
        // this confines propagation strictly to blocks between `defIdx` and
        // `useIdx` while still preserving loop-invariant outer defs).
        const bStampVal = ++curBwdStamp;
        bwdStamp[useIdx] = bStampVal;
        let qh = 0, qt = 0;
        qBuf[qt++] = useIdx;
        while (qh < qt) {
          const cur = qBuf[qh++];
          if (cur === defIdx) continue;
          const pr = predIdx[cur];
          if (!pr) continue;
          for (let pi = 0; pi < pr.length; pi++) {
            const nxt = pr[pi];
            if (bwdStamp[nxt] !== bStampVal) {
              bwdStamp[nxt] = bStampVal;
              qBuf[qt++] = nxt;
            }
          }
        }
        for (let bi = 1; bi < qt; bi++) {
          const bIdx = qBuf[bi];
          if (bIdx === defIdx) continue;
          if (reachMask ? !reachMask[bIdx] : (fwdStamp[bIdx] !== reachStampVal)) continue;
          const liveAtBid = liveArr[bIdx];
          const bid = bidList[bIdx];
          let ps = branchPhiRefRegs.get(bid);
          for (let ri = 0; ri < regs.length; ri++) {
            const r = regs[ri];
            if (liveAtBid && liveAtBid.has(r)) continue;
            if (!ps) { ps = new Set(); branchPhiRefRegs.set(bid, ps); }
            ps.add(r);
          }
        }
      }
    }
    // Strip already-live registers from `useBid` entries too so `deadFilter`
    // stays minimal at every block.
    for (const [bid, ps] of branchPhiRefRegs) {
      const liveAtBid = liveAfterPhis.get(bid);
      if (liveAtBid && liveAtBid.size > 0) {
        for (const r of liveAtBid) ps.delete(r);
      }
      if (ps.size === 0) branchPhiRefRegs.delete(bid);
    }
  }

  // Ensure every block's own PHI-defined registers stay live if used in that block
  // (already in bodyUse/liveOut, guaranteed by equations above; also check empty sets).
  // At OP.RETURN blocks of non-top functions, `interproc.js` reads every
  // parameter register `fn.params[pi]` on each exit variant to propagate
  // predicate parameter narrowings (`splitOutputs`) back to callers.
  //   - When the return value is non-constant (e.g. a short-circuit boolean
  //     PHI), keep `fn.params` in `liveAfterPhis` locally so correlated
  //     `(returnVal, narrowedParam)` exits are not collapsed before exit.
  //   - When the return value is a compile-time constant or void (`return null`,
  //     `return true`), every variant at that block shares the same return
  //     value; put `fn.params` in `branchPhiRefRegs` (`keepDeadRegs`) instead
  //     so variants merge cleanly while `mergeDeadRegs` still joins every
  //     narrowed parameter soundly.
  if (fn && fn.id !== 'F1' && Array.isArray(fn.params) && fn.params.length > 0) {
    for (const [bid, block] of cfg.blocks) {
      if (block.terminator && block.terminator.op === OP.RETURN) {
        const rv = block.terminator.value;
        const rDef = rv != null ? defs.get(rv) : null;
        const isConstRet = rv == null || (rDef && rDef.op === OP.CONST);
        const cur = liveAfterPhis.get(bid);
        if (isConstRet) {
          let ps = branchPhiRefRegs.get(bid);
          for (let pi = 0; pi < fn.params.length; pi++) {
            const pr = fn.params[pi];
            if (typeof pr === 'string' && (!cur || !cur.has(pr))) {
              if (!ps) { ps = new Set(); branchPhiRefRegs.set(bid, ps); }
              ps.add(pr);
            }
          }
        } else if (cur) {
          for (let pi = 0; pi < fn.params.length; pi++) {
            const pr = fn.params[pi];
            if (typeof pr === 'string') cur.add(pr);
          }
        }
      }
    }
  }
  fn._liveAfterPhis = liveAfterPhis;
  fn._branchPhiRefRegs = branchPhiRefRegs;
  fn._blockBodyUse = bodyUse;
  fn._blockPhis = blockPhis;
  return liveAfterPhis;
}

// Compute per-block control-relevant live registers (`ctrlRegs`: registers
// that can flow into a downstream BRANCH condition, CALL callee, NEW ctor, or
// GET_INDEX computed key) and control-relevant property names (`ctrlProps`).
// Used for trace-partitioned variant merging: variants that agree on `path`,
// every control-relevant register/property, taint labels, formulas, and
// ObjectRef/Closure identities can merge without losing branch correlation.
function computeControlRelevant(fn, defs) {
  if (fn._controlRelevant) return fn._controlRelevant;
  const cfg = fn.cfg;
  const seed = new Map();     // BlockId -> Set<Reg>
  const bodyDef = new Map();  // BlockId -> Set<Reg>
  const phiDefs = new Map();  // BlockId -> Set<Reg>
  const blockPhis = new Map();
  const ctrlProps = new Set();

  const NON_WRITABLE_BUILTIN_PROTO_GLOBALS = new Set([
    'Object', 'Array', 'Number', 'String', 'Boolean', 'Function',
    'Symbol', 'BigInt', 'RegExp', 'Date', 'Error', 'Map', 'Set',
    'WeakMap', 'WeakSet', 'Promise', 'ArrayBuffer', 'DataView',
  ]);
  const isBuiltinGlobalProtoRead = (d) => {
    if (!d || d.op !== OP.GET_PROP || d.propName !== 'prototype' || typeof d.object !== 'string') return false;
    const od = defs.get(d.object);
    return !!(od && od.op === OP.GET_GLOBAL && NON_WRITABLE_BUILTIN_PROTO_GLOBALS.has(od.name));
  };

  for (const [bid, block] of cfg.blocks) {
    const def = new Set();
    const pDefs = new Set();
    const phis = [];
    const roots = [];
    for (const instr of block.instructions) {
      if (instr.op === OP.PHI) {
        if (instr.dest != null) pDefs.add(instr.dest);
        phis.push(instr);
        continue;
      }
      if (instr.op === OP.CALL && typeof instr.callee === 'string') roots.push(instr.callee);
      else if (instr.op === OP.NEW && typeof instr.ctor === 'string') roots.push(instr.ctor);
      else if (instr.op === OP.GET_INDEX && typeof instr.key === 'string') roots.push(instr.key);
      if (instr.dest != null) def.add(instr.dest);
    }
    if (block.terminator && block.terminator.op === OP.BRANCH && typeof block.terminator.cond === 'string') {
      roots.push(block.terminator.cond);
    }
    const s = new Set();
    const seen = new Set();
    const stk = roots.slice();
    while (stk.length > 0) {
      const r = stk.pop();
      if (seen.has(r)) continue;
      seen.add(r);
      if (!def.has(r)) {
        s.add(r);
        continue;
      }
      const d = defs.get(r);
      if (!d || d.op === OP.PHI) continue;
      if (d.op === OP.GET_PROP && typeof d.propName === 'string' && !isBuiltinGlobalProtoRead(d)) {
        ctrlProps.add(d.propName);
      }
      const next = [];
      if (d.op === OP.UN_OP) next.push(d.operand);
      else if (d.op === OP.BIN_OP) next.push(d.left, d.right);
      else if (d.op === OP.GET_PROP) next.push(d.object);
      else if (d.op === OP.GET_INDEX) next.push(d.object, d.key);
      else if (d.op === OP.CAST) next.push(d.source);
      else if (d.op === OP.CALL) {
        next.push(d.callee, d.thisArg);
        if (d.args) for (let i = 0; i < d.args.length; i++) next.push(d.args[i]);
      }
      for (let i = 0; i < next.length; i++) {
        const nr = next[i];
        if (typeof nr === 'string' && !seen.has(nr)) stk.push(nr);
      }
    }
    seed.set(bid, s);
    bodyDef.set(bid, def);
    phiDefs.set(bid, pDefs);
    blockPhis.set(bid, phis);
  }

  const ctrlAfterPhis = new Map();
  const wl = [];
  const inWl = new Set();
  for (const [bid] of cfg.blocks) {
    ctrlAfterPhis.set(bid, new Set(seed.get(bid)));
    wl.push(bid);
    inWl.add(bid);
  }
  const addBackwardSlice = (cur, def, reg) => {
    let added = false;
    const stk = [reg];
    const seen = new Set();
    while (stk.length > 0) {
      const r = stk.pop();
      if (seen.has(r)) continue;
      seen.add(r);
      if (!def.has(r)) {
        if (!cur.has(r)) { cur.add(r); added = true; }
        continue;
      }
      const d = defs.get(r);
      if (!d || d.op === OP.PHI) continue;
      if (d.op === OP.GET_PROP && typeof d.propName === 'string' && !isBuiltinGlobalProtoRead(d)) {
        ctrlProps.add(d.propName);
      }
      const next = [];
      if (d.op === OP.UN_OP) next.push(d.operand);
      else if (d.op === OP.BIN_OP) next.push(d.left, d.right);
      else if (d.op === OP.GET_PROP) next.push(d.object);
      else if (d.op === OP.GET_INDEX) next.push(d.object, d.key);
      else if (d.op === OP.CAST) next.push(d.source);
      else if (d.op === OP.CALL) {
        next.push(d.callee, d.thisArg);
        if (d.args) for (let i = 0; i < d.args.length; i++) next.push(d.args[i]);
      }
      for (let i = 0; i < next.length; i++) {
        const nr = next[i];
        if (typeof nr === 'string' && !seen.has(nr)) stk.push(nr);
      }
    }
    return added;
  };
  while (wl.length > 0) {
    const bid = wl.pop();
    inWl.delete(bid);
    const block = cfg.blocks.get(bid);
    if (!block) continue;
    const cur = ctrlAfterPhis.get(bid);
    const def = bodyDef.get(bid);
    let grew = false;
    for (const succId of block.succs || []) {
      const sCtrl = ctrlAfterPhis.get(succId);
      if (!sCtrl) continue;
      const sPhiDefs = phiDefs.get(succId);
      for (const r of sCtrl) {
        if (sPhiDefs && sPhiDefs.has(r)) continue;
        if (addBackwardSlice(cur, def, r)) grew = true;
      }
      const sPhis = blockPhis.get(succId);
      if (sPhis && sPhis.length > 0) {
        for (let pi = 0; pi < sPhis.length; pi++) {
          const phi = sPhis[pi];
          if (!phi || phi.dest == null || !sCtrl.has(phi.dest)) continue;
          for (const inc of phi.incoming || []) {
            if (inc && inc.pred === bid && typeof inc.value === 'string') {
              if (addBackwardSlice(cur, def, inc.value)) grew = true;
            }
          }
        }
      }
    }
    if (grew) {
      for (const predId of block.preds || []) {
        if (!inWl.has(predId)) {
          inWl.add(predId);
          wl.push(predId);
        }
      }
    }
  }
  // Locally mark each OP.RETURN block's returned register — and any pure-PHI
  // ternary/short-circuit merge blocks feeding directly into that return
  // (`return a ? "x" : b ? "y" : c ? "z" : typeof e`) — as control-relevant
  // without propagating into loops or general function bodies, so correlated
  // `(returnVal, narrowedParam)` variants are never prematurely merged before
  // `collectFunctionExitSummary`.
  const isPurePhiJumpBlock = (blk) => {
    if (!blk || !blk.terminator || blk.terminator.op !== OP.JUMP) return false;
    const ins = blk.instructions;
    if (!ins || ins.length === 0) return false;
    for (let i = 0; i < ins.length; i++) {
      if (!ins[i] || ins[i].op !== OP.PHI) return false;
    }
    return true;
  };
  const retCtrlWork = [];
  const seenRetCtrl = new Set();
  for (const [bid, block] of cfg.blocks) {
    const term = block.terminator;
    if (term && term.op === OP.RETURN && typeof term.value === 'string') {
      retCtrlWork.push([bid, term.value]);
    }
  }
  while (retCtrlWork.length > 0) {
    const [bid, reg] = retCtrlWork.pop();
    const wk = bid + '\0' + reg;
    if (seenRetCtrl.has(wk)) continue;
    seenRetCtrl.add(wk);
    let sCtrl = ctrlAfterPhis.get(bid);
    if (!sCtrl) { sCtrl = new Set(); ctrlAfterPhis.set(bid, sCtrl); }
    sCtrl.add(reg);
    const blk = cfg.blocks.get(bid);
    if (!blk || !blk.instructions) continue;
    for (let ii = 0; ii < blk.instructions.length; ii++) {
      const ins = blk.instructions[ii];
      if (!ins || ins.op !== OP.PHI || ins.dest !== reg) continue;
      for (const inc of ins.incoming || []) {
        if (!inc || inc.pred == null || typeof inc.value !== 'string') continue;
        const pBlk = cfg.blocks.get(inc.pred);
        if (isPurePhiJumpBlock(pBlk)) {
          retCtrlWork.push([inc.pred, inc.value]);
        }
      }
    }
  }
  const computeSliceFromRoots = (includeReturn) => {
    const out = new Set();
    const stk = [];
    const pushR = (r) => {
      if (typeof r === 'string' && !out.has(r)) {
        out.add(r);
        stk.push(r);
      }
    };
    for (const [, block] of cfg.blocks) {
      for (let ii = 0; ii < block.instructions.length; ii++) {
        const instr = block.instructions[ii];
        if (!instr) continue;
        if (instr.op === OP.CALL) pushR(instr.callee);
        else if (instr.op === OP.NEW) pushR(instr.ctor);
        else if (instr.op === OP.GET_INDEX) pushR(instr.key);
        else if (instr.op === OP.SET_PROP && typeof instr.propName === 'string' && ctrlProps.has(instr.propName)) {
          pushR(instr.value);
        }
      }
      const term = block.terminator;
      if (term) {
        if (term.op === OP.BRANCH) pushR(term.cond);
        else if (term.op === OP.THROW || (includeReturn && term.op === OP.RETURN)) pushR(term.value);
      }
    }
    while (stk.length > 0) {
      const r = stk.pop();
      const d = defs.get(r);
      if (!d) continue;
      if (d.op === OP.PHI) {
        for (const inc of d.incoming || []) {
          if (inc) pushR(inc.value);
        }
      } else if (d.op === OP.UN_OP) {
        pushR(d.operand);
      } else if (d.op === OP.BIN_OP) {
        pushR(d.left);
        pushR(d.right);
      } else if (d.op === OP.GET_PROP) {
        pushR(d.object);
      } else if (d.op === OP.GET_INDEX) {
        pushR(d.object);
        pushR(d.key);
      } else if (d.op === OP.CAST) {
        pushR(d.source);
      } else if (d.op === OP.COPY) {
        pushR(d.src || d.source);
      } else if (d.op === OP.CALL) {
        pushR(d.callee);
        pushR(d.thisArg);
        if (d.args) for (let i = 0; i < d.args.length; i++) pushR(d.args[i]);
      } else if (d.op === OP.NEW) {
        pushR(d.ctor);
        if (d.args) for (let i = 0; i < d.args.length; i++) pushR(d.args[i]);
      } else if (d.op === OP.ALLOC) {
        if (d.fields) for (const pair of d.fields) if (Array.isArray(pair)) pushR(pair[1]);
        if (d.entries) for (const e of d.entries) if (e) { pushR(e.valReg); pushR(e.keyReg); pushR(e.reg); }
        if (d.computed) for (const p of d.computed) if (p) { pushR(p.keyReg); pushR(p.valReg); }
      }
    }
    return out;
  };
  const ctrlRegs = computeSliceFromRoots(false);
  const ctrlOrRetRegs = computeSliceFromRoots(true);
  // Collect receiver registers of `.length` reads whose result feeds control
  // flow (`OP.BRANCH` / `OP.SWITCH`) so Array length-truthiness guards
  // (`if (errs.length === 0) sink(s)`) stay exact without blocking merges on
  // unrelated diagnostic arrays whose `.length` is never tested.
  const ctrlLengthRegs = new Set();
  if (ctrlProps.has('length')) {
    const branchCtrl = new Set();
    for (const [, s] of ctrlAfterPhis) {
      for (const r of s) branchCtrl.add(r);
    }
    for (const [, block] of cfg.blocks) {
      for (let ii = 0; ii < block.instructions.length; ii++) {
        const instr = block.instructions[ii];
        if (!instr || instr.op !== OP.GET_PROP || instr.propName !== 'length') continue;
        if (instr.dest == null || (!branchCtrl.has(instr.dest) && !ctrlOrRetRegs.has(instr.dest))) continue;
        if (typeof instr.object === 'string') {
          const stk = [instr.object];
          while (stk.length > 0) {
            const r = stk.pop();
            if (ctrlLengthRegs.has(r)) continue;
            ctrlLengthRegs.add(r);
            const d = defs.get(r);
            if (!d) continue;
            if (d.op === OP.COPY && typeof (d.src || d.source) === 'string') stk.push(d.src || d.source);
            else if (d.op === OP.LOAD_CELL && typeof d.cellReg === 'string') stk.push(d.cellReg);
            else if (d.op === OP.PHI && Array.isArray(d.incoming)) {
              for (let pi = 0; pi < d.incoming.length; pi++) {
                if (d.incoming[pi] && typeof d.incoming[pi].value === 'string') stk.push(d.incoming[pi].value);
              }
            }
          }
        }
      }
    }
  }
  const res = { ctrlAfterPhis, ctrlProps, ctrlRegs, ctrlOrRetRegs, ctrlLengthRegs };
  fn._controlRelevant = res;
  return res;
}

// Add `newState` to the variant list for `blockId`. Returns a
// descriptor: { added: boolean, variantIdx: number }.
//
// The equivalence check is on (regs, heap, fromBlock). Two
// variants that arrived from different predecessors keep
// separate entries even if their post-predecessor shapes happen
// to match, because their phis resolve against different
// incoming edges. Once phis are resolved and the state enters
// the block body, `fromBlock` is immaterial — we still use it

// True iterative Bourdoncle Weak Topological Ordering (WTO):
// Recursively decomposes every strongly connected component `comp` by
// emitting its entry head `header` (smallest Tarjan discovery index in
// `comp`), then decomposing `comp \ {header}` into its own topologically
// ordered sub-SCCs. Every loop (outer AND arbitrarily nested inner loops)
// is scheduled contiguously and strictly BEFORE any block reachable only
// after exiting that loop, and every back-edge `(u -> head)` satisfies
// `order(head) <= order(u)` while acyclic forward edges satisfy
// `order(u) < order(v)`. Strictly iterative (zero recursion).
function computeReversePostorder(cfg) {
  const order = new Map();
  let nextOrd = 0;

  // Iterative Tarjan SCC over `allowed` (or all reachable blocks when `allowed === null`),
  // seeded from `roots` in forward order so direct successors of an enclosing
  // WTO header always establish discovery indices before any fallback roots.
  const tarjanSccs = (allowed, roots) => {
    let nextIndex = 0;
    const index = new Map();
    const lowlink = new Map();
    const onStack = new Set();
    const tarjanStack = [];
    const sccsRev = [];

    for (let ri = 0; ri < roots.length; ri++) {
      const startBid = roots[ri];
      if (index.has(startBid)) continue;
      if (allowed && !allowed.has(startBid)) continue;
      const dfs = [{ blockId: startBid, childIndex: -1, succs: null }];
      while (dfs.length > 0) {
        const frame = dfs[dfs.length - 1];
        const bid = frame.blockId;
        if (frame.childIndex === -1) {
          index.set(bid, nextIndex);
          lowlink.set(bid, nextIndex);
          nextIndex++;
          tarjanStack.push(bid);
          onStack.add(bid);
          const blk = cfg.blocks.get(bid);
          frame.succs = (blk && blk.succs) ? blk.succs : [];
          frame.childIndex = frame.succs.length;
        }
        if (frame.childIndex > 0) {
          const next = frame.succs[--frame.childIndex];
          if (allowed && !allowed.has(next)) continue;
          if (!index.has(next)) {
            dfs.push({ blockId: next, childIndex: -1, succs: null });
          } else if (onStack.has(next)) {
            const nl = index.get(next);
            if (nl < lowlink.get(bid)) lowlink.set(bid, nl);
          }
          continue;
        }
        // Finished all children of `bid`.
        dfs.pop();
        if (dfs.length > 0) {
          const parentId = dfs[dfs.length - 1].blockId;
          const cl = lowlink.get(bid);
          if (cl < lowlink.get(parentId)) lowlink.set(parentId, cl);
        }
        if (lowlink.get(bid) === index.get(bid)) {
          const comp = [];
          while (true) {
            const w = tarjanStack.pop();
            onStack.delete(w);
            comp.push(w);
            if (w === bid) break;
          }
          sccsRev.push(comp);
        }
      }
    }
    return { sccsRev, index };
  };

  // Explicit LIFO work stack for iterative Bourdoncle WTO decomposition:
  // entries are either `{ emit: blockId }` or `{ allowed: Set|null, roots: BlockId[] }`.
  const work = [{ allowed: null, roots: [cfg.entry] }];
  while (work.length > 0) {
    const task = work.pop();
    if (task.emit !== undefined) {
      if (!order.has(task.emit)) order.set(task.emit, nextOrd++);
      continue;
    }
    const { sccsRev, index } = tarjanSccs(task.allowed, task.roots);
    // `sccsRev` is in reverse topological order: push index 0..len-1 onto LIFO
    // `work` so the topological-first SCC (`len - 1`) pops first.
    for (let si = 0; si < sccsRev.length; si++) {
      const comp = sccsRev[si];
      if (comp.length === 1) {
        work.push({ emit: comp[0] });
        continue;
      }
      // Component head: smallest Tarjan discovery index inside `comp`
      // (the loop header first entered from outside the SCC).
      let header = comp[0];
      let minIdx = index.get(header);
      for (let i = 1; i < comp.length; i++) {
        const idx = index.get(comp[i]);
        if (idx < minIdx) { minIdx = idx; header = comp[i]; }
      }
      const subAllowed = new Set(comp);
      subAllowed.delete(header);
      const subRoots = [];
      const seenRoot = new Set();
      const hdrBlk = cfg.blocks.get(header);
      if (hdrBlk && Array.isArray(hdrBlk.succs)) {
        for (let i = 0; i < hdrBlk.succs.length; i++) {
          const s = hdrBlk.succs[i];
          if (subAllowed.has(s) && !seenRoot.has(s)) {
            seenRoot.add(s);
            subRoots.push(s);
          }
        }
      }
      if (seenRoot.size < subAllowed.size) {
        const rem = [];
        for (const nid of subAllowed) {
          if (!seenRoot.has(nid)) rem.push(nid);
        }
        rem.sort((a, b) => index.get(a) - index.get(b));
        for (let i = 0; i < rem.length; i++) subRoots.push(rem[i]);
      }
      // LIFO order: push sub-decomposition first, then `header` on top so
      // `header` is emitted strictly before every node in `comp \ {header}`.
      work.push({ allowed: subAllowed, roots: subRoots });
      work.push({ emit: header });
    }
  }

  for (const [blockId] of cfg.blocks) {
    if (!order.has(blockId)) order.set(blockId, nextOrd++);
  }
  return order;
}

// bakePhis — eagerly resolve the target block's phis using the
// predecessor variant's state, writing the phi dest registers
// into the outgoing state. Called at terminator time so each
// enqueued successor variant carries its own correlated phi
// values. Phi resolution therefore happens exactly once, on the
// predecessor side of the edge — the block body skips PHI
// instructions entirely.
//
// The phi's `incoming` list is keyed by predecessor block id;
// we pick the entry whose `pred` matches `fromBlock` and read
// the source register from `predState` (the outgoing state of
// the predecessor, NOT from any pooled variantOutStates list).
// This is exactly the semantics of SSA phi resolution at the
// predecessor side of the edge, and it preserves cross-register
// correlation because every variant carries its own register
// map into the target block.
//
// If no incoming matches the predecessor (shouldn't happen for
// a well-formed CFG, but we stay total just in case), the phi
// dest is left unchanged — the target's existing value (if any)
// is preserved.
function bakePhis(targetBlock, predState, fromBlock, phiByPred) {
  let state = predState;
  let phiAliases = null;
  let singleDest = null;
  let singleVal = null;
  let batchMap = null;
  let anyRefProps = false;
  const hasDynOrDense = !!(predState && (predState.dynIdx || predState.denseRel));
  if (phiByPred) {
    const entries = phiByPred.get(fromBlock);
    if (!entries || entries.length === 0) return predState;
    for (let ei = 0; ei < entries.length; ei++) {
      const e = entries[ei];
      let selected;
      let selectedSrc = null;
      let srcCount = 1;
      if (e.src !== null) {
        selected = D.getReg(predState, e.src);
        selectedSrc = e.src;
      } else {
        const srcs = e.srcs;
        srcCount = srcs.length;
        selected = D.getReg(predState, srcs[0]);
        for (let si = 1; si < srcCount; si++) {
          selected = D.join(selected, D.getReg(predState, srcs[si]));
        }
      }
      if (selected != null) {
        if (selected && selected.refinedProps) anyRefProps = true;
        if (batchMap) {
          batchMap.set(e.dest, selected);
        } else if (singleDest === null) {
          singleDest = e.dest;
          singleVal = selected;
        } else {
          batchMap = new Map();
          batchMap.set(singleDest, singleVal);
          batchMap.set(e.dest, selected);
        }
        if (srcCount === 1 && selectedSrc != null && selectedSrc !== e.dest && hasDynOrDense) {
          if (!phiAliases) phiAliases = [];
          phiAliases.push([selectedSrc, e.dest]);
        }
      }
    }
  } else {
    const instrs = targetBlock.instructions;
    if (!instrs || instrs.length === 0 || instrs[0].op !== OP.PHI) return predState;
    for (let idx = 0; idx < instrs.length; idx++) {
      const instr = instrs[idx];
      if (instr.op !== OP.PHI) break;
      let selected = null;
      let selectedSrc = null;
      let srcCount = 0;
      const incoming = instr.incoming;
      for (let i = 0; i < incoming.length; i++) {
        const inc = incoming[i];
        if (inc.pred !== fromBlock) continue;
        const v = D.getReg(predState, inc.value);
        selected = selected == null ? v : D.join(selected, v);
        selectedSrc = inc.value;
        srcCount++;
      }
      if (selected != null) {
        if (selected && selected.refinedProps) anyRefProps = true;
        if (batchMap) {
          batchMap.set(instr.dest, selected);
        } else if (singleDest === null) {
          singleDest = instr.dest;
          singleVal = selected;
        } else {
          batchMap = new Map();
          batchMap.set(singleDest, singleVal);
          batchMap.set(instr.dest, selected);
        }
        if (srcCount === 1 && selectedSrc != null && selectedSrc !== instr.dest && hasDynOrDense) {
          if (!phiAliases) phiAliases = [];
          phiAliases.push([selectedSrc, instr.dest]);
        }
      }
    }
  }
  if (batchMap) {
    state = D.setRegsBatch(state, batchMap, anyRefProps);
  } else if (singleDest !== null) {
    state = D.setReg(state, singleDest, singleVal);
  }
  if (phiAliases && state.dynIdx) {
    const preDi = predState.dynIdx;
    for (let i = 0; i < phiAliases.length; i++) {
      const srcReg = phiAliases[i][0];
      const dstReg = phiAliases[i][1];
      for (const dk in preDi) {
        const pe = preDi[dk];
        if (!pe || (pe.partial && !pe.specialOnly)) continue;
        if (!Object.prototype.hasOwnProperty.call(state.dynIdx, dk)) continue;
        if ((!pe.partial && pe.aliasReg === srcReg) || (pe.sameValRegs && pe.sameValRegs.indexOf(srcReg) !== -1)) {
          state = D.addDynIdxSameValReg(state, dk, dstReg);
        }
      }
    }
  }
  if (phiAliases && predState && predState.denseRel) {
    state = D.aliasDenseRelPhis(state, predState.denseRel, phiAliases);
  }
  return state;
}

// computeSingleUseReadRegs(cfg, fn) — returns the Set of SSA registers whose
// total static use count across the entire function CFG (instructions, PHIs,
// captures, liveBindings, and terminators) is exactly 1, and whose sole use is
// as the receiver of a pure property/index read (`OP.GET_PROP` or `OP.GET_INDEX`).
// Merging a 1-diff pair on such a register (`obj || {}`, `events || Object.create(null)`)
// into a Disjunct preserves 100% of precision (zero correlation with any other
// register or second read, and zero strong-vs-weak mutation risk) while
// preventing 2^k exponential variant blowup across fallback chains.
function computeSingleUseReadRegs(cfg, fn) {
  const useCount = new Map();
  const singleReadOk = new Set();
  const noteUse = (r, isPureObjRead) => {
    if (typeof r !== 'string') return;
    const prev = useCount.get(r) || 0;
    const next = prev + 1;
    useCount.set(r, next);
    if (next === 1 && isPureObjRead) singleReadOk.add(r);
    else if (next > 1) singleReadOk.delete(r);
  };
  const seenLb = new Set();
  const noteLiveBindings = (lb) => {
    if (!lb || seenLb.has(lb)) return;
    const proto = Object.getPrototypeOf(lb);
    if (proto && seenLb.has(proto)) {
      seenLb.add(lb);
      const ks = Object.keys(lb);
      for (let ki = 0; ki < ks.length; ki++) noteUse(lb[ks[ki]], false);
      return;
    }
    seenLb.add(lb);
    for (const k in lb) noteUse(lb[k], false);
  };
  if (fn) {
    if (fn._finalScope) {
      for (const k in fn._finalScope) noteUse(fn._finalScope[k], false);
    }
    if (fn._finalSlotRegs) {
      for (const k in fn._finalSlotRegs) noteUse(fn._finalSlotRegs[k], false);
    }
    if (fn._exitSlotFallbackCopies) {
      for (let ci = 0; ci < fn._exitSlotFallbackCopies.length; ci++) {
        noteUse(fn._exitSlotFallbackCopies[ci][1], false);
      }
    }
    if (Array.isArray(fn.returns)) {
      for (let i = 0; i < fn.returns.length; i++) noteUse(fn.returns[i], false);
    }
  }
  for (const [, block] of cfg.blocks) {
    for (let ii = 0; ii < block.instructions.length; ii++) {
      const instr = block.instructions[ii];
      switch (instr.op) {
        case OP.PHI:
          if (instr.incoming) {
            for (let i = 0; i < instr.incoming.length; i++) {
              noteUse(instr.incoming[i] && instr.incoming[i].value, false);
            }
          }
          break;
        case OP.YIELD:
          noteUse(instr.value, false);
          break;
        case OP.GET_PROP:
          noteUse(instr.object, true);
          noteUse(instr.superFallbackThis, false);
          break;
        case OP.GET_INDEX:
          noteUse(instr.object, true);
          noteUse(instr.key, false);
          noteUse(instr.superFallbackThis, false);
          break;
        case OP.SET_PROP:
        case OP.DELETE_PROP:
          noteUse(instr.object, false);
          noteUse(instr.value, false);
          break;
        case OP.SET_INDEX:
        case OP.DELETE_INDEX:
          noteUse(instr.object, false);
          noteUse(instr.key, false);
          noteUse(instr.value, false);
          break;
        case OP.SET_GLOBAL:
          noteUse(instr.value, false);
          break;
        case OP.BIN_OP:
          noteUse(instr.left, false);
          noteUse(instr.right, false);
          break;
        case OP.UN_OP:
          noteUse(instr.operand, false);
          break;
        case OP.ALLOC:
          if (instr.entries) {
            for (let i = 0; i < instr.entries.length; i++) {
              const e = instr.entries[i];
              if (e) { noteUse(e.valReg, false); noteUse(e.keyReg, false); noteUse(e.reg, false); }
            }
          }
          if (instr.fields) {
            for (const pair of instr.fields) {
              if (Array.isArray(pair)) noteUse(pair[1], false);
            }
          }
          if (instr.getters) {
            for (const pair of instr.getters) {
              if (Array.isArray(pair)) noteUse(pair[1], false);
            }
          }
          if (instr.setters) {
            for (const pair of instr.setters) {
              if (Array.isArray(pair)) noteUse(pair[1], false);
            }
          }
          if (instr.meta) {
            for (const pair of instr.meta) {
              if (Array.isArray(pair)) noteUse(pair[1], false);
            }
          }
          if (instr.spreads) {
            for (let i = 0; i < instr.spreads.length; i++) {
              const sp = instr.spreads[i];
              if (typeof sp === 'string') noteUse(sp, false);
              else if (sp && sp.reg) noteUse(sp.reg, false);
            }
          }
          if (instr.elements) {
            for (let i = 0; i < instr.elements.length; i++) noteUse(instr.elements[i], false);
          }
          if (instr.properties) {
            for (const k in instr.properties) noteUse(instr.properties[k], false);
          }
          if (instr.computed) {
            for (let i = 0; i < instr.computed.length; i++) {
              noteUse(instr.computed[i].keyReg, false);
              noteUse(instr.computed[i].valReg, false);
            }
          }
          noteUse(instr.restSource, false);
          break;
        case OP.FUNC:
          if (instr.captures) {
            for (let i = 0; i < instr.captures.length; i++) {
              const c = instr.captures[i];
              if (c) { noteUse(c.outerReg, false); noteUse(c.finalOuterReg, false); }
            }
          }
          break;
        case OP.CALL:
          noteUse(instr.callee, false);
          noteUse(instr.thisArg, false);
          if (instr.args) {
            for (let i = 0; i < instr.args.length; i++) noteUse(instr.args[i], false);
          }
          if (instr.liveBindings) noteLiveBindings(instr.liveBindings);
          break;
        case OP.NEW:
          noteUse(instr.ctor, false);
          if (instr.args) {
            for (let i = 0; i < instr.args.length; i++) noteUse(instr.args[i], false);
          }
          if (instr.liveBindings) noteLiveBindings(instr.liveBindings);
          break;
        case OP.CAST:
          noteUse(instr.source, false);
          noteUse(instr.catchFallbackReg, false);
          break;
        case OP.OPAQUE:
          noteUse(instr.catchFallbackReg, false);
          noteUse(instr.savedThrowReg, false);
          noteUse(instr.savedDefReg, false);
          break;
        default:
          break;
      }
    }
    const term = block.terminator;
    if (term) {
      if (term.op === OP.RETURN || term.op === OP.THROW) {
        noteUse(term.value, false);
        if (term.op === OP.RETURN && term.exitSlotCopies) {
          for (let ci = 0; ci < term.exitSlotCopies.length; ci++) {
            noteUse(term.exitSlotCopies[ci][1], false);
          }
        }
      }
      else if (term.op === OP.BRANCH) noteUse(term.cond, false);
      else if (term.op === OP.SWITCH) {
        noteUse(term.discriminant, false);
        if (term.cases) {
          for (let i = 0; i < term.cases.length; i++) noteUse(term.cases[i].test, false);
        }
      }
    }
  }
  return singleReadOk;
}

// Compute per-block future-use `state.dynIdx` relevance (`Map<BlockId, Rel>`).
// An entry `dk = objPart + '\0' + keyPart` can only affect downstream semantics
// from block `B` if some block reachable from `B` (before the referenced SSA
// registers are redefined) can consult it via `GET_INDEX`, `refineClosureCellIfRead`,
// `universalArrGuardLoops`, `SET_INDEX` correlated-copy lookup, `BRANCH`
// implicit-proto-key refinement, `PHI` aliasing, `CALL`/`NEW` rebinding or
// identity propagation, or `RETURN` exit rebinding.
// Strictly iterative fixed point; zero precision loss; cached on `fn._dynBlockRelevance`.
function computeBlockDynIdxRelevance(fn, defs, universalGuardLoopOfBlock, universalArrGuardLoops) {
  if (!fn || !fn.cfg || !fn.cfg.blocks || fn.hasDirectEval) return null;
  if (fn._dynBlockRelevance) return fn._dynBlockRelevance;
  const cfg = fn.cfg;
  const blocks = cfg.blocks;
  const numBlocks = blocks.size;
  if (numBlocks === 0) {
    const empty = new Map();
    fn._dynBlockRelevance = empty;
    return empty;
  }

  // Statically over-approximate all possible outputs of `resolveDynRef(state, defs, reg)`
  // (which peels COPY / unary `+` / single-level uniform PHI / GET_PROP).
  const peelSimpleStatic = (reg) => {
    const regs = [];
    const props = [];
    let mayBeCell = false;
    let cur = reg;
    const seen = new Set();
    while (typeof cur === 'string' && !seen.has(cur)) {
      seen.add(cur);
      regs.push(cur);
      const d = defs ? defs.get(cur) : null;
      if (!d) break;
      if (d.op === OP.COPY && typeof d.src === 'string') {
        cur = d.src;
        continue;
      }
      if (d.op === OP.UN_OP && d.operator === '+' && typeof d.operand === 'string') {
        cur = d.operand;
        continue;
      }
      if (d.op === OP.GET_PROP && typeof d.propName === 'string' && !d.superProp && !d.propKind) {
        props.push(d.propName);
        if (d.propName === 'v') mayBeCell = true;
      }
      break;
    }
    return { regs, props, mayBeCell, lastReg: cur };
  };

  const partCache = new Map();
  const staticDynParts = (reg) => {
    if (typeof reg !== 'string') return null;
    let cached = partCache.get(reg);
    if (cached !== undefined) return cached;
    const direct = peelSimpleStatic(reg);
    const d = defs ? defs.get(direct.lastReg) : null;
    if (d && d.op === OP.PHI && Array.isArray(d.incoming) && d.incoming.length > 0) {
      let commonRegs = null;
      let commonProps = null;
      let commonCell = true;
      for (let i = 0; i < d.incoming.length; i++) {
        const inc = d.incoming[i];
        if (!inc || typeof inc.value !== 'string') {
          commonRegs = null;
          commonProps = null;
          commonCell = false;
          break;
        }
        const sub = peelSimpleStatic(inc.value);
        if (i === 0) {
          commonRegs = sub.regs.slice();
          commonProps = sub.props.slice();
          commonCell = sub.mayBeCell;
        } else {
          if (commonRegs && commonRegs.length > 0) {
            commonRegs = commonRegs.filter(r => sub.regs.indexOf(r) !== -1);
          }
          if (commonProps && commonProps.length > 0) {
            commonProps = commonProps.filter(p => sub.props.indexOf(p) !== -1);
          }
          if (!sub.mayBeCell) commonCell = false;
        }
      }
      if (commonRegs) {
        for (let i = 0; i < commonRegs.length; i++) {
          if (direct.regs.indexOf(commonRegs[i]) === -1) direct.regs.push(commonRegs[i]);
        }
      }
      if (commonProps) {
        for (let i = 0; i < commonProps.length; i++) {
          if (direct.props.indexOf(commonProps[i]) === -1) direct.props.push(commonProps[i]);
        }
      }
      if (commonCell) direct.mayBeCell = true;
    }
    cached = { regs: direct.regs, props: direct.props, mayBeCell: direct.mayBeCell };
    partCache.set(reg, cached);
    return cached;
  };

  const bidList = new Array(numBlocks);
  const bidToIdx = new Map();
  let seq = 0;
  for (const [bid] of blocks) {
    bidList[seq] = bid;
    bidToIdx.set(bid, seq++);
  }

  const bodyDef = new Array(numBlocks);
  const phiDef = new Array(numBlocks);
  const succIdx = new Array(numBlocks);
  const predIdx = new Array(numBlocks);
  const rels = new Array(numBlocks);

  const addParts = (target, parts, defSoFar) => {
    if (!parts) return;
    for (let i = 0; i < parts.regs.length; i++) {
      const r = parts.regs[i];
      if (!defSoFar || !defSoFar.has(r)) target.regs.add(r);
    }
    for (let i = 0; i < parts.props.length; i++) {
      target.props.add(parts.props[i]);
    }
    if (parts.mayBeCell) target.mayBeCell = true;
  };

  for (let bi = 0; bi < numBlocks; bi++) {
    const bid = bidList[bi];
    const block = blocks.get(bid);
    const def = new Set();
    const pDef = new Set();
    const rel = {
      idxObj: { regs: new Set(), props: new Set(), mayBeCell: false },
      idxKey: { regs: new Set(), props: new Set(), mayBeCell: false },
      corrKey: { regs: new Set(), props: new Set(), mayBeCell: false },
      corrValRegs: new Set(),
      branchKeyRegs: new Set(),
      callArgRegs: new Set(),
      phiSrcRegs: new Set(),
      canReachCall: false,
      canReachReturn: false,
    };

    for (let ii = 0; ii < block.instructions.length; ii++) {
      const instr = block.instructions[ii];
      if (!instr) continue;
      if (instr.op === OP.PHI) {
        if (instr.dest != null) pDef.add(instr.dest);
        continue;
      }
      if (instr.op === OP.GET_INDEX) {
        addParts(rel.idxObj, staticDynParts(instr.object), def);
        addParts(rel.idxKey, staticDynParts(instr.key), def);
      } else if (instr.op === OP.SET_INDEX) {
        addParts(rel.corrKey, staticDynParts(instr.key), def);
        if (typeof instr.value === 'string' && !def.has(instr.value)) {
          rel.corrValRegs.add(instr.value);
        }
      } else if (instr.op === OP.CALL) {
        rel.canReachCall = true;
        if (typeof instr.thisArg === 'string' && !def.has(instr.thisArg)) {
          rel.callArgRegs.add(instr.thisArg);
        }
        if (instr.args) {
          for (let ai = 0; ai < instr.args.length; ai++) {
            const ar = instr.args[ai];
            if (typeof ar === 'string' && !def.has(ar)) rel.callArgRegs.add(ar);
          }
        }
      } else if (instr.op === OP.NEW) {
        rel.canReachCall = true;
        if (instr.args) {
          for (let ai = 0; ai < instr.args.length; ai++) {
            const ar = instr.args[ai];
            if (typeof ar === 'string' && !def.has(ar)) rel.callArgRegs.add(ar);
          }
        }
      }
      if (instr.dest != null) def.add(instr.dest);
    }

    if (universalGuardLoopOfBlock && universalArrGuardLoops) {
      const guardHdrs = universalGuardLoopOfBlock.get(bid);
      if (guardHdrs) {
        for (let gi = 0; gi < guardHdrs.length; gi++) {
          const gm = universalArrGuardLoops.get(guardHdrs[gi]);
          if (!gm) continue;
          addParts(rel.idxObj, staticDynParts(gm.arrReg), def);
          addParts(rel.idxKey, staticDynParts(gm.idxReg), def);
        }
      }
    }

    const term = block.terminator;
    if (term) {
      const sliceRoots = [];
      if (term.op === OP.RETURN) {
        rel.canReachReturn = true;
        if (typeof term.value === 'string') {
          const rd = defs ? defs.get(term.value) : null;
          if (rd && (rd.op === OP.PHI || (rd.op === OP.UN_OP && rd.operator === '!') ||
              (rd.op === OP.BIN_OP && (rd.operator === '===' || rd.operator === '!==' ||
                rd.operator === '==' || rd.operator === '!=' || rd.operator === '<' ||
                rd.operator === '<=' || rd.operator === '>' || rd.operator === '>=' ||
                rd.operator === 'in' || rd.operator === 'instanceof')) ||
              (rd.op === OP.CALL && (rd.methodName === 'has' || rd.methodName === 'includes' ||
                rd.methodName === 'isArray' || rd.methodName === 'test' ||
                rd.methodName === 'hasOwn' || rd.methodName === 'hasOwnProperty')))) {
            sliceRoots.push(term.value);
          }
        }
      } else if (term.op === OP.BRANCH && typeof term.cond === 'string') {
        sliceRoots.push(term.cond);
      } else if (term.op === OP.SWITCH) {
        if (typeof term.discriminant === 'string') sliceRoots.push(term.discriminant);
        if (term.cases) {
          for (let ci = 0; ci < term.cases.length; ci++) {
            if (term.cases[ci] && typeof term.cases[ci].test === 'string') {
              sliceRoots.push(term.cases[ci].test);
            }
          }
        }
      }
      if (sliceRoots.length > 0 && defs) {
        const seenSlice = new Set(sliceRoots);
        const stk = sliceRoots.slice();
        while (stk.length > 0) {
          const r = stk.pop();
          if (!def.has(r)) rel.branchKeyRegs.add(r);
          const d = defs.get(r);
          if (!d) continue;
          if (d.op === OP.GET_INDEX) {
            if (typeof d.key === 'string' && !def.has(d.key)) rel.branchKeyRegs.add(d.key);
            continue;
          }
          const next = [];
          if (d.op === OP.PHI) {
            if (d.incoming) {
              for (let ii = 0; ii < d.incoming.length; ii++) {
                const inc = d.incoming[ii];
                if (inc && typeof inc.value === 'string') next.push(inc.value);
              }
            }
          } else if (d.op === OP.UN_OP) {
            next.push(d.operand);
          } else if (d.op === OP.BIN_OP) {
            next.push(d.left, d.right);
          } else if (d.op === OP.GET_PROP) {
            next.push(d.object);
          } else if (d.op === OP.CALL) {
            next.push(d.callee, d.thisArg);
            if (d.args) for (let ai = 0; ai < d.args.length; ai++) next.push(d.args[ai]);
          }
          for (let ni = 0; ni < next.length; ni++) {
            const nr = next[ni];
            if (typeof nr === 'string' && !seenSlice.has(nr)) {
              seenSlice.add(nr);
              stk.push(nr);
            }
          }
        }
      }
    }

    bodyDef[bi] = def;
    phiDef[bi] = pDef;
    rels[bi] = rel;

    const sc = block.succs;
    if (sc && sc.length > 0) {
      const sArr = [];
      for (let si = 0; si < sc.length; si++) {
        const sIdx = bidToIdx.get(sc[si]);
        if (sIdx !== undefined) sArr.push(sIdx);
      }
      succIdx[bi] = sArr.length > 0 ? sArr : null;
    } else {
      succIdx[bi] = null;
    }
    const pr = block.preds;
    if (pr && pr.length > 0) {
      const pArr = [];
      for (let pi = 0; pi < pr.length; pi++) {
        const pIdx = bidToIdx.get(pr[pi]);
        if (pIdx !== undefined) pArr.push(pIdx);
      }
      predIdx[bi] = pArr.length > 0 ? pArr : null;
    } else {
      predIdx[bi] = null;
    }
  }

  // Seed `phiSrcRegs` for edges feeding successor PHIs (matching `bakePhis` L1411).
  const liveMap = fn._liveAfterPhis || null;
  for (let bi = 0; bi < numBlocks; bi++) {
    const sc = succIdx[bi];
    if (!sc) continue;
    const bid = bidList[bi];
    const def = bodyDef[bi];
    for (let si = 0; si < sc.length; si++) {
      const sBid = bidList[sc[si]];
      const sBlk = blocks.get(sBid);
      if (!sBlk || !sBlk.instructions) continue;
      const sLive = liveMap ? liveMap.get(sBid) : null;
      for (let ii = 0; ii < sBlk.instructions.length; ii++) {
        const ins = sBlk.instructions[ii];
        if (!ins || ins.op !== OP.PHI || ins.dest == null) continue;
        if (sLive && !sLive.has(ins.dest)) continue;
        if (!ins.incoming) continue;
        for (let ki = 0; ki < ins.incoming.length; ki++) {
          const inc = ins.incoming[ki];
          if (inc && inc.pred === bid && typeof inc.value === 'string' && inc.value !== ins.dest) {
            if (!def.has(inc.value)) {
              rels[bi].phiSrcRegs.add(inc.value);
            }
          }
        }
      }
    }
  }

  const unionKilledSet = (dst, src, killA, killB) => {
    let grew = false;
    for (const r of src) {
      if ((killA && killA.has(r)) || (killB && killB.has(r))) continue;
      if (!dst.has(r)) {
        dst.add(r);
        grew = true;
      }
    }
    return grew;
  };
  const unionProps = (dst, src) => {
    let grew = false;
    for (const p of src) {
      if (!dst.has(p)) {
        dst.add(p);
        grew = true;
      }
    }
    return grew;
  };

  const wl = new Int32Array(numBlocks);
  const inWl = new Uint8Array(numBlocks);
  let wlTop = 0;
  for (let bi = 0; bi < numBlocks; bi++) {
    wl[wlTop++] = bi;
    inWl[bi] = 1;
  }
  while (wlTop > 0) {
    const bi = wl[--wlTop];
    inWl[bi] = 0;
    const sc = succIdx[bi];
    if (!sc) continue;
    const dst = rels[bi];
    const bDef = bodyDef[bi];
    let grew = false;
    for (let si = 0; si < sc.length; si++) {
      const sIdx = sc[si];
      const src = rels[sIdx];
      const sPhiDef = phiDef[sIdx];
      if (unionKilledSet(dst.idxObj.regs, src.idxObj.regs, sPhiDef, bDef)) grew = true;
      if (unionProps(dst.idxObj.props, src.idxObj.props)) grew = true;
      if (src.idxObj.mayBeCell && !dst.idxObj.mayBeCell) { dst.idxObj.mayBeCell = true; grew = true; }
      if (unionKilledSet(dst.idxKey.regs, src.idxKey.regs, sPhiDef, bDef)) grew = true;
      if (unionProps(dst.idxKey.props, src.idxKey.props)) grew = true;
      if (src.idxKey.mayBeCell && !dst.idxKey.mayBeCell) { dst.idxKey.mayBeCell = true; grew = true; }
      if (unionKilledSet(dst.corrKey.regs, src.corrKey.regs, sPhiDef, bDef)) grew = true;
      if (unionProps(dst.corrKey.props, src.corrKey.props)) grew = true;
      if (src.corrKey.mayBeCell && !dst.corrKey.mayBeCell) { dst.corrKey.mayBeCell = true; grew = true; }
      if (unionKilledSet(dst.corrValRegs, src.corrValRegs, sPhiDef, bDef)) grew = true;
      if (unionKilledSet(dst.branchKeyRegs, src.branchKeyRegs, sPhiDef, bDef)) grew = true;
      if (unionKilledSet(dst.callArgRegs, src.callArgRegs, sPhiDef, bDef)) grew = true;
      if (unionKilledSet(dst.phiSrcRegs, src.phiSrcRegs, sPhiDef, bDef)) grew = true;
      if (src.canReachCall && !dst.canReachCall) { dst.canReachCall = true; grew = true; }
      if (src.canReachReturn && !dst.canReachReturn) { dst.canReachReturn = true; grew = true; }
    }
    if (grew) {
      const pr = predIdx[bi];
      if (pr) {
        for (let pi = 0; pi < pr.length; pi++) {
          const pIdx = pr[pi];
          if (!inWl[pIdx]) {
            inWl[pIdx] = 1;
            wl[wlTop++] = pIdx;
          }
        }
      }
    }
  }

  const out = new Map();
  for (let bi = 0; bi < numBlocks; bi++) {
    out.set(bidList[bi], rels[bi]);
  }
  fn._dynBlockRelevance = out;
  return out;
}

module.exports = {
  buildDefs,
  computeBlockLiveIn,
  computeBlockDynIdxRelevance,
  computeControlRelevant,
  computeReversePostorder,
  computeSingleUseReadRegs,
  bakePhis,
};
