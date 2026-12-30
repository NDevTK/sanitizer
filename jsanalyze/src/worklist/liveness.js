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
              const k = ownKs[ki];
              const pv = proto[k];
              if (pv !== undefined && pv !== node[k] && typeof pv === 'string' && regToIdx.has(pv)) {
                shadows = true;
                break;
              }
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

  const entryLiveIdx = lBidToIdx.get(cfg.entry);
  let rpoPos = null;
  let rpoOrder = null;
  let rpoLen = 0;
  const ensureRpo = () => {
    if (rpoPos !== null) return;
    rpoPos = new Int32Array(numLiveBlocks);
    rpoPos.fill(-1);
    rpoOrder = new Int32Array(numLiveBlocks);
    rpoLen = 0;
    if (entryLiveIdx === undefined) return;
    const seenDfs = new Uint8Array(numLiveBlocks);
    const dfsNode = new Int32Array(numLiveBlocks);
    const dfsChild = new Int32Array(numLiveBlocks);
    const postBuf = new Int32Array(numLiveBlocks);
    let postLen = 0;
    seenDfs[entryLiveIdx] = 1;
    dfsNode[0] = entryLiveIdx;
    dfsChild[0] = 0;
    let sp = 1;
    while (sp > 0) {
      const top = sp - 1;
      const cur = dfsNode[top];
      const sc = succIndices[cur];
      const ci = dfsChild[top];
      if (sc && ci < sc.length) {
        dfsChild[top] = ci + 1;
        const nxt = sc[ci];
        if (!seenDfs[nxt]) {
          seenDfs[nxt] = 1;
          dfsNode[sp] = nxt;
          dfsChild[sp] = 0;
          sp++;
        }
      } else {
        postBuf[postLen++] = cur;
        sp--;
      }
    }
    rpoLen = postLen;
    for (let i = 0; i < postLen; i++) {
      const b = postBuf[postLen - 1 - i];
      rpoOrder[i] = b;
      rpoPos[b] = i;
    }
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

    const phiBlockMap = new Map();
    for (const [pbid, phis] of blockPhis) {
      if (!phis) continue;
      for (let pi = 0; pi < phis.length; pi++) {
        const phi = phis[pi];
        if (phi && phi.dest != null) phiBlockMap.set(phi.dest, pbid);
      }
    }
    ensureRpo();
    const isBackEdgeBid = (predBid, targetBid) => {
      const pIdx = lBidToIdx.get(predBid);
      const tIdx = lBidToIdx.get(targetBid);
      if (pIdx === undefined || tIdx === undefined) return false;
      const pp = rpoPos[pIdx];
      const tp = rpoPos[tIdx];
      return pp !== -1 && tp !== -1 && pp >= tp;
    };
    const isConstFalsyOrNonPos = (reg) => {
      const dd = defs.get(reg);
      if (!dd || dd.op !== OP.CONST) return false;
      return !dd.value || (typeof dd.value === 'number' && dd.value <= 0);
    };
    // Return the exact incoming entries of `phiInstr` that `refine.js` /
    // `refine/*.js` can step through:
    //   1. Same-block PHI (`phiBid === curUseBid` when `allowSameBlock`),
    //   2. Acyclic 2-incoming short-circuit `&&` / `||` PHI,
    //   3. Single non-self / single non-const-falsy incoming PHI (`[entry, self]`
    //      or `cond ? arr.length : 0`).
    // Arbitrary loop-carried or multi-branch assignment PHIs are never walked by
    // `refineStep`, so skipping them prevents bloating `_branchPhiRefRegs` with
    // hundreds of dead loop registers.
    const getRefinablePhiIncoming = (phiInstr, curUseBid, allowSameBlock) => {
      const incs = phiInstr && phiInstr.incoming;
      if (!Array.isArray(incs) || incs.length === 0) return null;
      const phiBid = phiBlockMap.get(phiInstr.dest);
      if (allowSameBlock && phiBid === curUseBid) {
        return incs;
      }
      if (incs.length === 2 && phiBid != null &&
          !isBackEdgeBid(incs[0].pred, phiBid) && !isBackEdgeBid(incs[1].pred, phiBid)) {
        for (let idx = 0; idx < 2; idx++) {
          const shortInc = incs[idx];
          const rhsInc = incs[1 - idx];
          const predBlk = cfg.blocks.get(shortInc.pred);
          const pt = predBlk && predBlk.terminator;
          if (!pt || pt.op !== OP.BRANCH) continue;
          const lhsReg = pt.cond;
          const sd = defs.get(shortInc.value);
          const isConstBool = !!(sd && sd.op === OP.CONST && typeof sd.value === 'boolean');
          if ((pt.trueTarget === phiBid || pt.falseTarget === phiBid) &&
              (shortInc.value === lhsReg || isConstBool)) {
            if (typeof lhsReg === 'string' && lhsReg !== shortInc.value) {
              return [shortInc, rhsInc, { pred: shortInc.pred, value: lhsReg }];
            }
            return incs;
          }
          if (lhsReg === shortInc.value && pt.trueTarget === rhsInc.pred) {
            return incs;
          }
        }
      }
      let cand = null;
      let multi = false;
      for (let i = 0; i < incs.length; i++) {
        const iv = incs[i] && incs[i].value;
        if (iv == null || iv === phiInstr.dest || isConstFalsyOrNonPos(iv)) continue;
        if (cand === null) cand = iv;
        else if (cand !== iv) { multi = true; break; }
      }
      if (!multi && cand !== null) {
        const filtered = [];
        for (let i = 0; i < incs.length; i++) {
          if (incs[i] && incs[i].value === cand) filtered.push(incs[i]);
        }
        return filtered.length > 0 ? filtered : null;
      }
      return null;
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
          const topIncs = getRefinablePhiIncoming(d, bid, true);
          if (!topIncs) continue;
          let refSet = branchPhiRefRegs.get(bid);
          if (!refSet) { refSet = new Set(); branchPhiRefRegs.set(bid, refSet); }
          const phiVisited = new Set([r]);
          const phiQueue = [topIncs];
          while (phiQueue.length > 0) {
            const curIncs = phiQueue.pop();
            for (let ci = 0; ci < curIncs.length; ci++) {
              const inc = curIncs[ci];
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
                      const subIncs = getRefinablePhiIncoming(pd, bid, false);
                      if (subIncs) phiQueue.push(subIncs);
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
    const numBlocks = numLiveBlocks;
    const liveArr = new Array(numBlocks);
    for (let i = 0; i < numBlocks; i++) {
      liveArr[i] = liveAfterPhis.get(lBidList[i]) || null;
    }
    const entryIdx = entryLiveIdx;
    ensureRpo();
    // Cooper-Harvey-Kennedy immediate dominators in O(E) reusing `rpoOrder` / `rpoPos`.
    const idom = new Int32Array(numBlocks);
    idom.fill(-1);
    if (entryIdx !== undefined && rpoLen > 0) {
      idom[entryIdx] = entryIdx;
      const intersect = (a, b) => {
        let f1 = a;
        let f2 = b;
        while (f1 !== f2) {
          while (rpoPos[f1] > rpoPos[f2]) f1 = idom[f1];
          while (rpoPos[f2] > rpoPos[f1]) f2 = idom[f2];
        }
        return f1;
      };
      let changed = true;
      while (changed) {
        changed = false;
        for (let ri = 1; ri < rpoLen; ri++) {
          const b = rpoOrder[ri];
          const pr = predIndices[b];
          if (!pr) continue;
          let newIdom = -1;
          for (let pi = 0; pi < pr.length; pi++) {
            const p = pr[pi];
            if (idom[p] === -1) continue;
            newIdom = (newIdom === -1) ? p : intersect(p, newIdom);
          }
          if (newIdom !== -1 && idom[b] !== newIdom) {
            idom[b] = newIdom;
            changed = true;
          }
        }
      }
    }
    const doesDom = (defIdx, useIdx) => {
      if (defIdx === useIdx) return true;
      if (rpoPos[useIdx] === -1) return false;
      if (defIdx === entryIdx) return true;
      if (rpoPos[defIdx] === -1 || rpoPos[defIdx] > rpoPos[useIdx]) return false;
      let cur = useIdx;
      while (cur !== defIdx && cur !== entryIdx && cur !== -1) {
        const next = idom[cur];
        if (next === cur) break;
        cur = next;
      }
      return cur === defIdx;
    };

    const domRegToIdx = new Map();
    const domRegList = [];
    const domRegDefIdx = [];
    const domSeeds = []; // flat [useIdx, rid]
    const nonDomGroups = []; // { useIdx, defIdx, regs }

    const origEntries = Array.from(branchPhiRefRegs.entries());
    for (let ei = 0; ei < origEntries.length; ei++) {
      const [useBid, refSet] = origEntries[ei];
      const useIdx = lBidToIdx.get(useBid);
      if (useIdx === undefined || rpoPos[useIdx] === -1) continue;
      const nonDomByDef = new Map();
      for (const r of refSet) {
        const defBid = defBlockOf.get(r) || cfg.entry;
        if (!defBid || defBid === useBid) continue;
        const defIdx = lBidToIdx.get(defBid);
        if (defIdx === undefined || rpoPos[defIdx] === -1) continue;
        if (doesDom(defIdx, useIdx)) {
          let rid = domRegToIdx.get(r);
          if (rid === undefined) {
            rid = domRegList.length;
            domRegToIdx.set(r, rid);
            domRegList.push(r);
            domRegDefIdx.push(defIdx);
          }
          domSeeds.push(useIdx, rid);
        } else {
          let arr = nonDomByDef.get(defIdx);
          if (!arr) { arr = []; nonDomByDef.set(defIdx, arr); }
          arr.push(r);
        }
      }
      for (const [defIdx, regs] of nonDomByDef) {
        nonDomGroups.push({ useIdx, defIdx, regs });
      }
    }

    // Single-pass bitset backward fixpoint for all dominating (defIdx, useIdx) pairs:
    // every block reached backward from `useIdx` without crossing `defIdx` is
    // guaranteed dominated by (and forward-reachable from) `defIdx`.
    if (domRegList.length > 0) {
      const domWords = (domRegList.length + 31) >>> 5;
      const domBits = new Int32Array(numBlocks * domWords);
      const domNotKill = new Int32Array(numBlocks * domWords);
      domNotKill.fill(-1);
      for (let rid = 0; rid < domRegList.length; rid++) {
        const dIdx = domRegDefIdx[rid];
        domNotKill[dIdx * domWords + (rid >>> 5)] &= ~(1 << (rid & 31));
      }
      const wl = new Int32Array(numBlocks);
      const inWl = new Uint8Array(numBlocks);
      let wlTop = 0;
      for (let si = 0; si < domSeeds.length; si += 2) {
        const uIdx = domSeeds[si];
        const rid = domSeeds[si + 1];
        const w = rid >>> 5;
        const mask = 1 << (rid & 31);
        const pr = predIndices[uIdx];
        if (!pr) continue;
        for (let pi = 0; pi < pr.length; pi++) {
          const pIdx = pr[pi];
          if (rpoPos[pIdx] === -1) continue;
          const pOff = pIdx * domWords + w;
          if ((domNotKill[pOff] & mask) === 0) continue;
          const prev = domBits[pOff];
          const next = prev | mask;
          if (next !== prev) {
            domBits[pOff] = next;
            if (!inWl[pIdx]) { inWl[pIdx] = 1; wl[wlTop++] = pIdx; }
          }
        }
      }
      while (wlTop > 0) {
        const bIdx = wl[--wlTop];
        inWl[bIdx] = 0;
        const pr = predIndices[bIdx];
        if (!pr) continue;
        const bBase = bIdx * domWords;
        for (let pi = 0; pi < pr.length; pi++) {
          const pIdx = pr[pi];
          if (rpoPos[pIdx] === -1) continue;
          const pBase = pIdx * domWords;
          let grew = false;
          for (let w = 0; w < domWords; w++) {
            const add = domBits[bBase + w] & domNotKill[pBase + w];
            const prev = domBits[pBase + w];
            const next = prev | add;
            if (next !== prev) {
              domBits[pBase + w] = next;
              grew = true;
            }
          }
          if (grew && !inWl[pIdx]) {
            inWl[pIdx] = 1;
            wl[wlTop++] = pIdx;
          }
        }
      }
      for (let bIdx = 0; bIdx < numBlocks; bIdx++) {
        const bBase = bIdx * domWords;
        const liveAtBid = liveArr[bIdx];
        const bid = lBidList[bIdx];
        let ps = branchPhiRefRegs.get(bid);
        for (let w = 0; w < domWords; w++) {
          let bits = domBits[bBase + w];
          if (bits === 0) continue;
          const wBase = w << 5;
          while (bits !== 0) {
            const lsb = bits & -bits;
            const r = domRegList[wBase + (31 - Math.clz32(lsb))];
            if (!liveAtBid || !liveAtBid.has(r)) {
              if (!ps) { ps = new Set(); branchPhiRefRegs.set(bid, ps); }
              ps.add(r);
            }
            bits ^= lsb;
          }
        }
      }
    }

    // Bounded forward ∩ backward BFS strictly for non-dominating pairs
    // (e.g. short-circuit RHS operands inside loops).
    if (nonDomGroups.length > 0) {
      const qBuf = new Int32Array(numBlocks);
      const fwdStamp = new Uint32Array(numBlocks);
      const bwdStamp = new Uint32Array(numBlocks);
      let curFwdStamp = 0;
      let curBwdStamp = 0;
      for (let gi = 0; gi < nonDomGroups.length; gi++) {
        const { useIdx, defIdx, regs } = nonDomGroups[gi];
        const reachStampVal = ++curFwdStamp;
        fwdStamp[defIdx] = reachStampVal;
        let qh = 0;
        let qt = 0;
        qBuf[qt++] = defIdx;
        while (qh < qt) {
          const cur = qBuf[qh++];
          if (cur === useIdx) continue;
          const sc = succIndices[cur];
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
        const bStampVal = ++curBwdStamp;
        bwdStamp[useIdx] = bStampVal;
        qh = 0;
        qt = 0;
        qBuf[qt++] = useIdx;
        while (qh < qt) {
          const cur = qBuf[qh++];
          if (cur === defIdx) continue;
          const pr = predIndices[cur];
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
          if (bIdx === defIdx || fwdStamp[bIdx] !== reachStampVal) continue;
          const liveAtBid = liveArr[bIdx];
          const bid = lBidList[bIdx];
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
  // Generalize `ctrlLengthRegs` to every property in `ctrlProps`: compute
  // receiver-scoped alias metadata (`ctrlPropScope`) so a control-flow read on
  // an input/parameter object (e.g. `if (options.accept != null) opts.accept = ...`
  // or `if (Array.isArray(f.sinks)) findings.push({ sinks: ... })`) does not
  // block merging on an unrelated write-only freshly-allocated local object.
  // Strictly conservative & sound:
  //   - Caller/global/closure cells (`entryHeap`) always obey `ctrlProps`.
  //   - Any local object escaping via CALL/NEW/SET_GLOBAL/THROW/OP.FUNC or a
  //     non-local container store is tracked in `escapedRegs` (and matched
  //     whenever `externalProps.has(p)` or `dynReadExternal` is true).
  //   - Container stores (`OP.ALLOC`, `SET_PROP`, `SET_INDEX`, local-Array
  //     `push`/`unshift`) propagate backwards through `storedInto` so indirect
  //     reads (`wrap.inner.flag`, `findings[k].severity`) remain exact.
  let ctrlPropScope = null;
  if (ctrlProps.size > 0) {
    const storedInto = new Map();
    const addStore = (dst, val) => {
      if (typeof dst !== 'string' || typeof val !== 'string') return;
      let s = storedInto.get(dst);
      if (!s) { s = new Set(); storedInto.set(dst, s); }
      s.add(val);
    };
    const pureLocalCache = new Map();
    const pureLocalArrCache = new Map();
    const isPureLocalAlloc = (root, requireArray) => {
      if (typeof root !== 'string') return false;
      const cache = requireArray ? pureLocalArrCache : pureLocalCache;
      const hit = cache.get(root);
      if (hit !== undefined) return hit;
      const seen = new Set();
      const stk = [root];
      let sawAlloc = false;
      let ok = true;
      while (stk.length > 0 && ok) {
        const r = stk.pop();
        if (seen.has(r)) continue;
        seen.add(r);
        const d = defs.get(r);
        if (!d) { ok = false; break; }
        if (d.op === OP.ALLOC) {
          if (requireArray && d.kind !== 'Array' && d.kind !== 'array') { ok = false; break; }
          sawAlloc = true;
        } else if (d.op === OP.COPY) {
          const s = d.src || d.source;
          if (typeof s === 'string') stk.push(s);
          else { ok = false; break; }
        } else if (d.op === OP.CAST) {
          if (typeof d.source === 'string') stk.push(d.source);
          else { ok = false; break; }
        } else if (d.op === OP.PHI && Array.isArray(d.incoming) && d.incoming.length > 0) {
          for (let i = 0; i < d.incoming.length; i++) {
            const iv = d.incoming[i] && d.incoming[i].value;
            if (typeof iv === 'string') stk.push(iv);
            else { ok = false; break; }
          }
        } else {
          ok = false;
          break;
        }
      }
      const resOk = ok && sawAlloc;
      cache.set(root, resOk);
      return resOk;
    };
    const addStoreToAllocLeaves = (dst, val) => {
      if (typeof dst !== 'string' || typeof val !== 'string') return;
      const seen = new Set();
      const stk = [dst];
      while (stk.length > 0) {
        const r = stk.pop();
        if (seen.has(r)) continue;
        seen.add(r);
        addStore(r, val);
        const d = defs.get(r);
        if (!d) continue;
        if (d.op === OP.COPY && typeof (d.src || d.source) === 'string') stk.push(d.src || d.source);
        else if (d.op === OP.CAST && typeof d.source === 'string') stk.push(d.source);
        else if (d.op === OP.LOAD_CELL && typeof d.cellReg === 'string') stk.push(d.cellReg);
        else if (d.op === OP.PHI && Array.isArray(d.incoming)) {
          for (let i = 0; i < d.incoming.length; i++) {
            const iv = d.incoming[i] && d.incoming[i].value;
            if (typeof iv === 'string') stk.push(iv);
          }
        }
      }
    };

    const escapedRegs = new Set();
    const pushStoredRegs = new Set();
    const markEscaped = (r) => {
      if (typeof r === 'string') escapedRegs.add(r);
    };
    for (const [, block] of cfg.blocks) {
      for (let ii = 0; ii < block.instructions.length; ii++) {
        const instr = block.instructions[ii];
        if (!instr) continue;
        if (instr.op === OP.ALLOC && instr.dest != null) {
          if (instr.entries) {
            for (let ei = 0; ei < instr.entries.length; ei++) {
              const e = instr.entries[ei];
              if (!e) continue;
              addStore(instr.dest, e.valReg);
              addStore(instr.dest, e.reg);
            }
          }
          if (instr.fields) {
            for (let fi = 0; fi < instr.fields.length; fi++) {
              const pair = instr.fields[fi];
              if (Array.isArray(pair)) addStore(instr.dest, pair[1]);
            }
          }
          if (instr.computed) {
            for (let ci = 0; ci < instr.computed.length; ci++) {
              const p = instr.computed[ci];
              if (p) addStore(instr.dest, p.valReg);
            }
          }
          if (instr.spreads) {
            for (let si = 0; si < instr.spreads.length; si++) {
              const sp = instr.spreads[si];
              const sr = typeof sp === 'string' ? sp : (sp && sp.reg);
              if (typeof sr === 'string') markEscaped(sr);
            }
          }
          if (typeof instr.restSource === 'string') markEscaped(instr.restSource);
        } else if (instr.op === OP.SET_PROP || instr.op === OP.SET_INDEX) {
          if (typeof instr.object === 'string' && typeof instr.value === 'string') {
            addStoreToAllocLeaves(instr.object, instr.value);
            if (!isPureLocalAlloc(instr.object, false)) {
              markEscaped(instr.value);
            }
          }
        } else if (instr.op === OP.SET_GLOBAL) {
          markEscaped(instr.value);
        } else if (instr.op === OP.FUNC && instr.captures) {
          for (let ci = 0; ci < instr.captures.length; ci++) {
            const c = instr.captures[ci];
            if (!c) continue;
            markEscaped(c.outerReg);
            markEscaped(c.finalOuterReg);
          }
        } else if (instr.op === OP.CALL) {
          if ((instr.methodName === 'push' || instr.methodName === 'unshift') &&
              typeof instr.thisArg === 'string' && isPureLocalAlloc(instr.thisArg, true)) {
            if (instr.args) {
              for (let ai = 0; ai < instr.args.length; ai++) {
                const ar = instr.args[ai];
                if (typeof ar === 'string') {
                  addStoreToAllocLeaves(instr.thisArg, ar);
                  pushStoredRegs.add(ar);
                }
              }
            }
          } else {
            markEscaped(instr.thisArg);
            if (instr.args) {
              for (let ai = 0; ai < instr.args.length; ai++) markEscaped(instr.args[ai]);
            }
          }
        } else if (instr.op === OP.NEW) {
          if (instr.args) {
            for (let ai = 0; ai < instr.args.length; ai++) markEscaped(instr.args[ai]);
          }
        } else if (instr.op === OP.YIELD) {
          markEscaped(instr.value);
        }
      }
      const term = block.terminator;
      if (term && term.op === OP.THROW) {
        markEscaped(term.value);
      }
    }

    // Transitively close `escapedRegs` and `pushStoredRegs` through aliases and `storedInto`.
    const closeRegSet = (regSet) => {
      const stk = Array.from(regSet);
      while (stk.length > 0) {
        const r = stk.pop();
        const stored = storedInto.get(r);
        if (stored) {
          for (const sv of stored) {
            if (!regSet.has(sv)) { regSet.add(sv); stk.push(sv); }
          }
        }
        const d = defs.get(r);
        if (!d) continue;
        if (d.op === OP.COPY && typeof (d.src || d.source) === 'string') {
          const s = d.src || d.source;
          if (!regSet.has(s)) { regSet.add(s); stk.push(s); }
        } else if (d.op === OP.CAST && typeof d.source === 'string') {
          if (!regSet.has(d.source)) { regSet.add(d.source); stk.push(d.source); }
        } else if (d.op === OP.LOAD_CELL && typeof d.cellReg === 'string') {
          if (!regSet.has(d.cellReg)) { regSet.add(d.cellReg); stk.push(d.cellReg); }
        } else if (d.op === OP.PHI && Array.isArray(d.incoming)) {
          for (let i = 0; i < d.incoming.length; i++) {
            const iv = d.incoming[i] && d.incoming[i].value;
            if (typeof iv === 'string' && !regSet.has(iv)) { regSet.add(iv); stk.push(iv); }
          }
        }
      }
    };
    closeRegSet(escapedRegs);
    closeRegSet(pushStoredRegs);

    const byProp = new Map();
    const containersByProp = new Map();
    const externalProps = new Set();
    const dynReadRegs = new Set();
    const dynReadContainers = new Set();
    let dynReadExternal = false;

    const traceReceiver = (objReg, directOut, containerOut, markExternal) => {
      const seenDirect = new Set();
      const seenContainer = new Set();
      const valStk = [objReg];
      const walkContainer = (baseReg) => {
        const cStk = [baseReg];
        while (cStk.length > 0) {
          const cr = cStk.pop();
          if (typeof cr !== 'string' || seenContainer.has(cr)) continue;
          seenContainer.add(cr);
          containerOut.add(cr);
          const stored = storedInto.get(cr);
          if (stored) {
            for (const sv of stored) {
              if (!seenDirect.has(sv)) valStk.push(sv);
            }
          }
          const cd = defs.get(cr);
          if (!cd) {
            markExternal();
            continue;
          }
          if (cd.op === OP.ALLOC) {
            continue;
          } else if (cd.op === OP.COPY && typeof (cd.src || cd.source) === 'string') {
            cStk.push(cd.src || cd.source);
          } else if (cd.op === OP.CAST && typeof cd.source === 'string') {
            cStk.push(cd.source);
          } else if (cd.op === OP.LOAD_CELL && typeof cd.cellReg === 'string') {
            cStk.push(cd.cellReg);
          } else if (cd.op === OP.PHI && Array.isArray(cd.incoming)) {
            for (let i = 0; i < cd.incoming.length; i++) {
              const iv = cd.incoming[i] && cd.incoming[i].value;
              if (typeof iv === 'string') cStk.push(iv);
            }
          } else if (cd.op === OP.GET_PROP || cd.op === OP.GET_INDEX) {
            if (typeof cd.object === 'string') cStk.push(cd.object);
            else markExternal();
          } else {
            markExternal();
          }
        }
      };
      while (valStk.length > 0) {
        const r = valStk.pop();
        if (typeof r !== 'string' || seenDirect.has(r)) continue;
        seenDirect.add(r);
        directOut.add(r);
        const d = defs.get(r);
        if (!d) continue;
        if (d.op === OP.ALLOC) continue;
        if (d.op === OP.COPY && typeof (d.src || d.source) === 'string') {
          valStk.push(d.src || d.source);
        } else if (d.op === OP.CAST && typeof d.source === 'string') {
          valStk.push(d.source);
        } else if (d.op === OP.LOAD_CELL && typeof d.cellReg === 'string') {
          valStk.push(d.cellReg);
        } else if (d.op === OP.PHI && Array.isArray(d.incoming)) {
          for (let i = 0; i < d.incoming.length; i++) {
            const iv = d.incoming[i] && d.incoming[i].value;
            if (typeof iv === 'string') valStk.push(iv);
          }
        } else if (d.op === OP.GET_PROP || d.op === OP.GET_INDEX) {
          if (typeof d.object === 'string') walkContainer(d.object);
          else markExternal();
        } else if (d.op !== OP.CONST) {
          markExternal();
        }
      }
    };

    for (const [, block] of cfg.blocks) {
      for (let ii = 0; ii < block.instructions.length; ii++) {
        const instr = block.instructions[ii];
        if (!instr) continue;
        if (instr.op === OP.GET_PROP && typeof instr.propName === 'string' &&
            ctrlProps.has(instr.propName) && !isBuiltinGlobalProtoRead(instr) &&
            typeof instr.object === 'string') {
          const p = instr.propName;
          let dSet = byProp.get(p);
          if (!dSet) { dSet = new Set(); byProp.set(p, dSet); }
          let cSet = containersByProp.get(p);
          if (!cSet) { cSet = new Set(); containersByProp.set(p, cSet); }
          traceReceiver(instr.object, dSet, cSet, () => { externalProps.add(p); });
        } else if (instr.op === OP.GET_INDEX && typeof instr.object === 'string') {
          traceReceiver(instr.object, dynReadRegs, dynReadContainers, () => { dynReadExternal = true; });
        }
      }
    }

    ctrlPropScope = {
      byProp,
      containersByProp,
      externalProps,
      escapedRegs,
      pushStoredRegs,
      dynReadRegs,
      dynReadContainers,
      dynReadExternal,
    };
  }
  const res = { ctrlAfterPhis, ctrlProps, ctrlRegs, ctrlOrRetRegs, ctrlLengthRegs, ctrlPropScope };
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
function computeRegUseProfiles(cfg, fn) {
  const useCount = new Map();
  const singleReadOk = new Set();
  const nonBranchUsed = new Set();
  const branchUsed = new Set();
  const revBranchEdges = new Map(); // destReg -> Array<srcReg> for PHI / UN_OP('!') / COPY
  const trackBranchOnly = !(fn && fn.hasDirectEval);
  const addRevEdge = (dest, src) => {
    if (!trackBranchOnly || typeof dest !== 'string' || typeof src !== 'string') return;
    let list = revBranchEdges.get(dest);
    if (!list) { list = []; revBranchEdges.set(dest, list); }
    list.push(src);
  };
  const noteUse = (r, isPureObjRead, isBranchSafe) => {
    if (typeof r !== 'string') return;
    const prev = useCount.get(r) || 0;
    const next = prev + 1;
    useCount.set(r, next);
    if (next === 1 && isPureObjRead) singleReadOk.add(r);
    else if (next > 1) singleReadOk.delete(r);
    if (trackBranchOnly && !isBranchSafe) nonBranchUsed.add(r);
  };
  const seenLb = new Set();
  const noteLiveBindings = (lb) => {
    if (!lb || seenLb.has(lb)) return;
    const proto = Object.getPrototypeOf(lb);
    if (proto && seenLb.has(proto)) {
      seenLb.add(lb);
      const ks = Object.keys(lb);
      for (let ki = 0; ki < ks.length; ki++) noteUse(lb[ks[ki]], false, false);
      return;
    }
    seenLb.add(lb);
    for (const k in lb) noteUse(lb[k], false, false);
  };
  if (fn) {
    if (fn._finalScope) {
      for (const k in fn._finalScope) noteUse(fn._finalScope[k], false, false);
    }
    if (fn._finalSlotRegs) {
      for (const k in fn._finalSlotRegs) noteUse(fn._finalSlotRegs[k], false, false);
    }
    if (fn._exitSlotFallbackCopies) {
      for (let ci = 0; ci < fn._exitSlotFallbackCopies.length; ci++) {
        noteUse(fn._exitSlotFallbackCopies[ci][1], false, false);
      }
    }
    if (Array.isArray(fn.returns)) {
      for (let i = 0; i < fn.returns.length; i++) noteUse(fn.returns[i], false, false);
    }
  }
  for (const [, block] of cfg.blocks) {
    for (let ii = 0; ii < block.instructions.length; ii++) {
      const instr = block.instructions[ii];
      switch (instr.op) {
        case OP.PHI:
          if (instr.incoming) {
            for (let i = 0; i < instr.incoming.length; i++) {
              const v = instr.incoming[i] && instr.incoming[i].value;
              noteUse(v, false, true);
              addRevEdge(instr.dest, v);
            }
          }
          break;
        case OP.COPY:
          noteUse(instr.src, false, true);
          addRevEdge(instr.dest, instr.src);
          break;
        case OP.YIELD:
          noteUse(instr.value, false, false);
          break;
        case OP.GET_PROP:
          noteUse(instr.object, true, false);
          noteUse(instr.superFallbackThis, false, false);
          break;
        case OP.GET_INDEX:
          noteUse(instr.object, true, false);
          noteUse(instr.key, false, false);
          noteUse(instr.superFallbackThis, false, false);
          break;
        case OP.SET_PROP:
        case OP.DELETE_PROP:
          noteUse(instr.object, false, false);
          noteUse(instr.value, false, false);
          break;
        case OP.SET_INDEX:
        case OP.DELETE_INDEX:
          noteUse(instr.object, false, false);
          noteUse(instr.key, false, false);
          noteUse(instr.value, false, false);
          break;
        case OP.SET_GLOBAL:
          noteUse(instr.value, false, false);
          break;
        case OP.BIN_OP:
          noteUse(instr.left, false, false);
          noteUse(instr.right, false, false);
          break;
        case OP.UN_OP:
          if (instr.operator === '!') {
            noteUse(instr.operand, false, true);
            addRevEdge(instr.dest, instr.operand);
          } else {
            noteUse(instr.operand, false, false);
          }
          break;
        case OP.ALLOC:
          if (instr.entries) {
            for (let i = 0; i < instr.entries.length; i++) {
              const e = instr.entries[i];
              if (e) { noteUse(e.valReg, false, false); noteUse(e.keyReg, false, false); noteUse(e.reg, false, false); }
            }
          }
          if (instr.fields) {
            for (const pair of instr.fields) {
              if (Array.isArray(pair)) noteUse(pair[1], false, false);
            }
          }
          if (instr.getters) {
            for (const pair of instr.getters) {
              if (Array.isArray(pair)) noteUse(pair[1], false, false);
            }
          }
          if (instr.setters) {
            for (const pair of instr.setters) {
              if (Array.isArray(pair)) noteUse(pair[1], false, false);
            }
          }
          if (instr.meta) {
            for (const pair of instr.meta) {
              if (Array.isArray(pair)) noteUse(pair[1], false, false);
            }
          }
          if (instr.spreads) {
            for (let i = 0; i < instr.spreads.length; i++) {
              const sp = instr.spreads[i];
              if (typeof sp === 'string') noteUse(sp, false, false);
              else if (sp && sp.reg) noteUse(sp.reg, false, false);
            }
          }
          if (instr.elements) {
            for (let i = 0; i < instr.elements.length; i++) noteUse(instr.elements[i], false, false);
          }
          if (instr.properties) {
            for (const k in instr.properties) noteUse(instr.properties[k], false, false);
          }
          if (instr.computed) {
            for (let i = 0; i < instr.computed.length; i++) {
              noteUse(instr.computed[i].keyReg, false, false);
              noteUse(instr.computed[i].valReg, false, false);
            }
          }
          noteUse(instr.restSource, false, false);
          break;
        case OP.FUNC:
          if (instr.captures) {
            for (let i = 0; i < instr.captures.length; i++) {
              const c = instr.captures[i];
              if (c) { noteUse(c.outerReg, false, false); noteUse(c.finalOuterReg, false, false); }
            }
          }
          break;
        case OP.CALL:
          noteUse(instr.callee, false, false);
          noteUse(instr.thisArg, false, false);
          if (instr.args) {
            for (let i = 0; i < instr.args.length; i++) noteUse(instr.args[i], false, false);
          }
          if (instr.liveBindings) noteLiveBindings(instr.liveBindings);
          break;
        case OP.NEW:
          noteUse(instr.ctor, false, false);
          if (instr.args) {
            for (let i = 0; i < instr.args.length; i++) noteUse(instr.args[i], false, false);
          }
          if (instr.liveBindings) noteLiveBindings(instr.liveBindings);
          break;
        case OP.CAST:
          noteUse(instr.source, false, false);
          noteUse(instr.catchFallbackReg, false, false);
          break;
        case OP.OPAQUE:
          noteUse(instr.catchFallbackReg, false, false);
          noteUse(instr.savedThrowReg, false, false);
          noteUse(instr.savedDefReg, false, false);
          break;
        default:
          break;
      }
    }
    const term = block.terminator;
    if (term) {
      if (term.op === OP.RETURN || term.op === OP.THROW) {
        noteUse(term.value, false, false);
        if (term.op === OP.RETURN && term.exitSlotCopies) {
          for (let ci = 0; ci < term.exitSlotCopies.length; ci++) {
            noteUse(term.exitSlotCopies[ci][1], false, false);
          }
        }
      } else if (term.op === OP.BRANCH) {
        noteUse(term.cond, false, true);
        if (trackBranchOnly && typeof term.cond === 'string') branchUsed.add(term.cond);
      } else if (term.op === OP.SWITCH) {
        noteUse(term.discriminant, false, false);
        if (term.cases) {
          for (let i = 0; i < term.cases.length; i++) noteUse(term.cases[i].test, false, false);
        }
      }
    }
  }
  const branchOnlyRegs = new Set();
  if (trackBranchOnly && branchUsed.size > 0) {
    // Propagate non-branch uses backward along PHI / COPY / UN_OP('!') edges.
    const badQueue = Array.from(nonBranchUsed);
    for (let bi = 0; bi < badQueue.length; bi++) {
      const srcs = revBranchEdges.get(badQueue[bi]);
      if (!srcs) continue;
      for (let si = 0; si < srcs.length; si++) {
        const s = srcs[si];
        if (!nonBranchUsed.has(s)) {
          nonBranchUsed.add(s);
          badQueue.push(s);
        }
      }
    }
    // Collect registers reachable backward from OP.BRANCH conditions without
    // touching any non-branch use.
    const okQueue = [];
    for (const r of branchUsed) {
      if (!nonBranchUsed.has(r)) {
        branchOnlyRegs.add(r);
        okQueue.push(r);
      }
    }
    for (let oi = 0; oi < okQueue.length; oi++) {
      const srcs = revBranchEdges.get(okQueue[oi]);
      if (!srcs) continue;
      for (let si = 0; si < srcs.length; si++) {
        const s = srcs[si];
        if (!nonBranchUsed.has(s) && !branchOnlyRegs.has(s)) {
          branchOnlyRegs.add(s);
          okQueue.push(s);
        }
      }
    }
  }
  return { singleUseReadRegs: singleReadOk, branchOnlyRegs };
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

  // Flat Int32Array bitset backward fixpoint over all 7 register channels,
  // 3 property-name channels, and 5 boolean flags (exact semantics of the
  // killed Set union equations, using word-wide bitwise operations).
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
  const propToIdx = new Map();
  const propList = [];
  const internProp = (p) => {
    let id = propToIdx.get(p);
    if (id === undefined) {
      id = propList.length;
      propToIdx.set(p, id);
      propList.push(p);
    }
    return id;
  };
  for (let bi = 0; bi < numBlocks; bi++) {
    const rel = rels[bi];
    for (const r of rel.idxObj.regs) internReg(r);
    for (const r of rel.idxKey.regs) internReg(r);
    for (const r of rel.corrKey.regs) internReg(r);
    for (const r of rel.corrValRegs) internReg(r);
    for (const r of rel.branchKeyRegs) internReg(r);
    for (const r of rel.callArgRegs) internReg(r);
    for (const r of rel.phiSrcRegs) internReg(r);
    for (const p of rel.idxObj.props) internProp(p);
    for (const p of rel.idxKey.props) internProp(p);
    for (const p of rel.corrKey.props) internProp(p);
  }

  const regWords = (regList.length + 31) >>> 5;
  const propWords = (propList.length + 31) >>> 5;
  const totalRegWords = numBlocks * regWords;
  const ch0 = regWords > 0 ? new Int32Array(totalRegWords) : null;
  const ch1 = regWords > 0 ? new Int32Array(totalRegWords) : null;
  const ch2 = regWords > 0 ? new Int32Array(totalRegWords) : null;
  const ch3 = regWords > 0 ? new Int32Array(totalRegWords) : null;
  const ch4 = regWords > 0 ? new Int32Array(totalRegWords) : null;
  const ch5 = regWords > 0 ? new Int32Array(totalRegWords) : null;
  const ch6 = regWords > 0 ? new Int32Array(totalRegWords) : null;
  const notBodyDef = regWords > 0 ? new Int32Array(totalRegWords) : null;
  const notPhiDef = regWords > 0 ? new Int32Array(totalRegWords) : null;
  if (regWords > 0) {
    notBodyDef.fill(-1);
    notPhiDef.fill(-1);
  }

  const totalPropWords = numBlocks * propWords;
  const pr0 = propWords > 0 ? new Int32Array(totalPropWords) : null;
  const pr1 = propWords > 0 ? new Int32Array(totalPropWords) : null;
  const pr2 = propWords > 0 ? new Int32Array(totalPropWords) : null;
  const flags = new Uint8Array(numBlocks);

  const setBitsFromRegSet = (arr, base, set) => {
    for (const r of set) {
      const id = regToIdx.get(r);
      arr[base + (id >>> 5)] |= (1 << (id & 31));
    }
  };
  const setBitsFromPropSet = (arr, base, set) => {
    for (const p of set) {
      const id = propToIdx.get(p);
      arr[base + (id >>> 5)] |= (1 << (id & 31));
    }
  };
  for (let bi = 0; bi < numBlocks; bi++) {
    const rel = rels[bi];
    let fl = 0;
    if (rel.idxObj.mayBeCell) fl |= 1;
    if (rel.idxKey.mayBeCell) fl |= 2;
    if (rel.corrKey.mayBeCell) fl |= 4;
    if (rel.canReachCall) fl |= 8;
    if (rel.canReachReturn) fl |= 16;
    flags[bi] = fl;
    if (regWords > 0) {
      const rBase = bi * regWords;
      setBitsFromRegSet(ch0, rBase, rel.idxObj.regs);
      setBitsFromRegSet(ch1, rBase, rel.idxKey.regs);
      setBitsFromRegSet(ch2, rBase, rel.corrKey.regs);
      setBitsFromRegSet(ch3, rBase, rel.corrValRegs);
      setBitsFromRegSet(ch4, rBase, rel.branchKeyRegs);
      setBitsFromRegSet(ch5, rBase, rel.callArgRegs);
      setBitsFromRegSet(ch6, rBase, rel.phiSrcRegs);
      const bDef = bodyDef[bi];
      if (bDef) {
        for (const r of bDef) {
          const id = regToIdx.get(r);
          if (id !== undefined) notBodyDef[rBase + (id >>> 5)] &= ~(1 << (id & 31));
        }
      }
      const pDef = phiDef[bi];
      if (pDef) {
        for (const r of pDef) {
          const id = regToIdx.get(r);
          if (id !== undefined) notPhiDef[rBase + (id >>> 5)] &= ~(1 << (id & 31));
        }
      }
    }
    if (propWords > 0) {
      const pBase = bi * propWords;
      setBitsFromPropSet(pr0, pBase, rel.idxObj.props);
      setBitsFromPropSet(pr1, pBase, rel.idxKey.props);
      setBitsFromPropSet(pr2, pBase, rel.corrKey.props);
    }
  }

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
    const rBase = bi * regWords;
    const pBase = bi * propWords;
    let curFlags = flags[bi];
    let grew = false;
    for (let si = 0; si < sc.length; si++) {
      const sIdx = sc[si];
      const nextFlags = curFlags | flags[sIdx];
      if (nextFlags !== curFlags) {
        curFlags = nextFlags;
        grew = true;
      }
      if (regWords > 0) {
        const srBase = sIdx * regWords;
        for (let w = 0; w < regWords; w++) {
          const bOff = rBase + w;
          const sOff = srBase + w;
          const allow = notPhiDef[sOff] & notBodyDef[bOff];
          if (allow === 0) continue;
          let prev = ch0[bOff]; let next = prev | (ch0[sOff] & allow);
          if (next !== prev) { ch0[bOff] = next; grew = true; }
          prev = ch1[bOff]; next = prev | (ch1[sOff] & allow);
          if (next !== prev) { ch1[bOff] = next; grew = true; }
          prev = ch2[bOff]; next = prev | (ch2[sOff] & allow);
          if (next !== prev) { ch2[bOff] = next; grew = true; }
          prev = ch3[bOff]; next = prev | (ch3[sOff] & allow);
          if (next !== prev) { ch3[bOff] = next; grew = true; }
          prev = ch4[bOff]; next = prev | (ch4[sOff] & allow);
          if (next !== prev) { ch4[bOff] = next; grew = true; }
          prev = ch5[bOff]; next = prev | (ch5[sOff] & allow);
          if (next !== prev) { ch5[bOff] = next; grew = true; }
          prev = ch6[bOff]; next = prev | (ch6[sOff] & allow);
          if (next !== prev) { ch6[bOff] = next; grew = true; }
        }
      }
      if (propWords > 0) {
        const spBase = sIdx * propWords;
        for (let w = 0; w < propWords; w++) {
          const bOff = pBase + w;
          const sOff = spBase + w;
          let prev = pr0[bOff]; let next = prev | pr0[sOff];
          if (next !== prev) { pr0[bOff] = next; grew = true; }
          prev = pr1[bOff]; next = prev | pr1[sOff];
          if (next !== prev) { pr1[bOff] = next; grew = true; }
          prev = pr2[bOff]; next = prev | pr2[sOff];
          if (next !== prev) { pr2[bOff] = next; grew = true; }
        }
      }
    }
    if (grew) {
      flags[bi] = curFlags;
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

  const decodeBitsIntoSet = (arr, base, wordCount, list, targetSet) => {
    for (let w = 0; w < wordCount; w++) {
      let bits = arr[base + w];
      if (bits === 0) continue;
      const wBase = w << 5;
      while (bits !== 0) {
        const lsb = bits & -bits;
        targetSet.add(list[wBase + (31 - Math.clz32(lsb))]);
        bits ^= lsb;
      }
    }
  };
  const out = new Map();
  for (let bi = 0; bi < numBlocks; bi++) {
    const rel = rels[bi];
    const fl = flags[bi];
    rel.idxObj.mayBeCell = (fl & 1) !== 0;
    rel.idxKey.mayBeCell = (fl & 2) !== 0;
    rel.corrKey.mayBeCell = (fl & 4) !== 0;
    rel.canReachCall = (fl & 8) !== 0;
    rel.canReachReturn = (fl & 16) !== 0;
    if (regWords > 0) {
      const rBase = bi * regWords;
      decodeBitsIntoSet(ch0, rBase, regWords, regList, rel.idxObj.regs);
      decodeBitsIntoSet(ch1, rBase, regWords, regList, rel.idxKey.regs);
      decodeBitsIntoSet(ch2, rBase, regWords, regList, rel.corrKey.regs);
      decodeBitsIntoSet(ch3, rBase, regWords, regList, rel.corrValRegs);
      decodeBitsIntoSet(ch4, rBase, regWords, regList, rel.branchKeyRegs);
      decodeBitsIntoSet(ch5, rBase, regWords, regList, rel.callArgRegs);
      decodeBitsIntoSet(ch6, rBase, regWords, regList, rel.phiSrcRegs);
    }
    if (propWords > 0) {
      const pBase = bi * propWords;
      decodeBitsIntoSet(pr0, pBase, propWords, propList, rel.idxObj.props);
      decodeBitsIntoSet(pr1, pBase, propWords, propList, rel.idxKey.props);
      decodeBitsIntoSet(pr2, pBase, propWords, propList, rel.corrKey.props);
    }
    out.set(bidList[bi], rel);
  }
  fn._dynBlockRelevance = out;
  return out;
}

// Compute (and cache) per-block backward liveness of value-level `refinedProps`
// keys (`Map<blockId, Map<reg, '*' | Set<string>>>`). For every block `B`
// (after `B`'s own PHIs are baked) and every register `r`:
//   * `'*'` means `r` may escape (CALL/NEW/ALLOC/SET_PROP/GET_INDEX/RETURN/...)
//     so ALL keys in `r.refinedProps` must be retained.
//   * `Set<string>` means ONLY those property names can ever be observed on `r`
//     (via `GET_PROP` or primitive coercion `toString`/`valueOf`) on any path
//     from `B` onward; every other key in `r.refinedProps` is dead and safe to
//     drop so independent property checks do not multiply block variants.
//   * Absence means no `refinedProps` key on `r` is observable from `B` onward.
// Strictly iterative fixed point; pure function of static IR/CFG.
function computeBlockLiveRefProps(fn) {
  if (fn._liveRefProps) return fn._liveRefProps;
  const cfg = fn.cfg;
  const ALL = '*';
  const blocks = cfg.blocks;
  const numBlocks = blocks.size;
  if (numBlocks === 0) {
    const empty = new Map();
    fn._liveRefProps = empty;
    return empty;
  }

  const hoistedCaptureRegs = new Set();
  for (const [, block] of blocks) {
    const seenInBlock = new Set();
    for (const instr of block.instructions) {
      if (instr.op === OP.FUNC && instr.captures) {
        for (let ci = 0; ci < instr.captures.length; ci++) {
          const c = instr.captures[ci];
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

  // Keep parameter refinements at OP.RETURN for small read-only acyclic
  // predicate/classifier helpers (matching `computeBlockLiveIn`'s `keepParamsAtReturn`).
  let keepParamsAtReturn = false;
  if (fn && Array.isArray(fn.params) && fn.params.length > 0 && fn.params.length <= 4 && numBlocks <= 24) {
    let hasWrite = false;
    let hasReturn = false;
    for (const [, blk] of blocks) {
      if (!blk) continue;
      if (blk.terminator && blk.terminator.op === OP.RETURN && typeof blk.terminator.value === 'string') {
        hasReturn = true;
      }
      const ins = blk.instructions;
      if (ins) {
        for (let i = 0; i < ins.length; i++) {
          const op = ins[i] && ins[i].op;
          if (op === OP.SET_PROP || op === OP.SET_INDEX || op === OP.SET_GLOBAL ||
              op === OP.DELETE_PROP || op === OP.DELETE_INDEX) {
            hasWrite = true;
            break;
          }
        }
      }
      if (hasWrite) break;
    }
    if (hasReturn && !hasWrite) {
      let acyclic = true;
      const color = new Map();
      for (const [startBid] of blocks) {
        if (color.has(startBid)) continue;
        const stk = [[startBid, 0]];
        color.set(startBid, 1);
        while (stk.length > 0) {
          const top = stk[stk.length - 1];
          const blk = blocks.get(top[0]);
          const succs = (blk && blk.succs) || [];
          if (top[1] < succs.length) {
            const next = succs[top[1]++];
            const c = color.get(next) || 0;
            if (c === 1) { acyclic = false; break; }
            if (c === 0 && blocks.has(next)) {
              color.set(next, 1);
              stk.push([next, 0]);
            }
          } else {
            color.set(top[0], 2);
            stk.pop();
          }
        }
        if (!acyclic) break;
      }
      keepParamsAtReturn = acyclic;
    }
  }

  const addAll = (map, defSet, r) => {
    if (typeof r !== 'string' || defSet.has(r)) return;
    map.set(r, ALL);
  };
  const addProp = (map, defSet, r, prop) => {
    if (typeof r !== 'string' || defSet.has(r)) return;
    const prev = map.get(r);
    if (prev === ALL) return;
    if (!prev) {
      const s = new Set();
      s.add(prop);
      map.set(r, s);
    } else {
      prev.add(prop);
    }
  };
  const addCoerceProps = (map, defSet, r) => {
    addProp(map, defSet, r, 'toString');
    addProp(map, defSet, r, 'valueOf');
  };
  const addLiveBindings = (map, defSet, lb) => {
    let cur = lb;
    while (cur && cur !== Object.prototype) {
      const ks = Object.keys(cur);
      for (let ki = 0; ki < ks.length; ki++) {
        addAll(map, defSet, cur[ks[ki]]);
      }
      cur = Object.getPrototypeOf(cur);
    }
  };

  const bidList = [];
  const bidToIdx = new Map();
  for (const [bid] of blocks) {
    bidToIdx.set(bid, bidList.length);
    bidList.push(bid);
  }
  const genMaps = new Array(numBlocks);
  const defSets = new Array(numBlocks);
  const phiDefSets = new Array(numBlocks);
  const blockPhis = new Array(numBlocks);
  const predIdx = new Array(numBlocks);
  for (let i = 0; i < numBlocks; i++) predIdx[i] = [];

  for (let bi = 0; bi < numBlocks; bi++) {
    const bid = bidList[bi];
    const block = blocks.get(bid);
    const succs = (block && block.succs) || [];
    for (let si = 0; si < succs.length; si++) {
      const sIdx = bidToIdx.get(succs[si]);
      if (sIdx !== undefined) predIdx[sIdx].push(bi);
    }
    const gen = new Map();
    const def = new Set();
    const pDef = new Set();
    const phis = [];
    let hoistedDone = hoistedCaptureRegs.size === 0;
    const markHoisted = () => {
      if (hoistedDone) return;
      hoistedDone = true;
      for (const hr of hoistedCaptureRegs) addAll(gen, def, hr);
    };

    const instrs = block.instructions;
    for (let ii = 0; ii < instrs.length; ii++) {
      const instr = instrs[ii];
      const op = instr.op;
      if (op === OP.PHI) {
        if (instr.dest != null) pDef.add(instr.dest);
        phis.push(instr);
        continue;
      }
      switch (op) {
        case OP.GET_PROP:
          markHoisted();
          if (typeof instr.propName === 'string' && instr.propName.length > 0) {
            addProp(gen, def, instr.object, instr.propName);
          } else {
            addAll(gen, def, instr.object);
          }
          addAll(gen, def, instr.superFallbackThis);
          break;
        case OP.BIN_OP: {
          const bop = instr.operator;
          if (bop === '===' || bop === '!==') {
            // Strict equality never coerces or reads refinedProps.
          } else if (bop === 'in' || bop === 'instanceof') {
            addCoerceProps(gen, def, instr.left);
          } else {
            addCoerceProps(gen, def, instr.left);
            addCoerceProps(gen, def, instr.right);
          }
          break;
        }
        case OP.UN_OP: {
          const uop = instr.operator;
          if (uop !== '!' && uop !== 'typeof' && uop !== 'void') {
            addCoerceProps(gen, def, instr.operand);
          }
          break;
        }
        case OP.GET_INDEX:
          markHoisted();
          addAll(gen, def, instr.object);
          addAll(gen, def, instr.key);
          addAll(gen, def, instr.superFallbackThis);
          break;
        case OP.SET_PROP:
          markHoisted();
          addAll(gen, def, instr.object);
          addAll(gen, def, instr.value);
          break;
        case OP.SET_INDEX:
          markHoisted();
          addAll(gen, def, instr.object);
          addAll(gen, def, instr.key);
          addAll(gen, def, instr.value);
          break;
        case OP.SET_GLOBAL:
          addAll(gen, def, instr.value);
          break;
        case OP.DELETE_PROP:
          markHoisted();
          addAll(gen, def, instr.object);
          break;
        case OP.DELETE_INDEX:
          markHoisted();
          addAll(gen, def, instr.object);
          addAll(gen, def, instr.key);
          break;
        case OP.YIELD:
          addAll(gen, def, instr.value);
          break;
        case OP.ALLOC:
          if (instr.entries) {
            for (let ei = 0; ei < instr.entries.length; ei++) {
              const e = instr.entries[ei];
              addAll(gen, def, e.valReg);
              addAll(gen, def, e.keyReg);
              addAll(gen, def, e.reg);
            }
          }
          if (instr.fields) {
            for (let fi = 0; fi < instr.fields.length; fi++) {
              const pair = instr.fields[fi];
              if (Array.isArray(pair)) addAll(gen, def, pair[1]);
            }
          }
          if (instr.getters) {
            for (let gi = 0; gi < instr.getters.length; gi++) {
              const pair = instr.getters[gi];
              if (Array.isArray(pair)) addAll(gen, def, pair[1]);
            }
          }
          if (instr.setters) {
            for (let si = 0; si < instr.setters.length; si++) {
              const pair = instr.setters[si];
              if (Array.isArray(pair)) addAll(gen, def, pair[1]);
            }
          }
          if (instr.meta) {
            for (let mi = 0; mi < instr.meta.length; mi++) {
              const pair = instr.meta[mi];
              if (Array.isArray(pair)) addAll(gen, def, pair[1]);
            }
          }
          if (instr.spreads) {
            for (let si = 0; si < instr.spreads.length; si++) {
              const sp = instr.spreads[si];
              if (typeof sp === 'string') addAll(gen, def, sp);
              else if (sp && sp.reg) addAll(gen, def, sp.reg);
            }
          }
          if (instr.computed) {
            for (let ci = 0; ci < instr.computed.length; ci++) {
              const pair = instr.computed[ci];
              addAll(gen, def, pair.keyReg);
              addAll(gen, def, pair.valReg);
            }
          }
          addAll(gen, def, instr.restSource);
          break;
        case OP.FUNC:
          if (instr.captures) {
            for (let ci = 0; ci < instr.captures.length; ci++) {
              const c = instr.captures[ci];
              if (c) {
                addAll(gen, def, c.outerReg);
                addAll(gen, def, c.finalOuterReg);
              }
            }
          }
          break;
        case OP.CALL:
          markHoisted();
          addAll(gen, def, instr.callee);
          addAll(gen, def, instr.thisArg);
          if (instr.args) {
            for (let ai = 0; ai < instr.args.length; ai++) addAll(gen, def, instr.args[ai]);
          }
          if (instr.liveBindings) addLiveBindings(gen, def, instr.liveBindings);
          break;
        case OP.NEW:
          markHoisted();
          addAll(gen, def, instr.ctor);
          if (instr.args) {
            for (let ai = 0; ai < instr.args.length; ai++) addAll(gen, def, instr.args[ai]);
          }
          if (instr.liveBindings) addLiveBindings(gen, def, instr.liveBindings);
          break;
        case OP.GET_THIS:
          if (!instr.isNewTarget) addAll(gen, def, '__this__');
          break;
        case OP.CAST:
          addAll(gen, def, instr.source);
          addAll(gen, def, instr.catchFallbackReg);
          break;
        case OP.OPAQUE:
          addAll(gen, def, instr.catchFallbackReg);
          addAll(gen, def, instr.savedThrowReg);
          addAll(gen, def, instr.savedDefReg);
          break;
        default:
          break;
      }
      if (instr.dest != null) def.add(instr.dest);
    }

    const term = block.terminator;
    if (term) {
      if (term.op === OP.THROW) {
        addAll(gen, def, term.value);
      } else if (term.op === OP.RETURN) {
        addAll(gen, def, term.value);
        if (keepParamsAtReturn && fn.params) {
          for (let pi = 0; pi < fn.params.length; pi++) addAll(gen, def, fn.params[pi]);
        }
        if (term.exitSlotCopies) {
          for (let ci = 0; ci < term.exitSlotCopies.length; ci++) {
            addAll(gen, def, term.exitSlotCopies[ci][1]);
          }
        }
      }
    }
    if (bid === cfg.exit) {
      if (fn._exitSlotFallbackCopies) {
        for (let ci = 0; ci < fn._exitSlotFallbackCopies.length; ci++) {
          addAll(gen, def, fn._exitSlotFallbackCopies[ci][1]);
        }
      }
      if (fn._finalScope) {
        const fs = fn._finalScope;
        for (const k in fs) addAll(gen, def, fs[k]);
      }
    }

    genMaps[bi] = gen;
    defSets[bi] = def;
    phiDefSets[bi] = pDef;
    blockPhis[bi] = phis;
  }

  // Backward worklist fixpoint: `inMaps[bi]` holds live refinedProps needs
  // immediately AFTER `bi`'s PHIs (matching `bakePhis` + `liveAfterPhis`).
  const inMaps = new Array(numBlocks);
  const wl = [];
  const inWl = new Uint8Array(numBlocks);
  for (let bi = numBlocks - 1; bi >= 0; bi--) {
    const m = new Map();
    for (const [r, need] of genMaps[bi]) {
      m.set(r, need === ALL ? ALL : new Set(need));
    }
    inMaps[bi] = m;
    if (m.size > 0) {
      inWl[bi] = 1;
      wl.push(bi);
    }
  }

  const mergeNeed = (targetMap, targetDef, reg, need) => {
    if (typeof reg !== 'string' || !need || targetDef.has(reg)) return false;
    const prev = targetMap.get(reg);
    if (prev === ALL) return false;
    if (need === ALL) {
      targetMap.set(reg, ALL);
      return true;
    }
    if (!prev) {
      targetMap.set(reg, new Set(need));
      return true;
    }
    let changed = false;
    for (const p of need) {
      if (!prev.has(p)) {
        prev.add(p);
        changed = true;
      }
    }
    return changed;
  };

  while (wl.length > 0) {
    const bi = wl.pop();
    inWl[bi] = 0;
    const curIn = inMaps[bi];
    if (curIn.size === 0) continue;
    const pDef = phiDefSets[bi];
    const phis = blockPhis[bi];
    const preds = predIdx[bi];
    for (let pi = 0; pi < preds.length; pi++) {
      const pIdx = preds[pi];
      const pBid = bidList[pIdx];
      const pMap = inMaps[pIdx];
      const pBodyDef = defSets[pIdx];
      let pChanged = false;
      for (const [r, need] of curIn) {
        if (pDef.has(r)) continue;
        if (mergeNeed(pMap, pBodyDef, r, need)) pChanged = true;
      }
      for (let hi = 0; hi < phis.length; hi++) {
        const phi = phis[hi];
        const dNeed = curIn.get(phi.dest);
        if (!dNeed) continue;
        const inc = phi.incoming;
        for (let ii = 0; ii < inc.length; ii++) {
          if (inc[ii].pred === pBid) {
            if (mergeNeed(pMap, pBodyDef, inc[ii].value, dNeed)) pChanged = true;
          }
        }
      }
      if (pChanged && !inWl[pIdx]) {
        inWl[pIdx] = 1;
        wl.push(pIdx);
      }
    }
  }

  const out = new Map();
  for (let bi = 0; bi < numBlocks; bi++) {
    out.set(bidList[bi], inMaps[bi]);
  }
  fn._liveRefProps = out;
  return out;
}

module.exports = {
  buildDefs,
  computeBlockLiveIn,
  computeBlockLiveRefProps,
  computeBlockDynIdxRelevance,
  computeControlRelevant,
  computeRegUseProfiles,
  computeReversePostorder,
  bakePhis,
};
