// worklist/cfg-analysis.js — static per-function CFG analysis cached per IR
// function: RPO, loop headers & back-edges, structurally finite exact-array
// loops, array-validation guards, character-scanner loops, shrinking-string
// candidates, and widening threshold extraction.
//
// Strictly acyclic: depends only on ir.js, domain.js, and worklist/liveness.js.

'use strict';

const { OP } = require('../ir.js');
const D = require('../domain.js');
const {
  buildDefs,
  computeBlockLiveIn,
  computeControlRelevant,
  computeRegUseProfiles,
  computeReversePostorder,
} = require('./liveness.js');

// Detect structurally-finite indexed loops over materialized concrete
// Array/Arguments heap objects — both count-up (`for (i = 0; i < arr.length; i++)`)
// and count-down (`for (i = arr.length - 1; i >= 0; --i)`, `for (i = arr.length; i-- > 0;)`),
// generalizing `_exactForInIdx`. Termination is structurally guaranteed because
// every element `0..len-1` is already materialized in `arr`'s heap cell (never
// unrolls numeric literals like `i < 1e6` or sparse `new Array(1e6)`).
function detectExactArrayLoops(cfg, backPreds, defs, liveAfterPhis) {
  const exactArrLoops = new Map(); // blockId -> { idxReg, lenReg, arrReg, countDown }
  const loopNoMergeRegs = new Map(); // blockId -> Set<Reg>
  for (const [bid, bPreds] of backPreds) {
    const blk = cfg.blocks.get(bid);
    if (!blk || blk._exactForInIdx) continue;
    const term0 = blk.terminator;
    if (!term0 || term0.op !== OP.BRANCH || !term0.cond) continue;

    // Helper: iteratively resolve `reg` to `{ arrReg, requireArrLenGeBound }`
    // when `reg` is derived from `GET_PROP(arrReg, 'length')` through `COPY`,
    // `UN_OP(+)`, `BIN_OP('-', _, posInt)`, or `PHI`s whose non-self branches
    // all resolve to the same `arrReg.length` (or non-negative integer constants,
    // which set `requireArrLenGeBound: true` so runtime verifies `arr.length >= maxLen`).
    const resolveLengthDef = (reg) => {
      const visited = new Set();
      const stack = [reg];
      let arrReg = null;
      let requireGe = false;
      while (stack.length > 0) {
        const r = stack.pop();
        if (!r || visited.has(r)) continue;
        visited.add(r);
        const d = defs.get(r);
        if (!d) return null;
        if (d.op === OP.GET_PROP && d.propName === 'length' && d.object) {
          if (arrReg === null) arrReg = d.object;
          else if (arrReg !== d.object) return null;
          continue;
        }
        if (d.op === OP.COPY && d.source) {
          stack.push(d.source);
          continue;
        }
        if (d.op === OP.UN_OP && d.operator === '+' && d.operand) {
          stack.push(d.operand);
          continue;
        }
        if (d.op === OP.BIN_OP && d.operator === '-' && d.left) {
          const rConst = defs.get(d.right);
          if (rConst && rConst.op === OP.CONST &&
              ((typeof rConst.value === 'number' && Number.isInteger(rConst.value) && rConst.value >= 1) ||
               (typeof rConst.value === 'bigint' && rConst.value >= 1n))) {
            stack.push(d.left);
            continue;
          }
          return null;
        }
        if (d.op === OP.CONST && typeof d.value === 'number' &&
            Number.isInteger(d.value) && d.value >= 0) {
          requireGe = true;
          continue;
        }
        if (d.op === OP.PHI && Array.isArray(d.incoming) && d.incoming.length > 0) {
          let pushed = false;
          for (let ii = 0; ii < d.incoming.length; ii++) {
            const inc = d.incoming[ii];
            if (!inc || !inc.value) return null;
            if (bPreds.has(inc.pred) && inc.value === r) continue;
            if (inc.value === r) continue;
            stack.push(inc.value);
            pushed = true;
          }
          if (!pushed) return null;
          continue;
        }
        return null;
      }
      if (!arrReg) return null;
      return { object: arrReg, requireArrLenGeBound: requireGe };
    };

    const collectNaturalLoopBlocks = () => {
      const lb = new Set([bid]);
      const q = Array.from(bPreds);
      while (q.length > 0) {
        const cur = q.pop();
        if (lb.has(cur)) continue;
        lb.add(cur);
        const cb = cfg.blocks.get(cur);
        if (cb && cb.preds) {
          for (let pi = 0; pi < cb.preds.length; pi++) {
            const p = cb.preds[pi];
            if (!lb.has(p)) q.push(p);
          }
        }
      }
      return lb;
    };

    const findHeaderPhi = (reg) => {
      for (const ins of blk.instructions) {
        if (ins.op === OP.PHI && ins.dest === reg) return ins;
      }
      return null;
    };

    // True iff every SSA data-flow path from `reg` back to `idxReg` applies
    // one or more strict constant positive integer steps (`+ k` or `- k` with
    // `k >= 1`) through `BIN_OP`, `UN_OP(+)`, `COPY`, and `PHI` nodes (zero
    // resets or unknown steps). Guarantees finite termination within
    // `[minIdx, maxLen]` for concrete arrays and strings (e.g., stride-2 loops
    // and bytecode/parser loops that advance `i++` multiple times per step).
    const isExactStepByOne = (reg, idxReg, expectedOp, outPhiRegs) => {
      const isPosConst = (r) => {
        const c = defs.get(r);
        if (!c || c.op !== OP.CONST) return false;
        if (typeof c.value === 'number') return Number.isInteger(c.value) && c.value >= 1;
        if (typeof c.value === 'bigint') return c.value >= 1n;
        return false;
      };
      const memo = new Map(); // reg -> 'stepped' | 'zero' | 'no' | 'visiting'
      const stack = [{ r: reg, state: 0 }];
      while (stack.length > 0) {
        const top = stack[stack.length - 1];
        const r = top.r;
        if (r === idxReg) {
          memo.set(r, 'zero');
          stack.pop();
          continue;
        }
        const curMemo = memo.get(r);
        if (curMemo === 'stepped' || curMemo === 'zero' || curMemo === 'no') {
          stack.pop();
          continue;
        }
        const d = defs.get(r);
        if (!d) {
          memo.set(r, 'no');
          stack.pop();
          continue;
        }
        if (top.state === 0) {
          if (curMemo === 'visiting') {
            memo.set(r, 'no');
            stack.pop();
            continue;
          }
          memo.set(r, 'visiting');
          let deps = null;
          let addsStep = false;
          if (d.op === OP.COPY && d.source) {
            deps = [d.source];
          } else if (d.op === OP.UN_OP && d.operator === '+' && d.operand) {
            deps = [d.operand];
          } else if (d.op === OP.BIN_OP && d.operator === expectedOp) {
            if (isPosConst(d.right) && d.left) {
              deps = [d.left];
              addsStep = true;
            } else if (expectedOp === '+' && isPosConst(d.left) && d.right) {
              deps = [d.right];
              addsStep = true;
            }
          } else if (d.op === OP.PHI && Array.isArray(d.incoming) && d.incoming.length > 0) {
            deps = [];
            for (let ii = 0; ii < d.incoming.length; ii++) {
              const iv = d.incoming[ii] && d.incoming[ii].value;
              if (!iv) { deps = null; break; }
              deps.push(iv);
            }
          }
          if (!deps || deps.length === 0) {
            memo.set(r, 'no');
            stack.pop();
            continue;
          }
          top.deps = deps;
          top.addsStep = addsStep;
          top.state = 1;
          for (let di = 0; di < deps.length; di++) {
            const dep = deps[di];
            if (dep !== idxReg && !memo.has(dep)) {
              stack.push({ r: dep, state: 0 });
            }
          }
          continue;
        }
        let allReach = true;
        let allStepped = true;
        for (let di = 0; di < top.deps.length; di++) {
          const dep = top.deps[di];
          const dr = dep === idxReg ? 'zero' : memo.get(dep);
          if (dr !== 'stepped' && dr !== 'zero') {
            allReach = false;
            break;
          }
          if (dr !== 'stepped') allStepped = false;
        }
        if (!allReach) memo.set(r, 'no');
        else memo.set(r, (top.addsStep || allStepped) ? 'stepped' : 'zero');
        stack.pop();
      }
      if (memo.get(reg) !== 'stepped') return false;
      if (outPhiRegs) {
        for (const [r, st] of memo) {
          if (r === idxReg || (st !== 'zero' && st !== 'stepped')) continue;
          const d = defs.get(r);
          if (d && d.op === OP.PHI) outPhiRegs.push(r);
        }
      }
      return true;
    };

    // Unwrap IR BigInt dispatch diamond at loop header for `while (l--)`,
    // `while (--l)`, `for (; l-- > 0; )`, `while (i++ < len)`:
    //   blk:    Branch(typeof idxReg === 'bigint', bT, bF)
    //   bT/bF:  Jump(bMerge)
    //   bMerge: Phi(newIdx), Phi(oldIdx), Branch(loopCond)
    let testBlk = blk;
    let unwrapTestVal = (r) => r;
    const cond0 = defs.get(term0.cond);
    if (cond0 && cond0.op === OP.BIN_OP && cond0.operator === '===') {
      const lDef = defs.get(cond0.left);
      const rDef = defs.get(cond0.right);
      let typeofOperand = null;
      if (lDef && lDef.op === OP.UN_OP && lDef.operator === 'typeof' &&
          rDef && rDef.op === OP.CONST && rDef.value === 'bigint') {
        typeofOperand = lDef.operand;
      } else if (rDef && rDef.op === OP.UN_OP && rDef.operator === 'typeof' &&
          lDef && lDef.op === OP.CONST && lDef.value === 'bigint') {
        typeofOperand = rDef.operand;
      }
      if (typeofOperand && findHeaderPhi(typeofOperand)) {
        const bT = cfg.blocks.get(term0.trueTarget);
        const bF = cfg.blocks.get(term0.falseTarget);
        if (bT && bF && bT.terminator && bF.terminator &&
            bT.terminator.op === OP.JUMP && bF.terminator.op === OP.JUMP &&
            bT.terminator.target === bF.terminator.target) {
          const bMerge = cfg.blocks.get(bT.terminator.target);
          if (bMerge && bMerge.terminator && bMerge.terminator.op === OP.BRANCH && bMerge.terminator.cond) {
            testBlk = bMerge;
            const headerIdx = typeofOperand;
            unwrapTestVal = (r) => {
              if (r === headerIdx) return headerIdx;
              const d = defs.get(r);
              if (d && d.op === OP.PHI && Array.isArray(d.incoming) && d.incoming.length === 2) {
                let allOld = true;
                for (const inc of d.incoming) {
                  const id = defs.get(inc.value);
                  const base = (id && id.op === OP.UN_OP && id.operator === '+') ? id.operand : inc.value;
                  if (base !== headerIdx) { allOld = false; break; }
                }
                if (allOld) return headerIdx;
                if (isExactStepByOne(r, headerIdx, '-') || isExactStepByOne(r, headerIdx, '+')) {
                  return headerIdx;
                }
              }
              return r;
            };
          }
        }
      }
    }

    const term = testBlk.terminator;
    if (!term || term.op !== OP.BRANCH || !term.cond) continue;
    const condDef = defs.get(term.cond);

    // Case A: count-up (`idx < len` or `len > idx` with back-edge `idx + 1`).
    let matchedMeta = null;
    let extraNoMergeRegs = null;
    if (condDef && condDef.op === OP.BIN_OP && (condDef.operator === '<' || condDef.operator === '>')) {
      const idxReg = unwrapTestVal(condDef.operator === '<' ? condDef.left : condDef.right);
      let lenReg = condDef.operator === '<' ? condDef.right : condDef.left;
      const idxPhi = findHeaderPhi(idxReg);
      let lenDef = idxPhi && Array.isArray(idxPhi.incoming) ? resolveLengthDef(lenReg) : null;
      if (!lenDef && idxPhi && Array.isArray(idxPhi.incoming)) {
        // Fallback: if `lenReg` is a computed bound (e.g. `Math.max(arr.length - t, 0)`
        // or a sliced arity parameter `t`), bind to a loop-invariant array/string
        // indexed inside the loop body via `arr[idx]` or `arr[offset + idx]`.
        // Runtime enforces `arr.length >= maxLen` + full materialization so
        // termination remains structurally bounded by an existing concrete cell (D14).
        const bodyBlocks = collectNaturalLoopBlocks();
        const bodyDefs = new Set();
        for (const lb of bodyBlocks) {
          const b = cfg.blocks.get(lb);
          if (!b) continue;
          for (let ii = 0; ii < b.instructions.length; ii++) {
            const ins = b.instructions[ii];
            if (ins && ins.dest != null) bodyDefs.add(ins.dest);
          }
        }
        const keyUsesIdx = (kr) => {
          if (!kr) return false;
          if (kr === idxReg || unwrapTestVal(kr) === idxReg) return true;
          const kd = defs.get(kr);
          if (kd && kd.op === OP.BIN_OP && kd.operator === '+') {
            return kd.left === idxReg || kd.right === idxReg ||
              unwrapTestVal(kd.left) === idxReg || unwrapTestVal(kd.right) === idxReg;
          }
          return false;
        };
        let foundArr = null;
        for (const lb of bodyBlocks) {
          const b = cfg.blocks.get(lb);
          if (!b) continue;
          for (let ii = 0; ii < b.instructions.length; ii++) {
            const ins = b.instructions[ii];
            if (ins && ins.op === OP.GET_INDEX && ins.object &&
                !bodyDefs.has(ins.object) && keyUsesIdx(ins.key)) {
              foundArr = ins.object;
              break;
            }
          }
          if (foundArr) break;
        }
        if (foundArr) {
          lenDef = { object: foundArr, requireArrLenGeBound: true };
        }
      }
      if (lenDef) {
        let backStepOk = false;
        let sawBack = false;
        for (const inc of idxPhi.incoming) {
          if (!bPreds.has(inc.pred)) continue;
          sawBack = true;
          const stepPhis = [];
          if (isExactStepByOne(inc.value, idxReg, '+', stepPhis)) {
            backStepOk = true;
            if (inc.value !== idxReg || stepPhis.length > 0) {
              if (!extraNoMergeRegs) extraNoMergeRegs = [];
              if (inc.value !== idxReg) extraNoMergeRegs.push(inc.value);
              for (let spi = 0; spi < stepPhis.length; spi++) extraNoMergeRegs.push(stepPhis[spi]);
            }
            continue;
          }
          backStepOk = false;
          break;
        }
        if (sawBack && backStepOk) {
          matchedMeta = {
            idxReg,
            lenReg,
            arrReg: lenDef.object,
            countDown: false,
            requireArrLenGeBound: !!lenDef.requireArrLenGeBound,
          };
        }
      }
    }

    // Case B: count-down (`idx >= 0`, `idx > 0`, `0 <= idx`, `0 < idx`, `idx !== 0`,
    // or truthiness `while (idx--)` / `while (--idx)` / `while (idx)`) where
    // `idx` starts at `arr.length` or `arr.length - 1` and decrements by `- 1`.
    if (!matchedMeta) {
      let idxReg = null;
      if (condDef && condDef.op === OP.BIN_OP &&
          (condDef.operator === '>=' || condDef.operator === '>' ||
           condDef.operator === '<=' || condDef.operator === '<' ||
           condDef.operator === '!==' || condDef.operator === '!=')) {
        const lConst = defs.get(condDef.left);
        const rConst = defs.get(condDef.right);
        if ((condDef.operator === '>=' || condDef.operator === '>' ||
             condDef.operator === '!==' || condDef.operator === '!=') &&
            rConst && rConst.op === OP.CONST && rConst.value === 0) {
          idxReg = unwrapTestVal(condDef.left);
        } else if ((condDef.operator === '<=' || condDef.operator === '<' ||
             condDef.operator === '!==' || condDef.operator === '!=') &&
            lConst && lConst.op === OP.CONST && lConst.value === 0) {
          idxReg = unwrapTestVal(condDef.right);
        }
      } else {
        const cand = unwrapTestVal(term.cond);
        if (cand && findHeaderPhi(cand)) idxReg = cand;
      }
      const idxPhi = idxReg ? findHeaderPhi(idxReg) : null;
      if (idxPhi && Array.isArray(idxPhi.incoming)) {
        let backDecOk = false;
        let sawBack = false;
        let initLenReg = null;
        let initLenDef = null;
        let allInitOk = true;
        extraNoMergeRegs = null;
        for (const inc of idxPhi.incoming) {
          if (bPreds.has(inc.pred)) {
            sawBack = true;
            const stepPhis = [];
            if (isExactStepByOne(inc.value, idxReg, '-', stepPhis)) {
              backDecOk = true;
              if (inc.value !== idxReg || stepPhis.length > 0) {
                if (!extraNoMergeRegs) extraNoMergeRegs = [];
                if (inc.value !== idxReg) extraNoMergeRegs.push(inc.value);
                for (let spi = 0; spi < stepPhis.length; spi++) extraNoMergeRegs.push(stepPhis[spi]);
              }
            } else {
              backDecOk = false;
              break;
            }
          } else {
            let candLenReg = inc.value;
            let ld = resolveLengthDef(candLenReg);
            if (!ld) {
              const initDef = defs.get(inc.value);
              const r1 = initDef && initDef.op === OP.BIN_OP && initDef.operator === '-'
                ? defs.get(initDef.right) : null;
              if (initDef && initDef.op === OP.BIN_OP && initDef.operator === '-' &&
                  r1 && r1.op === OP.CONST && r1.value === 1) {
                candLenReg = initDef.left;
                ld = resolveLengthDef(candLenReg);
              }
            }
            if (!ld) { allInitOk = false; break; }
            if (initLenReg === null) { initLenReg = candLenReg; initLenDef = ld; }
            else if (initLenReg !== candLenReg) { allInitOk = false; break; }
          }
        }
        if (sawBack && backDecOk && allInitOk && initLenDef) {
          matchedMeta = { idxReg, lenReg: initLenReg, arrReg: initLenDef.object, countDown: true };
        }
      }
    }

    if (matchedMeta) {
      exactArrLoops.set(bid, matchedMeta);
      // Keep `lenReg` and `arrReg` live AND `idxReg` unmerged ONLY on blocks
      // inside this natural loop (reverse-BFS from `bPreds` stopping at `bid`)
      // so inner `if/else` diamonds don't collapse `idx` into `OneOf` before
      // the back-edge, without polluting liveness or merging in unrelated blocks.
      const loopBlocks = new Set([bid]);
      const q = Array.from(bPreds);
      while (q.length > 0) {
        const cur = q.pop();
        if (loopBlocks.has(cur)) continue;
        loopBlocks.add(cur);
        const cb = cfg.blocks.get(cur);
        if (cb && cb.preds) {
          for (let pi = 0; pi < cb.preds.length; pi++) {
            const p = cb.preds[pi];
            if (!loopBlocks.has(p)) q.push(p);
          }
        }
      }
      for (const lb of loopBlocks) {
        const lset = liveAfterPhis.get(lb);
        if (lset) { lset.add(matchedMeta.lenReg); lset.add(matchedMeta.arrReg); }
        let nm = loopNoMergeRegs.get(lb);
        if (!nm) { nm = new Map(); loopNoMergeRegs.set(lb, nm); }
        nm.set(matchedMeta.idxReg, matchedMeta.lenReg);
        if (extraNoMergeRegs) {
          for (let ei = 0; ei < extraNoMergeRegs.length; ei++) {
            nm.set(extraNoMergeRegs[ei], matchedMeta.lenReg);
          }
        }
      }
    }
  }
  return { exactArrLoops, loopNoMergeRegs };
}

const _fnCfgAnalysisCache = new WeakMap();

function getFnCfgAnalysis(fn, cfg) {
  let cached = _fnCfgAnalysisCache.get(fn);
  if (cached && cached.cfg === cfg) return cached;
  const defs = buildDefs(fn);
  const liveAfterPhis = computeBlockLiveIn(fn, defs);
  const { ctrlAfterPhis, ctrlProps, ctrlRegs, ctrlOrRetRegs, ctrlLengthRegs, ctrlPropScope } = computeControlRelevant(fn, defs);
  fn._ctrlRegs = ctrlRegs;
  fn._ctrlOrRetRegs = ctrlOrRetRegs;
  fn._ctrlProps = ctrlProps;
  const noMergeRegs = null;
  // Reverse postorder so blocks are processed in topological-
  // forward order on the first pass.
  const blockOrder = computeReversePostorder(cfg);

  // Identify loop-header blocks and their back-edge predecessors.
  // A predecessor `P` of block `L` is a back-edge predecessor iff
  // blockOrder(P) >= blockOrder(L) (under the reverse-postorder
  // numbering, forward edges point to strictly-higher-numbered
  // successors, so an equal-or-lower-numbered predecessor is
  // reached from a back edge).
  //
  // backPreds: Map<BlockId, Set<PredBlockId>>
  //
  // At loop headers we MUST widen variants that arrive via a
  // back edge — otherwise every loop iteration produces a new
  // variant with a slightly-different register value, and the
  // fixpoint never terminates in reasonable time (1000-iter
  // loops explode to 1000 variants → ~100s walks). Forward-
  // edge variants (from the loop pre-header) are still kept
  // distinct so cross-register correlation across the merge
  // of pre-loop and post-loop states is preserved.
  const backPreds = new Map();
  for (const [bid, blk] of cfg.blocks) {
    for (const pred of blk.preds || []) {
      const predOrder = blockOrder.get(pred);
      const selfOrder = blockOrder.get(bid);
      if (predOrder == null || selfOrder == null) continue;
      if (predOrder >= selfOrder) {
        if (!backPreds.has(bid)) backPreds.set(bid, new Set());
        backPreds.get(bid).add(pred);
      }
    }
  }
  const { exactArrLoops, loopNoMergeRegs } = detectExactArrayLoops(cfg, backPreds, defs, liveAfterPhis);
  // Map every block inside an exact non-`for-of` `for (k in obj)` natural loop
  // to its innermost enclosing loop's `{ keysReg, idxReg }` metadata so plain
  // 1-CFA allocations inside property-copy/deep-extend loops stay distinct per
  // concrete key `k` without changing heap finiteness. Also scope each
  // `_exactForInIdx.idxReg` to its natural-loop blocks in `loopNoMergeRegs`
  // paired with `lenReg` so widened or unbounded `for..in`/`for..of` loops do
  // not block variant merging.
  const exactForInLoopOfBlock = new Map();
  const exactForInLoopSize = new Map();
  const exactArrLoopOfBlock = new Map();
  const exactArrLoopSize = new Map();
  const collectNaturalLoopBlocks = (headerBid) => {
    const bPreds = backPreds.get(headerBid);
    if (!bPreds || bPreds.size === 0) return null;
    const loopBlocks = new Set([headerBid]);
    const q = Array.from(bPreds);
    while (q.length > 0) {
      const cur = q.pop();
      if (loopBlocks.has(cur)) continue;
      loopBlocks.add(cur);
      const cb = cfg.blocks.get(cur);
      if (cb && cb.preds) {
        for (let pi = 0; pi < cb.preds.length; pi++) {
          const p = cb.preds[pi];
          if (!loopBlocks.has(p)) q.push(p);
        }
      }
    }
    return loopBlocks;
  };
  for (const [bid, blk] of cfg.blocks) {
    if (!blk || !blk._exactForInIdx) continue;
    const loopBlocks = collectNaturalLoopBlocks(bid);
    if (!loopBlocks) continue;
    const fi = blk._exactForInIdx;
    const sz = loopBlocks.size;
    for (const lb of loopBlocks) {
      if (fi.idxReg) {
        const lset = liveAfterPhis.get(lb);
        if (lset && fi.lenReg) lset.add(fi.lenReg);
        let nm = loopNoMergeRegs.get(lb);
        if (!nm) { nm = new Map(); loopNoMergeRegs.set(lb, nm); }
        nm.set(fi.idxReg, fi.lenReg || null);
      }
      if (!fi.isForOf) {
        const prevSz = exactForInLoopSize.get(lb);
        if (prevSz == null || sz < prevSz) {
          exactForInLoopSize.set(lb, sz);
          exactForInLoopOfBlock.set(lb, fi);
        }
      }
    }
  }
  const shrinkLoopOfBlock = new Map();
  const shrinkLoopSize = new Map();
  const allLoopBlocks = new Set();
  const loopBlocksOfHeader = new Map();
  const enclosingLoopHeaders = new Map();
  for (const [bid] of backPreds) {
    const loopBlocks = collectNaturalLoopBlocks(bid);
    if (!loopBlocks) continue;
    loopBlocksOfHeader.set(bid, loopBlocks);
    for (const lb of loopBlocks) {
      allLoopBlocks.add(lb);
      let hdrs = enclosingLoopHeaders.get(lb);
      if (!hdrs) { hdrs = []; enclosingLoopHeaders.set(lb, hdrs); }
      hdrs.push(bid);
    }
    const blk = cfg.blocks.get(bid);
    if (!blk || blk._exactForInIdx || exactArrLoops.has(bid)) continue;
    const sz = loopBlocks.size;
    for (const lb of loopBlocks) {
      const prevSz = shrinkLoopSize.get(lb);
      if (prevSz == null || sz < prevSz) {
        shrinkLoopSize.set(lb, sz);
        shrinkLoopOfBlock.set(lb, bid);
      }
    }
  }
  // Per-loop-header widening thresholds (landmarks) extracted purely from
  // the loop's own exit-branch comparisons against static numeric constants
  // or loop-invariant bound registers. Guarantees finite-height termination
  // (fixed finite sorted set per loop header) while proving exact loop-exit
  // bounds on bounded ascending/descending/break loops in O(1) iterations.
  const CMP_OPS = new Set(['<', '<=', '>', '>=', '===', '!==', '==', '!=']);
  const FLIP_CMP = { '<': '>', '<=': '>=', '>': '<', '>=': '<=', '===': '===', '!==': '!==', '==': '==', '!=': '!=' };
  const addOpLandmarks = (set, op, c) => {
    if (typeof c !== 'number' || !Number.isFinite(c)) return;
    if (op === '<' || op === '>=') {
      set.add(c - 1);
      set.add(c);
    } else if (op === '<=' || op === '>') {
      set.add(c);
      set.add(c + 1);
    } else {
      set.add(c - 1);
      set.add(c);
      set.add(c + 1);
    }
    set.add(0);
  };
  const loopThresholds = new Map(); // hdrBid -> { staticSorted: Map<reg, number[]>, dynBounds: Map<reg, Array<{boundReg, op}>>|null }
  for (const [hdrBid, bPreds] of backPreds) {
    const loopBlocks = collectNaturalLoopBlocks(hdrBid);
    if (!loopBlocks) continue;
    const hdrBlk = cfg.blocks.get(hdrBid);
    if (!hdrBlk) continue;
    const definedInLoop = new Set();
    for (const lb of loopBlocks) {
      const b = cfg.blocks.get(lb);
      if (!b) continue;
      for (let ii = 0; ii < b.instructions.length; ii++) {
        const d = b.instructions[ii].dest;
        if (d != null) definedInLoop.add(d);
      }
    }
    const regToPhi = new Map();
    for (let pi = 0; pi < hdrBlk.instructions.length; pi++) {
      const ins = hdrBlk.instructions[pi];
      if (ins.op !== OP.PHI) break;
      if (ins.dest == null) continue;
      regToPhi.set(ins.dest, ins.dest);
      if (Array.isArray(ins.incoming)) {
        for (let ii = 0; ii < ins.incoming.length; ii++) {
          const inc = ins.incoming[ii];
          if (inc && bPreds.has(inc.pred) && inc.value != null) {
            if (!regToPhi.has(inc.value)) regToPhi.set(inc.value, ins.dest);
          }
        }
      }
    }
    if (regToPhi.size === 0) continue;
    const resolveToPhi = (reg) => {
      if (regToPhi.has(reg)) return regToPhi.get(reg);
      const d = defs.get(reg);
      if (!d) return null;
      if (d.op === OP.UN_OP && d.operator === '+' && regToPhi.has(d.operand)) {
        return regToPhi.get(d.operand);
      }
      if (d.op === OP.PHI && Array.isArray(d.incoming) && d.incoming.length > 0) {
        let matched = null;
        for (let ii = 0; ii < d.incoming.length; ii++) {
          const v = d.incoming[ii] && d.incoming[ii].value;
          const vd = v != null ? defs.get(v) : null;
          const base = (vd && vd.op === OP.UN_OP && vd.operator === '+') ? vd.operand : v;
          const phi = regToPhi.get(base);
          if (!phi) return null;
          if (matched === null) matched = phi;
          else if (matched !== phi) return null;
        }
        return matched;
      }
      return null;
    };
    const staticSets = new Map();
    const dynMap = new Map();
    const recordCmp = (phiReg, boundReg, op) => {
      const bDef = defs.get(boundReg);
      if (bDef && bDef.op === OP.CONST && typeof bDef.value === 'number' && Number.isFinite(bDef.value)) {
        let s = staticSets.get(phiReg);
        if (!s) { s = new Set(); staticSets.set(phiReg, s); }
        addOpLandmarks(s, op, bDef.value);
      } else if (!definedInLoop.has(boundReg)) {
        let arr = dynMap.get(phiReg);
        if (!arr) { arr = []; dynMap.set(phiReg, arr); }
        arr.push({ boundReg, op });
      }
    };
    for (const lb of loopBlocks) {
      const b = cfg.blocks.get(lb);
      const term = b && b.terminator;
      if (!term || term.op !== OP.BRANCH || term.cond == null) continue;
      if (loopBlocks.has(term.trueTarget) === loopBlocks.has(term.falseTarget)) continue;
      let condReg = term.cond;
      let condDef = defs.get(condReg);
      for (let hops = 0; hops < 2 && condDef && condDef.op === OP.UN_OP && condDef.operator === '!'; hops++) {
        condReg = condDef.operand;
        condDef = defs.get(condReg);
      }
      if (!condDef || condDef.op !== OP.BIN_OP || !CMP_OPS.has(condDef.operator)) continue;
      const op = condDef.operator;
      const lPhi = resolveToPhi(condDef.left);
      if (lPhi) {
        recordCmp(lPhi, condDef.right, op);
      } else {
        const rPhi = resolveToPhi(condDef.right);
        if (rPhi) recordCmp(rPhi, condDef.left, FLIP_CMP[op] || op);
      }
    }
    if (staticSets.size > 0 || dynMap.size > 0) {
      const staticSorted = new Map();
      for (const [phiReg, set] of staticSets) {
        staticSorted.set(phiReg, Object.freeze(Array.from(set).sort((x, y) => x - y)));
      }
      // Also attach each header PHI's thresholds to its back-edge incoming
      // registers so `latchJoin` blocks feeding `hdrBid` apply the same landmarks.
      for (const [aliasReg, phiReg] of regToPhi) {
        if (aliasReg === phiReg) continue;
        if (staticSorted.has(phiReg) && !staticSorted.has(aliasReg)) {
          staticSorted.set(aliasReg, staticSorted.get(phiReg));
        }
        if (dynMap.has(phiReg) && !dynMap.has(aliasReg)) {
          dynMap.set(aliasReg, dynMap.get(phiReg));
        }
      }
      loopThresholds.set(hdrBid, {
        staticSorted,
        dynBounds: dynMap.size > 0 ? dynMap : null,
      });
    }
  }
  const resolveLoopThresholds = (hdrBid, state) => {
    const spec = loopThresholds.get(hdrBid);
    if (!spec) return null;
    if (!spec.dynBounds) return spec.staticSorted;
    const out = new Map(spec.staticSorted);
    for (const [phiReg, list] of spec.dynBounds) {
      const base = spec.staticSorted.get(phiReg);
      const set = base ? new Set(base) : new Set();
      let added = false;
      for (let i = 0; i < list.length; i++) {
        const { boundReg, op } = list[i];
        const bv = D.getReg(state, boundReg);
        if (!bv) continue;
        if (bv.kind === D.V.CONCRETE && typeof bv.value === 'number' && Number.isFinite(bv.value)) {
          addOpLandmarks(set, op, bv.value);
          added = true;
        } else if (bv.kind === D.V.INTERVAL) {
          if (Number.isFinite(bv.lo)) { addOpLandmarks(set, op, bv.lo); added = true; }
          if (Number.isFinite(bv.hi)) { addOpLandmarks(set, op, bv.hi); added = true; }
        }
      }
      if (added) out.set(phiReg, Array.from(set).sort((x, y) => x - y));
    }
    return out.size > 0 ? out : null;
  };
  const universalArrGuardLoops = new Map(); // hdrBid -> { idxReg, lenReg, arrReg, exitBid }
  const universalGuardLoopOfBlock = new Map(); // blockId -> hdrBid[]
  for (const [bid, meta] of exactArrLoops) {
    const loopBlocks = collectNaturalLoopBlocks(bid);
    if (!loopBlocks) continue;
    const sz = loopBlocks.size;
    for (const lb of loopBlocks) {
      const prevSz = exactArrLoopSize.get(lb);
      if (prevSz == null || sz < prevSz) {
        exactArrLoopSize.set(lb, sz);
        exactArrLoopOfBlock.set(lb, meta);
      }
    }
    // Universal array-validation loop candidate:
    //   `for (let i = 0; i < arr.length; ++i) { ... if (!P(arr[i])) return/throw; }`
    // Must count up by +1 from concrete 0, exit solely via `!(i < arr.length)`
    // (`exitBlk.preds` contains only `bid` — no `break` jumps into `exitBid`),
    // and contain no direct property/index mutations on back-edge-reaching blocks.
    if (!meta.countDown) {
      const hdrBlk = cfg.blocks.get(bid);
      const hTerm = hdrBlk && hdrBlk.terminator;
      const exitBid = (hTerm && hTerm.op === OP.BRANCH) ? hTerm.falseTarget : null;
      const exitBlk = exitBid != null ? cfg.blocks.get(exitBid) : null;
      const bPreds = backPreds.get(bid);
      if (exitBlk && Array.isArray(exitBlk.preds) && exitBlk.preds.length === 1 &&
          exitBlk.preds[0] === bid && bPreds && bPreds.size > 0) {
        const idxPhi = defs.get(meta.idxReg);
        const isOneConst = (r) => {
          const c = defs.get(r);
          return !!(c && c.op === OP.CONST && (c.value === 1 || c.value === 1n));
        };
        const isIdxOrUnaryPlus = (r) => {
          if (r === meta.idxReg) return true;
          const u = defs.get(r);
          return !!(u && u.op === OP.UN_OP && u.operator === '+' && u.operand === meta.idxReg);
        };
        const isDirectPlusOne = (r) => {
          const b = defs.get(r);
          if (!b || b.op !== OP.BIN_OP || b.operator !== '+') return false;
          return (isIdxOrUnaryPlus(b.left) && isOneConst(b.right)) ||
                 (isIdxOrUnaryPlus(b.right) && isOneConst(b.left));
        };
        const isStrictUnitIncrement = (r) => {
          if (isDirectPlusOne(r)) return true;
          // Handle `++i` / `i++` bigint-vs-number diamond Phi.
          const p = defs.get(r);
          if (!p || p.op !== OP.PHI || !Array.isArray(p.incoming) || p.incoming.length === 0) return false;
          for (let pi = 0; pi < p.incoming.length; pi++) {
            const iv = p.incoming[pi] && p.incoming[pi].value;
            if (!isDirectPlusOne(iv)) return false;
          }
          return true;
        };
        let initZero = !!(idxPhi && idxPhi.op === OP.PHI && Array.isArray(idxPhi.incoming));
        let sawInit = false;
        let sawBack = false;
        if (initZero) {
          for (let ii = 0; ii < idxPhi.incoming.length; ii++) {
            const inc = idxPhi.incoming[ii];
            if (bPreds.has(inc.pred)) {
              sawBack = true;
              if (!isStrictUnitIncrement(inc.value)) { initZero = false; break; }
              continue;
            }
            sawInit = true;
            const iv = defs.get(inc.value);
            if (!(iv && iv.op === OP.CONST && iv.value === 0)) { initZero = false; break; }
          }
        }
        if (initZero && sawInit && sawBack) {
          let noDirectMut = true;
          for (const lb of loopBlocks) {
            const lBlk = cfg.blocks.get(lb);
            const insList = lBlk && lBlk.instructions;
            if (!insList) continue;
            for (let ki = 0; ki < insList.length; ki++) {
              const op = insList[ki].op;
              if (op === OP.SET_PROP || op === OP.SET_INDEX ||
                  op === OP.DELETE_PROP || op === OP.DELETE_INDEX ||
                  op === OP.EVAL) {
                noDirectMut = false;
                break;
              }
            }
            if (!noDirectMut) break;
          }
          if (noDirectMut) {
            universalArrGuardLoops.set(bid, {
              idxReg: meta.idxReg,
              lenReg: meta.lenReg,
              arrReg: meta.arrReg,
              exitBid,
            });
            for (const lb of loopBlocks) {
              let hs = universalGuardLoopOfBlock.get(lb);
              if (!hs) { hs = []; universalGuardLoopOfBlock.set(lb, hs); }
              hs.push(bid);
            }
          }
        }
      }
    }
  }
  // Character-scanner flush-on-match loop detector:
  //   `for (e = start; e < a.length; e++) { switch (a.charCodeAt(e)) { ... default: continue; } s += a.substring(t, e) + r; t = e + 1; }`
  // Strictly verifies:
  //   - `e` starts at `0`, `re.exec(a).index`, or `a.search(re)`, steps strictly `+1`, exits solely at `!(e < a.length)`
  //   - `a` is invariant inside the loop
  //   - `t` starts at `0`, unchanged on skip paths, strictly `e + 1` on every flush path
  //   - `s` unchanged on skip paths, `s [+ a.substring/slice(t, e)] + r` on every flush path
  const charScannerLoops = new Map();       // hdrBid -> metadata
  const charScannerTailSlices = new Map();  // instrId -> { hdrBid, cursorReg }
  const charScannerEdgeMap = new Map();     // "from->to" -> Array<{ hdrBid, kind: 'skip'|'flush', replReg? }>
  const charScannerMatchBlocks = new Map(); // matchDefBid -> Array<{ hdrBid, reReg }>
  const regDefBlock = new Map();
  for (const [rbid, rblk] of cfg.blocks) {
    if (!rblk || !rblk.instructions) continue;
    for (let ii = 0; ii < rblk.instructions.length; ii++) {
      const ins = rblk.instructions[ii];
      if (ins && ins.dest != null) regDefBlock.set(ins.dest, rbid);
    }
  }
  for (const [bid, meta] of exactArrLoops) {
    if (meta.countDown) continue;
    const hdrBlk = cfg.blocks.get(bid);
    const hTerm = hdrBlk && hdrBlk.terminator;
    const exitBid = (hTerm && hTerm.op === OP.BRANCH) ? hTerm.falseTarget : null;
    const exitBlk = exitBid != null ? cfg.blocks.get(exitBid) : null;
    const bPreds = backPreds.get(bid);
    if (!exitBlk || !Array.isArray(exitBlk.preds) || exitBlk.preds.length !== 1 ||
        exitBlk.preds[0] !== bid || !bPreds || bPreds.size === 0) continue;
    // `strReg` must be invariant across the loop (not a header phi).
    const strDef = defs.get(meta.arrReg);
    if (strDef && strDef.op === OP.PHI && regDefBlock.get(meta.arrReg) === bid) continue;

    // Collect loop body blocks.
    const loopBlocks = new Set([bid]);
    const lbWork = Array.from(bPreds);
    while (lbWork.length > 0) {
      const cur = lbWork.pop();
      if (loopBlocks.has(cur)) continue;
      loopBlocks.add(cur);
      const cb = cfg.blocks.get(cur);
      if (cb && cb.preds) {
        for (let pi = 0; pi < cb.preds.length; pi++) {
          if (!loopBlocks.has(cb.preds[pi])) lbWork.push(cb.preds[pi]);
        }
      }
    }

    const isOneC = (r) => {
      const c = defs.get(r);
      return !!(c && c.op === OP.CONST && (c.value === 1 || c.value === 1n));
    };
    const isIdxRef = (r) => {
      if (r === meta.idxReg) return true;
      const u = defs.get(r);
      return !!(u && u.op === OP.UN_OP && u.operator === '+' && u.operand === meta.idxReg);
    };
    const isPlusOne = (r) => {
      const b = defs.get(r);
      if (!b || b.op !== OP.BIN_OP || b.operator !== '+') return false;
      return (isIdxRef(b.left) && isOneC(b.right)) || (isIdxRef(b.right) && isOneC(b.left));
    };
    const isUnitStep = (r) => {
      if (isPlusOne(r)) return true;
      const p = defs.get(r);
      if (!p || p.op !== OP.PHI || !Array.isArray(p.incoming) || p.incoming.length === 0) return false;
      for (let pi = 0; pi < p.incoming.length; pi++) {
        if (!isPlusOne(p.incoming[pi] && p.incoming[pi].value)) return false;
      }
      return true;
    };

    // Check `idxPhi`: strict +1 step on every back-edge, and every forward init
    // is either `0`, `re.exec(str).index`, or `str.search(re)`.
    const idxPhi = defs.get(meta.idxReg);
    if (!idxPhi || idxPhi.op !== OP.PHI || !Array.isArray(idxPhi.incoming)) continue;
    let initKind = null;
    let reReg = null;
    let matchDefBid = null;
    let idxOk = true;
    let sawFwd = false;
    let sawBack = false;
    for (let ii = 0; ii < idxPhi.incoming.length; ii++) {
      const inc = idxPhi.incoming[ii];
      if (bPreds.has(inc.pred)) {
        sawBack = true;
        if (!isUnitStep(inc.value)) { idxOk = false; break; }
        continue;
      }
      sawFwd = true;
      const iv = defs.get(inc.value);
      let k = null;
      let rr = null;
      let mb = null;
      if (iv && iv.op === OP.CONST && iv.value === 0) {
        k = 'zero';
      } else if (iv && iv.op === OP.GET_PROP && iv.propName === 'index' && iv.object != null) {
        const mDef = defs.get(iv.object);
        if (mDef && mDef.op === OP.CALL && mDef.methodName === 'exec' &&
            mDef.thisArg != null && Array.isArray(mDef.args) &&
            mDef.args.length === 1 && mDef.args[0] === meta.arrReg) {
          k = 'regexExec';
          rr = mDef.thisArg;
          mb = regDefBlock.get(iv.object) || null;
        }
      } else if (iv && iv.op === OP.CALL && iv.methodName === 'search' &&
          iv.thisArg === meta.arrReg && Array.isArray(iv.args) && iv.args.length === 1) {
        k = 'regexSearch';
        rr = iv.args[0];
        mb = regDefBlock.get(inc.value) || null;
      }
      if (!k) { idxOk = false; break; }
      if (initKind === null) { initKind = k; reReg = rr; matchDefBid = mb; }
      else if (initKind !== k || reReg !== rr) { idxOk = false; break; }
    }
    if (!idxOk || !sawFwd || !sawBack || !initKind) continue;

    // Locate the character inspection instruction `str.charCodeAt/codePointAt/charAt/at(idx)` or `str[idx]`.
    let charReg = null;
    for (const lb of loopBlocks) {
      const lBlk = cfg.blocks.get(lb);
      if (!lBlk || !lBlk.instructions) continue;
      for (let ii = 0; ii < lBlk.instructions.length; ii++) {
        const ins = lBlk.instructions[ii];
        if (!ins || ins.dest == null) continue;
        if (ins.op === OP.CALL && ins.thisArg === meta.arrReg &&
            (ins.methodName === 'charCodeAt' || ins.methodName === 'codePointAt' ||
             ins.methodName === 'charAt' || ins.methodName === 'at') &&
            Array.isArray(ins.args) && ins.args.length === 1 && ins.args[0] === meta.idxReg) {
          charReg = ins.dest;
          break;
        }
        if (ins.op === OP.GET_INDEX && ins.object === meta.arrReg && ins.index === meta.idxReg) {
          charReg = ins.dest;
          break;
        }
      }
      if (charReg) break;
    }
    if (!charReg) continue;

    // Gather header phis for candidate cursor `t` (init === 0) and accumulator `s`.
    const hdrPhis = [];
    for (let ii = 0; ii < hdrBlk.instructions.length; ii++) {
      const ins = hdrBlk.instructions[ii];
      if (ins.op === OP.PHI && ins.dest !== meta.idxReg) hdrPhis.push(ins);
    }
    const zeroInitPhis = [];
    for (let pi = 0; pi < hdrPhis.length; pi++) {
      const p = hdrPhis[pi];
      let allZero = true;
      let hadFwd = false;
      for (let ii = 0; ii < p.incoming.length; ii++) {
        const inc = p.incoming[ii];
        if (bPreds.has(inc.pred)) continue;
        hadFwd = true;
        const iv = defs.get(inc.value);
        if (!(iv && iv.op === OP.CONST && iv.value === 0)) { allZero = false; break; }
      }
      if (allZero && hadFwd) zeroInitPhis.push(p);
    }
    if (zeroInitPhis.length === 0) continue;

    let matchedScanner = null;
    for (let ci = 0; ci < zeroInitPhis.length && !matchedScanner; ci++) {
      const cursorPhi = zeroInitPhis[ci];
      const isTailSliceCall = (r) => {
        const d = defs.get(r);
        return !!(d && d.op === OP.CALL && d.thisArg === meta.arrReg &&
          (d.methodName === 'substring' || d.methodName === 'slice') &&
          Array.isArray(d.args) && d.args.length === 2 &&
          d.args[0] === cursorPhi.dest && d.args[1] === meta.idxReg);
      };
      for (let ai = 0; ai < hdrPhis.length && !matchedScanner; ai++) {
        const accPhi = hdrPhis[ai];
        if (accPhi === cursorPhi) continue;
        let initAccReg = null;
        let accFwdOk = true;
        for (let ii = 0; ii < accPhi.incoming.length; ii++) {
          const inc = accPhi.incoming[ii];
          if (bPreds.has(inc.pred)) continue;
          if (initAccReg === null) initAccReg = inc.value;
          else if (initAccReg !== inc.value) { accFwdOk = false; break; }
        }
        if (!accFwdOk || initAccReg == null) continue;

        const isPrefixAcc = (r) => {
          if (r === accPhi.dest) return true;
          const d = defs.get(r);
          if (!d) return false;
          if (d.op === OP.BIN_OP && d.operator === '+' && d.left === accPhi.dest && isTailSliceCall(d.right)) {
            return true;
          }
          if (d.op === OP.PHI && Array.isArray(d.incoming) && d.incoming.length > 0) {
            for (let ki = 0; ki < d.incoming.length; ki++) {
              const iv = d.incoming[ki] && d.incoming[ki].value;
              if (iv === accPhi.dest) continue;
              const id = defs.get(iv);
              if (id && id.op === OP.BIN_OP && id.operator === '+' &&
                  id.left === accPhi.dest && isTailSliceCall(id.right)) continue;
              return false;
            }
            return true;
          }
          return false;
        };

        const extractFlushRepl = (r) => {
          const d = defs.get(r);
          if (!d || d.op !== OP.BIN_OP || d.operator !== '+') return null;
          if (isPrefixAcc(d.left)) return d.right;
          if (d.left === accPhi.dest) {
            const rd = defs.get(d.right);
            if (rd && rd.op === OP.BIN_OP && rd.operator === '+' && isTailSliceCall(rd.left)) {
              return rd.right;
            }
          }
          return null;
        };

        // Decompose back-edge (acc, cursor) phi merges into elementary skip / flush edges.
        const skipEdges = [];
        const flushEdges = [];
        const work = [];
        const seenState = new Set();
        let validPair = true;
        for (const bp of bPreds) {
          let aIn = null;
          let cIn = null;
          for (let ii = 0; ii < accPhi.incoming.length; ii++) {
            if (accPhi.incoming[ii].pred === bp) { aIn = accPhi.incoming[ii].value; break; }
          }
          for (let ii = 0; ii < cursorPhi.incoming.length; ii++) {
            if (cursorPhi.incoming[ii].pred === bp) { cIn = cursorPhi.incoming[ii].value; break; }
          }
          if (aIn == null || cIn == null) { validPair = false; break; }
          work.push({ accReg: aIn, curReg: cIn, fromBid: bp, toBid: bid });
        }
        while (validPair && work.length > 0) {
          const item = work.pop();
          const sk = item.accReg + '|' + item.curReg + '|' + item.fromBid + '|' + item.toBid;
          if (seenState.has(sk)) continue;
          seenState.add(sk);
          if (item.accReg === accPhi.dest && item.curReg === cursorPhi.dest) {
            skipEdges.push({ fromBid: item.fromBid, toBid: item.toBid });
            continue;
          }
          const replReg = isPlusOne(item.curReg) ? extractFlushRepl(item.accReg) : null;
          if (replReg != null) {
            flushEdges.push({ fromBid: item.fromBid, toBid: item.toBid, replReg });
            continue;
          }
          const aDef = defs.get(item.accReg);
          const cDef = defs.get(item.curReg);
          const aBlk = regDefBlock.get(item.accReg);
          const cBlk = regDefBlock.get(item.curReg);
          if (aDef && aDef.op === OP.PHI && aBlk && loopBlocks.has(aBlk) && aBlk !== bid &&
              cDef && cDef.op === OP.PHI && cBlk === aBlk) {
            const cMap = new Map();
            for (let ki = 0; ki < cDef.incoming.length; ki++) {
              cMap.set(cDef.incoming[ki].pred, cDef.incoming[ki].value);
            }
            for (let ki = 0; ki < aDef.incoming.length; ki++) {
              const pred = aDef.incoming[ki].pred;
              const cv = cMap.get(pred);
              if (cv == null) { validPair = false; break; }
              work.push({ accReg: aDef.incoming[ki].value, curReg: cv, fromBid: pred, toBid: aBlk });
            }
            continue;
          }
          validPair = false;
        }
        if (validPair && flushEdges.length > 0) {
          matchedScanner = {
            hdrBid: bid,
            exitBid,
            strReg: meta.arrReg,
            idxReg: meta.idxReg,
            charReg,
            accReg: accPhi.dest,
            cursorReg: cursorPhi.dest,
            initAccReg,
            initKind,
            reReg,
            matchDefBid,
            skipEdges,
            flushEdges,
          };
        }
      }
    }
    if (!matchedScanner) continue;
    charScannerLoops.set(bid, matchedScanner);

    // Keep `charReg` live in every intermediate skip block so branch-refined
    // char-exclusion facts survive into the skip edge.
    for (let si = 0; si < matchedScanner.skipEdges.length; si++) {
      const se = matchedScanner.skipEdges[si];
      const curLive = liveAfterPhis.get(se.fromBid);
      if (curLive && !curLive.has(matchedScanner.charReg)) {
        const nextLive = new Set(curLive);
        nextLive.add(matchedScanner.charReg);
        liveAfterPhis.set(se.fromBid, nextLive);
      }
      const ek = se.fromBid + '->' + se.toBid;
      let list = charScannerEdgeMap.get(ek);
      if (!list) { list = []; charScannerEdgeMap.set(ek, list); }
      list.push({ hdrBid: bid, kind: 'skip' });
    }
    for (let fi = 0; fi < matchedScanner.flushEdges.length; fi++) {
      const fe = matchedScanner.flushEdges[fi];
      const ek = fe.fromBid + '->' + fe.toBid;
      let list = charScannerEdgeMap.get(ek);
      if (!list) { list = []; charScannerEdgeMap.set(ek, list); }
      list.push({ hdrBid: bid, kind: 'flush', replReg: fe.replReg });
    }
    if (matchedScanner.matchDefBid && matchedScanner.reReg) {
      let ml = charScannerMatchBlocks.get(matchedScanner.matchDefBid);
      if (!ml) { ml = []; charScannerMatchBlocks.set(matchedScanner.matchDefBid, ml); }
      ml.push({ hdrBid: bid, reReg: matchedScanner.reReg });
    }
    // Locate post-exit tail slice calls `str.substring(t, e)` / `str.slice(t, e)`
    // / `str.substring(t)` / `str.slice(t)` reachable from `exitBid`.
    const postVisited = new Set();
    const postWork = [exitBid];
    while (postWork.length > 0) {
      const pb = postWork.pop();
      if (postVisited.has(pb) || loopBlocks.has(pb)) continue;
      postVisited.add(pb);
      const pBlk = cfg.blocks.get(pb);
      if (!pBlk) continue;
      if (pBlk.instructions) {
        for (let ii = 0; ii < pBlk.instructions.length; ii++) {
          const ins = pBlk.instructions[ii];
          if (ins && ins.op === OP.CALL && ins.thisArg === matchedScanner.strReg &&
              (ins.methodName === 'substring' || ins.methodName === 'slice') &&
              Array.isArray(ins.args) && ins.args.length >= 1 &&
              ins.args[0] === matchedScanner.cursorReg &&
              (ins.args.length === 1 || ins.args[1] === matchedScanner.idxReg)) {
            charScannerTailSlices.set(ins._id, { hdrBid: bid, cursorReg: matchedScanner.cursorReg });
          }
        }
      }
      if (pBlk.succs) {
        for (let si = 0; si < pBlk.succs.length; si++) postWork.push(pBlk.succs[si]);
      }
    }
  }
  // General `indexOf` + `substring`/`slice` global-replace partition loop detector.
  // Recognizes both canonical side-effect-free idioms:
  //   * Mode A (`rem`-shrinking):
  //       `let res = '', rem = src, [beg = 0];`
  //       `while ((end = rem.indexOf(find)) > -1) {`
  //       `  res += chunk + repl; rem = rem.substring(end + find.length[, rem.length]); [beg += end + find.length;]`
  //       `}`
  //       where `chunk` is `rem.substring/slice(0, end)` or `src.substring/slice(beg, beg + end)`.
  //   * Mode B (`pos`-cursor):
  //       `let res = '', pos = 0;`
  //       `while ((idx = src.indexOf(find, pos)) !== -1) {`
  //       `  res += src.substring/slice(pos, idx) + repl; pos = idx + find.length;`
  //       `}`
  // Strictly verifies single exit at `!(found)` (no `break` edges), loop-invariant
  // `src`/`find`/`repl`, zero mutations/unknown calls inside the loop body, exact
  // partition advancement `end + find.length`, and exact post-exit tail slices.
  const indexOfReplaceLoops = new Map();      // hdrBid -> metadata
  const indexOfReplaceTailSlices = new Map(); // instrId -> { hdrBid, carrierReg, mode }
  {
    const getConstNum = (r) => {
      const d = defs.get(r);
      if (!d) return null;
      if (d.op === OP.CONST && typeof d.value === 'number') return d.value;
      if (d.op === OP.UN_OP && d.operator === '-') {
        const o = defs.get(d.operand);
        if (o && o.op === OP.CONST && typeof o.value === 'number') return -o.value;
      }
      return null;
    };
    const isLenOf = (r, objReg) => {
      const d = defs.get(r);
      return !!(d && d.op === OP.GET_PROP && d.propName === 'length' && d.object === objReg);
    };
    const matchReg = (r, pat) => (typeof pat === 'function' ? pat(r) : r === pat);
    const isPairSum = (r, a, b) => {
      const d = defs.get(r);
      if (!d || d.op !== OP.BIN_OP || d.operator !== '+') return false;
      return (matchReg(d.left, a) && matchReg(d.right, b)) ||
             (matchReg(d.left, b) && matchReg(d.right, a));
    };
    const isTripleSum = (r, a, b, c) => {
      const d = defs.get(r);
      if (!d || d.op !== OP.BIN_OP || d.operator !== '+') return false;
      return (matchReg(d.left, a) && isPairSum(d.right, b, c)) ||
             (matchReg(d.right, a) && isPairSum(d.left, b, c)) ||
             (matchReg(d.left, b) && isPairSum(d.right, a, c)) ||
             (matchReg(d.right, b) && isPairSum(d.left, a, c)) ||
             (matchReg(d.left, c) && isPairSum(d.right, a, b)) ||
             (matchReg(d.right, c) && isPairSum(d.left, a, b));
    };
    const hasSpread = (ins) => !!(ins.spreadAt != null || (ins.spreadIndices && ins.spreadIndices.length > 0));
    const isSliceMethod = (m) => m === 'substring' || m === 'slice';

    for (const [bid, bPreds] of backPreds) {
      if (!bPreds || bPreds.size === 0 || charScannerLoops.has(bid)) continue;
      const hdrBlk = cfg.blocks.get(bid);
      const hTerm = hdrBlk && hdrBlk.terminator;
      if (!hTerm || hTerm.op !== OP.BRANCH || hTerm.cond == null) continue;
      const loopBlocks = loopBlocksOfHeader.get(bid);
      if (!loopBlocks) continue;
      if (!loopBlocks.has(hTerm.trueTarget) || loopBlocks.has(hTerm.falseTarget)) continue;
      const exitBid = hTerm.falseTarget;
      const exitBlk = cfg.blocks.get(exitBid);
      if (!exitBlk || !Array.isArray(exitBlk.preds) || exitBlk.preds.length !== 1 ||
          exitBlk.preds[0] !== bid) continue;

      // Verify loop condition is `idxCall > -1` / `>= 0` / `!== -1` / `!= -1` (or flipped).
      const condDef = defs.get(hTerm.cond);
      if (!condDef || condDef.op !== OP.BIN_OP) continue;
      let idxCallReg = null;
      const cop = condDef.operator;
      if ((cop === '>' && getConstNum(condDef.right) === -1) ||
          (cop === '>=' && getConstNum(condDef.right) === 0) ||
          ((cop === '!==' || cop === '!=') && getConstNum(condDef.right) === -1)) {
        idxCallReg = condDef.left;
      } else if ((cop === '<' && getConstNum(condDef.left) === -1) ||
                 (cop === '<=' && getConstNum(condDef.left) === 0) ||
                 ((cop === '!==' || cop === '!=') && getConstNum(condDef.left) === -1)) {
        idxCallReg = condDef.right;
      }
      if (idxCallReg == null || regDefBlock.get(idxCallReg) !== bid) continue;
      const idxCallDef = defs.get(idxCallReg);
      if (!idxCallDef || idxCallDef.op !== OP.CALL || idxCallDef.methodName !== 'indexOf' ||
          idxCallDef.thisArg == null || !Array.isArray(idxCallDef.args) || hasSpread(idxCallDef)) {
        continue;
      }

      // Require every instruction inside `loopBlocks` to be side-effect-free string/index math.
      let bodyPure = true;
      for (const lb of loopBlocks) {
        const lBlk = cfg.blocks.get(lb);
        const insList = lBlk && lBlk.instructions;
        if (!insList) continue;
        for (let ii = 0; ii < insList.length; ii++) {
          const ins = insList[ii];
          const op = ins.op;
          if (op === OP.PHI || op === OP.CONST || op === OP.COPY ||
              op === OP.UN_OP || op === OP.BIN_OP) continue;
          if (op === OP.GET_PROP &&
              (ins.propName === 'indexOf' || ins.propName === 'substring' ||
               ins.propName === 'slice' || ins.propName === 'length')) continue;
          if (op === OP.CALL && !hasSpread(ins) &&
              (ins.methodName === 'indexOf' || ins.methodName === 'substring' ||
               ins.methodName === 'slice')) continue;
          bodyPure = false;
          break;
        }
        if (!bodyPure) break;
      }
      if (!bodyPure) continue;

      const isLoopInv = (r) => r != null && !loopBlocks.has(regDefBlock.get(r));
      const hdrPhiByDest = new Map();
      for (let ii = 0; ii < hdrBlk.instructions.length; ii++) {
        const ins = hdrBlk.instructions[ii];
        if (ins.op === OP.PHI && ins.dest != null && Array.isArray(ins.incoming)) {
          hdrPhiByDest.set(ins.dest, ins);
        }
      }

      let mode = null;
      let srcReg = null;
      let findReg = null;
      let remReg = null;
      let begReg = null;
      let posReg = null;

      if (idxCallDef.args.length === 1) {
        // Mode A (`rem`-shrinking): `end = rem.indexOf(find)`.
        const candRem = idxCallDef.thisArg;
        const candFind = idxCallDef.args[0];
        const remPhi = hdrPhiByDest.get(candRem);
        if (!remPhi || !isLoopInv(candFind)) continue;
        const isFindLen = (r) => isLenOf(r, candFind);
        let initSrc = null;
        let remOk = true;
        let sawFwd = false;
        let sawBack = false;
        for (let ii = 0; ii < remPhi.incoming.length; ii++) {
          const inc = remPhi.incoming[ii];
          if (bPreds.has(inc.pred)) {
            sawBack = true;
            const rd = defs.get(inc.value);
            if (!rd || rd.op !== OP.CALL || !isSliceMethod(rd.methodName) ||
                rd.thisArg !== candRem || !Array.isArray(rd.args) || hasSpread(rd) ||
                rd.args.length < 1 || rd.args.length > 2 ||
                !isPairSum(rd.args[0], idxCallReg, isFindLen) ||
                (rd.args.length === 2 && !isLenOf(rd.args[1], candRem))) {
              remOk = false;
              break;
            }
          } else {
            sawFwd = true;
            if (!isLoopInv(inc.value)) { remOk = false; break; }
            if (initSrc === null) initSrc = inc.value;
            else if (initSrc !== inc.value) { remOk = false; break; }
          }
        }
        if (!remOk || !sawFwd || !sawBack || initSrc == null) continue;
        mode = 'rem';
        srcReg = initSrc;
        findReg = candFind;
        remReg = candRem;
        // Optional parallel cursor `beg` (init 0, step `beg + end + find.length`).
        for (const [pDest, phi] of hdrPhiByDest) {
          if (pDest === remReg) continue;
          let bOk = true;
          let bFwd = false;
          let bBack = false;
          for (let ii = 0; ii < phi.incoming.length; ii++) {
            const inc = phi.incoming[ii];
            if (bPreds.has(inc.pred)) {
              bBack = true;
              if (!isTripleSum(inc.value, pDest, idxCallReg, isFindLen)) { bOk = false; break; }
            } else {
              bFwd = true;
              if (getConstNum(inc.value) !== 0) { bOk = false; break; }
            }
          }
          if (bOk && bFwd && bBack) { begReg = pDest; break; }
        }
      } else if (idxCallDef.args.length === 2) {
        // Mode B (`pos`-cursor): `idx = src.indexOf(find, pos)`.
        const candSrc = idxCallDef.thisArg;
        const candFind = idxCallDef.args[0];
        const candPos = idxCallDef.args[1];
        const posPhi = hdrPhiByDest.get(candPos);
        if (!posPhi || !isLoopInv(candSrc) || !isLoopInv(candFind)) continue;
        const isFindLen = (r) => isLenOf(r, candFind);
        let pOk = true;
        let sawFwd = false;
        let sawBack = false;
        for (let ii = 0; ii < posPhi.incoming.length; ii++) {
          const inc = posPhi.incoming[ii];
          if (bPreds.has(inc.pred)) {
            sawBack = true;
            if (!isPairSum(inc.value, idxCallReg, isFindLen)) { pOk = false; break; }
          } else {
            sawFwd = true;
            if (getConstNum(inc.value) !== 0) { pOk = false; break; }
          }
        }
        if (!pOk || !sawFwd || !sawBack) continue;
        mode = 'pos';
        srcReg = candSrc;
        findReg = candFind;
        posReg = candPos;
      } else {
        continue;
      }

      const isChunkCall = (r) => {
        const d = defs.get(r);
        if (!d || d.op !== OP.CALL || !isSliceMethod(d.methodName) ||
            !Array.isArray(d.args) || d.args.length !== 2 || hasSpread(d)) {
          return false;
        }
        if (mode === 'rem') {
          if (d.thisArg === remReg && getConstNum(d.args[0]) === 0 && d.args[1] === idxCallReg) {
            return true;
          }
          if (begReg != null && d.thisArg === srcReg &&
              d.args[0] === begReg && isPairSum(d.args[1], begReg, idxCallReg)) {
            return true;
          }
          return false;
        }
        return d.thisArg === srcReg && d.args[0] === posReg && d.args[1] === idxCallReg;
      };
      const extractStepRepl = (r, resDest) => {
        const d = defs.get(r);
        if (!d || d.op !== OP.BIN_OP || d.operator !== '+') return null;
        const ld = defs.get(d.left);
        if (ld && ld.op === OP.BIN_OP && ld.operator === '+' &&
            ld.left === resDest && isChunkCall(ld.right)) {
          return d.right;
        }
        if (d.left === resDest) {
          const rd = defs.get(d.right);
          if (rd && rd.op === OP.BIN_OP && rd.operator === '+' && isChunkCall(rd.left)) {
            return rd.right;
          }
        }
        return null;
      };

      let matchedRes = null;
      let matchedRepl = null;
      for (const [pDest, phi] of hdrPhiByDest) {
        if (pDest === remReg || pDest === begReg || pDest === posReg) continue;
        let rOk = true;
        let sawFwd = false;
        let sawBack = false;
        let candRepl = null;
        for (let ii = 0; ii < phi.incoming.length; ii++) {
          const inc = phi.incoming[ii];
          if (bPreds.has(inc.pred)) {
            sawBack = true;
            const stepRepl = extractStepRepl(inc.value, pDest);
            if (!stepRepl || !isLoopInv(stepRepl)) { rOk = false; break; }
            if (candRepl === null) candRepl = stepRepl;
            else if (candRepl !== stepRepl) { rOk = false; break; }
          } else {
            sawFwd = true;
            const iv = defs.get(inc.value);
            if (!(iv && iv.op === OP.CONST && iv.value === '')) { rOk = false; break; }
          }
        }
        if (rOk && sawFwd && sawBack && candRepl != null) {
          matchedRes = pDest;
          matchedRepl = candRepl;
          break;
        }
      }
      if (matchedRes == null || matchedRepl == null) continue;

      const carrierReg = mode === 'rem' ? remReg : posReg;
      const meta = {
        hdrBid: bid,
        exitBid,
        mode,
        srcReg,
        findReg,
        replReg: matchedRepl,
        resReg: matchedRes,
        remReg,
        begReg,
        posReg,
        carrierReg,
      };
      indexOfReplaceLoops.set(bid, meta);

      // Keep loop-invariant inputs and carrier live at the loop header so
      // `narrowIndexOfReplaceOnExit` always observes them on `bid -> exitBid`.
      const hdrLive = liveAfterPhis.get(bid);
      if (hdrLive) {
        const nextHdrLive = new Set(hdrLive);
        nextHdrLive.add(srcReg);
        nextHdrLive.add(findReg);
        nextHdrLive.add(matchedRepl);
        nextHdrLive.add(carrierReg);
        nextHdrLive.add(matchedRes);
        liveAfterPhis.set(bid, nextHdrLive);
      }

      // Locate post-exit tail slices `src.substring/slice(tailStart[, src.length])`.
      const isTailStart = (r) => {
        if (mode === 'pos') return r === posReg;
        if (begReg != null && r === begReg) return true;
        const d = defs.get(r);
        return !!(d && d.op === OP.BIN_OP && d.operator === '-' &&
          isLenOf(d.left, srcReg) && isLenOf(d.right, remReg));
      };
      const postVisited = new Set();
      const postWork = [exitBid];
      while (postWork.length > 0) {
        const pb = postWork.pop();
        if (postVisited.has(pb) || loopBlocks.has(pb)) continue;
        postVisited.add(pb);
        const pBlk = cfg.blocks.get(pb);
        if (!pBlk) continue;
        if (pBlk.instructions) {
          for (let ii = 0; ii < pBlk.instructions.length; ii++) {
            const ins = pBlk.instructions[ii];
            if (ins && ins.op === OP.CALL && ins.thisArg === srcReg &&
                isSliceMethod(ins.methodName) && !hasSpread(ins) &&
                Array.isArray(ins.args) && ins.args.length >= 1 && ins.args.length <= 2 &&
                isTailStart(ins.args[0]) &&
                (ins.args.length === 1 || isLenOf(ins.args[1], srcReg))) {
              indexOfReplaceTailSlices.set(ins._id, { hdrBid: bid, carrierReg, mode });
            }
          }
        }
        if (pBlk.succs) {
          for (let si = 0; si < pBlk.succs.length; si++) postWork.push(pBlk.succs[si]);
        }
      }
    }
  }
  // Identify pure latch blocks: Phi-only (or empty) blocks whose unconditional
  // jump chain leads directly into a loop back-edge `cur -> hdr`. At runtime,
  // whenever `hdr` is not executing an exact finite `for-in`/`exactArrLoop` step,
  // joining all arrivals at the latch before jumping to `hdr` prevents N-way
  // redundant back-edge re-walks without losing any precision.
  const isPureLatchBlock = (b) => {
    const ins = b && b.instructions;
    if (!ins) return true;
    for (let ii = 0; ii < ins.length; ii++) {
      const op = ins[ii].op;
      if (op !== OP.PHI && op !== OP.CONST && op !== OP.COPY && op !== OP.UN_OP && op !== OP.BIN_OP) {
        return false;
      }
    }
    return true;
  };
  const pureBackEdgeLatches = new Map(); // latchBid -> hdrBid
  {
    let changed = true;
    while (changed) {
      changed = false;
      for (const [bid, blk] of cfg.blocks) {
        if (pureBackEdgeLatches.has(bid)) continue;
        if (!blk || !blk.preds || blk.preds.length === 0) continue;
        if (!isPureLatchBlock(blk)) continue;
        const term = blk.terminator;
        if (!term) continue;
        let succs = null;
        if (term.op === OP.JUMP && term.target != null) {
          succs = [term.target];
        } else if (term.op === OP.BRANCH && term.trueTarget != null && term.falseTarget != null) {
          succs = [term.trueTarget, term.falseTarget];
        } else {
          continue;
        }
        let targetHdr = null;
        let allToSameHdr = true;
        for (let si = 0; si < succs.length; si++) {
          const next = succs[si];
          let h = null;
          if (backPreds.has(next) && backPreds.get(next).has(bid)) {
            h = next;
          } else if (pureBackEdgeLatches.has(next)) {
            h = pureBackEdgeLatches.get(next);
          }
          if (h === null || (targetHdr !== null && targetHdr !== h)) {
            allToSameHdr = false;
            break;
          }
          targetHdr = h;
        }
        if (allToSameHdr && targetHdr !== null) {
          pureBackEdgeLatches.set(bid, targetHdr);
          changed = true;
        }
      }
    }
  }
  // Identify guarded straight-line pre-latch tails: unconditional OP.JUMP
  // blocks whose instructions are restricted to pure ops, plain Object/Array
  // allocations, plain property reads/writes, and verified pure String/Array.push
  // method calls, flowing directly into a `pureBackEdgeLatch`. At runtime,
  // when the target loop header is widening (`!hdrIsExactNow`), arrivals with
  // identical path conditions and verified non-DOM/non-proxy dispatch targets
  // coalesce before executing the tail instead of repeating N copies only to
  // widen immediately at the latch.
  const SAFE_TAIL_STRING_METHODS = new Set([
    'slice', 'substring', 'substr', 'trim', 'trimStart', 'trimEnd',
    'toLowerCase', 'toUpperCase', 'charAt', 'charCodeAt', 'indexOf',
    'lastIndexOf', 'startsWith', 'endsWith', 'includes', 'concat',
  ]);
  const straightLineLatchTails = new Map(); // bid -> { hdrBid, calls, setProps, getProps }
  {
    const traceLocalChain = (reg, localDefs) => {
      let cur = reg;
      const chain = [];
      const seen = new Set();
      while (cur != null && !seen.has(cur)) {
        seen.add(cur);
        const def = localDefs.get(cur);
        if (!def) return { reg: cur, propChain: chain.reverse(), isLocalAlloc: false };
        if (def.op === OP.COPY && def.src != null) { cur = def.src; continue; }
        if (def.op === OP.ALLOC) return { reg: null, propChain: null, isLocalAlloc: true };
        if (def.op === OP.GET_PROP && def.object != null && typeof def.propName === 'string') {
          chain.push(def.propName);
          cur = def.object;
          continue;
        }
        return null;
      }
      return null;
    };
    const buildTailSpec = (blk, hdrBid) => {
      const ins = blk && blk.instructions;
      if (!Array.isArray(ins) || ins.length === 0) return null;
      const localDefs = new Map();
      for (let ii = 0; ii < ins.length; ii++) {
        const it = ins[ii];
        if (!it) continue;
        if (it.dest != null) localDefs.set(it.dest, it);
      }
      const calls = [];
      const setProps = [];
      const getProps = [];
      const coveredGetPropIdx = new Set();
      for (let ii = 0; ii < ins.length; ii++) {
        const it = ins[ii];
        if (!it) continue;
        const op = it.op;
        if (op === OP.PHI || op === OP.CONST || op === OP.COPY || op === OP.UN_OP || op === OP.BIN_OP) {
          continue;
        }
        if (op === OP.ALLOC) {
          if ((it.kind !== 'Object' && it.kind !== 'Array') || it.spreads || it.computed || it.restSource) {
            return null;
          }
          if (Array.isArray(it.entries)) {
            for (let ei = 0; ei < it.entries.length; ei++) {
              const e = it.entries[ei];
              if (e && (e.accessorKind || e.key === '__proto__')) return null;
            }
          }
          continue;
        }
        if (op === OP.GET_PROP) {
          if (typeof it.propName !== 'string' || !it.object) return null;
          continue;
        }
        if (op === OP.SET_PROP) {
          if (typeof it.propName !== 'string' || it.propName === '__proto__' || !it.object) return null;
          const tr = traceLocalChain(it.object, localDefs);
          if (!tr) return null;
          if (!tr.isLocalAlloc) setProps.push({ reg: tr.reg, propChain: tr.propChain, propName: it.propName });
          continue;
        }
        if (op === OP.CALL) {
          if (it.spreadAt || !it.callee || !it.thisArg) return null;
          const cDef = localDefs.get(it.callee);
          if (!cDef || cDef.op !== OP.GET_PROP || cDef.object !== it.thisArg || typeof cDef.propName !== 'string') {
            return null;
          }
          const isArrayPush = cDef.propName === 'push' || cDef.propName === 'pop';
          if (!isArrayPush && !SAFE_TAIL_STRING_METHODS.has(cDef.propName)) return null;
          const tr = traceLocalChain(it.thisArg, localDefs);
          if (!tr) return null;
          if (!tr.isLocalAlloc) {
            calls.push({ reg: tr.reg, propChain: tr.propChain, method: cDef.propName, isArrayPush });
          }
          const cDefIdx = ins.indexOf(cDef);
          if (cDefIdx >= 0) coveredGetPropIdx.add(cDefIdx);
          continue;
        }
        return null;
      }
      for (let ii = 0; ii < ins.length; ii++) {
        if (coveredGetPropIdx.has(ii)) continue;
        const it = ins[ii];
        if (!it || it.op !== OP.GET_PROP) continue;
        const tr = traceLocalChain(it.object, localDefs);
        if (!tr) return null;
        if (!tr.isLocalAlloc) getProps.push({ reg: tr.reg, propChain: tr.propChain });
      }
      return { hdrBid, calls, setProps, getProps };
    };
    // Pass 1: blocks jumping directly into a `pureBackEdgeLatch` or directly
    // back to a loop header via a back-edge.
    for (const [bid, blk] of cfg.blocks) {
      if (pureBackEdgeLatches.has(bid) || backPreds.has(bid)) continue;
      if (!blk || !blk.preds || blk.preds.length === 0) continue;
      const term = blk.terminator;
      if (!term || term.op !== OP.JUMP || term.target == null) continue;
      let hdrBid = null;
      if (pureBackEdgeLatches.has(term.target)) {
        hdrBid = pureBackEdgeLatches.get(term.target);
      } else if (backPreds.has(term.target) && backPreds.get(term.target).has(bid)) {
        hdrBid = term.target;
      }
      if (hdrBid == null) continue;
      const spec = buildTailSpec(blk, hdrBid);
      if (spec) straightLineLatchTails.set(bid, spec);
    }
    // Pass 2: pure Phi/Copy/Const/UnOp/BinOp blocks jumping unconditionally into a tail block.
    let tailChanged = true;
    while (tailChanged) {
      tailChanged = false;
      for (const [bid, blk] of cfg.blocks) {
        if (pureBackEdgeLatches.has(bid) || straightLineLatchTails.has(bid) || backPreds.has(bid)) continue;
        if (!blk || !blk.preds || blk.preds.length === 0) continue;
        if (!isPureLatchBlock(blk)) continue;
        const term = blk.terminator;
        if (!term || term.op !== OP.JUMP || term.target == null) continue;
        const nextSpec = straightLineLatchTails.get(term.target);
        if (!nextSpec) continue;
        const localDefs = new Map();
        const ins = blk.instructions || [];
        for (let ii = 0; ii < ins.length; ii++) {
          if (ins[ii] && ins[ii].dest != null) localDefs.set(ins[ii].dest, ins[ii]);
        }
        const remapReg = (r) => {
          let cur = r;
          const seen = new Set();
          while (cur != null && !seen.has(cur)) {
            seen.add(cur);
            const d = localDefs.get(cur);
            if (!d) return cur;
            if (d.op === OP.COPY && d.src != null) { cur = d.src; continue; }
            return null;
          }
          return null;
        };
        let ok = true;
        const remapList = (list) => {
          const out = new Array(list.length);
          for (let i = 0; i < list.length; i++) {
            const nr = remapReg(list[i].reg);
            if (nr == null) { ok = false; return null; }
            out[i] = nr === list[i].reg ? list[i] : Object.assign({}, list[i], { reg: nr });
          }
          return out;
        };
        const calls = remapList(nextSpec.calls);
        const setProps = ok ? remapList(nextSpec.setProps) : null;
        const getProps = ok ? remapList(nextSpec.getProps) : null;
        if (ok) {
          straightLineLatchTails.set(bid, { hdrBid: nextSpec.hdrBid, calls, setProps, getProps });
          tailChanged = true;
        }
      }
    }
  }
  const { singleUseReadRegs, branchOnlyRegs } = computeRegUseProfiles(cfg, fn);
  // Forward-DAG topological depth (`topoLevel`) ignoring back-edges.
  // Computed in ascending RPO order so every forward edge `p -> b` satisfies
  // `topoLevel(p) < topoLevel(b)`: sibling branches advance breadth-first in
  // lockstep while merge blocks still wait for all forward predecessors.
  const topoLevel = new Map();
  const orderedBlocks = [];
  for (const [bid] of cfg.blocks) {
    if (blockOrder.has(bid)) orderedBlocks.push(bid);
  }
  orderedBlocks.sort((a, b) => (blockOrder.get(a) || 0) - (blockOrder.get(b) || 0));
  for (let i = 0; i < orderedBlocks.length; i++) {
    const bid = orderedBlocks[i];
    if (bid === cfg.entry) {
      topoLevel.set(bid, 0);
      continue;
    }
    const blk = cfg.blocks.get(bid);
    const bp = backPreds.get(bid);
    let maxPredLevel = -1;
    if (blk && blk.preds) {
      for (let pi = 0; pi < blk.preds.length; pi++) {
        const pred = blk.preds[pi];
        if (bp && bp.has(pred)) continue;
        const pl = topoLevel.get(pred);
        if (pl !== undefined && pl > maxPredLevel) maxPredLevel = pl;
      }
    }
    topoLevel.set(bid, maxPredLevel + 1);
  }
  // Topo-BFS + Bourdoncle Weak Topological Ordering (WTO) priority keys per block:
  // Every coordinate is a `(topoLevel, rpoOrder)` pair so non-loop sibling
  // branches advance strictly breadth-first while each loop's body blocks share
  // their enclosing header's `(topoLevel(H), ord(H))` prefix, keeping loop
  // stabilization ahead of post-loop continuations (`topoLevel(E) > topoLevel(H)`).
  // Back-edge re-enqueues use `(WTO_BACK_SENTINEL, WTO_BACK_SENTINEL)` so every
  // body block finishes its current pass before the header re-pops once.
  const wtoFwdKey = new Map();
  const wtoBackKey = new Map();
  const WTO_BACK_SENTINEL = 0x3fffffff;
  const cmpHeaderCoord = (a, b) => {
    const ta = topoLevel.get(a) || 0;
    const tb = topoLevel.get(b) || 0;
    if (ta !== tb) return ta - tb;
    return (blockOrder.get(a) || 0) - (blockOrder.get(b) || 0);
  };
  for (const [bid] of cfg.blocks) {
    const lvl = topoLevel.get(bid) || 0;
    const ord = blockOrder.get(bid) || 0;
    const hdrs = enclosingLoopHeaders.get(bid);
    if (!hdrs || hdrs.length === 0) {
      wtoFwdKey.set(bid, [lvl, ord]);
      wtoBackKey.set(bid, [lvl, ord]);
    } else {
      if (hdrs.length > 1) hdrs.sort(cmpHeaderCoord);
      const hCoords = [];
      for (let hi = 0; hi < hdrs.length; hi++) {
        hCoords.push(topoLevel.get(hdrs[hi]) || 0);
        hCoords.push(blockOrder.get(hdrs[hi]) || 0);
      }
      wtoFwdKey.set(bid, hCoords.concat([lvl, ord]));
      wtoBackKey.set(bid, hCoords.concat([WTO_BACK_SENTINEL, WTO_BACK_SENTINEL]));
    }
  }
  cached = {
    cfg,
    defs,
    liveAfterPhis,
    ctrlAfterPhis,
    ctrlProps,
    ctrlLengthRegs,
    ctrlPropScope,
    noMergeRegs,
    blockOrder,
    topoLevel,
    wtoFwdKey,
    wtoBackKey,
    backPreds,
    exactArrLoops,
    loopNoMergeRegs,
    exactForInLoopOfBlock,
    exactArrLoopOfBlock,
    shrinkLoopOfBlock,
    universalArrGuardLoops,
    universalGuardLoopOfBlock,
    charScannerLoops,
    charScannerTailSlices,
    charScannerEdgeMap,
    charScannerMatchBlocks,
    indexOfReplaceLoops,
    indexOfReplaceTailSlices,
    pureBackEdgeLatches,
    straightLineLatchTails,
    singleUseReadRegs,
    branchOnlyRegs,
    allLoopBlocks,
    loopBlocksOfHeader,
    enclosingLoopHeaders,
    resolveLoopThresholds,
  };
  _fnCfgAnalysisCache.set(fn, cached);
  return cached;
}

module.exports = {
  getFnCfgAnalysis,
};
