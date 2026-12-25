// regex/vm.js — Step-bounded iterative ECMA-262 §22.2.2 RegExp backtracking VM.
//
// Strictly iterative (explicit compiler and VM stacks), catch-free.

'use strict';

const { REGEX_VM_STEP_BUDGET } = require('../bounds.js');
const { csHas } = require('./charset.js');
const { pushChildren } = require('./parser.js');
const { atomSet } = require('./automata.js');

// --- Step-bounded ECMA-262 §22.2.2 backtracking VM -------------------------
//
// Evaluates concrete subjects against parsed patterns that the structural
// ReDoS gate cannot run on V8's unbounded engine (e.g. backreferences such as
// quote-matching `(["'])...\1` or lookaheads inside repetitions). Every VM
// instruction increments a shared step counter bounded by `stepBudget`, so
// adversarial patterns abort in O(stepBudget) and fail closed.
//
// Strictly iterative (explicit compiler stack and explicit VM frame/backtrack
// stacks), catch-free, zero recursion.

const VM_OP = Object.freeze({
  CLASS: 1,
  ASSERT: 2,
  BACKREF: 3,
  SAVE: 4,
  CLEAR_CAPS: 5,
  SPLIT: 6,
  JMP: 7,
  ZERO_MARK: 8,
  ZERO_CHECK: 9,
  LOOK: 10,
  MATCH: 11,
});

function canonicalizeNonUnicode(ch) {
  if (ch >= 0x61 && ch <= 0x7A) return ch - 32;
  if (ch < 0x80) return ch;
  const u = String.fromCharCode(ch).toUpperCase();
  if (u.length !== 1) return ch;
  const cu = u.charCodeAt(0);
  return cu < 0x80 ? ch : cu;
}

function isLineTermCodeUnit(c) {
  return c === 0x0A || c === 0x0D || c === 0x2028 || c === 0x2029;
}

function isAsciiWordCodeUnit(c) {
  return (c >= 0x30 && c <= 0x39) || (c >= 0x41 && c <= 0x5A) ||
    (c >= 0x61 && c <= 0x7A) || c === 0x5F;
}

// Precompute [minCap, maxCap] capture group range inside every AST node
// iteratively (post-order).
function computeCaptureBounds(root) {
  const bounds = new WeakMap();
  const stack = [{ node: root, visited: false }];
  while (stack.length > 0) {
    const item = stack.pop();
    const node = item.node;
    if (!node) continue;
    if (!item.visited) {
      stack.push({ node, visited: true });
      pushChildren(node, {
        push(child) { stack.push({ node: child, visited: false }); },
      });
      continue;
    }
    let lo = Infinity;
    let hi = -1;
    const mergeChild = (c) => {
      const cb = c ? bounds.get(c) : null;
      if (!cb) return;
      if (cb.lo < lo) lo = cb.lo;
      if (cb.hi > hi) hi = cb.hi;
    };
    if (node.type === 'group') {
      if (node.capture && node.index > 0) {
        if (node.index < lo) lo = node.index;
        if (node.index > hi) hi = node.index;
      }
      mergeChild(node.body);
    } else if (node.type === 'seq') {
      for (let i = 0; i < node.items.length; i++) mergeChild(node.items[i]);
    } else if (node.type === 'alt') {
      for (let i = 0; i < node.alts.length; i++) mergeChild(node.alts[i]);
    } else if (node.type === 'quant' || node.type === 'look') {
      mergeChild(node.body);
    }
    bounds.set(node, { lo, hi });
  }
  return bounds;
}

function compileVmProgram(rootNode, flags, capBounds) {
  const rootProg = { code: [], numMarks: 0 };
  const compileQueue = [{ prog: rootProg, node: rootNode }];
  let failed = false;

  while (compileQueue.length > 0 && !failed) {
    const job = compileQueue.pop();
    const code = job.prog.code;
    let numMarks = 0;
    const tasks = [{ kind: 'node', node: job.node }];

    while (tasks.length > 0 && !failed) {
      const task = tasks.pop();
      if (task.kind === 'emit') {
        code.push(task.instr);
        continue;
      }
      if (task.kind === 'alt_chain') {
        const { alts, idx, endJmps } = task;
        if (idx === alts.length - 1) {
          tasks.push({ kind: 'node', node: alts[idx] });
        } else {
          const splitIdx = code.length;
          code.push({ op: VM_OP.SPLIT, pc1: code.length + 1, pc2: -1 });
          tasks.push({ kind: 'alt_chain', alts, idx: idx + 1, endJmps });
          tasks.push({ kind: 'alt_next', splitIdx, endJmps });
          tasks.push({ kind: 'node', node: alts[idx] });
        }
        continue;
      }
      if (task.kind === 'alt_next') {
        const jmpIdx = code.length;
        code.push({ op: VM_OP.JMP, target: -1 });
        task.endJmps.push(jmpIdx);
        code[task.splitIdx].pc2 = code.length;
        continue;
      }
      if (task.kind === 'alt_end') {
        for (let i = 0; i < task.endJmps.length; i++) {
          code[task.endJmps[i]].target = code.length;
        }
        continue;
      }
      if (task.kind === 'quant_opt_head') {
        const splitIdx = code.length;
        if (task.lazy) {
          code.push({ op: VM_OP.SPLIT, pc1: -1, pc2: code.length + 1 });
          task.exitSplits.push({ idx: splitIdx, field: 'pc1' });
        } else {
          code.push({ op: VM_OP.SPLIT, pc1: code.length + 1, pc2: -1 });
          task.exitSplits.push({ idx: splitIdx, field: 'pc2' });
        }
        continue;
      }
      if (task.kind === 'quant_opt_end') {
        for (let i = 0; i < task.exitSplits.length; i++) {
          const s = task.exitSplits[i];
          code[s.idx][s.field] = code.length;
        }
        continue;
      }
      if (task.kind === 'quant_inf_head') {
        const loopTop = code.length;
        const splitIdx = code.length;
        if (task.lazy) {
          code.push({ op: VM_OP.SPLIT, pc1: -1, pc2: code.length + 1 });
          task.patchExit.idx = splitIdx;
          task.patchExit.field = 'pc1';
        } else {
          code.push({ op: VM_OP.SPLIT, pc1: code.length + 1, pc2: -1 });
          task.patchExit.idx = splitIdx;
          task.patchExit.field = 'pc2';
        }
        task.backJmp.target = loopTop;
        continue;
      }
      if (task.kind === 'quant_inf_end') {
        code.push({ op: VM_OP.JMP, target: task.backJmp.target });
        code[task.patchExit.idx][task.patchExit.field] = code.length;
        continue;
      }

      const node = task.node;
      if (!node || node.type === 'empty') continue;

      if (node.type === 'char' || node.type === 'class') {
        const set = atomSet(node, flags);
        if (set === null) { failed = true; break; }
        code.push({ op: VM_OP.CLASS, set });
        continue;
      }
      if (node.type === 'assert') {
        code.push({ op: VM_OP.ASSERT, kind: node.kind });
        continue;
      }
      if (node.type === 'backref') {
        if (!Number.isInteger(node.index) || node.index < 1) { failed = true; break; }
        code.push({ op: VM_OP.BACKREF, index: node.index });
        continue;
      }
      if (node.type === 'seq') {
        for (let i = node.items.length - 1; i >= 0; i--) {
          tasks.push({ kind: 'node', node: node.items[i] });
        }
        continue;
      }
      if (node.type === 'group') {
        if (node.capture && node.index > 0) {
          tasks.push({ kind: 'emit', instr: { op: VM_OP.SAVE, slot: node.index * 2 + 1 } });
          tasks.push({ kind: 'node', node: node.body });
          code.push({ op: VM_OP.SAVE, slot: node.index * 2 });
        } else {
          tasks.push({ kind: 'node', node: node.body });
        }
        continue;
      }
      if (node.type === 'alt') {
        const alts = node.alts;
        if (alts.length === 0) continue;
        if (alts.length === 1) { tasks.push({ kind: 'node', node: alts[0] }); continue; }
        const endJmps = [];
        tasks.push({ kind: 'alt_end', endJmps });
        tasks.push({ kind: 'alt_chain', alts, idx: 0, endJmps });
        continue;
      }
      if (node.type === 'look') {
        if (!node.ahead) { failed = true; break; }
        const subProg = { code: [], numMarks: 0 };
        compileQueue.push({ prog: subProg, node: node.body });
        code.push({ op: VM_OP.LOOK, negate: !!node.negate, subProg });
        continue;
      }
      if (node.type === 'quant') {
        const min = node.min;
        const max = node.max;
        if (min > 64 || (max !== Infinity && (max - min) > 64)) { failed = true; break; }
        const cb = capBounds.get(node.body);
        const hasCaps = !!(cb && cb.lo <= cb.hi);
        const clearInstr = hasCaps ? { op: VM_OP.CLEAR_CAPS, lo: cb.lo, hi: cb.hi } : null;
        if (max === Infinity) {
          const markSlot = numMarks++;
          const patchExit = { idx: -1, field: 'pc2' };
          const backJmp = { target: -1 };
          tasks.push({ kind: 'quant_inf_end', patchExit, backJmp });
          tasks.push({ kind: 'emit', instr: { op: VM_OP.ZERO_CHECK, slot: markSlot } });
          tasks.push({ kind: 'node', node: node.body });
          if (clearInstr) tasks.push({ kind: 'emit', instr: clearInstr });
          tasks.push({ kind: 'emit', instr: { op: VM_OP.ZERO_MARK, slot: markSlot } });
          tasks.push({ kind: 'quant_inf_head', lazy: !!node.lazy, patchExit, backJmp });
        } else if (max > min) {
          const optCount = max - min;
          const markSlot = numMarks++;
          const exitSplits = [];
          tasks.push({ kind: 'quant_opt_end', exitSplits });
          for (let oi = optCount - 1; oi >= 0; oi--) {
            tasks.push({ kind: 'emit', instr: { op: VM_OP.ZERO_CHECK, slot: markSlot } });
            tasks.push({ kind: 'node', node: node.body });
            if (clearInstr) tasks.push({ kind: 'emit', instr: clearInstr });
            tasks.push({ kind: 'emit', instr: { op: VM_OP.ZERO_MARK, slot: markSlot } });
            tasks.push({ kind: 'quant_opt_head', lazy: !!node.lazy, exitSplits });
          }
        }
        for (let ri = min - 1; ri >= 0; ri--) {
          tasks.push({ kind: 'node', node: node.body });
          if (clearInstr) tasks.push({ kind: 'emit', instr: clearInstr });
        }
        continue;
      }
      failed = true;
    }

    if (failed) return null;
    code.push({ op: VM_OP.MATCH });
    job.prog.numMarks = numMarks;
  }

  if (failed) return null;
  return rootProg;
}

function compileBoundedVm(parsed) {
  if (!parsed || !parsed.ok || !parsed.ast || !parsed.flags) return null;
  if (parsed._boundedVm !== undefined) return parsed._boundedVm;
  const fl = parsed.flags;
  if (fl.u || fl.v || fl.d) {
    parsed._boundedVm = null;
    return null;
  }
  const capBounds = computeCaptureBounds(parsed.ast);
  const prog = compileVmProgram(parsed.ast, fl, capBounds);
  if (!prog) {
    parsed._boundedVm = null;
    return null;
  }
  // Map named groups (index -> name) when present.
  let namedGroups = null;
  if (parsed.groupNames && parsed.groupNames.length > 0) {
    namedGroups = [];
    const stack = [parsed.ast];
    while (stack.length > 0) {
      const cur = stack.pop();
      if (cur.type === 'group' && cur.capture && cur.name && cur.index > 0) {
        namedGroups.push({ name: cur.name, index: cur.index });
      }
      pushChildren(cur, stack);
    }
  }
  const vm = {
    code: prog.code,
    numMarks: prog.numMarks,
    groupCount: parsed.groupCount || 0,
    namedGroups,
    flags: fl,
    pattern: parsed.pattern,
  };
  parsed._boundedVm = vm;
  return vm;
}

// Run `vm` anchored at `startPos` on `subject` using an explicit frame stack
// for nested lookaheads. Returns `{ endPos, caps }` or `null` (setting
// `budget.exceeded = true` on step limit).
function execBoundedAt(vm, subject, startPos, budget) {
  const len = subject.length;
  const flags = vm.flags;
  const multiline = !!flags.m;
  const ignoreCase = !!flags.i;
  const initCaps = new Int32Array((vm.groupCount + 1) * 2);
  initCaps.fill(-1);
  initCaps[0] = startPos;
  const initMarks = new Int32Array(vm.numMarks);
  initMarks.fill(-1);

  const frames = [{
    code: vm.code,
    pc: 0,
    pos: startPos,
    caps: initCaps,
    marks: initMarks,
    bt: [],
    isLook: false,
    negate: false,
    parentPc: 0,
    parentPos: 0,
    parentCaps: null,
    parentMarks: null,
  }];

  const backtrack = () => {
    while (frames.length > 0) {
      const f = frames[frames.length - 1];
      if (f.bt.length > 0) {
        const saved = f.bt.pop();
        f.pc = saved.pc;
        f.pos = saved.pos;
        f.caps = saved.caps;
        f.marks = saved.marks;
        return true;
      }
      if (!f.isLook) return false;
      frames.pop();
      const parent = frames[frames.length - 1];
      if (f.negate) {
        // Negative lookahead failed to match -> assertion SUCCEEDED!
        parent.pc = f.parentPc;
        parent.pos = f.parentPos;
        parent.caps = f.parentCaps;
        parent.marks = f.parentMarks;
        return true;
      }
      // Positive lookahead failed -> keep backtracking in parent.
    }
    return false;
  };

  while (frames.length > 0) {
    if (++budget.steps > budget.maxSteps) {
      budget.exceeded = true;
      return null;
    }
    const f = frames[frames.length - 1];
    const ins = f.code[f.pc];
    switch (ins.op) {
      case VM_OP.CLASS: {
        if (f.pos < len && csHas(ins.set, subject.charCodeAt(f.pos))) {
          f.pos++;
          f.pc++;
        } else if (!backtrack()) {
          return null;
        }
        break;
      }
      case VM_OP.ASSERT: {
        let ok = false;
        const p = f.pos;
        if (ins.kind === 'start') {
          ok = p === 0 || (multiline && isLineTermCodeUnit(subject.charCodeAt(p - 1)));
        } else if (ins.kind === 'end') {
          ok = p === len || (multiline && isLineTermCodeUnit(subject.charCodeAt(p)));
        } else {
          const prevW = p > 0 && isAsciiWordCodeUnit(subject.charCodeAt(p - 1));
          const curW = p < len && isAsciiWordCodeUnit(subject.charCodeAt(p));
          ok = ins.kind === 'wordb' ? (prevW !== curW) : (prevW === curW);
        }
        if (ok) f.pc++;
        else if (!backtrack()) return null;
        break;
      }
      case VM_OP.BACKREF: {
        const s = f.caps[ins.index * 2];
        const e = f.caps[ins.index * 2 + 1];
        if (s < 0 || e < 0) {
          f.pc++;
          break;
        }
        const n = e - s;
        if (f.pos + n > len) {
          if (!backtrack()) return null;
          break;
        }
        let eq = true;
        if (ignoreCase) {
          for (let k = 0; k < n; k++) {
            if (canonicalizeNonUnicode(subject.charCodeAt(f.pos + k)) !==
                canonicalizeNonUnicode(subject.charCodeAt(s + k))) {
              eq = false;
              break;
            }
          }
        } else {
          for (let k = 0; k < n; k++) {
            if (subject.charCodeAt(f.pos + k) !== subject.charCodeAt(s + k)) {
              eq = false;
              break;
            }
          }
        }
        if (eq) {
          f.pos += n;
          f.pc++;
        } else if (!backtrack()) {
          return null;
        }
        break;
      }
      case VM_OP.SAVE: {
        f.caps[ins.slot] = f.pos;
        f.pc++;
        break;
      }
      case VM_OP.CLEAR_CAPS: {
        for (let g = ins.lo; g <= ins.hi; g++) {
          f.caps[g * 2] = -1;
          f.caps[g * 2 + 1] = -1;
        }
        f.pc++;
        break;
      }
      case VM_OP.SPLIT: {
        f.bt.push({
          pc: ins.pc2,
          pos: f.pos,
          caps: f.caps.slice(),
          marks: f.marks.slice(),
        });
        f.pc = ins.pc1;
        break;
      }
      case VM_OP.JMP: {
        f.pc = ins.target;
        break;
      }
      case VM_OP.ZERO_MARK: {
        f.marks[ins.slot] = f.pos;
        f.pc++;
        break;
      }
      case VM_OP.ZERO_CHECK: {
        if (f.marks[ins.slot] === f.pos) {
          if (!backtrack()) return null;
        } else {
          f.pc++;
        }
        break;
      }
      case VM_OP.LOOK: {
        const subMarks = new Int32Array(ins.subProg.numMarks);
        subMarks.fill(-1);
        frames.push({
          code: ins.subProg.code,
          pc: 0,
          pos: f.pos,
          caps: f.caps.slice(),
          marks: subMarks,
          bt: [],
          isLook: true,
          negate: ins.negate,
          parentPc: f.pc + 1,
          parentPos: f.pos,
          parentCaps: f.caps,
          parentMarks: f.marks,
        });
        break;
      }
      case VM_OP.MATCH: {
        if (!f.isLook) {
          f.caps[1] = f.pos;
          return { endPos: f.pos, caps: f.caps };
        }
        frames.pop();
        const parent = frames[frames.length - 1];
        if (f.negate) {
          // Negative lookahead matched -> assertion FAILED!
          if (!backtrack()) return null;
        } else {
          // Positive lookahead matched -> propagate captures, keep parent pos.
          parent.pc = f.parentPc;
          parent.pos = f.parentPos;
          parent.caps = f.caps;
          parent.marks = f.parentMarks;
        }
        break;
      }
      default:
        return null;
    }
  }
  return null;
}

function buildMatchArray(vm, subject, startPos, res) {
  const arr = [];
  for (let g = 0; g <= vm.groupCount; g++) {
    const s = res.caps[g * 2];
    const e = res.caps[g * 2 + 1];
    arr.push(s >= 0 && e >= 0 ? subject.slice(s, e) : undefined);
  }
  arr.index = startPos;
  arr.input = subject;
  if (vm.namedGroups && vm.namedGroups.length > 0) {
    const groups = Object.create(null);
    for (let i = 0; i < vm.namedGroups.length; i++) {
      const ng = vm.namedGroups[i];
      groups[ng.name] = arr[ng.index];
    }
    arr.groups = groups;
  } else {
    arr.groups = undefined;
  }
  return arr;
}

function findNextBoundedMatch(vm, subject, fromPos, sticky, budget) {
  const len = subject.length;
  const maxStart = sticky ? fromPos : len;
  for (let p = fromPos; p <= maxStart; p++) {
    if (++budget.steps > budget.maxSteps) {
      budget.exceeded = true;
      return null;
    }
    const r = execBoundedAt(vm, subject, p, budget);
    if (budget.exceeded) return null;
    if (r) return buildMatchArray(vm, subject, p, r);
  }
  return null;
}

function applyReplacementTemplate(subject, match, replStr) {
  let out = '';
  const m0 = match[0];
  const idx = match.index;
  const tailPos = idx + m0.length;
  for (let i = 0; i < replStr.length; i++) {
    if (replStr.charCodeAt(i) !== 0x24 || i + 1 >= replStr.length) {
      out += replStr[i];
      continue;
    }
    const nxt = replStr[i + 1];
    if (nxt === '$') { out += '$'; i++; continue; }
    if (nxt === '&') { out += m0; i++; continue; }
    if (nxt === '`') { out += subject.slice(0, idx); i++; continue; }
    if (nxt === "'") { out += subject.slice(tailPos); i++; continue; }
    if (nxt >= '0' && nxt <= '9') {
      const c2 = i + 2 < replStr.length ? replStr[i + 2] : '';
      let num = Number(nxt);
      let adv = 1;
      if (c2 >= '0' && c2 <= '9') {
        const two = num * 10 + Number(c2);
        if (two > 0 && two < match.length) { num = two; adv = 2; }
      }
      if (num > 0 && num < match.length) {
        out += match[num] !== undefined ? match[num] : '';
        i += adv;
        continue;
      }
    }
    if (nxt === '<' && match.groups) {
      const close = replStr.indexOf('>', i + 2);
      if (close > i + 2) {
        const gName = replStr.slice(i + 2, close);
        const gv = match.groups[gName];
        out += gv !== undefined ? gv : '';
        i = close;
        continue;
      }
    }
    out += '$';
  }
  return out;
}

// Pre-evaluate `parsed` on concrete `subject` within `stepBudget` VM steps.
// Returns `{ ok: true, matcher }` (RegExp-compatible duck object supporting
// `.test`, `.exec`, `[Symbol.search]`, `[Symbol.match]`, `[Symbol.replace]`),
// `{ ok: false, exceeded: true }` if the step budget was exceeded, or `null`
// if the pattern is outside the VM's exact fragment.
function createBoundedMatcher(parsed, subject, stepBudget) {
  if (typeof subject !== 'string') return null;
  const vm = compileBoundedVm(parsed);
  if (!vm) return null;
  const budget = { steps: 0, maxSteps: stepBudget || REGEX_VM_STEP_BUDGET, exceeded: false };
  const isGlobal = !!vm.flags.g;
  const isSticky = !!vm.flags.y;
  const matches = [];

  if (isGlobal) {
    let pos = 0;
    while (pos <= subject.length) {
      const mt = findNextBoundedMatch(vm, subject, pos, isSticky, budget);
      if (budget.exceeded) return { ok: false, exceeded: true };
      if (!mt) break;
      matches.push(mt);
      if (mt[0].length === 0) {
        pos = mt.index + 1;
      } else {
        pos = mt.index + mt[0].length;
      }
    }
  } else {
    const mt = findNextBoundedMatch(vm, subject, 0, isSticky, budget);
    if (budget.exceeded) return { ok: false, exceeded: true };
    if (mt) matches.push(mt);
  }

  const flagsStr = (vm.flags.g ? 'g' : '') + (vm.flags.i ? 'i' : '') +
    (vm.flags.m ? 'm' : '') + (vm.flags.s ? 's' : '') + (vm.flags.y ? 'y' : '');

  const matcher = {
    _isBoundedVm: true,
    source: vm.pattern,
    flags: flagsStr,
    global: isGlobal,
    ignoreCase: !!vm.flags.i,
    multiline: !!vm.flags.m,
    dotAll: !!vm.flags.s,
    unicode: false,
    unicodeSets: false,
    sticky: isSticky,
    lastIndex: 0,
    exec(s) {
      const str = String(s);
      if (str !== subject) {
        const b2 = { steps: 0, maxSteps: budget.maxSteps, exceeded: false };
        const from = (isGlobal || isSticky) ? Math.max(0, matcher.lastIndex | 0) : 0;
        const m = from <= str.length ? findNextBoundedMatch(vm, str, from, isSticky, b2) : null;
        if (isGlobal || isSticky) matcher.lastIndex = m ? m.index + m[0].length : 0;
        return m;
      }
      if (!isGlobal && !isSticky) {
        return matches.length > 0 ? matches[0] : null;
      }
      const from = matcher.lastIndex | 0;
      if (from < 0 || from > subject.length) {
        matcher.lastIndex = 0;
        return null;
      }
      for (let i = 0; i < matches.length; i++) {
        const mt = matches[i];
        if (isSticky) {
          if (mt.index === from) {
            matcher.lastIndex = mt.index + mt[0].length;
            return mt;
          }
          if (mt.index > from) break;
        } else if (mt.index >= from) {
          matcher.lastIndex = mt.index + mt[0].length;
          return mt;
        }
      }
      matcher.lastIndex = 0;
      return null;
    },
    test(s) {
      return matcher.exec(s) !== null;
    },
    [Symbol.search](s) {
      if (String(s) === subject && !isSticky) {
        return matches.length > 0 ? matches[0].index : -1;
      }
      const prev = matcher.lastIndex;
      matcher.lastIndex = 0;
      const m = matcher.exec(s);
      matcher.lastIndex = prev;
      return m ? m.index : -1;
    },
    [Symbol.match](s) {
      if (String(s) === subject && !isSticky) {
        if (!isGlobal) return matches.length > 0 ? matches[0] : null;
        return matches.length > 0 ? matches.map(m => m[0]) : null;
      }
      if (!isGlobal) return matcher.exec(s);
      matcher.lastIndex = 0;
      const out = [];
      let m;
      while ((m = matcher.exec(s)) !== null) {
        out.push(m[0]);
        if (m[0].length === 0) matcher.lastIndex++;
      }
      return out.length > 0 ? out : null;
    },
    [Symbol.replace](s, repl) {
      const str = String(s);
      if (str !== subject || typeof repl !== 'string') return str;
      if (matches.length === 0) return str;
      let out = '';
      let lastEnd = 0;
      for (let i = 0; i < matches.length; i++) {
        const mt = matches[i];
        out += str.slice(lastEnd, mt.index) + applyReplacementTemplate(str, mt, repl);
        lastEnd = mt.index + mt[0].length;
      }
      return out + str.slice(lastEnd);
    },
  };
  return { ok: true, matcher };
}

module.exports = {
  createBoundedMatcher,
};
