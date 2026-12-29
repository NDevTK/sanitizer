// ir/ops.js — SSA IR opcodes, core data constructors, emission helpers, and validator
//
// Foundation layer of the IR subsystem: zero dependencies on other src/ir/* modules.
// Every analysis pass dispatches on the OP strings defined here.

'use strict';

const { REASONS } = require('../assumptions.js');

// --- Instruction kinds (opcodes) -----------------------------------------
//
// Closed enumeration. Adding a new kind requires a transfer function in
// transfer.js and a source-level lowering in this file. Order here is
// purely for readability; callers dispatch on the string.
const OP = Object.freeze({
  // Value-producing
  CONST:        'Const',
  ALLOC:        'Alloc',
  FUNC:         'Func',
  PHI:          'Phi',
  BIN_OP:       'BinOp',
  UN_OP:        'UnOp',
  GET_PROP:     'GetProp',
  GET_INDEX:    'GetIndex',
  GET_GLOBAL:   'GetGlobal',
  GET_THIS:     'GetThis',
  GET_ARGS:     'GetArguments',
  CALL:         'Call',
  NEW:          'New',
  CAST:         'Cast',
  YIELD:        'Yield',
  OPAQUE:       'Opaque',

  // Side-effecting (no dest)
  SET_PROP:     'SetProp',
  SET_INDEX:    'SetIndex',
  SET_GLOBAL:   'SetGlobal',
  DELETE_PROP:  'DeleteProp',
  DELETE_INDEX: 'DeleteIndex',

  // Terminators
  JUMP:         'Jump',
  BRANCH:       'Branch',
  RETURN:       'Return',
  THROW:        'Throw',
  SWITCH:       'Switch',
  UNREACHABLE:  'Unreachable',
});

// --- Accessors & internal sentinels ---------------------------------------
//
// `get name() {}` / `set name(v) {}` are lowered into dedicated `getters` /
// `setters` compartments (or `propKind` tags on `SetProp`) so accessor
// closures never share the page-visible property namespace.
function isAccessorKind(kind) {
  return kind === 'get' || kind === 'set';
}

// Unique non-string sentinel emitted on implicit catch Phi edges when no
// explicit `throw` reached the handler. Using a JS Symbol makes it
// impossible for any page JavaScript literal value to collide with it.
const IMPLICIT_ERR_SENTINEL = Symbol('jsanalyze.implicitErr');

const TERMINATOR_KINDS = new Set([
  OP.JUMP, OP.BRANCH, OP.RETURN, OP.THROW, OP.SWITCH, OP.UNREACHABLE,
]);

const BIND = Object.freeze({
  VAR:      'var',
  LET:      'let',
  CONST:    'const',
  FUNCTION: 'function',
  PARAM:    'param',
});

// A variable that is not declared by any enclosing function.
const GLOBAL_ORIGIN = Object.freeze({ level: -1, depth: -1 });
const NO_WITH_OBJECTS = Object.freeze([]);

// --- Core types ----------------------------------------------------------
//
// A Module owns functions; a Function owns a CFG; a CFG owns blocks; a
// block owns instructions. Everything is plain data — no classes — so
// consumers can freeze, clone, or serialise freely.

function createModule(name) {
  return {
    name: name || '<anon>',
    functions: [],
    top: null,              // set by the builder to the top-level function
    sourceMap: new Map(),   // InstrId → Location
    assumptions: [],        // IR-time assumptions replayed into trace.assumptions
    nextInstrId: 1,
    nextBlockId: 1,
    nextFunctionId: 1,
    nextRegister: 1,
    nextFrameId: 1,
  };
}

function createIRAssumptions(module) {
  return {
    raise(reason, details, loc, extra) {
      const entry = {
        reason,
        details,
        loc: loc || { file: module.name, line: 0, col: 0, pos: 0 },
        extra: extra || null,
      };
      module.assumptions.push(entry);
      return entry;
    },
  };
}

// Canonical schema for the mutable AST->IR lowering context shared across
// `src/ir.js` and `src/ir/*`. Declaring every internal `_` field up front
// keeps hidden classes monomorphic and lets architectural boundary tests
// verify that no IR submodule invents ad-hoc undeclared context slots.
function createIrContext(module, filename, fn, scope, entry, opts) {
  const o = opts || {};
  return {
    module,
    filename,
    fn,
    scope,
    blocks: fn.cfg.blocks,
    currentBlock: entry,
    assumptions: createIRAssumptions(module),
    // Stack of enclosing catch targets: when an instruction inside a
    // try body throws, control transfers to the top of this stack.
    // Empty means "uncaught → module exit".
    _catchStack: [],
    _loopStack: [],
    _finallyStack: [],
    _pendingLabels: null,
    _withStack: [],
    _outerWiths: [],
    _funcStack: [],
    _hoistedFnNodes: new Map(),
    _annexBFnNodes: new WeakSet(),
    _callInstrs: [],
    _nextSuperId: 1,
    _nextPrivateClassId: 0,
    _privateScopeStack: null,
    _moduleExports: o.moduleExports || null,
    _moduleExportBoxed: o.moduleExportBoxed || null,
    _projectFileSet: o.projectFileSet || null,
    _importMap: o.importMap || null,
    _moduleResolveOpts: o.moduleResolveOpts || null,
    _cjsModuleExportsReg: o.cjsModuleExportsReg || null,
    _preAllocatedModuleCells: null,
    _preAllocatedModuleDefaultCell: null,
    _preAllocatedModuleExportCells: null,
    _boxedByScope: o.boxedByScope || null,
    _argumentsInfo: o.argumentsInfo || null,
    _analyzedFnNodes: o.analyzedFnNodes || null,
    _fnsWithInnerFn: o.fnsWithInnerFn || null,
    _strict: !!o.strict,
    _work: [],
  };
}

function createFunction(module, name, paramNames) {
  const id = 'F' + (module.nextFunctionId++);
  const fn = {
    id,
    name: name || null,
    params: [],             // registers bound to caller args
    paramNames: paramNames ? paramNames.slice() : [],
    thisReg: null,
    selfReg: null,          // named FunctionExpression self-reference register
    cfg: null,              // set after buildCFG
    captures: [],           // registers from enclosing scopes
    returns: [],            // registers that flow into `return`
    isGenerator: false,
    isAsync: false,
    isArrow: false,
    usesArguments: false,
    hasDirectEval: false,
    hasExplicitSuper: false,
    _superBindingName: null,
    _funcInstrs: [],
    location: null,         // source location of the function
  };
  module.functions.push(fn);
  return fn;
}

function createBlock(module) {
  return {
    id: 'B' + (module.nextBlockId++),
    instructions: [],
    terminator: null,
    preds: [],
    succs: [],
  };
}

// Fresh SSA register. Registers are globally unique within a module so
// cross-function summaries can reference them without ambiguity.
function newRegister(module) {
  return '%r' + (module.nextRegister++);
}

// Attach a location to the next instruction emitted on `block`.
const MAY_THROW_BIN_OPS = new Set([
  'in', 'instanceof', '+', '-', '*', '/', '%', '**', '&', '|', '^', '<<', '>>', '>>>',
  '==', '!=', '<', '<=', '>', '>=',
]);

function instrMayThrowAtRuntime(instr) {
  switch (instr.op) {
    case OP.CALL:
    case OP.NEW:
    case OP.GET_PROP:
    case OP.SET_PROP:
    case OP.GET_INDEX:
    case OP.SET_INDEX:
    case OP.DELETE_PROP:
    case OP.DELETE_INDEX:
    case OP.GET_GLOBAL:
    case OP.SET_GLOBAL:
    case OP.YIELD:
      return true;
    case OP.CAST:
      return instr.castKind === 'await' || instr.castKind === 'forOfItems' ||
        instr.castKind === 'forInKeys' || instr.castKind === 'iterItems' ||
        instr.castKind === 'withScope' || instr.castKind === 'closeIterator';
    case OP.UN_OP:
      return instr.operator === '+' || instr.operator === '-' || instr.operator === '~';
    case OP.ALLOC:
      return !!(instr.spreads || instr.restSource ||
        (instr.entries && instr.entries.some(e => e.kind === 'spread')));
    case OP.BIN_OP:
      return MAY_THROW_BIN_OPS.has(instr.operator);
    default:
      return false;
  }
}

// [engine-model E19] Instructions that can run user code without call
// syntax — a getter or setter, a Proxy trap, `toString` / `valueOf` /
// `Symbol.toPrimitive` during coercion, an iterator step, a getter read
// by object spread. They are recorded like `Call` / `New` so that
// `attachLiveBindings` gives them the same `liveBindings` map, and the
// closure they invoke sees the current value of its captured variables
// rather than the creation-time snapshot.
//
// Per ECMA-262, strict equality (`===`/`!==`), logical NOT (`!`), `typeof`,
// `void`, and plain object/array allocations without spreads, computed keys,
// or rest destructuring never coerce or invoke user code.
function instrMayImplicitlyCall(instr) {
  switch (instr.op) {
    case OP.GET_PROP:
    case OP.GET_INDEX:
    case OP.SET_PROP:
    case OP.SET_INDEX:
    case OP.DELETE_PROP:
    case OP.DELETE_INDEX:
    case OP.CAST:
    case OP.YIELD:
      return true;
    case OP.BIN_OP:
      return instr.operator !== '===' && instr.operator !== '!==';
    case OP.UN_OP:
      return instr.operator !== '!' && instr.operator !== 'typeof' && instr.operator !== 'void';
    case OP.ALLOC:
      return !!(instr.spreads || instr.computed || instr.restSource);
    default:
      return false;
  }
}

function emit(module, block, instr, loc) {
  instr._id = module.nextInstrId++;
  if (loc) module.sourceMap.set(instr._id, loc);
  if (module._implicitCallSink && instrMayImplicitlyCall(instr)) module._implicitCallSink(instr);
  if (TERMINATOR_KINDS.has(instr.op)) {
    if (block.terminator) {
      throw new Error(
        'ir: block ' + block.id + ' already has a terminator ' + block.terminator.op
      );
    }
    block.terminator = instr;
  } else {
    if (block.terminator) {
      throw new Error(
        'ir: instructions cannot be added to block ' + block.id +
        ' after its terminator ' + block.terminator.op
      );
    }
    if (instrMayThrowAtRuntime(instr)) block._hasMayThrow = true;
    block.instructions.push(instr);
  }
  return instr;
}

// Wire a CFG edge from src to dst. Both directions are stored so
// transfer functions can look up predecessors for phi resolution.
//
// An edge is recorded on both ends together, so its presence in
// `src.succs` (a block has a handful of successors at most) already
// tells us it is in `dst.preds` — which, for a merge point such as a
// big switch's exit, can be very long and must not be scanned per edge.
function addEdge(src, dst) {
  if (src.succs.includes(dst.id)) return;
  src.succs.push(dst.id);
  dst.preds.push(src.id);
}

// Helper: true iff `block` is live (reachable) and has no terminator yet.
function isLiveOpenBlock(block) {
  return !!(block && !block.terminator && !block._dead);
}

function emitUndefinedConst(ctx, loc) {
  const reg = newRegister(ctx.module);
  emit(ctx.module, ctx.currentBlock, {
    op: OP.CONST, dest: reg, value: undefined,
  }, loc);
  return reg;
}

function lowerUnimplementedStmt(ctx, node, loc) {
  const reg = newRegister(ctx.module);
  emit(ctx.module, ctx.currentBlock, {
    op: OP.OPAQUE,
    dest: reg,
    reason: REASONS.UNIMPLEMENTED,
    details: 'statement kind not yet implemented: ' + node.type,
    affects: null,
  }, loc);
}

function lowerUnimplementedExpr(ctx, node, loc) {
  const dest = newRegister(ctx.module);
  emit(ctx.module, ctx.currentBlock, {
    op: OP.OPAQUE,
    dest,
    reason: REASONS.UNIMPLEMENTED,
    details: 'expression kind not yet implemented: ' + node.type,
    affects: null,
  }, loc);
  return dest;
}

// --- Module validation --------------------------------------------------
//
// Verifies all structural SSA & CFG invariants across every function:
//   1. module.top exists and is registered in module.functions.
//   2. Every function has a CFG with valid entry and exit blocks.
//   3. Every block has a valid terminator and no mid-block terminators.
//   4. All OP.PHI instructions appear before non-PHI instructions.
//   5. SSA single-assignment: each dest register is written at most once.
//   6. Every terminator target exists within the owning function's CFG.
//   7. Block preds/succs are symmetric and all PHI incoming preds exist.
function validateModule(module) {
  if (!module || !module.top) {
    throw new Error('ir: module has no top function');
  }
  const maxRegHint = typeof module.nextRegister === 'number' && module.nextRegister > 0
    ? module.nextRegister + 16
    : 64;
  const writtenRegArr = new Uint8Array(maxRegHint);
  let writtenRegs = null;
  const markWrittenReg = (dest) => {
    if (typeof dest === 'string' && dest.length >= 3 &&
        dest.charCodeAt(0) === 37 && dest.charCodeAt(1) === 114) {
      let n = 0;
      let ok = true;
      for (let ci = 2; ci < dest.length; ci++) {
        const d = dest.charCodeAt(ci) - 48;
        if (d < 0 || d > 9) { ok = false; break; }
        n = n * 10 + d;
      }
      if (ok && n < writtenRegArr.length) {
        if (writtenRegArr[n]) {
          throw new Error('ir: SSA violation — register ' + dest + ' written more than once');
        }
        writtenRegArr[n] = 1;
        return;
      }
    }
    if (!writtenRegs) writtenRegs = new Set();
    if (writtenRegs.has(dest)) {
      throw new Error('ir: SSA violation — register ' + dest + ' written more than once');
    }
    writtenRegs.add(dest);
  };
  for (let fi = 0; fi < module.functions.length; fi++) {
    const fn = module.functions[fi];
    if (!fn.cfg) throw new Error('ir: function ' + fn.id + ' has no cfg');
    const blocks = fn.cfg.blocks;
    if (!blocks.has(fn.cfg.entry)) {
      throw new Error('ir: function ' + fn.id + ' entry block missing: ' + fn.cfg.entry);
    }
    if (fn.cfg.exit && !blocks.has(fn.cfg.exit)) {
      throw new Error('ir: function ' + fn.id + ' exit block missing: ' + fn.cfg.exit);
    }
    // Membership sets for the edge-symmetry check, built lazily only for
    // high-fan-in merge blocks (> 4 predecessors).
    let predSets = null;
    const hasPred = (succ, predId) => {
      if (succ.preds.length <= 4) return succ.preds.includes(predId);
      if (!predSets) predSets = new Map();
      let set = predSets.get(succ.id);
      if (!set) { set = new Set(succ.preds); predSets.set(succ.id, set); }
      return set.has(predId);
    };
    for (const [blockId, block] of blocks) {
      const term = block.terminator;
      if (!term || !TERMINATOR_KINDS.has(term.op)) {
        throw new Error('ir: block ' + blockId + ' in ' + fn.id + ' has no valid terminator');
      }
      let sawNonPhi = false;
      const instrs = block.instructions;
      for (let ii = 0; ii < instrs.length; ii++) {
        const instr = instrs[ii];
        const op = instr.op;
        if (!op) throw new Error('ir: instr missing op in ' + blockId);
        if (TERMINATOR_KINDS.has(op)) {
          throw new Error('ir: terminator ' + op + ' in middle of block ' + blockId);
        }
        if (op === OP.PHI) {
          if (sawNonPhi) {
            throw new Error('ir: PHI after non-PHI instruction in ' + blockId + ' of ' + fn.id);
          }
          const incs = instr.incoming;
          if (incs) {
            for (let ki = 0; ki < incs.length; ki++) {
              const inc = incs[ki];
              if (!blocks.has(inc.pred)) {
                throw new Error('ir: PHI incoming pred ' + inc.pred + ' not in ' + fn.id);
              }
            }
          }
        } else {
          sawNonPhi = true;
        }
        if (instr.dest != null) {
          markWrittenReg(instr.dest);
        }
      }
      if (term.op === OP.JUMP) {
        if (term.target && !blocks.has(term.target)) {
          throw new Error('ir: terminator target ' + term.target + ' in ' + blockId + ' not in ' + fn.id);
        }
      } else if (term.op === OP.BRANCH) {
        if (term.trueTarget && !blocks.has(term.trueTarget)) {
          throw new Error('ir: terminator target ' + term.trueTarget + ' in ' + blockId + ' not in ' + fn.id);
        }
        if (term.falseTarget && !blocks.has(term.falseTarget)) {
          throw new Error('ir: terminator target ' + term.falseTarget + ' in ' + blockId + ' not in ' + fn.id);
        }
      } else if (term.op === OP.SWITCH) {
        if (term.defaultTarget && !blocks.has(term.defaultTarget)) {
          throw new Error('ir: terminator target ' + term.defaultTarget + ' in ' + blockId + ' not in ' + fn.id);
        }
        const cases = term.cases;
        if (cases) {
          for (let ci = 0; ci < cases.length; ci++) {
            const t = cases[ci].target;
            if (t && !blocks.has(t)) {
              throw new Error('ir: terminator target ' + t + ' in ' + blockId + ' not in ' + fn.id);
            }
          }
        }
      }
      const succs = block.succs;
      for (let si = 0; si < succs.length; si++) {
        const sId = succs[si];
        const succ = blocks.get(sId);
        if (!succ) {
          throw new Error('ir: succ ' + sId + ' of ' + blockId + ' not in ' + fn.id);
        }
        if (!hasPred(succ, blockId)) {
          throw new Error('ir: asymmetric edge ' + blockId + ' -> ' + sId + ' in ' + fn.id);
        }
      }
      const preds = block.preds;
      for (let pi = 0; pi < preds.length; pi++) {
        const pId = preds[pi];
        const pred = blocks.get(pId);
        if (!pred) {
          throw new Error('ir: pred ' + pId + ' of ' + blockId + ' not in ' + fn.id);
        }
        if (!pred.succs.includes(blockId)) {
          throw new Error('ir: asymmetric pred ' + pId + ' -> ' + blockId + ' in ' + fn.id);
        }
      }
    }
  }
}

module.exports = {
  OP,
  isAccessorKind,
  IMPLICIT_ERR_SENTINEL,
  TERMINATOR_KINDS,
  BIND,
  GLOBAL_ORIGIN,
  NO_WITH_OBJECTS,
  createModule,
  createIrContext,
  createFunction,
  createBlock,
  newRegister,
  emit,
  addEdge,
  isLiveOpenBlock,
  emitUndefinedConst,
  lowerUnimplementedStmt,
  lowerUnimplementedExpr,
  validateModule,
};
