// ir/scope.js — Lexical/function scope frames, persistent binding vectors,
// static scope/capture analysis, hoisting, ClosureCell boxing, scope Phis,
// `with` resolution, identifier load/store, and `using` frame disposal.
//
// Depends only on ./ops.js (and ../parse.js for locFromNode).

'use strict';

const { locFromNode } = require('../parse.js');
const { childKeys } = require('../ast-keys.js');
const {
  OP, BIND, GLOBAL_ORIGIN, NO_WITH_OBJECTS,
  createBlock, newRegister, emit, addEdge, isLiveOpenBlock,
} = require('./ops.js');

// --- Scope map: source names → current SSA register --------------------
//
// A scope is a stack of frames, innermost last:
//
//   scope = { frames: Frame[] }
//   Frame = { id, kind: 'function' | 'block', scopeNode, names, bindings,
//             disposables }
//
// A binding records the current SSA register, declaration kind,
// and owning frame id:
//
//   { reg, kind: 'var' | 'let' | 'const' | 'function' | 'param', frameId,
//     boxed?, tdz?, implicitGlobal?, selfName? }
//
// Declaration kind drives several JS semantics:
//
//   * `var` and `function` are FUNCTION-scoped: defineHoisted walks
//     outward until it finds the nearest 'function' frame, so
//     `{ var x = 1; } x` is visible.
//   * `let` and `const` are BLOCK-scoped: defineLexical only touches
//     the innermost (block or function) frame. A post-pop reference
//     becomes unbound.
//   * Reassigning a `const` binding raises an explicit
//     assumption — the value lattice still updates (we stay
//     sound) but the imprecision is visible.
//   * TDZ: let/const/class declarations seed the binding with a
//     placeholder (`tdz: true`) at block entry so closures declared
//     before the initializer capture the lexical slot instead of
//     falling through to GetGlobal.
//
// Frames and binding records are IMMUTABLE. A write installs a new
// Frame value in `scope.frames`; the frame's bindings are a persistent
// vector (below), so the new value shares everything it did not touch
// with the old one. That is what keeps the builder linear:
//
//   * a snapshot (taken at every branch, call, closure creation, break,
//     may-throw point, …) copies frame POINTERS, never bindings;
//   * a control-flow merge compares its predecessors frame by frame,
//     skips frames that are the same value, and inside a frame visits
//     only the bindings that actually differ.

// --- Persistent binding vector ------------------------------------------
//
// `{ root, shift }`: an immutable radix trie indexed by a frame's dense
// name index (`frame.names`). Setting one slot copies only the path to
// its leaf. Height is the logarithm of the number of names declared in
// ONE frame, so the loops here are bounded by that — never by how deeply
// the program nests.
const PV_BITS = 5;
const PV_FANOUT_MASK = (1 << PV_BITS) - 1;
const PV_EMPTY = Object.freeze({ root: null, shift: 0 });

function pvGet(pv, index) {
  let node = pv.root;
  if (node === null || (index >>> pv.shift) > PV_FANOUT_MASK) return undefined;
  for (let s = pv.shift; s > 0; s -= PV_BITS) {
    node = node[(index >>> s) & PV_FANOUT_MASK];
    if (node === undefined) return undefined;
  }
  return node[index & PV_FANOUT_MASK];
}

function pvSet(pv, index, value) {
  let root = pv.root === null ? [] : pv.root;
  let shift = pv.shift;
  while ((index >>> shift) > PV_FANOUT_MASK) {
    root = [root];
    shift += PV_BITS;
  }
  const newRoot = root.slice();
  let node = newRoot;
  for (let s = shift; s > 0; s -= PV_BITS) {
    const slot = (index >>> s) & PV_FANOUT_MASK;
    const child = node[slot];
    const copy = child === undefined ? [] : child.slice();
    node[slot] = copy;
    node = copy;
  }
  node[index & PV_FANOUT_MASK] = value;
  return { root: newRoot, shift };
}

// Add to `out` (a Set) every index whose value differs between `a` and
// `b`. Shared subtrees are skipped by reference, so the cost follows the
// number of differing slots rather than the size of either vector.
function pvDiffInto(a, b, out) {
  if (a.root === b.root) return;
  let ra = a.root;
  let rb = b.root;
  let shift = a.shift;
  // Bring both tries to the same height: the old root of a vector that
  // grew is child 0 of its new root.
  for (let s = a.shift; s < b.shift && ra !== null; s += PV_BITS) ra = [ra];
  for (let s = b.shift; s < a.shift && rb !== null; s += PV_BITS) rb = [rb];
  if (b.shift > shift) shift = b.shift;
  const stack = [{ na: ra, nb: rb, shift, base: 0 }];
  while (stack.length > 0) {
    const { na, nb, shift: s, base } = stack.pop();
    const la = na ? na.length : 0;
    const lb = nb ? nb.length : 0;
    const n = la > lb ? la : lb;
    for (let k = 0; k < n; k++) {
      const ca = k < la ? na[k] : undefined;
      const cb = k < lb ? nb[k] : undefined;
      if (ca === cb) continue;
      if (s === 0) out.add(base + k);
      else stack.push({ na: ca || null, nb: cb || null, shift: s - PV_BITS, base: base + (k << s) });
    }
  }
}

function nextScopeFrameId(module, fallbackCounter) {
  if (module) return module.nextFrameId++;
  if (fallbackCounter) return fallbackCounter.n++;
  return 1;
}

// `names` is the frame's name table: `index` maps a name to its slot in
// `bindings`, `list` is the inverse. It is the one piece of a frame that
// is shared, append-only, by every version of that frame — a slot index
// must mean the same name in all of them for versions to be diffable.
function createFrame(module, kind, scopeNode, fallbackCounter) {
  return {
    id: nextScopeFrameId(module, fallbackCounter),
    kind,
    scopeNode: scopeNode || null,
    names: { index: new Map(), list: [] },
    bindings: PV_EMPTY,
    disposables: null,
  };
}

// _shared is set while rames (the array itself) is also held by a
// snapshot; the next change to the stack copies it first (copy-on-write),
// so taking or restoring a snapshot never copies anything.
//
// `declared` is every name that was ever bound in any frame of this
// scope. It only grows, so it stays valid across snapshot restores, and
// it lets a lookup of a name the function does not bind (a global, a
// name captured later, a declaration not reached yet) answer without
// walking the frame stack.
function createScopeMap(module, scopeNode) {
  const fallbackCounter = module ? null : { n: 1 };
  return {
    frames: [createFrame(module, 'function', scopeNode, fallbackCounter)],
    declared: new Set(),
    _shared: false,
    _snap: null,
    _fallbackCounter: fallbackCounter,
  };
}
function ownScopeFrames(scope) {
  if (scope._shared) {
    scope.frames = scope.frames.slice();
    scope._shared = false;
    scope._snap = null;
  }
}
function pushFunctionFrame(scope, module, scopeNode) {
  ownScopeFrames(scope);
  scope.frames.push(createFrame(module, 'function', scopeNode, scope._fallbackCounter));
}
function pushBlockFrame(scope, module, scopeNode) {
  ownScopeFrames(scope);
  scope.frames.push(createFrame(module, 'block', scopeNode, scope._fallbackCounter));
}
function popFrame(scope) {
  ownScopeFrames(scope);
  scope.frames.pop();
}

// The binding `name` has in this version of `frame`, or undefined.
function frameBinding(frame, name) {
  const index = frame.names.index.get(name);
  return index === undefined ? undefined : pvGet(frame.bindings, index);
}

// Install `binding` for `name` in frame `frameIdx` of `scope`.
function setFrameBinding(scope, frameIdx, name, binding) {
  const frame = scope.frames[frameIdx];
  let index = frame.names.index.get(name);
  if (index === undefined) {
    index = frame.names.list.length;
    frame.names.index.set(name, index);
    frame.names.list.push(name);
  }
  if (frame.kind !== 'function' && binding && !binding.tdz && binding.reg != null) {
    if (!frame.names.regs) frame.names.regs = new Map();
    let rset = frame.names.regs.get(name);
    if (!rset) { rset = new Set(); frame.names.regs.set(name, rset); }
    rset.add(binding.reg);
  }
  scope.declared.add(name);
  ownScopeFrames(scope);
  scope.frames[frameIdx] = {
    id: frame.id,
    kind: frame.kind,
    scopeNode: frame.scopeNode,
    names: frame.names,
    bindings: pvSet(frame.bindings, index, binding),
    disposables: frame.disposables,
  };
}

// Visit every binding present in this version of `frame`.
function forEachFrameBinding(frame, fn) {
  const list = frame.names.list;
  for (let i = 0; i < list.length; i++) {
    const b = pvGet(frame.bindings, i);
    if (b !== undefined) fn(list[i], b);
  }
}

// Record a `using` / `await using` resource on the innermost frame.
function addFrameDisposable(scope, disposable) {
  const frameIdx = scope.frames.length - 1;
  const frame = scope.frames[frameIdx];
  ownScopeFrames(scope);
  scope.frames[frameIdx] = {
    id: frame.id,
    kind: frame.kind,
    scopeNode: frame.scopeNode,
    names: frame.names,
    bindings: frame.bindings,
    disposables: frame.disposables ? frame.disposables.concat([disposable]) : [disposable],
  };
}

// `boxed`: the binding's value lives in a heap cell and `reg` holds the
// cell. `boxKey` names the field — 'v' (omitted) for a ClosureCell, or
// an index into the function's `arguments` object for a formal parameter
// the arguments object aliases (see enterFunctionStep).
function makeBinding(reg, kind, frameId, boxed, boxKey) {
  if (!boxed) return { reg, kind, frameId };
  return boxKey != null
    ? { reg, kind, frameId, boxed: true, boxKey }
    : { reg, kind, frameId, boxed: true };
}

// Find the nearest enclosing 'function' frame index (or 0 if none).
function nearestFunctionFrame(scope) {
  for (let i = scope.frames.length - 1; i >= 0; i--) {
    if (scope.frames[i].kind === 'function') return i;
  }
  return 0;
}

// var / function / param binding: define in the nearest function frame.
function defineHoisted(scope, name, reg, kind, boxed, boxKey) {
  const i = nearestFunctionFrame(scope);
  setFrameBinding(scope, i, name, makeBinding(reg, kind, scope.frames[i].id, boxed, boxKey));
}
// let / const binding: define in the innermost (block or function) frame.
function defineLexical(scope, name, reg, kind, boxed) {
  const i = scope.frames.length - 1;
  setFrameBinding(scope, i, name, makeBinding(reg, kind, scope.frames[i].id, boxed));
}
// Pre-bind a lexical declaration in the innermost frame as a TDZ
// placeholder (without emitting any instruction) so inner closures
// declared earlier in the same block capture the lexical slot.
function defineLexicalTDZ(scope, name, reg, kind, boxed) {
  const i = scope.frames.length - 1;
  const frame = scope.frames[i];
  if (frameBinding(frame, name)) return;
  setFrameBinding(scope, i, name, boxed
    ? { reg, kind, frameId: frame.id, tdz: true, boxed: true }
    : { reg, kind, frameId: frame.id, tdz: true });
}

// Selective mutable closure cell boxing helpers:
// A binding declared in an outer scope that is assigned/updated inside
// a nested function is allocated in a single-field heap `ClosureCell`
// (`{ v }`). Reads emit `GET_PROP(cell, 'v')` and writes emit
// `SET_PROP(cell, 'v', val)`. All other bindings remain pure immutable
// SSA registers with zero overhead.
function isBoxedSlot(ctx, frame, name) {
  if (!ctx || !ctx._boxedByScope || !frame || !frame.scopeNode) return false;
  const set = ctx._boxedByScope.get(frame.scopeNode);
  return !!(set && set.has(name));
}
function emitAllocBox(ctx, initReg, loc) {
  const boxReg = newRegister(ctx.module);
  const fields = new Map([['v', initReg]]);
  emit(ctx.module, ctx.currentBlock, {
    op: OP.ALLOC, dest: boxReg, kind: 'ClosureCell', fields,
  }, loc);
  return boxReg;
}
// Read / write the value of a boxed binding through its cell.
function emitReadBox(ctx, binding, loc) {
  const dest = newRegister(ctx.module);
  emit(ctx.module, ctx.currentBlock, {
    op: OP.GET_PROP, dest, object: binding.reg, propName: binding.boxKey != null ? binding.boxKey : 'v',
  }, loc);
  return dest;
}
function emitWriteBox(ctx, binding, valReg, loc) {
  emit(ctx.module, ctx.currentBlock, {
    op: OP.SET_PROP, object: binding.reg, propName: binding.boxKey != null ? binding.boxKey : 'v', value: valReg,
  }, loc);
}
function bindOrWriteBox(ctx, frameIdx, name, reg, kind, loc) {
  const frame = ctx.scope.frames[frameIdx];
  const existing = frameBinding(frame, name);
  if (existing && existing.boxed) {
    emitWriteBox(ctx, existing, reg, loc);
    setFrameBinding(ctx.scope, frameIdx, name, makeBinding(existing.reg, kind, frame.id, true, existing.boxKey));
    return existing.reg;
  }
  if (isBoxedSlot(ctx, frame, name)) {
    const boxReg = emitAllocBox(ctx, reg, loc);
    setFrameBinding(ctx.scope, frameIdx, name, makeBinding(boxReg, kind, frame.id, true));
    return boxReg;
  }
  setFrameBinding(ctx.scope, frameIdx, name, makeBinding(reg, kind, frame.id, false));
  return reg;
}

// `Array.prototype` methods that only read their receiver:
// `[].slice.call(arguments)` cannot store into the arguments object.
const NON_MUTATING_ARRAY_METHODS = new Set([
  'slice', 'concat', 'join', 'indexOf', 'lastIndexOf', 'includes', 'forEach', 'map',
  'filter', 'some', 'every', 'reduce', 'reduceRight', 'find', 'findIndex', 'findLast',
  'findLastIndex', 'keys', 'values', 'entries', 'flat', 'flatMap', 'at', 'toString',
]);

// Scope pre-pass over the whole program, run before lowering. Strictly
// iterative (explicit DFS stack, no recursion). Computes
//
//   boxedByScope   — which (scopeNode, varName) declarations are
//                    assigned inside a nested function, and so must live
//                    in a ClosureCell;
//   argumentsInfo  — for each non-arrow function whose `arguments`
//                    object is referenced (by itself or by an arrow
//                    function inside it): `{ elementRead, nonPure,
//                    paramAssigned }`. `nonPure` is set when some
//                    reference may store into the object or lets it
//                    escape; `elementRead` when one reads more than
//                    `.length`; `paramAssigned` when a formal parameter
//                    is assigned. enterFunctionStep uses these to decide
//                    whether the sloppy-mode aliasing between
//                    `arguments[i]` and the i-th parameter is observable.
function hasParamExpressions(paramNodes) {
  if (!paramNodes || paramNodes.length === 0) return false;
  const stack = paramNodes.slice();
  while (stack.length > 0) {
    const p = stack.pop();
    if (!p) continue;
    if (p.type === 'AssignmentPattern') return true;
    if (p.type === 'RestElement') { stack.push(p.argument); continue; }
    if (p.type === 'ArrayPattern') {
      for (const e of p.elements || []) if (e) stack.push(e);
      continue;
    }
    if (p.type === 'ObjectPattern') {
      for (const prop of p.properties || []) {
        if (!prop) continue;
        if (prop.type === 'RestElement') stack.push(prop.argument);
        else {
          if (prop.computed) return true;
          if (prop.value) stack.push(prop.value);
        }
      }
      continue;
    }
  }
  return false;
}

function collectModuleLocalExports(bodyNodes) {
  const names = new Set();
  for (const stmt of bodyNodes || []) {
    if (!stmt) continue;
    if (stmt.type === 'ExportNamedDeclaration') {
      if (stmt.declaration) {
        const d = stmt.declaration;
        if ((d.type === 'FunctionDeclaration' || d.type === 'ClassDeclaration') && d.id && d.id.name) {
          names.add(d.id.name);
        } else if (d.type === 'VariableDeclaration') {
          for (const vd of d.declarations || []) {
            if (vd && vd.id) collectPatternIdentifiers(vd.id, names);
          }
        }
      } else if (!stmt.source && stmt.specifiers) {
        for (const sp of stmt.specifiers) {
          if (sp && sp.local && sp.local.name) names.add(sp.local.name);
        }
      }
    } else if (stmt.type === 'ExportDefaultDeclaration' && stmt.declaration) {
      const d = stmt.declaration;
      if ((d.type === 'FunctionDeclaration' || d.type === 'ClassDeclaration') && d.id && d.id.name) {
        names.add(d.id.name);
      }
    }
  }
  return names;
}

function analyzeScopes(roots, topScopeKey, isEsModuleGroup) {
  const boxedByScope = new Map();
  const argumentsInfo = new Map();
  const analyzedFnNodes = new Set();
  const fnsWithInnerFn = new Set();
  const moduleExportedLocals = isEsModuleGroup ? new Map() : null;
  const moduleVarInits = isEsModuleGroup ? new Map() : null;
  const argumentsInfoOf = (fnNode) => {
    let info = argumentsInfo.get(fnNode);
    if (!info) {
      info = { elementRead: false, nonPure: false, paramAssigned: false, referenced: false };
      argumentsInfo.set(fnNode, info);
    }
    return info;
  };
  // `arguments` identifiers whose use has already been classified by
  // the construct that contains them.
  const classifiedArguments = new WeakSet();
  const isArgumentsRef = (n) => !!(n && n.type === 'Identifier' && n.name === 'arguments');
  const markBoxed = (ownerNode, name) => {
    if (!ownerNode || !name) return;
    let s = boxedByScope.get(ownerNode);
    if (!s) { s = new Set(); boxedByScope.set(ownerNode, s); }
    s.add(name);
  };

  // Iterative helper: collect Identifier names written by an assignment/for-lhs target.
  // Does NOT treat MemberExpression bases (`obj.x = 1`) as binding writes.
  // `memberTargets` (optional) receives the MemberExpression targets.
  const collectWriteTargetNames = (target, out, memberTargets) => {
    if (!target) return;
    const st = [target];
    while (st.length > 0) {
      const p = st.pop();
      if (!p) continue;
      if (p.type === 'Identifier') { out.add(p.name); continue; }
      if (p.type === 'MemberExpression') { if (memberTargets) memberTargets.push(p); continue; }
      if (p.type === 'AssignmentPattern' ||
          (p.type === 'AssignmentExpression' && p.operator === '=')) { st.push(p.left); continue; }
      if (p.type === 'RestElement' || p.type === 'SpreadElement') { st.push(p.argument); continue; }
      if (p.type === 'ObjectPattern' || p.type === 'ObjectExpression') {
        const props = p.properties || [];
        for (let i = props.length - 1; i >= 0; i--) {
          const prop = props[i];
          if (!prop) continue;
          if (prop.type === 'RestElement' || prop.type === 'SpreadElement') st.push(prop.argument);
          else if (prop.value) st.push(prop.value);
        }
        continue;
      }
      if (p.type === 'ArrayPattern' || p.type === 'ArrayExpression') {
        const elems = p.elements || [];
        for (let i = elems.length - 1; i >= 0; i--) {
          if (elems[i]) st.push(elems[i]);
        }
        continue;
      }
    }
  };

  // Every frame records whether its code is strict (inherited lexically;
  // switched on by a directive prologue, a class body or module code).
  // Annex B function hoisting — which decides the frame a block-level
  // function's name resolves to — only exists in sloppy code.
  const scopeStack = [{
    node: topScopeKey,
    isFn: true,
    fnDepth: 0,
    bindings: new Map(),
    strict: !!isEsModuleGroup,
  }];
  const curStrict = () => scopeStack[scopeStack.length - 1].strict;

  const nearestFnFrame = () => {
    for (let i = scopeStack.length - 1; i >= 0; i--) {
      if (scopeStack[i].isFn) return scopeStack[i];
    }
    return scopeStack[0];
  };

  // First declaration wins, except that a named function expression's
  // own name (`selfName`) is replaced by any declaration in its body.
  const declareInFrame = (frame, name, kind, selfName) => {
    if (!frame || !name) return;
    const existing = frame.bindings.get(name);
    if (!existing || existing.selfName) {
      const initialized = kind === BIND.PARAM || kind === BIND.FUNCTION || !!selfName;
      frame.bindings.set(name, {
        ownerNode: frame.node, fnDepth: frame.fnDepth, kind, selfName: !!selfName,
        initialized, capturedDeep: false, mutated: false,
      });
    }
  };

  // The function declarations that are direct members of a block-level
  // statement list are bindings of that block.
  const declareBlockFunctions = (frame, stmts) => {
    const fns = [];
    collectDirectFunctionDecls(stmts, fns);
    for (const fnNode of fns) {
      if (fnNode.id && fnNode.id.name) declareInFrame(frame, fnNode.id.name, BIND.FUNCTION);
    }
  };

  // Mirrors hoistDeclarationsStep: the declarations a function / script /
  // module body introduces at entry.
  const hoistBodyIntoCurrent = (bodyNodes, strict) => {
    if (!bodyNodes || bodyNodes.length === 0) return;
    const fnF = nearestFnFrame();
    const curF = scopeStack[scopeStack.length - 1];
    const vars = new Set();
    collectHoistedVarNames(bodyNodes, vars);
    for (const nm of vars) declareInFrame(fnF, nm, BIND.VAR);
    if (!strict) {
      const annexB = [];
      collectAnnexBFunctionDecls(bodyNodes, annexB);
      for (const fnNode of annexB) declareInFrame(fnF, fnNode.id.name, BIND.VAR);
    }
    const lex = [];
    collectDirectLexicalNames(bodyNodes, lex);
    for (const d of lex) declareInFrame(curF, d.name, d.kind);
    const fns = [];
    collectDirectFunctionDecls(bodyNodes, fns);
    for (const fnNode of fns) {
      if (fnNode.id && fnNode.id.name) declareInFrame(fnF, fnNode.id.name, BIND.FUNCTION);
    }
  };

  const markInitialized = (name) => {
    for (let i = scopeStack.length - 1; i >= 0; i--) {
      const b = scopeStack[i].bindings.get(name);
      if (b) { b.initialized = true; return; }
    }
  };

  const recordRead = (name) => {
    const curDepth = scopeStack[scopeStack.length - 1].fnDepth;
    for (let i = scopeStack.length - 1; i >= 0; i--) {
      const b = scopeStack[i].bindings.get(name);
      if (b) {
        if (b.fnDepth + 2 <= curDepth) {
          b.capturedDeep = true;
          if (!b.initialized || b.mutated) markBoxed(b.ownerNode, name);
        }
        return;
      }
    }
  };

  const recordWrite = (name) => {
    const curDepth = scopeStack[scopeStack.length - 1].fnDepth;
    for (let i = scopeStack.length - 1; i >= 0; i--) {
      const b = scopeStack[i].bindings.get(name);
      if (b) {
        b.mutated = true;
        if (b.kind === BIND.PARAM) argumentsInfoOf(b.ownerNode).paramAssigned = true;
        if (b.kind !== BIND.CONST && (b.fnDepth < curDepth || b.capturedDeep ||
            (isEsModuleGroup && b.fnDepth === 0 && moduleExportedLocals &&
             moduleExportedLocals.has(b.ownerNode) &&
             moduleExportedLocals.get(b.ownerNode).has(name)))) {
          markBoxed(b.ownerNode, name);
        }
        return;
      }
    }
  };

  // The function whose `arguments` object an `arguments` reference at
  // the current position denotes: the nearest enclosing non-arrow
  // function, unless a parameter, lexical, or function declaration named
  // `arguments` is in scope before it. Per ECMA-262 §10.2.11, a `var arguments`
  // declaration in the function's own body does NOT suppress creation of
  // the built-in `arguments` object.
  const argumentsOwner = () => {
    for (let i = scopeStack.length - 1; i >= 0; i--) {
      const fr = scopeStack[i];
      const ab = fr.bindings.get('arguments');
      if (ab && !(fr.isFn && ab.kind === BIND.VAR)) return null;
      if (!fr.isFn) continue;
      if (fr.isParamBody) continue;
      const t = fr.node && fr.node.type;
      if (t === 'ArrowFunctionExpression') continue;
      return (t === 'FunctionDeclaration' || t === 'FunctionExpression') ? fr.node : null;
    }
    return null;
  };
  // kind: 'length' (reads only `.length`), 'read' (reads elements),
  // 'write' (may store into the object, or lets it escape).
  const noteArgumentsUse = (identNode, kind) => {
    classifiedArguments.add(identNode);
    const owner = argumentsOwner();
    if (!owner) return;
    const info = argumentsInfoOf(owner);
    info.referenced = true;
    if (kind !== 'length') info.elementRead = true;
    if (kind === 'write') info.nonPure = true;
  };
  const noteWriteTargets = (target) => {
    const written = new Set();
    const members = [];
    collectWriteTargetNames(target, written, members);
    for (const nm of written) recordWrite(nm);
    for (const m of members) {
      if (isArgumentsRef(m.object)) noteArgumentsUse(m.object, 'write');
    }
  };

  // Pre-hoist all top-level scripts into the shared root frame when classic scripts.
  if (!isEsModuleGroup) {
    for (const ast of roots) {
      if (ast && Array.isArray(ast.body)) {
        hoistBodyIntoCurrent(ast.body, isStrictProgram(ast.body));
      }
    }
  }

  const stack = [];
  for (let i = roots.length - 1; i >= 0; i--) {
    const ast = roots[i];
    if (!ast) continue;
    if (isEsModuleGroup) {
      stack.push({ kind: 'pop_scope' });
      if (Array.isArray(ast.body)) {
        for (let j = ast.body.length - 1; j >= 0; j--) {
          stack.push({ kind: 'node', node: ast.body[j] });
        }
      }
      stack.push({ kind: 'push_module', node: ast });
    } else if (Array.isArray(ast.body)) {
      for (let j = ast.body.length - 1; j >= 0; j--) {
        stack.push({ kind: 'node', node: ast.body[j] });
      }
      stack.push({ kind: 'set_strict', strict: isStrictProgram(ast.body) });
    }
  }

  while (stack.length > 0) {
    const item = stack.pop();
    if (item.kind === 'pop_scope') {
      scopeStack.pop();
      continue;
    }
    if (item.kind === 'mark_init') {
      const ids = new Set();
      collectPatternIdentifiers(item.id, ids);
      for (const nm of ids) markInitialized(nm);
      continue;
    }
    if (item.kind === 'set_strict') {
      scopeStack[scopeStack.length - 1].strict = item.strict;
      continue;
    }
    if (item.kind === 'push_strict_region') {
      // A class: no bindings of its own here, but everything inside is strict.
      scopeStack.push({
        node: item.node, isFn: false, fnDepth: scopeStack[scopeStack.length - 1].fnDepth,
        bindings: new Map(), strict: true,
      });
      continue;
    }
    if (item.kind === 'push_module') {
      const ast = item.node;
      const curDepth = scopeStack[scopeStack.length - 1].fnDepth;
      if (moduleExportedLocals) {
        moduleExportedLocals.set(ast, collectModuleLocalExports(ast.body));
      }
      if (moduleVarInits) {
        moduleVarInits.set(ast, new Set());
      }
      scopeStack.push({ node: ast, isFn: true, fnDepth: curDepth, bindings: new Map(), strict: true });
      if (Array.isArray(ast.body)) hoistBodyIntoCurrent(ast.body, true);
      continue;
    }
    if (item.kind === 'push_param_body') {
      const bf = {
        node: item.bodyNode,
        isFn: true,
        isParamBody: true,
        fnDepth: item.fnDepth,
        bindings: new Map(),
        strict: item.strict,
      };
      scopeStack.push(bf);
      hoistBodyIntoCurrent(item.bodyNode.body, item.strict);
      continue;
    }
    if (item.kind === 'push_block_custom') {
      const bf = { node: item.node, isFn: false, fnDepth: item.curDepth, bindings: new Map(), strict: curStrict() };
      const lex = [];
      collectDirectLexicalNames(item.lexBody || [], lex);
      for (const d of lex) declareInFrame(bf, d.name, d.kind);
      declareBlockFunctions(bf, item.lexBody || []);
      scopeStack.push(bf);
      continue;
    }
    if (item.kind === 'push_frame_direct') {
      scopeStack.push(item.frame);
      continue;
    }
    const n = item.node;
    if (!n || typeof n !== 'object' || typeof n.type !== 'string') continue;

    switch (n.type) {
      case 'FunctionDeclaration':
      case 'FunctionExpression':
      case 'ArrowFunctionExpression': {
        for (let fi = scopeStack.length - 1; fi >= 0; fi--) {
          if (scopeStack[fi].isFn && !scopeStack[fi].isParamBody) {
            fnsWithInnerFn.add(scopeStack[fi].node);
            break;
          }
        }
        analyzedFnNodes.add(n);
        const nextDepth = scopeStack[scopeStack.length - 1].fnDepth + 1;
        const hasBlockBody = !!(n.body && n.body.type === 'BlockStatement' && Array.isArray(n.body.body));
        const strict = (!n._nonInheritingStrict && curStrict()) || (hasBlockBody && hasUseStrictDirective(n.body.body));
        const fnFrame = { node: n, isFn: true, fnDepth: nextDepth, bindings: new Map(), strict };
        if (n.type === 'FunctionExpression' && n.id && n.id.name) {
          declareInFrame(fnFrame, n.id.name, BIND.CONST, true);
        }
        const pNames = new Set();
        for (const p of (n.params || [])) collectPatternIdentifiers(p, pNames);
        for (const nm of pNames) declareInFrame(fnFrame, nm, BIND.PARAM);
        scopeStack.push(fnFrame);
        const separateBody = hasBlockBody && hasParamExpressions(n.params);
        if (hasBlockBody && !separateBody) hoistBodyIntoCurrent(n.body.body, strict);
        stack.push({ kind: 'pop_scope' });
        if (separateBody) {
          stack.push({ kind: 'pop_scope' });
          for (let i = n.body.body.length - 1; i >= 0; i--) {
            stack.push({ kind: 'node', node: n.body.body[i] });
          }
          stack.push({ kind: 'push_param_body', bodyNode: n.body, fnDepth: nextDepth, strict });
        } else if (n.body) {
          if (hasBlockBody) {
            for (let i = n.body.body.length - 1; i >= 0; i--) {
              stack.push({ kind: 'node', node: n.body.body[i] });
            }
          } else {
            stack.push({ kind: 'node', node: n.body });
          }
        }
        // Visit default parameter expressions inside the parameter scope (before body vars).
        for (let i = (n.params || []).length - 1; i >= 0; i--) {
          stack.push({ kind: 'node', node: n.params[i] });
        }
        continue;
      }
      case 'StaticBlock': {
        for (let fi = scopeStack.length - 1; fi >= 0; fi--) {
          if (scopeStack[fi].isFn && !scopeStack[fi].isParamBody) {
            fnsWithInnerFn.add(scopeStack[fi].node);
            break;
          }
        }
        const nextDepth = scopeStack[scopeStack.length - 1].fnDepth + 1;
        scopeStack.push({ node: n, isFn: true, fnDepth: nextDepth, bindings: new Map(), strict: true });
        if (Array.isArray(n.body)) hoistBodyIntoCurrent(n.body, true);
        stack.push({ kind: 'pop_scope' });
        for (let i = (n.body || []).length - 1; i >= 0; i--) {
          stack.push({ kind: 'node', node: n.body[i] });
        }
        continue;
      }
      case 'BlockStatement': {
        const curDepth = scopeStack[scopeStack.length - 1].fnDepth;
        const bf = { node: n, isFn: false, fnDepth: curDepth, bindings: new Map(), strict: curStrict() };
        scopeStack.push(bf);
        const lex = [];
        collectDirectLexicalNames(n.body || [], lex);
        for (const d of lex) declareInFrame(bf, d.name, d.kind);
        declareBlockFunctions(bf, n.body || []);
        stack.push({ kind: 'pop_scope' });
        for (let i = (n.body || []).length - 1; i >= 0; i--) {
          stack.push({ kind: 'node', node: n.body[i] });
        }
        continue;
      }
      case 'SwitchStatement': {
        const curDepth = scopeStack[scopeStack.length - 1].fnDepth;
        if (n.discriminant) {
          // Discriminant runs in the enclosing scope before switch block.
          const swBody = [];
          for (const c of (n.cases || [])) {
            if (c && Array.isArray(c.consequent)) {
              for (const s of c.consequent) swBody.push(s);
            }
          }
          stack.push({ kind: 'pop_scope' });
          for (let i = (n.cases || []).length - 1; i >= 0; i--) {
            stack.push({ kind: 'node', node: n.cases[i] });
          }
          stack.push({ kind: 'push_block_custom', node: n, lexBody: swBody, curDepth });
          stack.push({ kind: 'node', node: n.discriminant });
          continue;
        }
        break;
      }
      case 'ForStatement': {
        const initKind = n.init && n.init.type === 'VariableDeclaration' ? n.init.kind : null;
        const isLex = initKind === 'let' || initKind === 'const' ||
          initKind === 'using' || initKind === 'await using';
        if (isLex) {
          const curDepth = scopeStack[scopeStack.length - 1].fnDepth;
          const bf = { node: n, isFn: false, fnDepth: curDepth, bindings: new Map(), strict: curStrict() };
          const bindKind = initKind === 'let' ? BIND.LET : BIND.CONST;
          const names = new Set();
          for (const d of (n.init.declarations || [])) {
            if (d && d.id) collectPatternIdentifiers(d.id, names);
          }
          for (const nm of names) declareInFrame(bf, nm, bindKind);
          scopeStack.push(bf);
          stack.push({ kind: 'pop_scope' });
        }
        if (n.body) stack.push({ kind: 'node', node: n.body });
        if (n.update) stack.push({ kind: 'node', node: n.update });
        if (n.test) stack.push({ kind: 'node', node: n.test });
        if (n.init) stack.push({ kind: 'node', node: n.init });
        continue;
      }
      case 'ForInStatement':
      case 'ForOfStatement': {
        if (n.left && n.left.type !== 'VariableDeclaration') noteWriteTargets(n.left);
        const leftKind = n.left && n.left.type === 'VariableDeclaration' ? n.left.kind : null;
        const isLex = leftKind === 'let' || leftKind === 'const' ||
          leftKind === 'using' || leftKind === 'await using';
        if (isLex) {
          const curDepth = scopeStack[scopeStack.length - 1].fnDepth;
          const bf = { node: n, isFn: false, fnDepth: curDepth, bindings: new Map(), strict: curStrict() };
          const bindKind = leftKind === 'let' ? BIND.LET : BIND.CONST;
          const names = new Set();
          for (const d of (n.left.declarations || [])) {
            if (d && d.id) collectPatternIdentifiers(d.id, names);
          }
          for (const nm of names) declareInFrame(bf, nm, bindKind);
          stack.push({ kind: 'pop_scope' });
          if (n.body) stack.push({ kind: 'node', node: n.body });
          if (n.left) stack.push({ kind: 'node', node: n.left });
          stack.push({ kind: 'push_frame_direct', frame: bf });
          if (n.right) stack.push({ kind: 'node', node: n.right });
          continue;
        }
        if (n.left && n.left.type === 'VariableDeclaration' && leftKind === 'var') {
          for (const d of (n.left.declarations || [])) {
            if (d && d.id) noteWriteTargets(d.id);
          }
        }
        if (n.body) stack.push({ kind: 'node', node: n.body });
        if (n.left) stack.push({ kind: 'node', node: n.left });
        if (n.right) stack.push({ kind: 'node', node: n.right });
        continue;
      }
      case 'VariableDeclaration': {
        if (isEsModuleGroup && n.kind === 'var' && scopeStack[scopeStack.length - 1].fnDepth === 0) {
          const modNode = nearestFnFrame().node;
          const seen = moduleVarInits && moduleVarInits.get(modNode);
          if (seen) {
            for (const d of n.declarations || []) {
              if (!d || !d.id || !d.init) continue;
              const ids = new Set();
              collectPatternIdentifiers(d.id, ids);
              for (const nm of ids) {
                if (seen.has(nm)) recordWrite(nm);
                else seen.add(nm);
              }
            }
          }
        }
        break;
      }
      case 'VariableDeclarator': {
        if (n.id) stack.push({ kind: 'mark_init', id: n.id });
        if (n.id && n.id.type !== 'Identifier') stack.push({ kind: 'node', node: n.id });
        if (n.init) stack.push({ kind: 'node', node: n.init });
        continue;
      }
      case 'CatchClause': {
        const curDepth = scopeStack[scopeStack.length - 1].fnDepth;
        const bf = { node: n, isFn: false, fnDepth: curDepth, bindings: new Map(), strict: curStrict() };
        if (n.param) {
          const names = new Set();
          collectPatternIdentifiers(n.param, names);
          for (const nm of names) declareInFrame(bf, nm, BIND.LET);
        }
        scopeStack.push(bf);
        stack.push({ kind: 'pop_scope' });
        if (n.body) stack.push({ kind: 'node', node: n.body });
        if (n.param) stack.push({ kind: 'node', node: n.param });
        continue;
      }
      case 'IfStatement': {
        // A bare function declaration as a branch sits in an implicit block.
        if (n.alternate) stack.push({ kind: 'node', node: asBranchStatement(n.alternate) });
        if (n.consequent) stack.push({ kind: 'node', node: asBranchStatement(n.consequent) });
        if (n.test) stack.push({ kind: 'node', node: n.test });
        continue;
      }
      case 'ClassDeclaration':
      case 'ClassExpression': {
        for (let fi = scopeStack.length - 1; fi >= 0; fi--) {
          if (scopeStack[fi].isFn && !scopeStack[fi].isParamBody) {
            fnsWithInnerFn.add(scopeStack[fi].node);
            break;
          }
        }
        if (n.type === 'ClassDeclaration' && n.id) stack.push({ kind: 'mark_init', id: n.id });
        stack.push({ kind: 'pop_scope' });
        if (n.body) stack.push({ kind: 'node', node: n.body });
        if (n.superClass) stack.push({ kind: 'node', node: n.superClass });
        stack.push({ kind: 'push_strict_region', node: n });
        continue;
      }
      case 'AssignmentExpression': {
        noteWriteTargets(n.left);
        if (n.right) stack.push({ kind: 'node', node: n.right });
        if (n.left) stack.push({ kind: 'node', node: n.left });
        continue;
      }
      case 'UpdateExpression': {
        if (n.argument) noteWriteTargets(n.argument);
        if (n.argument) stack.push({ kind: 'node', node: n.argument });
        continue;
      }
      case 'UnaryExpression': {
        if (n.operator === 'delete' && n.argument && n.argument.type === 'MemberExpression' &&
            isArgumentsRef(n.argument.object)) {
          noteArgumentsUse(n.argument.object, 'write');
        }
        break;
      }
      case 'Identifier': {
        recordRead(n.name);
        // A bare reference nothing above classified: the object escapes.
        if (n.name === 'arguments' && !classifiedArguments.has(n)) noteArgumentsUse(n, 'write');
        continue;
      }
      case 'MemberExpression': {
        if (isArgumentsRef(n.object) && !classifiedArguments.has(n.object)) {
          const lengthOnly = !n.computed && n.property && n.property.name === 'length';
          noteArgumentsUse(n.object, lengthOnly ? 'length' : 'read');
        }
        // A non-computed property name is not a reference.
        if (n.computed && n.property) stack.push({ kind: 'node', node: n.property });
        if (n.object) stack.push({ kind: 'node', node: n.object });
        continue;
      }
      case 'SpreadElement': {
        if (isArgumentsRef(n.argument)) noteArgumentsUse(n.argument, 'read');
        break;
      }
      case 'CallExpression': {
        // The forwarding idioms that only READ the arguments object:
        // `f.apply(thisArg, arguments)`, `[].slice.call(arguments, …)`
        // (any non-mutating Array method) and `Array.from(arguments)`.
        const callee = n.callee;
        const args = n.arguments || [];
        if (callee && callee.type === 'MemberExpression' && !callee.computed && callee.property) {
          const method = callee.property.name;
          const recv = callee.object;
          if (method === 'apply' && isArgumentsRef(args[1])) {
            noteArgumentsUse(args[1], 'read');
          } else if ((method === 'call' || method === 'apply') && isArgumentsRef(args[0]) &&
                     recv && recv.type === 'MemberExpression' && !recv.computed && recv.property &&
                     NON_MUTATING_ARRAY_METHODS.has(recv.property.name)) {
            noteArgumentsUse(args[0], 'read');
          } else if (method === 'from' && recv && recv.type === 'Identifier' && recv.name === 'Array' &&
                     isArgumentsRef(args[0])) {
            noteArgumentsUse(args[0], 'read');
          }
        }
        break;
      }
      case 'Property':
      case 'MethodDefinition': {
        // A non-computed key is a name, not a reference.
        if (n.value) stack.push({ kind: 'node', node: n.value });
        if (n.computed && n.key) stack.push({ kind: 'node', node: n.key });
        continue;
      }
      case 'PropertyDefinition': {
        // A non-computed key is a name, not a reference. Field initializers
        // run in synthetic helper functions (static or instance init), so
        // outer variable writes inside `n.value` must box their targets.
        if (n.value) {
          const nextDepth = scopeStack[scopeStack.length - 1].fnDepth + 1;
          stack.push({ kind: 'pop_scope' });
          stack.push({ kind: 'node', node: n.value });
          stack.push({
            kind: 'push_frame_direct',
            frame: { node: n, isFn: true, fnDepth: nextDepth, bindings: new Map(), strict: true },
          });
        }
        if (n.computed && n.key) stack.push({ kind: 'node', node: n.key });
        continue;
      }
      case 'LabeledStatement': {
        if (n.body) stack.push({ kind: 'node', node: n.body });
        continue;
      }
      case 'BreakStatement':
      case 'ContinueStatement':
        continue;
      default:
        break;
    }

    // Generic AST child traversal.
    const keys = childKeys(n);
    for (let i = keys.length - 1; i >= 0; i--) {
      const v = n[keys[i]];
      if (!v) continue;
      if (Array.isArray(v)) {
        for (let j = v.length - 1; j >= 0; j--) {
          if (v[j] && typeof v[j] === 'object' && typeof v[j].type === 'string') {
            stack.push({ kind: 'node', node: v[j] });
          }
        }
      } else if (typeof v === 'object' && typeof v.type === 'string') {
        stack.push({ kind: 'node', node: v });
      }
    }
  }

  return { boxedByScope, argumentsInfo, analyzedFnNodes, fnsWithInnerFn };
}

// Walk frames innermost-outward; return the register only.
function lookupName(scope, name) {
  const b = lookupBinding(scope, name);
  return b ? b.reg : null;
}

// Full lookup: returns the binding record ({reg, kind, frameId}) or null.
function lookupBinding(scope, name) {
  // (A snapshot has no `declared` set and is searched directly.)
  if (scope.declared && !scope.declared.has(name)) return null;
  for (let i = scope.frames.length - 1; i >= 0; i--) {
    const b = frameBinding(scope.frames[i], name);
    if (b) return b;
  }
  return null;
}

// Index of the innermost frame binding `name`, or -1 when unbound.
function bindingFrameDepth(scope, name) {
  if (scope.declared && !scope.declared.has(name)) return -1;
  for (let i = scope.frames.length - 1; i >= 0; i--) {
    if (frameBinding(scope.frames[i], name)) return i;
  }
  return -1;
}

// Look up a specific (frameId, name) slot inside a scope or snapshot.
function lookupSlotInScope(scope, frameId, name) {
  if (!scope || !scope.frames) return null;
  for (let i = scope.frames.length - 1; i >= 0; i--) {
    const f = scope.frames[i];
    if (f.id === frameId) {
      return frameBinding(f, name) || null;
    }
  }
  return null;
}

// Update (reassignment) — finds the nearest existing binding and
// replaces it with a fresh record (binding records are immutable:
// snapshots taken earlier keep seeing the old one).
//
// const reassignment is tolerated at the IR level (the transfer
// still tracks the new value), but the caller may want to raise an
// assumption about it. Undeclared implicit globals are NOT cached in
// local SSA frames; callers emit OP.SET_GLOBAL so reads always see
// cross-call global mutations via OP.GET_GLOBAL.
function updateName(scope, name, reg) {
  for (let i = scope.frames.length - 1; i >= 0; i--) {
    const f = scope.frames[i];
    const b = frameBinding(f, name);
    if (b) {
      if (b.implicitGlobal) return null;
      const next = makeBinding(reg, b.kind, f.id, !!b.boxed, b.boxKey);
      if (b.capturedFrom) next.capturedFrom = b.capturedFrom;
      setFrameBinding(scope, i, name, next);
      return { frameIndex: i, kind: b.kind, frameId: f.id };
    }
  }
  return null;
}

// --- Scope snapshots for phi generation ---------------------------------

// A snapshot is the stack of (immutable) frame values current at one
// program point. Taking one shares the scope's frame array; the scope
// copies it on its next change (see ownScopeFrames), so neither taking
// nor restoring a snapshot costs anything per binding or per frame.
function snapshotScope(scope) {
  if (!scope._snap) scope._snap = { frames: scope.frames };
  scope._shared = true;
  return scope._snap;
}
function restoreScope(scope, snap) {
  scope.frames = snap.frames;
  scope._shared = true;
  scope._snap = snap;
}
function lookupInSnapshot(snap, name) {
  const b = lookupBinding(snap, name);
  return b ? b.reg : null;
}

// Trim a scope snapshot down to `depth` frames so block-local
// `let`/`const` bindings inside exited inner blocks never leak
// into outer loop/switch/label merge Phis.
function trimSnapshotToDepth(snap, depth) {
  if (!snap || !snap.frames) return snap;
  if (snap.frames.length <= depth) return snap;
  return { frames: snap.frames.slice(0, depth) };
}

function trimScopeInPlace(scope, depth) {
  if (scope.frames.length > depth) {
    ownScopeFrames(scope);
    scope.frames.length = depth;
  }
}

// snapshotFinalBindings — flatten a scope's frames into a
// name→reg map (excluding uninitialized TDZ placeholders).
function snapshotFinalBindings(scope) {
  const out = Object.create(null);
  for (const f of scope.frames) {
    forEachFrameBinding(f, (name, b) => {
      if (!b.tdz) out[name] = b.reg;
    });
  }
  return out;
}

// emitScopePhis — merge the scopes of `mergeBlock`'s predecessors into
// ctx.scope (which the caller has already restored to the frame stack
// live at the merge point) and emit a phi for every binding whose
// register differs between predecessors.
//
// The merge works frame by frame on the immutable frame values the
// predecessors carry. A frame that is the same value on every edge is
// adopted as is; otherwise only the slots that differ between the
// versions are visited (shared subtrees of the binding vectors are
// skipped), so the cost follows what the merged branches changed.
function emitScopePhis(ctx, mergeBlock, preds, loc) {
  // Filter to predecessors that actually have an edge to mergeBlock
  // (avoiding dead/unreachable branches leaking into Phis).
  const activePreds = preds.filter(
    p => p && p.block && p.block.succs.includes(mergeBlock.id)
  );
  if (activePreds.length === 0) return;
  // Deduplicate identical predecessor block IDs (keep last seen).
  const deduped = [];
  const seenPreds = new Set();
  for (let i = activePreds.length - 1; i >= 0; i--) {
    if (seenPreds.has(activePreds[i].block.id)) continue;
    seenPreds.add(activePreds[i].block.id);
    deduped.push(activePreds[i]);
  }
  deduped.reverse();

  const scope = ctx.scope;
  const depth = scope.frames.length;
  for (let i = 0; i < depth; i++) {
    const base = scope.frames[i];
    let allSame = true;
    for (let k = 0; k < deduped.length; k++) {
      const f = deduped[k].scope.frames[i];
      if (!f || f.id !== base.id) {
        throw new Error(
          'ir: scope merge at ' + mergeBlock.id + ' — predecessor ' + deduped[k].block.id +
          ' does not carry frame ' + base.id + ' at depth ' + i
        );
      }
      if (f !== deduped[0].scope.frames[i]) allSame = false;
    }
    const merged = allSame
      ? deduped[0].scope.frames[i]
      : mergeFrameVersions(ctx, mergeBlock, deduped, i, loc);
    if (merged !== base) {
      ownScopeFrames(scope);
      scope.frames[i] = merged;
    }
  }
}

// Merge the versions of the frame at depth `frameIdx` that reach
// `mergeBlock` through `preds`, emitting phis into `mergeBlock`.
function mergeFrameVersions(ctx, mergeBlock, preds, frameIdx, loc) {
  const first = preds[0].scope.frames[frameIdx];
  const differing = new Set();
  let disposables = first.disposables;
  for (let k = 1; k < preds.length; k++) {
    const f = preds[k].scope.frames[frameIdx];
    pvDiffInto(first.bindings, f.bindings, differing);
    // `using` resources are declared in statement order, so the versions'
    // lists are prefixes of one another; the longest covers every edge.
    if (f.disposables && (!disposables || f.disposables.length > disposables.length)) {
      disposables = f.disposables;
    }
  }
  let bindings = first.bindings;
  const indices = Array.from(differing).sort((a, b) => a - b);
  for (const index of indices) {
    const incoming = [];
    let proto = null;
    let sameReg = true;
    for (let k = 0; k < preds.length; k++) {
      const b = pvGet(preds[k].scope.frames[frameIdx].bindings, index);
      if (!b || b.reg == null) continue;
      if (incoming.length > 0 && b.reg !== incoming[0].value) sameReg = false;
      incoming.push({ pred: preds[k].block.id, value: b.reg });
      // The merged binding keeps the flags (kind, boxed, implicitGlobal)
      // of an edge that carries it; an initialised binding wins over a
      // TDZ placeholder.
      if (!proto || (proto.tdz && !b.tdz)) proto = b;
    }
    if (incoming.length === 0) continue;
    let merged = proto;
    if (!sameReg) {
      const dest = newRegister(ctx.module);
      emit(ctx.module, mergeBlock, { op: OP.PHI, dest, incoming }, loc);
      merged = Object.assign({}, proto, { reg: dest });
    }
    if (pvGet(bindings, index) !== merged) bindings = pvSet(bindings, index, merged);
  }
  if (bindings === first.bindings && disposables === first.disposables) return first;
  return {
    id: first.id,
    kind: first.kind,
    scopeNode: first.scopeNode,
    names: first.names,
    bindings,
    disposables,
  };
}

// --- Hoisting ----------------------------------------------------------
//
// Declarations are instantiated when their scope is ENTERED, never when
// control reaches the declaration statement:
//
//   Function / script / module entry (`hoist_decls`):
//     1. every `var` name (including destructuring pattern identifiers
//        and the Annex B var bindings of step 2) is bound to `undefined`
//        in the function frame unless a parameter, an earlier `var` or a
//        function of that name is already there;
//     2. direct lexical declarations (`let`, `const`, `class`) are bound
//        as TDZ placeholders so closures created before the initialiser
//        capture the lexical slot instead of falling through to GetGlobal;
//     3. every FunctionDeclaration directly in the body gets its function
//        record and an OP.FUNC in the entry block, and its name is bound
//        to that closure — replacing a parameter or `var` of the same
//        name; of several declarations of one name the LAST wins.
//
//   Block entry (`block_enter`, and a `switch` body): steps 2 and 3 for
//     the block's own statement list. A function declared in a block is
//     a block-scoped binding initialised at block entry.
//
// Reaching a FunctionDeclaration STATEMENT therefore creates no function
// and assigns nothing: `var f = g; function f() {}` leaves `f === g`.
// The one exception is Annex B.3.3 (sloppy mode only): evaluating a
// block-level function declaration copies the current value of the
// block-scoped binding to the var-scoped binding of the same name that
// step 1 created.
//
// The function BODY is still lowered when lowerStatement reaches the
// declaration, so the enclosing block frames are on `_funcStack` for
// capture resolution.

// A statement's declaration once `export` wrappers and labels are
// peeled off (`export function f(){}`, `a: function f(){}`).
function unwrapDeclaration(node) {
  let n = node;
  while (n) {
    if ((n.type === 'ExportNamedDeclaration' || n.type === 'ExportDefaultDeclaration') && n.declaration) {
      n = n.declaration;
    } else if (n.type === 'LabeledStatement') {
      n = n.body;
    } else {
      break;
    }
  }
  return n;
}

// FunctionDeclarations that are direct members of a statement list, in
// source order. They are instantiated when that list's scope is entered.
function collectDirectFunctionDecls(nodes, out) {
  for (const raw of nodes) {
    const n = unwrapDeclaration(raw);
    if (n && n.type === 'FunctionDeclaration') out.push(n);
  }
}

// `if (c) function f() {}` (Annex B.3.4) behaves as if the declaration
// were wrapped in a block. The wrapper is created once per declaration
// so every pass that keys scopes by AST node sees the same block.
const _implicitFunctionBlocks = new WeakMap();
function asBranchStatement(stmt) {
  if (!stmt || stmt.type !== 'FunctionDeclaration') return stmt;
  let block = _implicitFunctionBlocks.get(stmt);
  if (!block) {
    block = { type: 'BlockStatement', body: [stmt], loc: stmt.loc, start: stmt.start, end: stmt.end };
    _implicitFunctionBlocks.set(stmt, block);
  }
  return block;
}

// A directive prologue containing `"use strict"` (unescaped per ECMA-262 §11.2.1).
function hasUseStrictDirective(bodyNodes) {
  if (!bodyNodes) return false;
  for (const n of bodyNodes) {
    if (!n || n.type !== 'ExpressionStatement') return false;
    const e = n.expression;
    if (!e || e.type !== 'Literal' || typeof e.value !== 'string' || e._paren) return false;
    if (e.value === 'use strict' &&
        (e.raw == null || e.raw === "'use strict'" || e.raw === '"use strict"')) {
      return true;
    }
  }
  return false;
}

// Whether a program body is strict mode code: a `"use strict"` prologue,
// or module syntax (a file with `import` / `export` is a module, and
// module code is always strict).
function isStrictProgram(bodyNodes) {
  if (hasUseStrictDirective(bodyNodes)) return true;
  for (const n of bodyNodes || []) {
    if (n && (n.type === 'ImportDeclaration' || n.type === 'ExportNamedDeclaration' ||
        n.type === 'ExportDefaultDeclaration' || n.type === 'ExportAllDeclaration')) {
      return true;
    }
  }
  return false;
}

// Annex B.3.3: the block-level FunctionDeclarations of a (sloppy)
// function body that ALSO get a var-scoped binding — those for which
// `var <name>` in place of the declaration would not clash with a
// `let` / `const` / `class` / loop-head / pattern-catch-parameter binding
// of an enclosing block or of the body's own top level. (A function of
// the same name in an enclosing block does not prevent it, and neither
// does a simple catch parameter; that is what V8 implements.)
//
// Walks statements only — never into nested functions — with an
// explicit stack. `shadow` is the chain of lexical name sets enclosing
// the statement being visited.
function collectAnnexBFunctionDecls(bodyNodes, out) {
  const lexicalNamesOf = (stmts) => {
    const decls = [];
    collectDirectLexicalNames(stmts, decls);
    const names = new Set();
    for (const d of decls) names.add(d.name);
    return names;
  };
  const isShadowed = (name, shadow) => {
    for (let s = shadow; s; s = s.parent) {
      if (s.names.has(name)) return true;
    }
    return false;
  };
  const top = { names: lexicalNamesOf(bodyNodes), parent: null };
  const stack = [];
  // `inList`: the statement is a direct member of a block-level
  // statement list, so a function declaration there is block-scoped.
  const pushList = (stmts, shadow, inList) => {
    for (let i = stmts.length - 1; i >= 0; i--) stack.push({ node: stmts[i], shadow, inList });
  };
  pushList(bodyNodes, top, false);
  while (stack.length > 0) {
    const { node: raw, shadow, inList } = stack.pop();
    const n = unwrapDeclaration(raw);
    if (!n) continue;
    switch (n.type) {
      case 'FunctionDeclaration':
        if (inList && n.id && n.id.name && !isShadowed(n.id.name, shadow)) out.push(n);
        break;
      case 'BlockStatement':
        pushList(n.body, { names: lexicalNamesOf(n.body), parent: shadow }, true);
        break;
      case 'IfStatement':
        if (n.alternate) stack.push({ node: asBranchStatement(n.alternate), shadow, inList: false });
        if (n.consequent) stack.push({ node: asBranchStatement(n.consequent), shadow, inList: false });
        break;
      case 'WithStatement':
      case 'WhileStatement':
      case 'DoWhileStatement':
        if (n.body) stack.push({ node: n.body, shadow, inList: false });
        break;
      case 'ForStatement':
      case 'ForInStatement':
      case 'ForOfStatement': {
        const head = n.type === 'ForStatement' ? n.init : n.left;
        let inner = shadow;
        if (head && head.type === 'VariableDeclaration' && head.kind !== 'var') {
          inner = { names: lexicalNamesOf([head]), parent: shadow };
        }
        if (n.body) stack.push({ node: n.body, shadow: inner, inList: false });
        break;
      }
      case 'SwitchStatement': {
        const stmts = [];
        for (const c of n.cases) {
          for (const s of c.consequent) stmts.push(s);
        }
        pushList(stmts, { names: lexicalNamesOf(stmts), parent: shadow }, true);
        break;
      }
      case 'TryStatement': {
        if (n.finalizer) stack.push({ node: n.finalizer, shadow, inList: false });
        if (n.handler && n.handler.body) {
          let inner = shadow;
          const param = n.handler.param;
          if (param && param.type !== 'Identifier') {
            const names = new Set();
            collectPatternIdentifiers(param, names);
            inner = { names, parent: shadow };
          }
          stack.push({ node: n.handler.body, shadow: inner, inList: false });
        }
        if (n.block) stack.push({ node: n.block, shadow, inList: false });
        break;
      }
      default:
        break;
    }
  }
}

// Bind `name` to `undefined` in the function frame unless a parameter,
// `var` or function already holds it. A named function expression's own
// name is NOT such a binding — `var` shadows it. When a function has a
// separate parameter scope (default param initializers), copy the initial
// value from the parameter frame per ECMA-262 §10.2.11 step 27.
function hoistVarName(ctx, name) {
  const fnIdx = nearestFunctionFrame(ctx.scope);
  const frame = ctx.scope.frames[fnIdx];
  const existing = frameBinding(frame, name);
  if (existing && !existing.selfName) {
    if (existing.preBoxed && existing.tdz) {
      setFrameBinding(ctx.scope, fnIdx, name, makeBinding(existing.reg, BIND.VAR, frame.id, true, existing.boxKey));
    }
    return;
  }
  if (fnIdx > 0 && ctx.fn && ctx.fn._hasSeparateParamScope) {
    const paramBinding = frameBinding(ctx.scope.frames[0], name);
    if (paramBinding && !paramBinding.selfName && paramBinding.reg != null) {
      const initReg = paramBinding.boxed ? emitReadBox(ctx, paramBinding, null) : paramBinding.reg;
      bindOrWriteBox(ctx, fnIdx, name, initReg, BIND.VAR, null);
      return;
    }
  }
  const reg = newRegister(ctx.module);
  emit(ctx.module, ctx.currentBlock, {
    op: OP.CONST, dest: reg, value: undefined,
  }, null);
  bindOrWriteBox(ctx, fnIdx, name, reg, BIND.VAR, null);
}

// Annex B.3.3 step at function entry: give each eligible block-level
// function declaration its var-scoped binding and remember the
// declaration so that evaluating it performs the copy.
function hoistAnnexBFunctionNames(ctx, bodyNodes) {
  if (ctx._strict) return;
  const decls = [];
  collectAnnexBFunctionDecls(bodyNodes, decls);
  if (decls.length === 0) return;
  if (!ctx._annexBFnNodes) ctx._annexBFnNodes = new WeakSet();
  const fnIdx = nearestFunctionFrame(ctx.scope);
  for (const fnNode of decls) {
    const name = fnNode.id.name;
    const existing = frameBinding(ctx.scope.frames[fnIdx], name);
    // Not applied when the name is a parameter, or is lexically
    // declared at the top level by an earlier script of the project.
    if (existing && !existing.selfName &&
        existing.kind !== BIND.VAR && existing.kind !== BIND.FUNCTION) {
      continue;
    }
    ctx._annexBFnNodes.add(fnNode);
    hoistVarName(ctx, name);
  }
}

// Project (multi-script) entry. Scripts of one page share the global
// scope but are evaluated one after another, so:
//
//   * names — every script's `var`s, function names and top-level
//     lexical declarations — are bound up front. A function in an
//     earlier script may close over a binding a later script declares,
//     and capture resolution needs the slot to exist when that
//     function's body is lowered;
//   * each script's FunctionDeclarations are instantiated when THAT
//     script starts (see `script_enter`), not before: while script 1
//     runs, a function declared by script 2 does not exist yet, and a
//     same-named function in script 1 is the one that gets called.
function hoistProjectDeclarationsStep(ctx, task) {
  const parsedFiles = task.parsedFiles || [];
  const savedStrict = ctx._strict;
  const varNames = new Set();
  for (const pf of parsedFiles) {
    collectHoistedVarNames(pf.ast.body, varNames);
    const fnDecls = [];
    collectDirectFunctionDecls(pf.ast.body, fnDecls);
    for (const fnNode of fnDecls) {
      if (fnNode.id && fnNode.id.name) varNames.add(fnNode.id.name);
    }
  }
  for (const name of varNames) hoistVarName(ctx, name);
  for (const pf of parsedFiles) {
    ctx._strict = isStrictProgram(pf.ast.body);
    hoistAnnexBFunctionNames(ctx, pf.ast.body);
  }
  ctx._strict = savedStrict;
  for (const pf of parsedFiles) {
    prebindDirectLexicals(ctx, pf.ast.body);
  }
}

// Pre-bind direct lexical declarations (let / const / using / class) in
// `bodyNodes` into the current innermost frame as TDZ placeholders.
function prebindDirectLexicals(ctx, bodyNodes) {
  if (!bodyNodes || bodyNodes.length === 0) return;
  const lexDecls = [];
  collectDirectLexicalNames(bodyNodes, lexDecls);
  const curIdx = ctx.scope.frames.length - 1;
  const curFrame = ctx.scope.frames[curIdx];
  for (const d of lexDecls) {
    const existing = frameBinding(curFrame, d.name);
    if (existing) {
      if (existing.preBoxed) {
        setFrameBinding(ctx.scope, curIdx, d.name, {
          reg: existing.reg, kind: d.kind, frameId: curFrame.id, tdz: true, boxed: true,
        });
      }
      continue;
    }
    if (isBoxedSlot(ctx, curFrame, d.name)) {
      const undefReg = newRegister(ctx.module);
      emit(ctx.module, ctx.currentBlock, {
        op: OP.CONST, dest: undefReg, value: undefined,
      }, null);
      const boxReg = emitAllocBox(ctx, undefReg, null);
      defineLexicalTDZ(ctx.scope, d.name, boxReg, d.kind, true);
    } else {
      const placeholderReg = newRegister(ctx.module);
      defineLexicalTDZ(ctx.scope, d.name, placeholderReg, d.kind);
    }
  }
}

// Iteratively collect every bound Identifier name from a binding
// or assignment destructuring pattern.
function collectPatternIdentifiers(pattern, out) {
  if (!pattern) return;
  const stack = [pattern];
  while (stack.length > 0) {
    const p = stack.pop();
    if (!p) continue;
    if (p.type === 'Identifier') {
      out.add(p.name);
      continue;
    }
    if (p.type === 'AssignmentPattern' ||
        (p.type === 'AssignmentExpression' && p.operator === '=')) {
      stack.push(p.left);
      continue;
    }
    if (p.type === 'RestElement' || p.type === 'SpreadElement') {
      stack.push(p.argument);
      continue;
    }
    if (p.type === 'ObjectPattern' || p.type === 'ObjectExpression') {
      const props = p.properties || [];
      for (let i = props.length - 1; i >= 0; i--) {
        const prop = props[i];
        if (!prop) continue;
        if (prop.type === 'RestElement' || prop.type === 'SpreadElement') {
          stack.push(prop.argument);
        } else if (prop.value) {
          stack.push(prop.value);
        }
      }
      continue;
    }
    if (p.type === 'ArrayPattern' || p.type === 'ArrayExpression') {
      const elems = p.elements || [];
      for (let i = elems.length - 1; i >= 0; i--) {
        if (elems[i]) stack.push(elems[i]);
      }
      continue;
    }
  }
}

// Collect direct lexical declarations (let, const, using, await using, class) in a
// statement list without descending into nested block scopes.
function collectDirectLexicalNames(nodes, out) {
  const seen = new Set();
  for (const raw of nodes) {
    if (!raw) continue;
    const n = ((raw.type === 'ExportNamedDeclaration' || raw.type === 'ExportDefaultDeclaration') && raw.declaration)
      ? raw.declaration
      : raw;
    if (n.type === 'VariableDeclaration' &&
        (n.kind === 'let' || n.kind === 'const' || n.kind === 'using' || n.kind === 'await using')) {
      const kind = n.kind === 'let' ? BIND.LET : BIND.CONST;
      const names = new Set();
      for (const d of n.declarations) {
        if (d && d.id) collectPatternIdentifiers(d.id, names);
      }
      for (const name of names) {
        if (!seen.has(name)) {
          seen.add(name);
          out.push({ name, kind });
        }
      }
    } else if (n.type === 'ClassDeclaration' && n.id && n.id.name) {
      if (!seen.has(n.id.name)) {
        seen.add(n.id.name);
        out.push({ name: n.id.name, kind: BIND.LET });
      }
    }
  }
}

// Collect var names from a statement list. Descends into nested
// BlockStatement / IfStatement / LabeledStatement / SwitchStatement
// / TryStatement (the places where `var` might appear), but
// stops at any function boundary.
function collectHoistedVarNames(nodes, out) {
  const stack = nodes.slice().reverse();
  while (stack.length > 0) {
    const n = stack.pop();
    if (!n) continue;
    if (n.type === 'ExportNamedDeclaration' && n.declaration) {
      stack.push(n.declaration);
      continue;
    }
    if (n.type === 'VariableDeclaration' && n.kind === 'var') {
      for (const d of n.declarations) {
        if (d && d.id) collectPatternIdentifiers(d.id, out);
      }
      continue;
    }
    if (n.type === 'BlockStatement') {
      for (let i = n.body.length - 1; i >= 0; i--) stack.push(n.body[i]);
      continue;
    }
    if (n.type === 'IfStatement') {
      if (n.alternate) stack.push(n.alternate);
      if (n.consequent) stack.push(n.consequent);
      continue;
    }
    if (n.type === 'LabeledStatement') {
      stack.push(n.body);
      continue;
    }
    if (n.type === 'WithStatement') {
      if (n.body) stack.push(n.body);
      continue;
    }
    if (n.type === 'ForStatement' || n.type === 'ForInStatement' ||
        n.type === 'ForOfStatement' || n.type === 'WhileStatement' ||
        n.type === 'DoWhileStatement') {
      const initDecl = n.init || n.left;
      if (initDecl && initDecl.type === 'VariableDeclaration' && initDecl.kind === 'var') {
        for (const d of initDecl.declarations) {
          if (d && d.id) collectPatternIdentifiers(d.id, out);
        }
      }
      if (n.body) stack.push(n.body);
      continue;
    }
    if (n.type === 'SwitchStatement') {
      for (const c of n.cases) {
        for (let i = c.consequent.length - 1; i >= 0; i--) stack.push(c.consequent[i]);
      }
      continue;
    }
    if (n.type === 'TryStatement') {
      if (n.block) stack.push(n.block);
      if (n.handler && n.handler.body) stack.push(n.handler.body);
      if (n.finalizer) stack.push(n.finalizer);
      continue;
    }
    // Function boundaries stop the walk: FunctionDeclaration /
    // FunctionExpression / ArrowFunctionExpression. We DO walk
    // into the function's body separately when we hoist it.
    // Other statement kinds (Expression, Return, Break, etc.)
    // don't contain `var` bindings we care about.
  }
}

// --- Helpers for loop lowering ------------------------------------------

function collectPatternAssignedNames(pattern, out) {
  if (!pattern) return;
  const stack = [pattern];
  while (stack.length > 0) {
    const p = stack.pop();
    if (!p) continue;
    if (p.type === 'Identifier') {
      out.add(p.name);
      continue;
    }
    if (p.type === 'MemberExpression') {
      collectAssignedNamesFromExpression(p, out);
      continue;
    }
    if (p.type === 'AssignmentPattern' ||
        (p.type === 'AssignmentExpression' && p.operator === '=')) {
      if (p.left) stack.push(p.left);
      if (p.right) collectAssignedNamesFromExpression(p.right, out);
      continue;
    }
    if (p.type === 'RestElement' || p.type === 'SpreadElement') {
      if (p.argument) stack.push(p.argument);
      continue;
    }
    if (p.type === 'ObjectPattern' || p.type === 'ObjectExpression') {
      const props = p.properties || [];
      for (let i = props.length - 1; i >= 0; i--) {
        const prop = props[i];
        if (!prop) continue;
        if (prop.type === 'RestElement' || prop.type === 'SpreadElement') {
          if (prop.argument) stack.push(prop.argument);
        } else {
          if (prop.computed && prop.key) collectAssignedNamesFromExpression(prop.key, out);
          if (prop.value) stack.push(prop.value);
        }
      }
      continue;
    }
    if (p.type === 'ArrayPattern' || p.type === 'ArrayExpression') {
      const elems = p.elements || [];
      for (let i = elems.length - 1; i >= 0; i--) {
        if (elems[i]) stack.push(elems[i]);
      }
      continue;
    }
  }
}

function collectAssignedNamesFromClass(cls, out) {
  if (!cls) return;
  if (cls.superClass) collectAssignedNamesFromExpression(cls.superClass, out);
  const members = (cls.body && cls.body.body) || [];
  for (const m of members) {
    if (!m) continue;
    if (m.computed && m.key) collectAssignedNamesFromExpression(m.key, out);
    if (m.type === 'PropertyDefinition' && m.static && m.value) {
      collectAssignedNamesFromExpression(m.value, out);
    }
  }
}

// collectAssignedNames(nodes, out)
//
// Walks a list of statement AST nodes and collects the names of
// all identifiers declared or assigned (including destructuring
// patterns, defaults, computed keys, nested member targets, catch
// param defaults, class heritage/computed keys/static fields,
// loop tests, initializers, and updates). Stops at nested function
// boundaries.
function collectAssignedNames(nodes, out) {
  const stack = nodes.slice().reverse();
  while (stack.length > 0) {
    const n = stack.pop();
    if (!n) continue;
    if (n.type === 'VariableDeclaration') {
      for (const d of n.declarations) {
        if (!d) continue;
        if (d.id) collectPatternAssignedNames(d.id, out);
        if (d.init) collectAssignedNamesFromExpression(d.init, out);
      }
      continue;
    }
    if (n.type === 'FunctionDeclaration') {
      // Only reachable below the list being scanned, i.e. block-level:
      // evaluating it may write the var-scoped binding (Annex B.3.3).
      if (n.id && n.id.name) out.add(n.id.name);
      continue;
    }
    if (n.type === 'ClassDeclaration') {
      if (n.id && n.id.name) out.add(n.id.name);
      collectAssignedNamesFromClass(n, out);
      continue;
    }
    if (n.type === 'ExpressionStatement') {
      collectAssignedNamesFromExpression(n.expression, out);
      continue;
    }
    if (n.type === 'ReturnStatement' || n.type === 'ThrowStatement') {
      if (n.argument) collectAssignedNamesFromExpression(n.argument, out);
      continue;
    }
    if (n.type === 'BlockStatement') {
      for (let i = n.body.length - 1; i >= 0; i--) stack.push(n.body[i]);
      continue;
    }
    if (n.type === 'IfStatement') {
      if (n.test) collectAssignedNamesFromExpression(n.test, out);
      if (n.consequent) stack.push(n.consequent);
      if (n.alternate) stack.push(n.alternate);
      continue;
    }
    if (n.type === 'ForStatement' || n.type === 'WhileStatement' ||
        n.type === 'DoWhileStatement') {
      if (n.init) {
        if (n.init.type === 'VariableDeclaration') {
          for (const d of n.init.declarations) {
            if (!d) continue;
            if (d.id) collectPatternAssignedNames(d.id, out);
            if (d.init) collectAssignedNamesFromExpression(d.init, out);
          }
        } else {
          collectAssignedNamesFromExpression(n.init, out);
        }
      }
      if (n.test) collectAssignedNamesFromExpression(n.test, out);
      if (n.update) collectAssignedNamesFromExpression(n.update, out);
      if (n.body) stack.push(n.body);
      continue;
    }
    if (n.type === 'ForInStatement' || n.type === 'ForOfStatement') {
      if (n.left && n.left.type === 'VariableDeclaration') {
        for (const d of n.left.declarations) {
          if (!d) continue;
          if (d.id) collectPatternAssignedNames(d.id, out);
          if (d.init) collectAssignedNamesFromExpression(d.init, out);
        }
      } else if (n.left) {
        collectPatternAssignedNames(n.left, out);
      }
      if (n.right) collectAssignedNamesFromExpression(n.right, out);
      if (n.body) stack.push(n.body);
      continue;
    }
    if (n.type === 'LabeledStatement') { stack.push(n.body); continue; }
    if (n.type === 'WithStatement') {
      if (n.object) collectAssignedNamesFromExpression(n.object, out);
      if (n.body) stack.push(n.body);
      continue;
    }
    if (n.type === 'TryStatement') {
      if (n.block) stack.push(n.block);
      if (n.handler) {
        if (n.handler.param) collectPatternAssignedNames(n.handler.param, out);
        if (n.handler.body) stack.push(n.handler.body);
      }
      if (n.finalizer) stack.push(n.finalizer);
      continue;
    }
    if (n.type === 'SwitchStatement') {
      if (n.discriminant) collectAssignedNamesFromExpression(n.discriminant, out);
      for (const c of n.cases) {
        if (c.test) collectAssignedNamesFromExpression(c.test, out);
        for (let i = c.consequent.length - 1; i >= 0; i--) stack.push(c.consequent[i]);
      }
      continue;
    }
  }
}

function collectAssignedNamesFromExpression(node, out) {
  const stack = [node];
  while (stack.length > 0) {
    const n = stack.pop();
    if (!n) continue;
    if (n.type === 'AssignmentExpression') {
      if (n.left) collectPatternAssignedNames(n.left, out);
      stack.push(n.right);
      continue;
    }
    if (n.type === 'UpdateExpression') {
      if (n.argument && n.argument.type === 'Identifier') out.add(n.argument.name);
      else if (n.argument && n.argument.type === 'MemberExpression') stack.push(n.argument);
      continue;
    }
    if (n.type === 'ClassExpression') {
      collectAssignedNamesFromClass(n, out);
      continue;
    }
    if (n.type === 'BinaryExpression' || n.type === 'LogicalExpression') {
      stack.push(n.left); stack.push(n.right); continue;
    }
    if (n.type === 'UnaryExpression' || n.type === 'SpreadElement' ||
        n.type === 'YieldExpression' || n.type === 'AwaitExpression') {
      stack.push(n.argument); continue;
    }
    if (n.type === 'ConditionalExpression') {
      stack.push(n.test); stack.push(n.consequent); stack.push(n.alternate);
      continue;
    }
    if (n.type === 'CallExpression' || n.type === 'NewExpression') {
      stack.push(n.callee);
      if (n.arguments) for (const a of n.arguments) stack.push(a);
      continue;
    }
    if (n.type === 'MemberExpression') {
      stack.push(n.object);
      if (n.computed && n.property) stack.push(n.property);
      continue;
    }
    if (n.type === 'SequenceExpression') {
      for (const e of n.expressions) stack.push(e);
      continue;
    }
    if (n.type === 'TaggedTemplateExpression') {
      stack.push(n.tag);
      stack.push(n.quasi);
      continue;
    }
    if (n.type === 'TemplateLiteral' && n.expressions) {
      for (const e of n.expressions) stack.push(e);
      continue;
    }
    if (n.type === 'ArrayExpression' && n.elements) {
      for (const e of n.elements) if (e) stack.push(e);
      continue;
    }
    if (n.type === 'ObjectExpression' && n.properties) {
      for (const p of n.properties) {
        if (!p) continue;
        if (p.type === 'SpreadElement') stack.push(p.argument);
        else {
          if (p.computed && p.key) stack.push(p.key);
          if (p.value) stack.push(p.value);
        }
      }
      continue;
    }
  }
}

// tryCaptureFromOuterScope — if `name` is bound in any enclosing
// function's scope (recorded on ctx._funcStack), mark the
// current function as capturing that register, bind the name
// in the inner scope to a fresh "capture register", and return
// the inner register. Returns null if the name isn't found in
// any outer scope.
//
// Captures are threaded at call time: applyCall reads each
// captured outer register's value from the caller's state and
// binds it to the inner register in the callee's initial state.
// This models JavaScript closure semantics where an inner
// function "sees" the outer variables via reference.
//
// Note: since our SSA registers are immutable, captures
// snapshot the outer register at the point of the inner
// function's invocation (not at the point of its definition).
// This matches JS semantics when the outer variable isn't
// reassigned between closure creation and invocation, which is
// the dominant case. For correct mutation-across-closure
// modeling a future refinement would introduce "cell" boxes.
function recordCallInstr(ctx, instr) {
  if (ctx.fn && ctx.fn._noInnerFn) return;
  if (!ctx._callInstrs) ctx._callInstrs = [];
  ctx._callInstrs.push({
    instr,
    fn: ctx.fn,
    scope: snapshotScope(ctx.scope),
  });
}

function tryCaptureFromOuterScope(ctx, name, loc) {
  if (!ctx._funcStack || ctx._funcStack.length === 0) return null;

  // Find the frame where the name is defined (walking from
  // the immediate parent up to the module top).
  let frameIdx = -1;
  for (let i = ctx._funcStack.length - 1; i >= 0; i--) {
    if (lookupBinding(ctx._funcStack[i].scope, name) != null) {
      frameIdx = i;
      break;
    }
  }
  if (frameIdx === -1) return null;

  // Walk outermost-to-innermost so every intermediate function in
  // the chain records its own slot-keyed capture.
  for (let level = frameIdx + 1; level <= ctx._funcStack.length; level++) {
    const levelFn = (level === ctx._funcStack.length)
      ? ctx.fn
      : ctx._funcStack[level].fn;
    const levelScope = (level === ctx._funcStack.length)
      ? ctx.scope
      : ctx._funcStack[level].scope;

    if (lookupBinding(levelScope, name) != null) continue;

    const parentScope = ctx._funcStack[level - 1].scope;
    const parentFn = ctx._funcStack[level - 1].fn;
    const parentBinding = lookupBinding(parentScope, name);
    if (!parentBinding || parentBinding.reg == null) continue;

    // `capturedFrom`: the function level and frame depth of the variable's
    // own declaration — what decides which enclosing `with` scopes sit
    // between a use and the declaration.
    const capturedFrom = parentBinding.capturedFrom ||
      (parentBinding.implicitGlobal
        ? GLOBAL_ORIGIN
        : { level: level - 1, depth: bindingFrameDepth(parentScope, name) });
    const originSlotKey = parentBinding.originSlotKey ||
      (parentFn.id + ':' + parentBinding.frameId + ':' + name);
    const originFn = parentBinding.originFn || parentFn;
    const defineCapture = (reg) => {
      const i = 0;
      const rec = makeBinding(reg, BIND.VAR, levelScope.frames[i].id, !!parentBinding.boxed, parentBinding.boxKey);
      rec.capturedFrom = capturedFrom;
      rec.originSlotKey = originSlotKey;
      rec.originFn = originFn;
      setFrameBinding(levelScope, i, name, rec);
    };
    if (!levelFn._captureMap) levelFn._captureMap = Object.create(null);
    if (levelFn._captureMap[name] != null) {
      if (lookupBinding(levelScope, name) == null) defineCapture(levelFn._captureMap[name]);
      continue;
    }
    const innerReg = newRegister(ctx.module);
    levelFn._captureMap[name] = innerReg;
    if (!levelFn.captures) levelFn.captures = [];
    levelFn.captures.push({
      name,
      slotKey: originSlotKey,
      frameId: parentBinding.frameId,
      outerReg: parentBinding.reg,
      innerReg,
      definingFn: parentFn,
      originFn,
      tdzAtCapture: !!parentBinding.tdz,
      boxed: !!parentBinding.boxed,
    });
    defineCapture(innerReg);
  }

  return lookupName(ctx.scope, name);
}

function hasActiveLoop(ctx) {
  if (!ctx || !Array.isArray(ctx._loopStack)) return false;
  for (let i = ctx._loopStack.length - 1; i >= 0; i--) {
    if (ctx._loopStack[i] && ctx._loopStack[i].continueTarget != null) return true;
  }
  return false;
}

// Record all non-TDZ slot registers from a single scope frame
// onto `fn._finalSlotRegs` before that frame is popped.
function recordDyingFrameSlots(fn, frame, skipNames, inLoop) {
  if (!fn || !frame || fn._noInnerFn) return;
  if (!fn._finalSlotRegs) fn._finalSlotRegs = Object.create(null);
  const slots = fn._finalSlotRegs;
  const prefix = fn.id + ':' + frame.id + ':';
  forEachFrameBinding(frame, (name, b) => {
    if (b.originSlotKey) return;
    const sk = prefix + name;
    const rset = frame.names && frame.names.regs ? frame.names.regs.get(name) : null;
    if (rset && rset.size > 1) {
      if (!fn._mutatedOrHoistedSlots) fn._mutatedOrHoistedSlots = new Set();
      fn._mutatedOrHoistedSlots.add(sk);
    }
    if (inLoop && !b.tdz) {
      if (!fn._perIterationSlots) fn._perIterationSlots = new Set();
      fn._perIterationSlots.add(sk);
      if (rset && rset.size > 0) {
        if (!fn._perIterationSlotAllRegs) fn._perIterationSlotAllRegs = Object.create(null);
        fn._perIterationSlotAllRegs[sk] = rset;
      }
    }
    if (skipNames && skipNames.has(name)) return;
    if (!b.tdz && b.reg != null) slots[sk] = b.reg;
  });
}

// Record all non-TDZ slot registers across every remaining frame
// in `scope` onto `fn._finalSlotRegs`.
function recordFinalSlotRegs(fn, scope) {
  if (!fn || !scope || fn._noInnerFn) return;
  for (const frame of scope.frames) {
    recordDyingFrameSlots(fn, frame);
  }
}

const EXIT_SLOT_FALLBACK = Symbol.for('jsanalyze.exitSlotFallback');

// Snapshot all non-TDZ function-owned slot registers at an explicit
// `OP.RETURN` terminator so `runCaptureFixup` can synthesize canonical
// exit-slot copies when early returns disagree with `fn._finalSlotRegs`.
function snapshotReturnSlotRegs(fn, scope) {
  if (!fn || !scope || fn._noInnerFn) return null;
  let map = null;
  for (const frame of scope.frames) {
    const prefix = fn.id + ':' + frame.id + ':';
    forEachFrameBinding(frame, (name, b) => {
      if (b.originSlotKey) return;
      if (!b.tdz && b.reg != null) {
        if (!map) map = Object.create(null);
        map[prefix + name] = b.reg;
      }
    });
  }
  return map;
}

// runCaptureFixup — populate each OP.FUNC instruction's `captures`
// using the exact register live for each captured (frameId, name)
// slot AT THAT OP.FUNC SITE (preserving early-returned closures,
// pre-reassignment snapshots, and shadowed block-scoped `let`s),
// AND attach pruned `liveBindings` maps onto OP.CALL / OP.NEW
// instructions for captured slots so live mutations in the
// enclosing function are observed at call time without clobbering
// escaped or pre-mutation snapshots.
function runCaptureFixup(module, ctx) {
  const capturedSlotKeys = new Set();
  for (const fn of module.functions) {
    if (fn.captures && fn.captures.length > 0) {
      for (let ci = 0; ci < fn.captures.length; ci++) {
        const sk = fn.captures[ci] && fn.captures[ci].slotKey;
        if (sk) capturedSlotKeys.add(sk);
      }
    }
  }
  // ECMA-262 §9.1: when a function reassigns a captured binding on an
  // early-return path and returns before the function tail, `fn._finalSlotRegs`
  // only recorded the tail-block register. Synthesize a canonical exit register
  // and per-terminator `exitSlotCopies` so every return path populates the
  // exact value live at that return without clobbering sibling paths.
  for (const fn of module.functions) {
    if (!fn.cfg || !fn.cfg.blocks) continue;
    const retTerms = [];
    for (const [, block] of fn.cfg.blocks) {
      const t = block && block.terminator;
      if (t && t.op === OP.RETURN) retTerms.push(t);
    }
    if (retTerms.length > 0 && capturedSlotKeys.size > 0) {
      let mismatchKeys = null;
      const finalSlots = fn._finalSlotRegs || null;
      const perIter = fn._perIterationSlots || null;
      for (let ri = 0; ri < retTerms.length; ri++) {
        const rs = retTerms[ri]._returnSlotRegs;
        if (!rs) continue;
        for (const sk in rs) {
          if (!capturedSlotKeys.has(sk)) continue;
          if (perIter && perIter.has(sk)) continue;
          const tailReg = finalSlots ? (finalSlots[sk] || null) : null;
          if (rs[sk] !== tailReg) {
            if (!mismatchKeys) mismatchKeys = new Set();
            mismatchKeys.add(sk);
          }
        }
      }
      if (mismatchKeys) {
        if (!fn._finalSlotRegs) fn._finalSlotRegs = Object.create(null);
        if (!fn._mutatedOrHoistedSlots) fn._mutatedOrHoistedSlots = new Set();
        let fallbackRegs = fn._finalSlotRegs[EXIT_SLOT_FALLBACK] || null;
        for (const sk of mismatchKeys) {
          const oldFinal = fn._finalSlotRegs[sk] || null;
          const exitReg = newRegister(module);
          fn._finalSlotRegs[sk] = exitReg;
          fn._mutatedOrHoistedSlots.add(sk);
          if (oldFinal != null) {
            if (!fallbackRegs) fallbackRegs = Object.create(null);
            fallbackRegs[sk] = oldFinal;
            if (!fn._exitSlotFallbackCopies) fn._exitSlotFallbackCopies = [];
            fn._exitSlotFallbackCopies.push([exitReg, oldFinal]);
          }
          for (let ri = 0; ri < retTerms.length; ri++) {
            const t = retTerms[ri];
            const srcReg = (t._returnSlotRegs && t._returnSlotRegs[sk]) || oldFinal;
            if (srcReg != null) {
              if (!t.exitSlotCopies) t.exitSlotCopies = [];
              t.exitSlotCopies.push([exitReg, srcReg]);
            }
          }
        }
        if (fallbackRegs) fn._finalSlotRegs[EXIT_SLOT_FALLBACK] = fallbackRegs;
      }
    }
    for (let ri = 0; ri < retTerms.length; ri++) {
      if (retTerms[ri]._returnSlotRegs !== undefined) delete retTerms[ri]._returnSlotRegs;
    }
  }
  for (const fn of module.functions) {
    const funcInstrs = fn._funcInstrs || (fn._funcInstr ? [fn._funcInstr] : []);
    if (fn.captures && fn.captures.length > 0) {
      for (const funcInstr of funcInstrs) {
        const emitScope = funcInstr._emitScope || null;
        funcInstr.captures = fn.captures.map(c => {
          const declaringFn = c.definingFn;
          const originFn = c.originFn || declaringFn;
          const isDirectCapture = !!(originFn && declaringFn && originFn === declaringFn);
          const finalSlotReg = (isDirectCapture && declaringFn._finalSlotRegs && c.slotKey)
            ? (declaringFn._finalSlotRegs[c.slotKey] || null)
            : null;
          // Prefer the exact register bound to THIS (frameId, name)
          // slot at the OP.FUNC emission site (when initialized).
          let creationReg = null;
          if (emitScope && c.frameId != null) {
            const slotBinding = lookupSlotInScope(emitScope, c.frameId, c.name);
            if (slotBinding && !slotBinding.tdz && slotBinding.reg != null) {
              creationReg = slotBinding.reg;
            }
          }
          if (creationReg == null) {
            // Hoisted OP.FUNC emitted before a block/TDZ lexical init:
            // fall back to the slot's final register, or original capture reg.
            creationReg = finalSlotReg || c.outerReg;
          }
          if (isDirectCapture && c.slotKey &&
              (c.tdzAtCapture || (finalSlotReg != null && finalSlotReg !== creationReg))) {
            if (!originFn._mutatedOrHoistedSlots) originFn._mutatedOrHoistedSlots = new Set();
            originFn._mutatedOrHoistedSlots.add(c.slotKey);
          }
          if (isDirectCapture && declaringFn && c.slotKey && declaringFn._perIterationSlots &&
              declaringFn._perIterationSlots.has(c.slotKey)) {
            const allRegs = declaringFn._perIterationSlotAllRegs && declaringFn._perIterationSlotAllRegs[c.slotKey];
            const hasOtherReg = (finalSlotReg != null && finalSlotReg !== creationReg) ||
              (allRegs && allRegs.size > 1);
            if (hasOtherReg) {
              if (!declaringFn._perIterationMutatedSlots) declaringFn._perIterationMutatedSlots = new Set();
              declaringFn._perIterationMutatedSlots.add(c.slotKey);
              if (!declaringFn._perIterationMutatedRegToSlot) declaringFn._perIterationMutatedRegToSlot = new Map();
              const addRegSlot = (r) => {
                if (r == null) return;
                let arr = declaringFn._perIterationMutatedRegToSlot.get(r);
                if (!arr) { arr = []; declaringFn._perIterationMutatedRegToSlot.set(r, arr); }
                if (!arr.includes(c.slotKey)) arr.push(c.slotKey);
              };
              if (allRegs) {
                for (const r of allRegs) {
                  if (r !== creationReg) addRegSlot(r);
                }
              }
              if (finalSlotReg != null) addRegSlot(finalSlotReg);
            }
          }
          return {
            slotKey: c.slotKey || null,
            outerReg: creationReg,
            finalOuterReg: finalSlotReg || creationReg,
            isTopSlot: !!(originFn && module.top && originFn.id === module.top.id),
            tdzAtCapture: !!c.tdzAtCapture,
            innerReg: c.innerReg,
          };
        });
      }
      // Update fn.captures metadata for consumers/tests that inspect it.
      for (const c of fn.captures) {
        const declaringFn = c.definingFn;
        const originFn = c.originFn || declaringFn;
        const isDirectCapture = !!(originFn && declaringFn && originFn === declaringFn);
        const finalSlotReg = (isDirectCapture && declaringFn._finalSlotRegs && c.slotKey)
          ? (declaringFn._finalSlotRegs[c.slotKey] || null)
          : null;
        if (c.tdzAtCapture && finalSlotReg != null) {
          c.outerReg = finalSlotReg;
        }
      }
    }
    for (const funcInstr of funcInstrs) {
      delete funcInstr._emitScope;
    }
  }
  for (const fn of module.functions) {
    if (fn._perIterationSlotAllRegs) delete fn._perIterationSlotAllRegs;
    if (fn._finalSlotRegs) {
      let kept = 0;
      for (const sk in fn._finalSlotRegs) {
        if (!capturedSlotKeys.has(sk)) {
          delete fn._finalSlotRegs[sk];
        } else {
          kept++;
        }
      }
      if (kept === 0) fn._finalSlotRegs = null;
    }
  }

  // Attach `liveBindings` — the register of every captured slot of the
  // frames in scope — onto every recorded OP.CALL / OP.NEW instruction.
  attachLiveBindings(module, (ctx && ctx._callInstrs) || []);
}

// liveBindings maps are read-only and SHARED. Consecutive calls usually
// see the same captured registers, and when one captured slot is rebound
// the next call's map differs from the previous one in that slot only.
// So each map is an object that holds just its own changes and inherits
// everything else from an older map through its prototype; consumers
// read it with `map[slotKey]` and `for (key in map)`, both of which see
// inherited entries.
//
// Per frame we keep the last version seen and a stack of such layers,
// each at least twice the size of the one above it (adjacent layers are
// folded together when that stops holding), so a map's prototype chain
// is logarithmic in the number of captured slots and the total work is
// O(changes · log slots) instead of O(calls · slots).
function attachLiveBindings(module, callInstrs) {
  const capturedNamesByFrame = new Map();   // frameId → Set<name>
  for (const fn of module.functions) {
    for (const c of fn.captures || []) {
      if (!c.slotKey || c.frameId == null) continue;
      if (c.originFn && c.definingFn && c.originFn !== c.definingFn) continue;
      let names = capturedNamesByFrame.get(c.frameId);
      if (!names) { names = new Set(); capturedNamesByFrame.set(c.frameId, names); }
      names.add(c.name);
    }
  }
  if (capturedNamesByFrame.size === 0) return;

  const liveReg = (b) => (!b || b.tdz || b.reg == null) ? null : b.reg;
  const pushLayer = (layers, own, size) => {
    const top = layers.length > 0 ? layers[layers.length - 1].map : null;
    layers.push({ map: top === null ? own : Object.assign(Object.create(top), own), own, size });
    // Fold while the new layer is more than half the one beneath it.
    while (layers.length >= 2 &&
           layers[layers.length - 1].size * 2 > layers[layers.length - 2].size) {
      const upper = layers.pop();
      const lower = layers.pop();
      const merged = Object.assign(Object.create(null), lower.own, upper.own);
      let mergedSize = 0;
      for (const _ in merged) mergedSize++;
      const below = layers.length > 0 ? layers[layers.length - 1].map : null;
      layers.push({ map: below === null ? merged : Object.assign(Object.create(below), merged), own: merged, size: mergedSize });
    }
  };
  const rebuild = (state, prefix, names, frame) => {
    const own = Object.create(null);
    let size = 0;
    for (const name of names) {
      const reg = liveReg(frameBinding(frame, name));
      if (reg == null) continue;
      own[prefix + name] = reg;
      size++;
    }
    state.layers = [];
    if (size > 0) pushLayer(state.layers, own, size);
  };

  const stateByFrame = new Map();           // frameId → { frame, layers }
  const liveSlotsOfFrame = (fnId, frame) => {
    const names = capturedNamesByFrame.get(frame.id);
    if (!names) return null;
    const prefix = fnId + ':' + frame.id + ':';
    let state = stateByFrame.get(frame.id);
    if (!state) {
      state = { frame, layers: [] };
      stateByFrame.set(frame.id, state);
      rebuild(state, prefix, names, frame);
    } else if (state.frame !== frame) {
      const differing = new Set();
      pvDiffInto(state.frame.bindings, frame.bindings, differing);
      const own = Object.create(null);
      let size = 0;
      let slotLost = false;
      for (const index of differing) {
        const name = frame.names.list[index];
        if (!names.has(name)) continue;
        const now = liveReg(pvGet(frame.bindings, index));
        if (now === liveReg(pvGet(state.frame.bindings, index))) continue;
        // A slot that is live in the older version but not here (this
        // version is on another branch, before its initialisation)
        // cannot be expressed as an override of the older map.
        if (now == null) { slotLost = true; break; }
        own[prefix + name] = now;
        size++;
      }
      state.frame = frame;
      if (slotLost) rebuild(state, prefix, names, frame);
      else if (size > 0) pushLayer(state.layers, own, size);
    }
    return state.layers.length > 0 ? state.layers[state.layers.length - 1].map : null;
  };

  // When several frames in scope carry captured slots, the outermost
  // frame's map is extended with the (few) slots of the inner frames;
  // the combination is reused while its parts are unchanged.
  const lastCombined = new Map();           // fnId → { parts, live }
  const liveBySnap = new Map();             // scopeSnap → { fnId, live }
  for (let ci = 0; ci < callInstrs.length; ci++) {
    const entry = callInstrs[ci];
    if (!entry.scope || !entry.fn) continue;
    const fnId = entry.fn.id;
    const snapHit = liveBySnap.get(entry.scope);
    if (snapHit !== undefined && snapHit.fnId === fnId) {
      if (snapHit.live) entry.instr.liveBindings = snapHit.live;
      continue;
    }
    const frames = entry.scope.frames;
    let firstLive = null;
    let parts = null;
    for (let fi = 0; fi < frames.length; fi++) {
      const live = liveSlotsOfFrame(fnId, frames[fi]);
      if (!live) continue;
      if (firstLive === null) {
        firstLive = live;
      } else {
        if (!parts) parts = [firstLive];
        parts.push(live);
      }
    }
    if (firstLive === null) {
      liveBySnap.set(entry.scope, { fnId, live: null });
      continue;
    }
    if (!parts) {
      liveBySnap.set(entry.scope, { fnId, live: firstLive });
      entry.instr.liveBindings = firstLive;
      continue;
    }
    const prev = lastCombined.get(fnId);
    if (prev && prev.parts.length === parts.length && prev.parts.every((p, i) => p === parts[i])) {
      liveBySnap.set(entry.scope, { fnId, live: prev.live });
      entry.instr.liveBindings = prev.live;
      continue;
    }
    const combined = Object.create(parts[0]);
    for (let i = 1; i < parts.length; i++) {
      for (const slotKey in parts[i]) combined[slotKey] = parts[i][slotKey];
    }
    lastCombined.set(fnId, { parts, live: combined });
    liveBySnap.set(entry.scope, { fnId, live: combined });
    entry.instr.liveBindings = combined;
  }
}

// The innermost `with` chain enclosing the current point, as `{ chainReg, pairReg }`
// valid in the current function, or null when there is none.
function enclosingWithChainEntry(ctx, loc) {
  const local = ctx._withStack || NO_WITH_OBJECTS;
  if (local.length > 0) {
    const top = local[local.length - 1];
    return { chainReg: top.chainReg, pairReg: top.pairReg || null };
  }
  const inherited = ctx._outerWiths || NO_WITH_OBJECTS;
  if (inherited.length === 0) return null;
  const top = inherited[0];
  const name = top.chainHiddenName;
  let chainReg = lookupName(ctx.scope, name);
  if (chainReg == null) chainReg = tryCaptureFromOuterScope(ctx, name, loc);
  if (chainReg == null) return null;
  let pairReg = null;
  if (top.pairHiddenName) {
    pairReg = lookupName(ctx.scope, top.pairHiddenName);
    if (pairReg == null) pairReg = tryCaptureFromOuterScope(ctx, top.pairHiddenName, loc);
  }
  return { chainReg, pairReg };
}

// The `with` scope entries `{ objReg, pairReg }` an identifier reference
// to `name` must consult before its lexical binding, innermost first.
// When `pairReg != null`, `objReg` is a chained proxy covering nested `with`
// statements and `pairReg` is its `{ inner, outer, outerPair? }` link so
// call sites can recover the actual owning `with` object as `this`.
function activeWithEntries(ctx, name, loc) {
  const local = ctx._withStack || NO_WITH_OBJECTS;
  const inherited = ctx._outerWiths || NO_WITH_OBJECTS;
  if (local.length === 0 && inherited.length === 0) return NO_WITH_OBJECTS;
  if (!isLiveOpenBlock(ctx.currentBlock)) return NO_WITH_OBJECTS;
  // Builder-internal bindings ('<with:1>', '<class_field_key_2>') are
  // not source identifiers and are never looked up dynamically.
  if (name.charCodeAt(0) === 60) return NO_WITH_OBJECTS;
  const own = lookupBinding(ctx.scope, name);
  const declaredHere = !!(own && !own.capturedFrom && !own.implicitGlobal);
  const ownDepth = declaredHere ? bindingFrameDepth(ctx.scope, name) : -1;
  // How many of the enclosing `with` statements apply, innermost first.
  let localCount = 0;
  for (let i = local.length - 1; i >= 0; i--) {
    if (ownDepth >= local[i].scopeDepth) break;
    localCount++;
  }
  let inheritedCount = 0;
  if (!declaredHere && localCount === local.length && inherited.length > 0) {
    const origin = (own && own.capturedFrom) ? own.capturedFrom : findBindingOrigin(ctx, name);
    for (const w of inherited) {
      const inside = w.level > origin.level || (w.level === origin.level && w.scopeDepth > origin.depth);
      if (!inside) break;
      inheritedCount++;
    }
  }
  if (localCount + inheritedCount === 0) return NO_WITH_OBJECTS;
  // All of them: one test against the innermost chain object covers the
  // whole nest (see "with scope chains").
  if (localCount === local.length && inheritedCount === inherited.length) {
    const chainEntry = enclosingWithChainEntry(ctx, loc);
    if (chainEntry && chainEntry.chainReg != null) {
      return [{ objReg: chainEntry.chainReg, pairReg: chainEntry.pairReg || null }];
    }
  }
  // Only the inner ones (a lexical declaration sits between two `with`
  // statements): test those scope objects one by one.
  const out = [];
  for (let i = 0; i < localCount; i++) {
    out.push({ objReg: local[local.length - 1 - i].objReg, pairReg: null });
  }
  for (let i = 0; i < inheritedCount; i++) {
    const w = inherited[i];
    let reg = lookupName(ctx.scope, w.hiddenName);
    if (reg == null) reg = tryCaptureFromOuterScope(ctx, w.hiddenName, loc);
    if (reg != null) out.push({ objReg: reg, pairReg: null });
  }
  return out;
}

// The `with` scope objects an identifier reference to `name` must consult
// before its lexical binding, innermost first, as registers valid in the
// current function. A `with` applies when it was entered INSIDE the scope
// that declares the name — its own function's later frames, or (for a name
// that is free in this function) the `with` statements enclosing the
// function, down to the one that encloses the name's declaration.
function activeWithObjects(ctx, name, loc) {
  const entries = activeWithEntries(ctx, name, loc);
  if (entries.length === 0) return NO_WITH_OBJECTS;
  return entries.map((e) => e.objReg);
}

// Where a name that is free in the current function is declared:
// `{ level, depth }` — the _funcStack index of the declaring function and
// the frame depth inside it — or GLOBAL_ORIGIN.
function findBindingOrigin(ctx, name) {
  const stack = ctx._funcStack || [];
  for (let i = stack.length - 1; i >= 0; i--) {
    const scope = stack[i].scope;
    const b = lookupBinding(scope, name);
    if (!b) continue;
    if (b.capturedFrom) return b.capturedFrom;
    if (b.implicitGlobal) return GLOBAL_ORIGIN;
    return { level: i, depth: bindingFrameDepth(scope, name) };
  }
  return GLOBAL_ORIGIN;
}

// Resolve an identifier outside any `with` object: local binding,
// implicit `arguments`, outer closure capture, or global read.
function resolveOuterIdent(ctx, name, loc) {
  let binding = lookupBinding(ctx.scope, name);
  if (binding && binding.reg != null) {
    return binding.boxed ? emitReadBox(ctx, binding, loc) : binding.reg;
  }
  if (name === 'arguments' && ctx.fn && !ctx.fn.isArrow && ctx.fn !== ctx.module.top) {
    ctx.fn.usesArguments = true;
    const dest = newRegister(ctx.module);
    emit(ctx.module, ctx.currentBlock, { op: OP.GET_ARGS, dest }, loc);
    return dest;
  }
  const captured = tryCaptureFromOuterScope(ctx, name, loc);
  if (captured != null) {
    binding = lookupBinding(ctx.scope, name);
    return (binding && binding.boxed) ? emitReadBox(ctx, binding, loc) : captured;
  }
  const dest = newRegister(ctx.module);
  emit(ctx.module, ctx.currentBlock, {
    op: OP.GET_GLOBAL, dest, name,
  }, loc);
  return dest;
}

// emitIdentStore — PutValue(name, valueReg) for an identifier reference:
// a boxed slot is written through its cell, an undeclared or implicit
// global emits OP.SET_GLOBAL, and anything else rebinds the name to the
// new SSA register. Inside `with (obj)` the write goes to `obj[name]`
// when `name in obj`, and to the lexical binding otherwise.
//
// Every write to an identifier goes through here (`=`, compound and
// logical assignment, `++` / `--`) so they all agree on resolution.
function emitIdentStore(ctx, name, valueReg, loc) {
  const storeToBinding = () => {
    let existingBinding = lookupBinding(ctx.scope, name);
    if (!existingBinding) {
      tryCaptureFromOuterScope(ctx, name, loc);
      existingBinding = lookupBinding(ctx.scope, name);
    }
    if (existingBinding && existingBinding.boxed) {
      emitWriteBox(ctx, existingBinding, valueReg, loc);
    } else if (!existingBinding || existingBinding.implicitGlobal) {
      // Undeclared / implicit globals live on the global object; never cache
      // them in function-local SSA bindings so mutations across calls stay visible.
      emit(ctx.module, ctx.currentBlock, {
        op: OP.SET_GLOBAL,
        name,
        value: valueReg,
      }, loc);
    } else {
      updateName(ctx.scope, name, valueReg);
    }
  };
  const withObjRegs = activeWithObjects(ctx, name, loc);
  if (withObjRegs.length === 0) {
    storeToBinding();
    return;
  }
  // Walk the `with` objects innermost first: the first one that has the
  // property receives the write; if none has it, the lexical binding does.
  const entryScope = snapshotScope(ctx.scope);
  const mergeBlock = createBlock(ctx.module);
  ctx.blocks.set(mergeBlock.id, mergeBlock);
  const preds = [];
  for (const objReg of withObjRegs) {
    const checkBlock = ctx.currentBlock;
    const keyReg = newRegister(ctx.module);
    emit(ctx.module, checkBlock, { op: OP.CONST, dest: keyReg, value: name }, loc);
    const hasReg = newRegister(ctx.module);
    emit(ctx.module, checkBlock, {
      op: OP.BIN_OP, dest: hasReg, operator: 'in', left: keyReg, right: objReg, isWithCheck: true,
    }, loc);
    const hitBlock = createBlock(ctx.module);
    const missBlock = createBlock(ctx.module);
    ctx.blocks.set(hitBlock.id, hitBlock);
    ctx.blocks.set(missBlock.id, missBlock);
    emit(ctx.module, checkBlock, {
      op: OP.BRANCH, cond: hasReg, trueTarget: hitBlock.id, falseTarget: missBlock.id,
    }, loc);
    addEdge(checkBlock, hitBlock);
    addEdge(checkBlock, missBlock);
    emit(ctx.module, hitBlock, {
      op: OP.SET_PROP, object: objReg, propName: name, value: valueReg,
    }, loc);
    emit(ctx.module, hitBlock, { op: OP.JUMP, target: mergeBlock.id }, loc);
    addEdge(hitBlock, mergeBlock);
    preds.push({ block: hitBlock, scope: entryScope });
    ctx.currentBlock = missBlock;
  }
  storeToBinding();
  const missExitBlock = ctx.currentBlock;
  const missScope = snapshotScope(ctx.scope);
  if (isLiveOpenBlock(missExitBlock)) {
    emit(ctx.module, missExitBlock, { op: OP.JUMP, target: mergeBlock.id }, loc);
    addEdge(missExitBlock, mergeBlock);
  }
  preds.push({ block: missExitBlock, scope: missScope });
  ctx.currentBlock = mergeBlock;
  restoreScope(ctx.scope, entryScope);
  emitScopePhis(ctx, mergeBlock, preds, loc);
}

// Wired scope lowering helpers that depend on control-flow (`emitTryThrowCheck`)
// or function shell construction (`createHoistedFunctionShell`).
function createScopeLowering(hooks) {
  function hoistDeclarationsStep(ctx, task) {
    const bodyNodes = task.bodyNodes || [];
    // Step 1: var names, then the Annex B var bindings of block-level
    // function declarations.
    const varNames = new Set();
    collectHoistedVarNames(bodyNodes, varNames);
    for (const name of varNames) hoistVarName(ctx, name);
    hoistAnnexBFunctionNames(ctx, bodyNodes);
    // Step 2: pre-bind direct lexical (let/const/class) names in the
    // current frame so earlier closures capture the lexical slot.
    prebindDirectLexicals(ctx, bodyNodes);
    // Step 3: instantiate the body's own FunctionDeclarations.
    hoistFunctionDecls(ctx, bodyNodes, nearestFunctionFrame(ctx.scope), false);
  }

  // Instantiate the FunctionDeclarations that are direct members of
  // `bodyNodes` into frame `frameIdx` (the function frame for a function
  // body, the block's own frame for a block).
  function hoistFunctionDecls(ctx, bodyNodes, frameIdx, blockLevel) {
    const fnDecls = [];
    collectDirectFunctionDecls(bodyNodes, fnDecls);
    for (const fnNode of fnDecls) {
      hoistSingleFunctionDecl(ctx, fnNode, locFromNode(fnNode, ctx.filename), frameIdx, blockLevel);
    }
  }

  function hoistSingleFunctionDecl(ctx, fnNode, loc, frameIdx, blockLevel) {
    if (!ctx._hoistedFnNodes) ctx._hoistedFnNodes = new Map();
    const shell = hooks.createHoistedFunctionShell(ctx, fnNode, loc);
    shell.frameId = ctx.scope.frames[frameIdx].id;
    shell.blockLevel = !!blockLevel;
    ctx._hoistedFnNodes.set(fnNode, shell);
    // The closure exists from scope entry, so forward references
    // (including callback registrations like
    // `addEventListener('click', fn)`) receive it.
    const funcInstr = {
      op: OP.FUNC,
      dest: shell.dest,
      functionId: shell.fn.id,
      captures: [],
      _emitScope: snapshotScope(ctx.scope),
    };
    emit(ctx.module, ctx.currentBlock, funcInstr, loc);
    shell.fn._funcInstr = funcInstr;
    shell.fn._funcInstrs.push(funcInstr);
    if (fnNode.id) {
      bindOrWriteBox(ctx, frameIdx, fnNode.id.name, shell.dest, BIND.FUNCTION, loc);
    }
  }

  function emitDisposeForFrame(ctx, frame) {
    if (!frame || !frame.disposables || frame.disposables.length === 0) return;
    if (!isLiveOpenBlock(ctx.currentBlock)) return;
    // ES2026 Explicit Resource Management: dispose resources in reverse (LIFO) order.
    const disposables = frame.disposables;
    for (let i = disposables.length - 1; i >= 0; i--) {
      const d = disposables[i];
      if (!d || d.reg == null || !isLiveOpenBlock(ctx.currentBlock)) continue;
      const loc = d.loc || null;
      const predBlock = ctx.currentBlock;
      const callBlock = createBlock(ctx.module);
      const doneBlock = createBlock(ctx.module);
      ctx.blocks.set(callBlock.id, callBlock);
      ctx.blocks.set(doneBlock.id, doneBlock);
      // Check `resource != null` before looking up `[Symbol.dispose]` / `[Symbol.asyncDispose]`
      const nullReg = newRegister(ctx.module);
      emit(ctx.module, predBlock, { op: OP.CONST, dest: nullReg, value: null }, loc);
      const notNullReg = newRegister(ctx.module);
      emit(ctx.module, predBlock, {
        op: OP.BIN_OP, dest: notNullReg, operator: '!=', left: d.reg, right: nullReg,
      }, loc);
      emit(ctx.module, predBlock, {
        op: OP.BRANCH, cond: notNullReg, trueTarget: callBlock.id, falseTarget: doneBlock.id,
      }, loc);
      addEdge(predBlock, callBlock);
      addEdge(predBlock, doneBlock);
      ctx.currentBlock = callBlock;
      const dispFnReg = newRegister(ctx.module);
      emit(ctx.module, callBlock, {
        op: OP.GET_PROP,
        dest: dispFnReg,
        object: d.reg,
        propName: d.isAsync ? 'asyncDispose' : 'dispose',
        propKind: 'symbol',
      }, loc);
      const fnCallBlock = createBlock(ctx.module);
      ctx.blocks.set(fnCallBlock.id, fnCallBlock);
      emit(ctx.module, callBlock, {
        op: OP.BRANCH, cond: dispFnReg, trueTarget: fnCallBlock.id, falseTarget: doneBlock.id,
      }, loc);
      addEdge(callBlock, fnCallBlock);
      addEdge(callBlock, doneBlock);
      ctx.currentBlock = fnCallBlock;
      const callDest = newRegister(ctx.module);
      const callInstr = {
        op: OP.CALL,
        dest: callDest,
        callee: dispFnReg,
        args: [],
        thisArg: d.reg,
        methodName: d.isAsync ? 'asyncDispose' : 'dispose',
        calleeName: null,
        spreadAt: null,
      };
      emit(ctx.module, fnCallBlock, callInstr, loc);
      recordCallInstr(ctx, callInstr);
      if (d.isAsync) {
        const awDest = newRegister(ctx.module);
        emit(ctx.module, fnCallBlock, {
          op: OP.CAST, castKind: 'await', dest: awDest, source: callDest,
        }, loc);
      }
      hooks.emitTryThrowCheck(ctx, loc);
      if (isLiveOpenBlock(ctx.currentBlock)) {
        emit(ctx.module, ctx.currentBlock, { op: OP.JUMP, target: doneBlock.id }, loc);
        addEdge(ctx.currentBlock, doneBlock);
      }
      ctx.currentBlock = doneBlock;
    }
  }

  function emitDisposeDownToDepth(ctx, targetDepth) {
    if (!ctx.scope || !ctx.scope.frames) return;
    for (let i = ctx.scope.frames.length - 1; i >= targetDepth; i--) {
      emitDisposeForFrame(ctx, ctx.scope.frames[i]);
    }
  }

  return {
    hoistDeclarationsStep,
    hoistFunctionDecls,
    hoistSingleFunctionDecl,
    emitDisposeForFrame,
    emitDisposeDownToDepth,
  };
}

module.exports = {
  BIND,
  createScopeMap,
  pushFunctionFrame,
  pushBlockFrame,
  popFrame,
  frameBinding,
  setFrameBinding,
  addFrameDisposable,
  makeBinding,
  nearestFunctionFrame,
  defineHoisted,
  defineLexical,
  emitAllocBox,
  emitReadBox,
  bindOrWriteBox,
  hasParamExpressions,
  analyzeScopes,
  lookupName,
  lookupBinding,
  updateName,
  snapshotScope,
  restoreScope,
  lookupInSnapshot,
  trimSnapshotToDepth,
  trimScopeInPlace,
  snapshotFinalBindings,
  emitScopePhis,
  asBranchStatement,
  hasUseStrictDirective,
  isStrictProgram,
  hoistProjectDeclarationsStep,
  prebindDirectLexicals,
  collectPatternIdentifiers,
  collectPatternAssignedNames,
  collectAssignedNames,
  collectAssignedNamesFromExpression,
  recordCallInstr,
  recordDyingFrameSlots,
  recordFinalSlotRegs,
  snapshotReturnSlotRegs,
  hasActiveLoop,
  tryCaptureFromOuterScope,
  runCaptureFixup,
  attachLiveBindings,
  enclosingWithChainEntry,
  activeWithEntries,
  activeWithObjects,
  findBindingOrigin,
  resolveOuterIdent,
  emitIdentStore,
  createScopeLowering,
};
