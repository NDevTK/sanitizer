// ast-scope.js — Canonical iterative ESTree AST traversal, lexical scope
// analysis, and expression-purity utilities over `parse()` ASTs.
//
// Exposed publicly on `jsanalyze.ast` so engine passes, built-in consumers,
// and external tools share one single-source-of-truth scope resolver without
// reimplementing JS lexical scoping.
//
// Binding: { name, kind, scope, declCount, writes, refs, declarator, initNode,
//            fnNode, loopStmt, paramOf, paramIndex, dynamic }
//   kind: "var" | "let" | "const" | "function" | "class" | "param" | "catch" |
//         "import" | "fn-name"
//
// Strictly iterative; zero catch clauses; zero external dependencies.

"use strict";

const AST_SKIP_KEYS = new Set(['type', 'start', 'end', 'loc', 'range', 'parent']);

function isAstNode(v) {
  return !!v && typeof v === 'object' && typeof v.type === 'string';
}

// traverse(root, enter, leave?) — iterative pre/post-order walk. `enter` may
// return false to skip a node's children.
function traverse(root, enter, leave) {
  if (!isAstNode(root)) return;
  const stack = [{ node: root, parent: null, key: null, index: -1, phase: 0 }];
  while (stack.length > 0) {
    const fr = stack.pop();
    if (fr.phase === 1) {
      if (leave) leave(fr.node, fr.parent, fr.key, fr.index);
      continue;
    }
    const node = fr.node;
    const descend = enter(node, fr.parent, fr.key, fr.index);
    if (leave) stack.push({ node, parent: fr.parent, key: fr.key, index: fr.index, phase: 1 });
    if (descend === false) continue;
    const keys = Object.keys(node);
    for (let ki = keys.length - 1; ki >= 0; ki--) {
      const key = keys[ki];
      if (AST_SKIP_KEYS.has(key)) continue;
      const child = node[key];
      if (!child || typeof child !== 'object') continue;
      if (Array.isArray(child)) {
        for (let ci = child.length - 1; ci >= 0; ci--) {
          if (isAstNode(child[ci])) stack.push({ node: child[ci], parent: node, key, index: ci, phase: 0 });
        }
      } else if (isAstNode(child)) {
        stack.push({ node: child, parent: node, key, index: -1, phase: 0 });
      }
    }
  }
}

function isFunctionNode(n) {
  return !!n && (n.type === 'FunctionDeclaration' || n.type === 'FunctionExpression' ||
    n.type === 'ArrowFunctionExpression');
}

function collectPatternIdentifiers(pattern, out) {
  const stack = [pattern];
  while (stack.length > 0) {
    const p = stack.pop();
    if (!p) continue;
    if (p.type === 'Identifier') out.push(p);
    else if (p.type === 'ArrayPattern') { for (const e of p.elements || []) stack.push(e); }
    else if (p.type === 'ObjectPattern') { for (const pr of p.properties || []) stack.push(pr); }
    else if (p.type === 'Property') stack.push(p.value);
    else if (p.type === 'RestElement') stack.push(p.argument);
    else if (p.type === 'AssignmentPattern') stack.push(p.left);
  }
  return out;
}

function hasUseStrictDirective(body) {
  for (const st of body || []) {
    if (st.type !== 'ExpressionStatement' || !st.expression ||
        st.expression.type !== 'Literal' || typeof st.expression.value !== 'string') return false;
    if (st.expression.value === 'use strict') return true;
  }
  return false;
}

function analyzeScopes(ast) {
  const parents = new Map();
  const scopeOfNode = new Map();
  const resolved = new Map();
  const declIds = new Set();
  const allNames = new Set();
  const unresolved = new Map();
  const bindings = [];
  let hasDirectEval = false;
  let hasWith = false;

  function mkScope(parent, type, node) {
    const s = { parent, type, node, vars: new Map(), strict: false };
    if (node) scopeOfNode.set(node, s);
    return s;
  }
  function declare(scope, idNode, kind, extra) {
    declIds.add(idNode);
    let b = scope.vars.get(idNode.name);
    if (!b) {
      b = {
        name: idNode.name, kind, scope, declCount: 0, writes: 0, refs: [],
        declarator: null, initNode: null, fnNode: null, loopStmt: null,
        paramOf: null, paramIndex: -1, dynamic: false, idNode,
      };
      scope.vars.set(idNode.name, b);
      bindings.push(b);
    } else if (kind !== 'var' || b.kind !== 'var') {
      // `var x; function x(){}` and other redeclarations: not a constant.
      b.dynamic = b.dynamic || (b.kind !== kind);
    }
    b.declCount++;
    if (extra) Object.assign(b, extra);
    return b;
  }
  function functionScopeOf(scope) {
    let s = scope;
    while (s.type !== 'function' && s.parent) s = s.parent;
    return s;
  }

  // Pass 1: scopes + declarations (so hoisted names resolve), parent links.
  const root = mkScope(null, 'function', ast);
  root.strict = ast.sourceType === 'module' || hasUseStrictDirective(ast.body);
  let stack = [root];
  traverse(ast, (node, parent, key, index) => {
    parents.set(node, { parent, key, index });
    if (node.type === 'Identifier') allNames.add(node.name);
    else if (node.type === 'PrivateIdentifier' && node.name) allNames.add(node.name);
    const cur = stack[stack.length - 1];
    if (node.type === 'WithStatement') hasWith = true;
    if (node.type === 'CallExpression' && node.callee && node.callee.type === 'Identifier' &&
        node.callee.name === 'eval') hasDirectEval = true;

    if (isFunctionNode(node)) {
      if (node.type === 'FunctionDeclaration' && node.id) {
        declare(cur, node.id, 'function', { fnNode: node });
      }
      const fs = mkScope(cur, 'function', node);
      fs.strict = cur.strict || (node.body && node.body.type === 'BlockStatement' &&
        hasUseStrictDirective(node.body.body));
      if (node.type === 'FunctionExpression' && node.id) {
        declare(fs, node.id, 'fn-name', { fnNode: node });
      }
      (node.params || []).forEach((p, pi) => {
        const simple = p.type === 'Identifier' ? p
          : (p.type === 'AssignmentPattern' && p.left && p.left.type === 'Identifier' ? p.left : null);
        for (const id of collectPatternIdentifiers(p, [])) {
          declare(fs, id, 'param', {
            paramOf: node,
            paramIndex: (id === simple && p.type === 'Identifier') ? pi : -1,
          });
        }
      });
      stack.push(fs);
      return;
    }
    if (node.type === 'ClassDeclaration' && node.id) declare(cur, node.id, 'class');
    if (node.type === 'ClassDeclaration' || node.type === 'ClassExpression') {
      const cs = mkScope(cur, 'block', node);
      cs.strict = true;
      if (node.type === 'ClassExpression' && node.id) declare(cs, node.id, 'class');
      stack.push(cs);
      return;
    }
    if (node.type === 'StaticBlock') {
      stack.push(mkScope(cur, 'function', node));
      return;
    }
    if (node.type === 'BlockStatement') {
      // A function body block shares the function's scope.
      if (parent && isFunctionNode(parent) && key === 'body') return;
      stack.push(mkScope(cur, 'block', node));
      return;
    }
    if (node.type === 'ForStatement' || node.type === 'ForInStatement' ||
        node.type === 'ForOfStatement' || node.type === 'SwitchStatement') {
      stack.push(mkScope(cur, 'block', node));
      return;
    }
    if (node.type === 'CatchClause') {
      const cs = mkScope(cur, 'block', node);
      if (node.param) {
        for (const id of collectPatternIdentifiers(node.param, [])) declare(cs, id, 'catch');
      }
      stack.push(cs);
      return;
    }
    if (node.type === 'VariableDeclaration') {
      const target = node.kind === 'var' ? functionScopeOf(cur) : cur;
      const loopStmt = (parent && (parent.type === 'ForInStatement' || parent.type === 'ForOfStatement') &&
        key === 'left') ? parent : null;
      for (const d of node.declarations || []) {
        const ids = collectPatternIdentifiers(d.id, []);
        for (const id of ids) {
          const simple = d.id === id;
          const b = declare(target, id, node.kind || 'var');
          if (simple && b.declCount === 1) {
            b.declarator = d;
            b.initNode = d.init || null;
            b.loopStmt = loopStmt;
            if (isFunctionNode(d.init)) b.fnNode = d.init;
          } else {
            // Destructured or redeclared: value not statically tracked.
            b.declarator = null;
            b.initNode = null;
            b.fnNode = null;
            if (!simple) b.dynamic = true;
            if (b.declCount > 1 && d.init) b.writes++;
          }
        }
      }
      return;
    }
    if (node.type === 'ImportDeclaration') {
      for (const sp of node.specifiers || []) {
        if (sp.local && sp.local.type === 'Identifier') declare(root, sp.local, 'import');
      }
    }
  }, (node, parent, key) => {
    if (scopeOfNode.has(node) && node !== ast) stack.pop();
  });

  function lookup(scope, name) {
    for (let s = scope; s; s = s.parent) {
      const b = s.vars.get(name);
      if (b) return b;
    }
    return null;
  }

  function isWriteTarget(node) {
    // Climb through destructuring shapes to the assignment that owns them.
    let cur = node;
    for (;;) {
      const link = parents.get(cur);
      if (!link || !link.parent) return null;
      const p = link.parent;
      if (p.type === 'AssignmentExpression' && link.key === 'left') {
        return { compound: p.operator !== '=' && cur === node, node: p };
      }
      if (p.type === 'UpdateExpression') return { compound: true, node: p };
      if ((p.type === 'ForInStatement' || p.type === 'ForOfStatement') && link.key === 'left') {
        return { compound: false, node: p };
      }
      // The parser keeps assignment targets as expression nodes
      // (`[a, b] = …` has an ArrayExpression on the left), so climb through
      // both the pattern and the expression spellings.
      if (p.type === 'ArrayPattern' || p.type === 'ObjectPattern' || p.type === 'RestElement' ||
          p.type === 'ArrayExpression' || p.type === 'ObjectExpression' || p.type === 'SpreadElement' ||
          (p.type === 'AssignmentPattern' && link.key === 'left') ||
          (p.type === 'Property' && link.key === 'value')) {
        cur = p;
        continue;
      }
      return null;
    }
  }

  // Pass 2: resolve references.
  stack = [root];
  let withDepth = 0;
  traverse(ast, (node, parent, key) => {
    if (scopeOfNode.has(node) && node !== ast) stack.push(scopeOfNode.get(node));
    if (node.type === 'WithStatement') withDepth++;
    if (node.type !== 'Identifier' || declIds.has(node)) return;
    if (parent) {
      const pt = parent.type;
      if (pt === 'MemberExpression' && key === 'property' && !parent.computed) return;
      if ((pt === 'Property' || pt === 'MethodDefinition' || pt === 'PropertyDefinition') &&
          key === 'key' && !parent.computed) {
        // Shorthand `{ x }` may share one node for key and value.
        if (!(pt === 'Property' && parent.shorthand && parent.value === node)) return;
      }
      if ((pt === 'LabeledStatement' && key === 'label') ||
          pt === 'BreakStatement' || pt === 'ContinueStatement') return;
      if (pt === 'ImportSpecifier' || pt === 'ImportDefaultSpecifier' ||
          pt === 'ImportNamespaceSpecifier' || pt === 'MetaProperty') return;
      if (pt === 'ExportSpecifier' && key === 'exported') return;
      if (isFunctionNode(parent) && key === 'id') return;
      if ((pt === 'ClassDeclaration' || pt === 'ClassExpression') && key === 'id') return;
    }
    // A function declaration's own name is declared in the enclosing scope;
    // references inside resolve normally through the scope chain.
    const scope = stack[stack.length - 1];
    const b = lookup(scope, node.name);
    const w = isWriteTarget(node);
    const ref = { node, parent, key, write: !!w, read: !w || w.compound, scope };
    if (!b) {
      resolved.set(node, null);
      let list = unresolved.get(node.name);
      if (!list) { list = []; unresolved.set(node.name, list); }
      list.push(ref);
      return;
    }
    resolved.set(node, b);
    b.refs.push(ref);
    if (w) b.writes++;
    if (withDepth > 0) b.dynamic = true;
  }, (node) => {
    if (node.type === 'WithStatement') withDepth--;
    if (scopeOfNode.has(node) && node !== ast) stack.pop();
  });

  if (hasDirectEval) {
    for (const b of bindings) b.dynamic = true;
  }

  function parentOf(node) {
    const l = parents.get(node);
    return l ? l.parent : null;
  }
  function enclosingFunction(node) {
    for (let p = parentOf(node); p; p = parentOf(p)) {
      if (isFunctionNode(p) || p.type === 'StaticBlock') return p;
    }
    return null;
  }
  function scopeAt(node) {
    for (let p = node; p; p = parentOf(p)) {
      const s = scopeOfNode.get(p);
      if (s) return s;
    }
    return root;
  }

  return {
    ast,
    allNames,
    bindings,
    unresolved,
    hasWith,
    hasDirectEval,
    rootScope: root,
    resolve: (idNode) => (resolved.has(idNode) ? resolved.get(idNode) : undefined),
    isResolved: (idNode) => resolved.has(idNode),
    lookupFrom: (node, name) => lookup(scopeAt(node), name),
    link: (node) => parents.get(node) || null,
    parentOf,
    enclosingFunction,
    scopeAt,
    isStrictAt: (node) => scopeAt(node).strict,
  };
}

// True when the binding holds one value for its whole lifetime.
function isSingleAssignment(b) {
  if (!b || b.dynamic) return false;
  if (b.kind === 'const') return b.declCount === 1 && !b.loopStmt;
  if (b.kind === 'var' || b.kind === 'let') {
    return b.declCount === 1 && b.writes === 0 && !!b.declarator && !b.loopStmt;
  }
  if (b.kind === 'function') return b.declCount === 1 && b.writes === 0;
  return false;
}

// usesFunctionContext(node) — which function-bound constructs an expression
// uses, ignoring ones that belong to a nested non-arrow function.
function usesFunctionContext(root) {
  const out = { this: false, arguments: false, super: false, newTarget: false, await: false, yield: false };
  if (!isAstNode(root)) return out;
  const worklist = [{ node: root, inArrow: false }];
  while (worklist.length > 0) {
    const item = worklist.pop();
    const curRoot = item.node;
    const inArrow = item.inArrow;
    traverse(curRoot, (node, parent, key) => {
      if (node !== curRoot && (node.type === 'FunctionDeclaration' || node.type === 'FunctionExpression' ||
          node.type === 'StaticBlock')) return false;
      if (node !== curRoot && node.type === 'ArrowFunctionExpression') {
        // `await`/`yield` do not cross into an arrow; this/arguments/super/newTarget do.
        if (isAstNode(node.body)) worklist.push({ node: node.body, inArrow: true });
        return false;
      }
      if (node.type === 'ThisExpression') out.this = true;
      else if (node.type === 'Super') out.super = true;
      else if (node.type === 'MetaProperty') out.newTarget = true;
      else if (!inArrow && node.type === 'AwaitExpression') out.await = true;
      else if (!inArrow && node.type === 'YieldExpression') out.yield = true;
      else if (!inArrow && node.type === 'ForOfStatement' && node.await) out.await = true;
      else if (node.type === 'Identifier' && node.name === 'arguments' &&
          !(parent && parent.type === 'MemberExpression' && key === 'property' && !parent.computed)) {
        out.arguments = true;
      }
    });
  }
  return out;
}

const IMPURE_NODE_TYPES = new Set([
  'CallExpression', 'NewExpression', 'AssignmentExpression', 'UpdateExpression',
  'AwaitExpression', 'YieldExpression', 'TaggedTemplateExpression', 'ImportExpression',
]);

// isPureExpr(node) — evaluating the expression has no observable side effect
// (property getters are assumed to be pure). Function literals are pure to
// create, whatever their bodies do.
function isPureExpr(root) {
  if (!root) return true;
  let pure = true;
  traverse(root, (node) => {
    if (!pure) return false;
    if (isFunctionNode(node) || node.type === 'ClassExpression') return false;
    if (IMPURE_NODE_TYPES.has(node.type)) { pure = false; return false; }
    if (node.type === 'UnaryExpression' && node.operator === 'delete') { pure = false; return false; }
  });
  return pure;
}

function memberName(node) {
  if (!node || node.type !== 'MemberExpression') return null;
  if (!node.computed && node.property && node.property.type === 'Identifier') return node.property.name;
  if (node.computed && node.property && node.property.type === 'Literal' &&
      typeof node.property.value === 'string') return node.property.value;
  return null;
}

function ensureScopeInfo(scopeInfoOrAst) {
  if (scopeInfoOrAst && typeof scopeInfoOrAst === 'object' &&
      Array.isArray(scopeInfoOrAst.bindings) && typeof scopeInfoOrAst.resolve === 'function') {
    return scopeInfoOrAst;
  }
  if (isAstNode(scopeInfoOrAst)) return analyzeScopes(scopeInfoOrAst);
  throw new TypeError('jsanalyze.ast: expected an AST node or analyzeScopes() result');
}

function makeRangeMatcher(range) {
  if (isAstNode(range)) {
    if (typeof range.start === 'number' && typeof range.end === 'number') {
      const s = range.start;
      const e = range.end;
      return (n) => !!n && typeof n.start === 'number' && typeof n.end === 'number' &&
        n.start >= s && n.end <= e;
    }
    if (range.loc && range.loc.start && range.loc.end) {
      const sl = range.loc.start.line;
      const el = range.loc.end.line;
      return (n) => !!(n && n.loc && n.loc.start && n.loc.end &&
        n.loc.start.line >= sl && n.loc.end.line <= el);
    }
  }
  if (range && typeof range === 'object') {
    if (typeof range.startPos === 'number' && typeof range.endPos === 'number') {
      const s = range.startPos;
      const e = range.endPos;
      return (n) => !!n && typeof n.start === 'number' && typeof n.end === 'number' &&
        n.start >= s && n.end <= e;
    }
    if (typeof range.startLine === 'number' && typeof range.endLine === 'number') {
      const sl = range.startLine;
      const el = range.endLine;
      return (n) => !!(n && n.loc && n.loc.start && n.loc.end &&
        n.loc.start.line >= sl && n.loc.end.line <= el);
    }
  }
  throw new TypeError('jsanalyze.ast: range must be an AST node, { startLine, endLine }, or { startPos, endPos }');
}

function nodeLine(n) {
  return (n && n.loc && n.loc.start && typeof n.loc.start.line === 'number') ? n.loc.start.line : 0;
}

// analyzeRegion(scopeInfoOrAst, range) — lexical extraction-boundary summary for
// a source span (`{ startLine, endLine }`, `{ startPos, endPos }`, or an AST node).
// Reports exact outer bindings read/written inside `range`, bindings declared
// inside `range` that escape to outer code, internal/unused declarations,
// unresolved globals, and control-flow constructs crossing the region boundary.
function analyzeRegion(scopeInfoOrAst, range) {
  const info = ensureScopeInfo(scopeInfoOrAst);
  const inRange = makeRangeMatcher(range);
  const rangeIsFnNode = isAstNode(range) && isFunctionNode(range);

  const freeReads = [];
  const freeWrites = [];
  const escapingDecls = [];
  const internalDecls = [];
  const unusedDecls = [];

  for (let i = 0; i < info.bindings.length; i++) {
    const b = info.bindings[i];
    const declInside = inRange(b.idNode);
    let innerReads = 0;
    let innerWrites = 0;
    let outerReads = 0;
    let outerWrites = 0;
    for (let ri = 0; ri < b.refs.length; ri++) {
      const ref = b.refs[ri];
      const refInside = inRange(ref.node);
      if (refInside) {
        if (ref.read) innerReads++;
        if (ref.write) innerWrites++;
      } else {
        if (ref.read) outerReads++;
        if (ref.write) outerWrites++;
      }
    }
    const declLine = nodeLine(b.idNode);
    if (!declInside) {
      if (innerReads > 0) {
        freeReads.push(Object.freeze({
          name: b.name,
          kind: b.kind,
          declLine,
          readCount: innerReads,
          writeCount: innerWrites,
          outerWrites,
        }));
      }
      if (innerWrites > 0) {
        freeWrites.push(Object.freeze({
          name: b.name,
          kind: b.kind,
          declLine,
          readCount: innerReads,
          writeCount: innerWrites,
          outerWrites,
        }));
      }
    } else if (outerReads > 0 || outerWrites > 0) {
      escapingDecls.push(Object.freeze({
        name: b.name,
        kind: b.kind,
        declLine,
        outerReads,
        outerWrites,
        innerReads,
        innerWrites,
      }));
    } else if (innerReads > 0 || innerWrites > 0) {
      internalDecls.push(Object.freeze({
        name: b.name,
        kind: b.kind,
        declLine,
      }));
    } else {
      unusedDecls.push(Object.freeze({
        name: b.name,
        kind: b.kind,
        declLine,
      }));
    }
  }

  const unresolvedSet = new Set();
  for (const [name, refs] of info.unresolved) {
    for (let i = 0; i < refs.length; i++) {
      if (inRange(refs[i].node)) {
        unresolvedSet.add(name);
        break;
      }
    }
  }

  const cf = {
    hasAwait: false,
    hasYield: false,
    hasReturn: false,
    hasThis: false,
    hasArguments: false,
    hasSuper: false,
    hasNewTarget: false,
  };
  // Determine which control-flow constructs inside `range` cross out of `range`
  // (ignoring constructs owned by nested functions declared wholly inside `range`).
  const isOwnedByNestedFn = (node, allowArrowCrossing) => {
    for (let p = info.parentOf(node); p; p = info.parentOf(p)) {
      if (rangeIsFnNode && p === range) return false;
      if (p.type === 'FunctionDeclaration' || p.type === 'FunctionExpression' || p.type === 'StaticBlock') {
        return inRange(p);
      }
      if (p.type === 'ArrowFunctionExpression') {
        if (!allowArrowCrossing) return inRange(p);
      }
    }
    return false;
  };
  traverse(info.ast, (node, parent, key) => {
    if (!inRange(node)) return;
    const t = node.type;
    if (t === 'ReturnStatement' && !isOwnedByNestedFn(node, false)) cf.hasReturn = true;
    else if ((t === 'AwaitExpression' || (t === 'ForOfStatement' && node.await)) && !isOwnedByNestedFn(node, false)) cf.hasAwait = true;
    else if (t === 'YieldExpression' && !isOwnedByNestedFn(node, false)) cf.hasYield = true;
    else if (t === 'ThisExpression' && !isOwnedByNestedFn(node, true)) cf.hasThis = true;
    else if (t === 'Super' && !isOwnedByNestedFn(node, true)) cf.hasSuper = true;
    else if (t === 'MetaProperty' && !isOwnedByNestedFn(node, true)) cf.hasNewTarget = true;
    else if (t === 'Identifier' && node.name === 'arguments' &&
        !(parent && parent.type === 'MemberExpression' && key === 'property' && !parent.computed) &&
        info.resolve(node) === null && !isOwnedByNestedFn(node, true)) {
      cf.hasArguments = true;
    }
  });

  const byName = (a, b) => (a.name < b.name ? -1 : (a.name > b.name ? 1 : a.declLine - b.declLine));
  freeReads.sort(byName);
  freeWrites.sort(byName);
  escapingDecls.sort(byName);
  internalDecls.sort(byName);
  unusedDecls.sort(byName);

  return Object.freeze({
    freeReads: Object.freeze(freeReads),
    freeWrites: Object.freeze(freeWrites),
    escapingDecls: Object.freeze(escapingDecls),
    internalDecls: Object.freeze(internalDecls),
    unusedDecls: Object.freeze(unusedDecls),
    unresolvedGlobals: Object.freeze(Array.from(unresolvedSet).sort()),
    controlFlow: Object.freeze(cf),
  });
}

// freeVariables(scopeInfoOrAst, targetNode) — exact lexical free variables of
// any function, block, or expression AST node.
function freeVariables(scopeInfoOrAst, targetNode) {
  if (!isAstNode(targetNode)) {
    throw new TypeError('jsanalyze.ast.freeVariables: targetNode must be an AST node');
  }
  const region = analyzeRegion(scopeInfoOrAst, targetNode);
  return Object.freeze({
    reads: Object.freeze(region.freeReads.map(b => b.name)),
    writes: Object.freeze(region.freeWrites.map(b => b.name)),
    unresolved: region.unresolvedGlobals,
    details: Object.freeze({
      reads: region.freeReads,
      writes: region.freeWrites,
    }),
  });
}

// findUnusedBindings(scopeInfoOrAst, opts?) — lexical bindings with zero
// references. Optional `opts.range` restricts to bindings declared in a span,
// and `opts.kinds` filters by binding kind (`'const'`, `'let'`, `'param'`, …).
function findUnusedBindings(scopeInfoOrAst, opts) {
  const info = ensureScopeInfo(scopeInfoOrAst);
  const inRange = (opts && opts.range) ? makeRangeMatcher(opts.range) : null;
  const kindFilter = (opts && Array.isArray(opts.kinds)) ? new Set(opts.kinds) : null;
  const out = [];
  for (let i = 0; i < info.bindings.length; i++) {
    const b = info.bindings[i];
    if (b.refs.length > 0) continue;
    if (inRange && !inRange(b.idNode)) continue;
    if (kindFilter && !kindFilter.has(b.kind)) continue;
    out.push(Object.freeze({
      name: b.name,
      kind: b.kind,
      line: nodeLine(b.idNode),
      col: (b.idNode && b.idNode.loc && b.idNode.loc.start) ? b.idNode.loc.start.column : 0,
      start: (b.idNode && typeof b.idNode.start === 'number') ? b.idNode.start : -1,
      end: (b.idNode && typeof b.idNode.end === 'number') ? b.idNode.end : -1,
      isParam: b.kind === 'param',
      scopeType: b.scope ? b.scope.type : 'function',
    }));
  }
  out.sort((a, b) => (a.line !== b.line ? a.line - b.line : (a.name < b.name ? -1 : (a.name > b.name ? 1 : 0))));
  return Object.freeze(out);
}

// findPropertyAccesses(scopeInfoOrAst, targetName, opts?) — scope-aware audit
// of every static property read, write, delete, direct call, and method call
// (`target.prop` / `target['prop']`) on bindings named `targetName`.
function findPropertyAccesses(scopeInfoOrAst, targetName, opts) {
  if (typeof targetName !== 'string' || targetName.length === 0) {
    throw new TypeError('jsanalyze.ast.findPropertyAccesses: targetName must be a non-empty string');
  }
  const info = ensureScopeInfo(scopeInfoOrAst);
  const inRange = (opts && opts.range) ? makeRangeMatcher(opts.range) : null;
  const prefix = (opts && typeof opts.prefix === 'string') ? opts.prefix : null;
  const includeUnresolved = !!(opts && opts.includeUnresolved);
  const byProp = new Map();

  const getEntry = (prop) => {
    let e = byProp.get(prop);
    if (!e) {
      e = { prop, reads: 0, writes: 0, deletes: 0, calls: 0, methodCalls: new Set(), sites: [] };
      byProp.set(prop, e);
    }
    return e;
  };

  traverse(info.ast, (node, parent, key) => {
    if (node.type !== 'MemberExpression') return;
    if (inRange && !inRange(node)) return;
    const obj = node.object;
    if (!obj || obj.type !== 'Identifier' || obj.name !== targetName) return;
    const binding = info.resolve(obj);
    if (binding === undefined) return;
    if (binding === null && !includeUnresolved) return;
    const prop = memberName(node);
    if (prop === null) return;
    if (prefix && !prop.startsWith(prefix)) return;

    const e = getEntry(prop);
    let accessKind = 'read';
    if (parent && parent.type === 'AssignmentExpression' && key === 'left') {
      e.writes++;
      if (parent.operator !== '=') {
        e.reads++;
        accessKind = 'read-write';
      } else {
        accessKind = 'write';
      }
    } else if (parent && parent.type === 'UpdateExpression' && key === 'argument') {
      e.reads++;
      e.writes++;
      accessKind = 'read-write';
    } else if (parent && (parent.type === 'ForInStatement' || parent.type === 'ForOfStatement') && key === 'left') {
      e.writes++;
      accessKind = 'write';
    } else if (parent && parent.type === 'UnaryExpression' && parent.operator === 'delete' && key === 'argument') {
      e.deletes++;
      accessKind = 'delete';
    } else if (parent && parent.type === 'CallExpression' && key === 'callee') {
      e.reads++;
      e.calls++;
      accessKind = 'call';
    } else {
      e.reads++;
      // Detect method calls on the property value (e.g. `obj.map.set(...)`).
      if (parent && parent.type === 'MemberExpression' && key === 'object') {
        const mName = memberName(parent);
        const gp = info.link(parent);
        if (mName && gp && gp.parent && gp.parent.type === 'CallExpression' && gp.key === 'callee') {
          e.methodCalls.add(mName);
          accessKind = 'method-call:' + mName;
        }
      }
    }
    e.sites.push(Object.freeze({
      kind: accessKind,
      line: nodeLine(node),
      start: typeof node.start === 'number' ? node.start : -1,
      end: typeof node.end === 'number' ? node.end : -1,
    }));
  });

  const summary = [];
  const properties = new Map();
  const sortedKeys = Array.from(byProp.keys()).sort();
  for (let i = 0; i < sortedKeys.length; i++) {
    const k = sortedKeys[i];
    const e = byProp.get(k);
    const frozenMethods = Object.freeze(Array.from(e.methodCalls).sort());
    const frozenEntry = Object.freeze({
      prop: e.prop,
      reads: e.reads,
      writes: e.writes,
      deletes: e.deletes,
      calls: e.calls,
      methodCalls: frozenMethods,
      sites: Object.freeze(e.sites),
    });
    properties.set(k, frozenEntry);
    summary.push(Object.freeze({
      prop: e.prop,
      reads: e.reads,
      writes: e.writes,
      deletes: e.deletes,
      calls: e.calls,
      methodCalls: frozenMethods,
    }));
  }

  return Object.freeze({
    targetName,
    properties,
    summary: Object.freeze(summary),
  });
}

module.exports = Object.freeze({
  isAstNode,
  traverse,
  isFunctionNode,
  collectPatternIdentifiers,
  hasUseStrictDirective,
  analyzeScopes,
  isSingleAssignment,
  usesFunctionContext,
  isPureExpr,
  memberName,
  analyzeRegion,
  freeVariables,
  findUnusedBindings,
  findPropertyAccesses,
});
