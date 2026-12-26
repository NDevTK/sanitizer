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
// Strictly iterative; zero catch clauses; reuses canonical parser and
// multi-file unit preparation from `parse.js` / `pipeline/prepare.js`.

"use strict";

const { tryParse } = require('./parse.js');
const {
  prepareSyncUnits,
  scanModuleSpecifiers,
  resolveModulePath,
} = require('./pipeline/prepare.js');

const AST_SKIP_KEYS = new Set(['type', 'start', 'end', 'loc', 'range', 'parent']);

// Static child-key table per ESTree ES2025 node type in canonical traversal
// order, eliminating `Object.keys(node)` array allocations on every AST node.
// Unknown node types fall back cleanly to filtered `Object.keys(node)`.
const EMPTY_KEYS = Object.freeze([]);
const ESTREE_CHILD_KEYS = Object.freeze(Object.assign(Object.create(null), {
  Program: Object.freeze(['body']),
  BlockStatement: Object.freeze(['body']),
  StaticBlock: Object.freeze(['body']),
  ExpressionStatement: Object.freeze(['expression']),
  EmptyStatement: EMPTY_KEYS,
  DebuggerStatement: EMPTY_KEYS,
  ThisExpression: EMPTY_KEYS,
  Super: EMPTY_KEYS,
  Literal: EMPTY_KEYS,
  Identifier: EMPTY_KEYS,
  PrivateIdentifier: EMPTY_KEYS,
  TemplateElement: EMPTY_KEYS,
  ReturnStatement: Object.freeze(['argument']),
  ThrowStatement: Object.freeze(['argument']),
  BreakStatement: Object.freeze(['label']),
  ContinueStatement: Object.freeze(['label']),
  LabeledStatement: Object.freeze(['label', 'body']),
  WithStatement: Object.freeze(['object', 'body']),
  IfStatement: Object.freeze(['test', 'consequent', 'alternate']),
  SwitchStatement: Object.freeze(['discriminant', 'cases']),
  SwitchCase: Object.freeze(['test', 'consequent']),
  WhileStatement: Object.freeze(['test', 'body']),
  DoWhileStatement: Object.freeze(['body', 'test']),
  ForStatement: Object.freeze(['init', 'test', 'update', 'body']),
  ForInStatement: Object.freeze(['left', 'right', 'body']),
  ForOfStatement: Object.freeze(['left', 'right', 'body']),
  TryStatement: Object.freeze(['block', 'handler', 'finalizer']),
  CatchClause: Object.freeze(['param', 'body']),
  VariableDeclaration: Object.freeze(['declarations']),
  VariableDeclarator: Object.freeze(['id', 'init']),
  FunctionDeclaration: Object.freeze(['id', 'params', 'body']),
  FunctionExpression: Object.freeze(['id', 'params', 'body']),
  ArrowFunctionExpression: Object.freeze(['params', 'body']),
  ClassDeclaration: Object.freeze(['id', 'superClass', 'body']),
  ClassExpression: Object.freeze(['id', 'superClass', 'body']),
  ClassBody: Object.freeze(['body']),
  MethodDefinition: Object.freeze(['key', 'value']),
  PropertyDefinition: Object.freeze(['key', 'value']),
  Property: Object.freeze(['key', 'value']),
  ObjectExpression: Object.freeze(['properties']),
  ObjectPattern: Object.freeze(['properties']),
  ArrayExpression: Object.freeze(['elements']),
  ArrayPattern: Object.freeze(['elements']),
  RestElement: Object.freeze(['argument']),
  SpreadElement: Object.freeze(['argument']),
  AssignmentPattern: Object.freeze(['left', 'right']),
  AssignmentExpression: Object.freeze(['left', 'right']),
  BinaryExpression: Object.freeze(['left', 'right']),
  LogicalExpression: Object.freeze(['left', 'right']),
  UnaryExpression: Object.freeze(['argument']),
  UpdateExpression: Object.freeze(['argument']),
  AwaitExpression: Object.freeze(['argument']),
  YieldExpression: Object.freeze(['argument']),
  ConditionalExpression: Object.freeze(['test', 'consequent', 'alternate']),
  SequenceExpression: Object.freeze(['expressions']),
  MemberExpression: Object.freeze(['object', 'property']),
  CallExpression: Object.freeze(['callee', 'arguments']),
  NewExpression: Object.freeze(['callee', 'arguments']),
  ChainExpression: Object.freeze(['expression']),
  TemplateLiteral: Object.freeze(['quasis', 'expressions']),
  TaggedTemplateExpression: Object.freeze(['tag', 'quasi']),
  MetaProperty: Object.freeze(['meta', 'property']),
  ImportExpression: Object.freeze(['source', 'options']),
  ImportDeclaration: Object.freeze(['specifiers', 'source', 'attributes']),
  ImportSpecifier: Object.freeze(['imported', 'local']),
  ImportDefaultSpecifier: Object.freeze(['local']),
  ImportNamespaceSpecifier: Object.freeze(['local']),
  ImportAttribute: Object.freeze(['key', 'value']),
  ExportNamedDeclaration: Object.freeze(['declaration', 'specifiers', 'source', 'attributes']),
  ExportDefaultDeclaration: Object.freeze(['declaration']),
  ExportAllDeclaration: Object.freeze(['exported', 'source', 'attributes']),
  ExportSpecifier: Object.freeze(['local', 'exported']),
}));

function childKeys(node) {
  if (!node || typeof node !== 'object') return EMPTY_KEYS;
  const known = ESTREE_CHILD_KEYS[node.type];
  if (known !== undefined) return known;
  const raw = Object.keys(node);
  const out = [];
  for (let i = 0; i < raw.length; i++) {
    if (!AST_SKIP_KEYS.has(raw[i])) out.push(raw[i]);
  }
  return out;
}

function isAstNode(v) {
  return !!v && typeof v === 'object' && typeof v.type === 'string';
}

// traverse(root, enter, leave?) — iterative pre/post-order walk using cursor-
// indexed flat parallel stacks and direct static ESTree child-key lookup (zero
// per-node frame objects, zero `.push()`/`.pop()` length churn, and immediate
// post-order `leave` on leaf / skipped nodes). `enter` may return false to
// skip a node's children.
function traverse(root, enter, leave) {
  if (!isAstNode(root)) return;
  const nodeStack = [root];
  const parentStack = [null];
  const keyStack = [null];
  const idxStack = [-1];
  let sp = 1;
  if (!leave) {
    while (sp > 0) {
      sp--;
      const node = nodeStack[sp];
      const parent = parentStack[sp];
      const key = keyStack[sp];
      const index = idxStack[sp];
      if (enter(node, parent, key, index) === false) continue;
      let keys = ESTREE_CHILD_KEYS[node.type];
      if (keys === undefined) keys = childKeys(node);
      for (let ki = keys.length - 1; ki >= 0; ki--) {
        const k = keys[ki];
        const child = node[k];
        if (!child || typeof child !== 'object') continue;
        if (Array.isArray(child)) {
          for (let ci = child.length - 1; ci >= 0; ci--) {
            const elem = child[ci];
            if (elem && typeof elem === 'object' && typeof elem.type === 'string') {
              nodeStack[sp] = elem;
              parentStack[sp] = node;
              keyStack[sp] = k;
              idxStack[sp] = ci;
              sp++;
            }
          }
        } else if (typeof child.type === 'string') {
          nodeStack[sp] = child;
          parentStack[sp] = node;
          keyStack[sp] = k;
          idxStack[sp] = -1;
          sp++;
        }
      }
    }
    return;
  }
  const phaseStack = [0];
  while (sp > 0) {
    sp--;
    const node = nodeStack[sp];
    const parent = parentStack[sp];
    const key = keyStack[sp];
    const index = idxStack[sp];
    const phase = phaseStack[sp];
    if (phase === 1) {
      leave(node, parent, key, index);
      continue;
    }
    const descend = enter(node, parent, key, index);
    if (descend === false) {
      leave(node, parent, key, index);
      continue;
    }
    let keys = ESTREE_CHILD_KEYS[node.type];
    if (keys === undefined) keys = childKeys(node);
    const klen = keys.length;
    if (klen === 0) {
      leave(node, parent, key, index);
      continue;
    }
    const leaveSlot = sp;
    nodeStack[sp] = node;
    parentStack[sp] = parent;
    keyStack[sp] = key;
    idxStack[sp] = index;
    phaseStack[sp] = 1;
    sp++;
    const afterLeave = sp;
    for (let ki = klen - 1; ki >= 0; ki--) {
      const k = keys[ki];
      const child = node[k];
      if (!child || typeof child !== 'object') continue;
      if (Array.isArray(child)) {
        for (let ci = child.length - 1; ci >= 0; ci--) {
          const elem = child[ci];
          if (elem && typeof elem === 'object' && typeof elem.type === 'string') {
            nodeStack[sp] = elem;
            parentStack[sp] = node;
            keyStack[sp] = k;
            idxStack[sp] = ci;
            phaseStack[sp] = 0;
            sp++;
          }
        }
      } else if (typeof child.type === 'string') {
        nodeStack[sp] = child;
        parentStack[sp] = node;
        keyStack[sp] = k;
        idxStack[sp] = -1;
        phaseStack[sp] = 0;
        sp++;
      }
    }
    if (sp === afterLeave) {
      sp = leaveSlot;
      leave(node, parent, key, index);
    }
  }
}

function isFunctionNode(n) {
  return !!n && (n.type === 'FunctionDeclaration' || n.type === 'FunctionExpression' ||
    n.type === 'ArrowFunctionExpression');
}

function collectPatternIdentifiers(pattern, out) {
  out = out || [];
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

const SCOPE_INFO_CACHE = new WeakMap();
const TRACE_PARSED_UNIT_CACHE = new WeakMap();
const TRACE_RAW_AST_CACHE = new WeakMap();

// Register an unmodified AST already parsed by `analyze()` for `trace` so
// `parseAndAnalyze` skips reparsing the exact same JS source.
function registerTraceAst(trace, source, sourceType, ast) {
  if (!trace || typeof trace !== 'object' || typeof source !== 'string' || !ast) return;
  const st = sourceType === 'module' ? 'module' : 'script';
  let perTrace = TRACE_RAW_AST_CACHE.get(trace);
  if (!perTrace) {
    perTrace = { script: new Map(), module: new Map() };
    TRACE_RAW_AST_CACHE.set(trace, perTrace);
  }
  const bucket = st === 'module' ? perTrace.module : perTrace.script;
  if (!bucket.has(source)) bucket.set(source, ast);
}

// Parse `source` (via non-throwing `tryParse`, or reuse the unmodified AST
// already parsed during `analyze()`) and compute its lexical `analyzeScopes(ast)`,
// memoizing per `(trace, sourceType, source)` in a Trace-scoped `WeakMap` so
// `deadCode`, `attackerSlice`, and `domConvert` sharing the same Trace parse
// and scope-analyze each file at most once.
function parseAndAnalyze(source, filename, options) {
  if (typeof source !== 'string') return null;
  const opts = options || {};
  const sourceType = opts.sourceType === 'module' ? 'module' : 'script';
  const trace = (opts.trace && typeof opts.trace === 'object') ? opts.trace : null;
  let bucket = null;
  if (trace) {
    let perTrace = TRACE_PARSED_UNIT_CACHE.get(trace);
    if (!perTrace) {
      perTrace = { script: new Map(), module: new Map() };
      TRACE_PARSED_UNIT_CACHE.set(trace, perTrace);
    }
    bucket = sourceType === 'module' ? perTrace.module : perTrace.script;
    if (bucket.has(source)) return bucket.get(source);
  }
  let ast = null;
  if (trace) {
    const rawPerTrace = TRACE_RAW_AST_CACHE.get(trace);
    if (rawPerTrace) {
      const rawBucket = sourceType === 'module' ? rawPerTrace.module : rawPerTrace.script;
      if (rawBucket.has(source)) ast = rawBucket.get(source);
    }
  }
  if (!ast) {
    ast = tryParse(source, filename || '<input>.js', sourceType === 'module' ? { sourceType: 'module' } : undefined);
  }
  const res = ast ? { ast, scopes: analyzeScopes(ast) } : null;
  if (bucket) bucket.set(source, res);
  return res;
}

function analyzeScopes(ast) {
  if (ast && typeof ast === 'object') {
    const cached = SCOPE_INFO_CACHE.get(ast);
    if (cached) return cached;
  }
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

  // Pass 1: single AST traversal collecting scopes, declarations (so hoisted
  // names resolve), parent links, and candidate identifier references.
  const root = mkScope(null, 'function', ast);
  root.strict = ast.sourceType === 'module' || hasUseStrictDirective(ast.body);
  const stack = [root];
  const pendingIds = [];
  let withDepth = 0;
  traverse(ast, (node, parent, key, index) => {
    parents.set(node, { parent, key, index });
    const t = node.type;
    if (t === 'Identifier') {
      allNames.add(node.name);
      if (!declIds.has(node)) {
        let isRef = true;
        if (parent) {
          const pt = parent.type;
          if ((pt === 'MemberExpression' && key === 'property' && !parent.computed) ||
              ((pt === 'Property' || pt === 'MethodDefinition' || pt === 'PropertyDefinition') &&
                key === 'key' && !parent.computed &&
                !(pt === 'Property' && parent.shorthand && parent.value === node)) ||
              (pt === 'LabeledStatement' && key === 'label') ||
              pt === 'BreakStatement' || pt === 'ContinueStatement' ||
              pt === 'ImportSpecifier' || pt === 'ImportDefaultSpecifier' ||
              pt === 'ImportNamespaceSpecifier' || pt === 'MetaProperty' ||
              (pt === 'ExportSpecifier' && key === 'exported') ||
              (isFunctionNode(parent) && key === 'id') ||
              ((pt === 'ClassDeclaration' || pt === 'ClassExpression') && key === 'id')) {
            isRef = false;
          }
        }
        if (isRef) {
          pendingIds.push(node, parent, key, stack[stack.length - 1], withDepth);
        }
      }
      return;
    }
    if (t === 'Literal' || t === 'TemplateElement' || t === 'ThisExpression') return;
    if (t === 'PrivateIdentifier') {
      if (node.name) allNames.add(node.name);
      return;
    }
    const cur = stack[stack.length - 1];
    if (t === 'WithStatement') {
      hasWith = true;
      withDepth++;
      return;
    }
    if (t === 'CallExpression') {
      if (node.callee && node.callee.type === 'Identifier' && node.callee.name === 'eval') {
        hasDirectEval = true;
      }
      return;
    }

    if (t === 'FunctionDeclaration' || t === 'FunctionExpression' || t === 'ArrowFunctionExpression') {
      if (t === 'FunctionDeclaration' && node.id) {
        declare(cur, node.id, 'function', { fnNode: node });
      }
      const fs = mkScope(cur, 'function', node);
      fs.strict = cur.strict || (node.body && node.body.type === 'BlockStatement' &&
        hasUseStrictDirective(node.body.body));
      if (t === 'FunctionExpression' && node.id) {
        declare(fs, node.id, 'fn-name', { fnNode: node });
      }
      const params = node.params;
      if (params) {
        for (let pi = 0; pi < params.length; pi++) {
          const p = params[pi];
          const simple = p.type === 'Identifier' ? p
            : (p.type === 'AssignmentPattern' && p.left && p.left.type === 'Identifier' ? p.left : null);
          const ids = p.type === 'Identifier' ? [p] : collectPatternIdentifiers(p, []);
          for (let ii = 0; ii < ids.length; ii++) {
            const id = ids[ii];
            declare(fs, id, 'param', {
              paramOf: node,
              paramIndex: (id === simple && p.type === 'Identifier') ? pi : -1,
            });
          }
        }
      }
      stack.push(fs);
      return;
    }
    if (t === 'ClassDeclaration' && node.id) declare(cur, node.id, 'class');
    if (t === 'ClassDeclaration' || t === 'ClassExpression') {
      const cs = mkScope(cur, 'block', node);
      cs.strict = true;
      if (t === 'ClassExpression' && node.id) declare(cs, node.id, 'class');
      stack.push(cs);
      return;
    }
    if (t === 'StaticBlock') {
      stack.push(mkScope(cur, 'function', node));
      return;
    }
    if (t === 'BlockStatement') {
      // A function body block shares the function's scope.
      if (parent && isFunctionNode(parent) && key === 'body') return;
      stack.push(mkScope(cur, 'block', node));
      return;
    }
    if (t === 'ForStatement' || t === 'ForInStatement' ||
        t === 'ForOfStatement' || t === 'SwitchStatement') {
      stack.push(mkScope(cur, 'block', node));
      return;
    }
    if (t === 'CatchClause') {
      const cs = mkScope(cur, 'block', node);
      if (node.param) {
        for (const id of collectPatternIdentifiers(node.param, [])) declare(cs, id, 'catch');
      }
      stack.push(cs);
      return;
    }
    if (t === 'VariableDeclaration') {
      const target = node.kind === 'var' ? functionScopeOf(cur) : cur;
      const loopStmt = (parent && (parent.type === 'ForInStatement' || parent.type === 'ForOfStatement') &&
        key === 'left') ? parent : null;
      const decls = node.declarations || [];
      for (let di = 0; di < decls.length; di++) {
        const d = decls[di];
        const ids = d.id && d.id.type === 'Identifier' ? [d.id] : collectPatternIdentifiers(d.id, []);
        for (let ii = 0; ii < ids.length; ii++) {
          const id = ids[ii];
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
    if (t === 'ImportDeclaration') {
      for (const sp of node.specifiers || []) {
        if (sp.local && sp.local.type === 'Identifier') declare(root, sp.local, 'import');
      }
    }
  }, (node) => {
    const t = node.type;
    if (t === 'Identifier' || t === 'Literal' || t === 'TemplateElement' || t === 'ThisExpression') return;
    if (t === 'WithStatement') withDepth--;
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

  // Pass 2: resolve collected identifier references without re-walking the AST.
  for (let i = 0; i < pendingIds.length; i += 5) {
    const node = pendingIds[i];
    if (declIds.has(node)) continue;
    const parent = pendingIds[i + 1];
    const key = pendingIds[i + 2];
    const scope = pendingIds[i + 3];
    const wDepth = pendingIds[i + 4];
    const b = lookup(scope, node.name);
    const w = isWriteTarget(node);
    const ref = { node, parent, key, write: !!w, read: !w || w.compound, scope };
    if (!b) {
      resolved.set(node, null);
      let list = unresolved.get(node.name);
      if (!list) { list = []; unresolved.set(node.name, list); }
      list.push(ref);
      continue;
    }
    resolved.set(node, b);
    b.refs.push(ref);
    if (w) b.writes++;
    if (wDepth > 0) b.dynamic = true;
  }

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

  const info = {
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
  if (ast && typeof ast === 'object') SCOPE_INFO_CACHE.set(ast, info);
  return info;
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
  throw new TypeError('jsanalyze.ast: expected an AST node, analyzeScopes() result, Trace, or project input');
}

function isMultiUnitInput(input) {
  if (typeof input === 'string') return true;
  if (!input || typeof input !== 'object' || Array.isArray(input)) return false;
  if (isAstNode(input)) return false;
  if (Array.isArray(input.bindings) && typeof input.resolve === 'function') return false;
  return true;
}

function parseUnitsForAst(input, opts) {
  const units = prepareSyncUnits(input, opts);
  const parsed = [];
  const parseErrors = [];
  const includeHandlers = !!(opts && opts.includeHandlers);
  const includeExternal = opts && opts.includeExternal === false ? false : true;
  for (let i = 0; i < units.length; i++) {
    const unit = units[i];
    if (!unit || typeof unit.source !== 'string') continue;
    if (unit.isHandler && !includeHandlers) continue;
    if (unit.isExternal && !includeExternal) continue;
    const parseOpts = unit.isModule ? { sourceType: 'module' } : undefined;
    const ast = tryParse(unit.source, unit.id, parseOpts);
    if (!ast) {
      parseErrors.push(Object.freeze({ unitId: unit.id, file: unit.file }));
      continue;
    }
    parsed.push({ unit, ast });
  }
  return { units, parsed, parseErrors: Object.freeze(parseErrors) };
}

function makeRangeMatcher(range) {
  if (Array.isArray(range) && range.length > 0) {
    let minStart = Infinity;
    let maxEnd = -Infinity;
    let allPos = true;
    let minLine = Infinity;
    let maxLine = -Infinity;
    let allLoc = true;
    for (let i = 0; i < range.length; i++) {
      const item = range[i];
      if (!isAstNode(item)) {
        throw new TypeError('jsanalyze.ast: range array elements must be AST nodes');
      }
      if (typeof item.start === 'number' && typeof item.end === 'number') {
        if (item.start < minStart) minStart = item.start;
        if (item.end > maxEnd) maxEnd = item.end;
      } else {
        allPos = false;
      }
      if (item.loc && item.loc.start && item.loc.end) {
        if (item.loc.start.line < minLine) minLine = item.loc.start.line;
        if (item.loc.end.line > maxLine) maxLine = item.loc.end.line;
      } else {
        allLoc = false;
      }
    }
    if (allPos && minStart <= maxEnd) {
      return (n) => !!n && typeof n.start === 'number' && typeof n.end === 'number' &&
        n.start >= minStart && n.end <= maxEnd;
    }
    if (allLoc && minLine <= maxLine) {
      return (n) => !!(n && n.loc && n.loc.start && n.loc.end &&
        n.loc.start.line >= minLine && n.loc.end.line <= maxLine);
    }
  }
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
    if (typeof range.start === 'number' && typeof range.end === 'number') {
      const s = range.start;
      const e = range.end;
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
  throw new TypeError('jsanalyze.ast: range must be an AST node, non-empty AST node array, { startLine, endLine }, { startPos, endPos }, or { start, end }');
}

function nodeLine(n) {
  return (n && n.loc && n.loc.start && typeof n.loc.start.line === 'number') ? n.loc.start.line : 0;
}

function nodeEndLine(n) {
  return (n && n.loc && n.loc.end && typeof n.loc.end.line === 'number') ? n.loc.end.line : nodeLine(n);
}

// Conservative, strictly iterative definite-exit check for a statement list
// (returns true iff control can never fall through past the end of `stmts`
// without hitting `return` or `throw`).
function hasTargetedBreak(rootNode, targetLabel) {
  const stack = [{ node: rootNode, loopOrSwitchDepth: 0 }];
  while (stack.length > 0) {
    const fr = stack.pop();
    const n = fr.node;
    if (!isAstNode(n)) continue;
    const t = n.type;
    if (isFunctionNode(n) || t === 'ClassDeclaration' || t === 'ClassExpression' || t === 'StaticBlock') continue;
    if (t === 'BreakStatement') {
      const lbl = n.label ? n.label.name : null;
      if (targetLabel === null) {
        if (lbl === null && fr.loopOrSwitchDepth === 0) return true;
      } else if (lbl === targetLabel) {
        return true;
      }
      continue;
    }
    const nextDepth = (t === 'ForStatement' || t === 'ForInStatement' || t === 'ForOfStatement' ||
      t === 'WhileStatement' || t === 'DoWhileStatement' || t === 'SwitchStatement')
      ? fr.loopOrSwitchDepth + 1 : fr.loopOrSwitchDepth;
    const keys = Object.keys(n);
    for (let i = 0; i < keys.length; i++) {
      const k = keys[i];
      if (AST_SKIP_KEYS.has(k)) continue;
      const child = n[k];
      if (!child || typeof child !== 'object') continue;
      if (Array.isArray(child)) {
        for (let ci = 0; ci < child.length; ci++) {
          if (isAstNode(child[ci])) stack.push({ node: child[ci], loopOrSwitchDepth: nextDepth });
        }
      } else if (isAstNode(child)) {
        stack.push({ node: child, loopOrSwitchDepth: nextDepth });
      }
    }
  }
  return false;
}

function statementsAlwaysExit(stmts) {
  if (!Array.isArray(stmts) || stmts.length === 0) return false;
  const memo = new Map();
  // Post-order evaluation stack for statement nodes.
  const stack = [];
  for (let i = stmts.length - 1; i >= 0; i--) {
    if (isAstNode(stmts[i])) stack.push({ node: stmts[i], expanded: false });
  }
  while (stack.length > 0) {
    const fr = stack.pop();
    const n = fr.node;
    if (!n || memo.has(n)) continue;
    const t = n.type;
    if (t === 'ReturnStatement' || t === 'ThrowStatement') {
      memo.set(n, true);
      continue;
    }
    if (t === 'BlockStatement') {
      if (!fr.expanded) {
        stack.push({ node: n, expanded: true });
        for (let i = (n.body || []).length - 1; i >= 0; i--) {
          stack.push({ node: n.body[i], expanded: false });
        }
      } else {
        let exits = false;
        for (let i = 0; i < (n.body || []).length; i++) {
          if (memo.get(n.body[i])) { exits = true; break; }
        }
        memo.set(n, exits);
      }
      continue;
    }
    if (t === 'IfStatement') {
      if (!n.alternate) {
        memo.set(n, false);
        continue;
      }
      if (!fr.expanded) {
        stack.push({ node: n, expanded: true });
        stack.push({ node: n.alternate, expanded: false });
        stack.push({ node: n.consequent, expanded: false });
      } else {
        memo.set(n, !!(memo.get(n.consequent) && memo.get(n.alternate)));
      }
      continue;
    }
    if (t === 'TryStatement') {
      if (!fr.expanded) {
        stack.push({ node: n, expanded: true });
        if (n.finalizer) stack.push({ node: n.finalizer, expanded: false });
        if (n.handler && n.handler.body) stack.push({ node: n.handler.body, expanded: false });
        if (n.block) stack.push({ node: n.block, expanded: false });
      } else {
        const finExits = !!(n.finalizer && memo.get(n.finalizer));
        const tryExits = !!(n.block && memo.get(n.block));
        const catchExits = !n.handler || !!(n.handler.body && memo.get(n.handler.body));
        memo.set(n, finExits || (tryExits && catchExits));
      }
      continue;
    }
    if (t === 'LabeledStatement') {
      const lbl = n.label ? n.label.name : null;
      if (lbl && hasTargetedBreak(n.body, lbl)) {
        memo.set(n, false);
        continue;
      }
      if (!fr.expanded) {
        stack.push({ node: n, expanded: true });
        stack.push({ node: n.body, expanded: false });
      } else {
        memo.set(n, !!memo.get(n.body));
      }
      continue;
    }
    if (t === 'SwitchStatement') {
      const cases = n.cases || [];
      let hasDefault = false;
      for (let i = 0; i < cases.length; i++) {
        if (cases[i].test === null) { hasDefault = true; break; }
      }
      if (!hasDefault) {
        memo.set(n, false);
        continue;
      }
      if (!fr.expanded) {
        stack.push({ node: n, expanded: true });
        for (let ci = cases.length - 1; ci >= 0; ci--) {
          const cons = cases[ci].consequent || [];
          for (let si = cons.length - 1; si >= 0; si--) {
            stack.push({ node: cons[si], expanded: false });
          }
        }
      } else {
        // Every case must exit (directly or by falling through into a later exiting case)
        // and no case may break out of this switch.
        let allExit = cases.length > 0;
        let nextCaseExits = false;
        for (let ci = cases.length - 1; ci >= 0; ci--) {
          const cons = cases[ci].consequent || [];
          let thisExits = false;
          let breaksSwitch = false;
          for (let si = 0; si < cons.length; si++) {
            if (hasTargetedBreak(cons[si], null)) { breaksSwitch = true; break; }
            if (memo.get(cons[si])) { thisExits = true; break; }
          }
          const resolved = !breaksSwitch && (thisExits || nextCaseExits);
          if (!resolved) { allExit = false; break; }
          nextCaseExits = resolved;
        }
        memo.set(n, allExit);
      }
      continue;
    }
    memo.set(n, false);
  }
  for (let i = 0; i < stmts.length; i++) {
    if (memo.get(stmts[i])) return true;
  }
  return false;
}

// analyzeRegion(scopeInfoOrAst, range) — lexical extraction-boundary summary for
// a source span (`{ startLine, endLine }`, `{ startPos, endPos }`, `{ start, end }`,
// an AST node, or a non-empty array of AST nodes).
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
    alwaysExits: false,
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
  const topRegionStmts = [];
  traverse(info.ast, (node, parent, key) => {
    if (!inRange(node)) return;
    if (parent && !inRange(parent)) {
      topRegionStmts.push(node);
    }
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
  let exitStmts = topRegionStmts;
  if (rangeIsFnNode && range.body) {
    exitStmts = range.body.type === 'BlockStatement' ? (range.body.body || []) : [];
  } else if (isAstNode(range) && (range.type === 'BlockStatement' || range.type === 'Program')) {
    exitStmts = range.body || [];
  } else if (Array.isArray(range)) {
    exitStmts = range;
  }
  cf.alwaysExits = statementsAlwaysExit(exitStmts);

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

// declarationGraph(scopeInfoOrAstOrProject, opts?) — intra-scope declaration
// dependency graph + reverse-topological strongly connected components (leaves
// first) via strictly iterative Tarjan SCC. Accepts a single AST / scopeInfo,
// a `Trace` (reusing `trace.units`), or a multi-file project input (parsed via
// the canonical `prepareSyncUnits` + `parseModule` pipeline).
function declarationGraph(scopeInfoOrAst, opts) {
  if (isMultiUnitInput(scopeInfoOrAst)) {
    const { parsed, parseErrors } = parseUnitsForAst(scopeInfoOrAst, opts);
    const byFile = Object.create(null);
    const files = [];
    for (let i = 0; i < parsed.length; i++) {
      const { unit, ast } = parsed[i];
      files.push(unit.id);
      byFile[unit.id] = declarationGraph(ast, opts);
    }
    return Object.freeze({
      files: Object.freeze(files),
      byFile: Object.freeze(byFile),
      parseErrors,
    });
  }
  const info = ensureScopeInfo(scopeInfoOrAst);
  const scopeNode = (opts && isAstNode(opts.scopeNode)) ? opts.scopeNode : info.ast;
  const targetScope = info.scopeAt(scopeNode) || info.rootScope;
  const includeParams = !!(opts && opts.includeParams);

  // Locate each declaration's owning AST node inside `scopeNode`.
  const bodyContainer = (isFunctionNode(scopeNode) && scopeNode.body && scopeNode.body.type === 'BlockStatement')
    ? scopeNode.body : scopeNode;

  const declMap = new Map(); // name -> { binding, declNode, name, kind, line, endLine, start, end }
  for (const [name, b] of targetScope.vars) {
    if (b.kind === 'param' && !includeParams) continue;
    if (b.kind === 'fn-name') continue;
    let declNode = b.fnNode || b.declarator || b.idNode;
    if (b.kind === 'function' && b.fnNode) {
      declNode = b.fnNode;
    } else if (b.idNode) {
      // Walk up to the direct child statement/declarator inside bodyContainer.
      let cur = b.idNode;
      for (let p = info.parentOf(cur); p && p !== bodyContainer && p !== scopeNode; p = info.parentOf(p)) {
        cur = p;
        if (cur.type === 'VariableDeclarator' || cur.type === 'FunctionDeclaration' || cur.type === 'ClassDeclaration') {
          break;
        }
      }
      declNode = cur;
    }
    const start = (declNode && typeof declNode.start === 'number') ? declNode.start : -1;
    const end = (declNode && typeof declNode.end === 'number') ? declNode.end : -1;
    declMap.set(name, {
      binding: b,
      declNode,
      name,
      kind: b.kind,
      line: nodeLine(declNode || b.idNode),
      endLine: nodeEndLine(declNode || b.idNode),
      start,
      end,
      depsSet: new Set(),
      selfEdge: false,
    });
  }

  // Build intra-scope edges: if a reference to declaration B lies inside A's declNode, A -> B.
  const declList = Array.from(declMap.values());
  // Sort declarations by source span start for deterministic output ordering.
  declList.sort((a, b) => (a.start !== b.start ? a.start - b.start : a.line - b.line));
  const declByNode = new Map();
  for (let i = 0; i < declList.length; i++) {
    const d = declList[i];
    if (!d.declNode) continue;
    let bucket = declByNode.get(d.declNode);
    if (!bucket) { bucket = []; declByNode.set(d.declNode, bucket); }
    bucket.push(d);
  }

  for (let i = 0; i < declList.length; i++) {
    const target = declList[i];
    const refs = target.binding.refs;
    for (let ri = 0; ri < refs.length; ri++) {
      const refNode = refs[ri].node;
      if (!refNode) continue;
      // Walk parent pointers from refNode to find which declNode owns this reference.
      let owners = null;
      for (let p = refNode; p && p !== bodyContainer && p !== scopeNode; p = info.parentOf(p)) {
        const hit = declByNode.get(p);
        if (hit) { owners = hit; break; }
      }
      if (!owners) continue;
      for (let oi = 0; oi < owners.length; oi++) {
        const owner = owners[oi];
        if (owner.name === target.name) {
          owner.selfEdge = true;
        } else {
          owner.depsSet.add(target.name);
        }
      }
    }
  }

  // Strictly iterative Tarjan SCC (emits leaves first — reverse topological order).
  const names = declList.map(d => d.name).sort();
  const edges = new Map();
  for (let i = 0; i < names.length; i++) {
    const d = declMap.get(names[i]);
    edges.set(names[i], Object.freeze(Array.from(d.depsSet).sort()));
  }

  let nextIdx = 0;
  const indexMap = new Map();
  const lowMap = new Map();
  const onStack = new Set();
  const tarjanStack = [];
  const rawSccs = [];

  for (let ni = 0; ni < names.length; ni++) {
    const startName = names[ni];
    if (indexMap.has(startName)) continue;
    const callStack = [{ node: startName, edgeIdx: 0 }];
    indexMap.set(startName, nextIdx);
    lowMap.set(startName, nextIdx);
    nextIdx++;
    tarjanStack.push(startName);
    onStack.add(startName);

    while (callStack.length > 0) {
      const top = callStack[callStack.length - 1];
      const v = top.node;
      const neighbors = edges.get(v) || [];
      if (top.edgeIdx < neighbors.length) {
        const w = neighbors[top.edgeIdx++];
        if (!indexMap.has(w)) {
          indexMap.set(w, nextIdx);
          lowMap.set(w, nextIdx);
          nextIdx++;
          tarjanStack.push(w);
          onStack.add(w);
          callStack.push({ node: w, edgeIdx: 0 });
        } else if (onStack.has(w)) {
          const lv = lowMap.get(v);
          const iw = indexMap.get(w);
          if (iw < lv) lowMap.set(v, iw);
        }
      } else {
        if (lowMap.get(v) === indexMap.get(v)) {
          const members = [];
          for (;;) {
            const w = tarjanStack.pop();
            onStack.delete(w);
            members.push(w);
            if (w === v) break;
          }
          members.sort();
          rawSccs.push(members);
        }
        callStack.pop();
        if (callStack.length > 0) {
          const parent = callStack[callStack.length - 1].node;
          const lp = lowMap.get(parent);
          const lv = lowMap.get(v);
          if (lv < lp) lowMap.set(parent, lv);
        }
      }
    }
  }

  const sccIndexOf = new Map();
  for (let si = 0; si < rawSccs.length; si++) {
    for (let mi = 0; mi < rawSccs[si].length; mi++) {
      sccIndexOf.set(rawSccs[si][mi], si);
    }
  }

  const sccs = rawSccs.map((members, index) => {
    const depIdxSet = new Set();
    let isCycle = members.length > 1;
    for (let mi = 0; mi < members.length; mi++) {
      const d = declMap.get(members[mi]);
      if (d.selfEdge) isCycle = true;
      for (const dep of d.depsSet) {
        const di = sccIndexOf.get(dep);
        if (di !== undefined && di !== index) depIdxSet.add(di);
      }
    }
    return Object.freeze({
      index,
      members: Object.freeze(members),
      isCycle,
      deps: Object.freeze(Array.from(depIdxSet).sort((a, b) => a - b)),
    });
  });

  const declarations = declList.map(d => Object.freeze({
    name: d.name,
    kind: d.kind,
    line: d.line,
    endLine: d.endLine,
    start: d.start,
    end: d.end,
    deps: edges.get(d.name),
    sccIndex: sccIndexOf.get(d.name),
  }));

  return Object.freeze({
    declarations: Object.freeze(declarations),
    edges,
    sccs: Object.freeze(sccs),
  });
}

function isBindingDestructuredParam(info, b) {
  if (b.kind !== 'param' || !b.idNode) return false;
  for (let p = info.parentOf(b.idNode); p && p !== b.paramOf; p = info.parentOf(p)) {
    if (p.type === 'ObjectPattern' || p.type === 'ArrayPattern') return true;
  }
  return false;
}

// findUnusedBindings(scopeInfoOrAstOrProject, opts?) — lexical bindings with
// zero references. Accepts a single AST / scopeInfo, a `Trace` (reusing
// `trace.units`), or a multi-file project input (parsed via `prepareSyncUnits`).
function findUnusedBindings(scopeInfoOrAst, opts) {
  if (isMultiUnitInput(scopeInfoOrAst)) {
    const { parsed, parseErrors } = parseUnitsForAst(scopeInfoOrAst, opts);
    const byFile = Object.create(null);
    const files = [];
    const unused = [];
    for (let i = 0; i < parsed.length; i++) {
      const { unit, ast } = parsed[i];
      const list = findUnusedBindings(ast, opts);
      files.push(unit.id);
      byFile[unit.id] = list;
      for (let j = 0; j < list.length; j++) {
        unused.push(Object.freeze(Object.assign({}, list[j], {
          file: unit.file,
          unitId: unit.id,
        })));
      }
    }
    return Object.freeze({
      files: Object.freeze(files),
      byFile: Object.freeze(byFile),
      unused: Object.freeze(unused),
      parseErrors,
    });
  }
  const info = ensureScopeInfo(scopeInfoOrAst);
  const inRange = (opts && opts.range) ? makeRangeMatcher(opts.range) : null;
  const kindFilter = (opts && Array.isArray(opts.kinds)) ? new Set(opts.kinds) : null;
  const includeParams = (opts && opts.includeParams !== undefined) ? !!opts.includeParams : true;
  const includeDestructuredParams = (opts && opts.includeDestructuredParams !== undefined)
    ? !!opts.includeDestructuredParams : includeParams;
  const out = [];
  for (let i = 0; i < info.bindings.length; i++) {
    const b = info.bindings[i];
    if (b.refs.length > 0) continue;
    if (inRange && !inRange(b.idNode)) continue;
    if (kindFilter && !kindFilter.has(b.kind)) continue;
    const isDestructuredParam = isBindingDestructuredParam(info, b);
    if (b.kind === 'param') {
      if (isDestructuredParam && !includeDestructuredParams) continue;
      if (!isDestructuredParam && !includeParams) continue;
    }
    out.push(Object.freeze({
      name: b.name,
      kind: b.kind,
      line: nodeLine(b.idNode),
      col: (b.idNode && b.idNode.loc && b.idNode.loc.start) ? b.idNode.loc.start.column : 0,
      start: (b.idNode && typeof b.idNode.start === 'number') ? b.idNode.start : -1,
      end: (b.idNode && typeof b.idNode.end === 'number') ? b.idNode.end : -1,
      isParam: b.kind === 'param',
      isDestructuredParam,
      scopeType: b.scope ? b.scope.type : 'function',
    }));
  }
  out.sort((a, b) => (a.line !== b.line ? a.line - b.line : (a.name < b.name ? -1 : (a.name > b.name ? 1 : 0))));
  return Object.freeze(out);
}

function staticPatternPropName(propNode) {
  if (!propNode || propNode.type !== 'Property' || !propNode.key) return null;
  if (!propNode.computed && propNode.key.type === 'Identifier') return propNode.key.name;
  if (propNode.key.type === 'Literal') {
    const v = propNode.key.value;
    if (typeof v === 'string' || typeof v === 'number') return String(v);
  }
  return null;
}

// Compute the sound lexical alias closure of `targetName` inside `info`:
//   1. `const alias = target` / `let alias; alias = target` where every write
//      to `alias` is an identifier resolving to `target` or an existing alias.
//   2. Local helper calls `fn(target)` where `fn` has a single local definition,
//      never escapes (every reference to `fn` is a direct call), and every call
//      passes `target`/alias in parameter slot `i` (with no non-alias writes to
//      that parameter).
function computeTargetAliasBindings(info, targetName, includeUnresolved) {
  const targetBindings = new Set();
  const declBindingById = new Map();
  for (let i = 0; i < info.bindings.length; i++) {
    const b = info.bindings[i];
    if (b.idNode) declBindingById.set(b.idNode, b);
    if (b.name === targetName) targetBindings.add(b);
  }

  const resolveDecl = (idNode) => {
    if (!idNode || idNode.type !== 'Identifier') return null;
    return declBindingById.get(idNode) || info.lookupFrom(idNode, idNode.name) || null;
  };

  const isTargetRef = (idNode) => {
    if (!idNode || idNode.type !== 'Identifier') return false;
    const b = info.resolve(idNode);
    if (b === undefined) return false;
    if (b === null) return includeUnresolved && idNode.name === targetName;
    return targetBindings.has(b);
  };

  const bindingWrites = new Map();
  const addWrite = (b, entry) => {
    if (!b) return;
    let list = bindingWrites.get(b);
    if (!list) {
      list = [];
      bindingWrites.set(b, list);
    }
    list.push(entry);
  };

  const fnDefsByBinding = new Map();
  const addFnDef = (b, fnNode) => {
    if (!b || !fnNode) return;
    let list = fnDefsByBinding.get(b);
    if (!list) {
      list = [];
      fnDefsByBinding.set(b, list);
    }
    list.push(fnNode);
  };

  const callsByCalleeBinding = new Map();

  traverse(info.ast, (node) => {
    if (node.type === 'FunctionDeclaration' && node.id) {
      const b = resolveDecl(node.id);
      if (b) addFnDef(b, node);
      return;
    }
    if (node.type === 'VariableDeclarator' && node.id) {
      if (node.id.type === 'Identifier') {
        const b = resolveDecl(node.id);
        if (b && node.init) {
          if (node.init.type === 'Identifier') {
            addWrite(b, { kind: 'id', idNode: node.init });
          } else {
            addWrite(b, { kind: 'other' });
            if (isFunctionNode(node.init) && isSingleAssignment(b)) {
              addFnDef(b, node.init);
            }
          }
        }
      } else {
        const ids = collectPatternIdentifiers(node.id, []);
        for (let i = 0; i < ids.length; i++) {
          const b = resolveDecl(ids[i]);
          if (b) addWrite(b, { kind: 'other' });
        }
      }
      return;
    }
    if (node.type === 'AssignmentExpression' && node.left) {
      if (node.left.type === 'Identifier') {
        const b = info.resolve(node.left);
        if (b) {
          if (node.operator === '=' && node.right && node.right.type === 'Identifier') {
            addWrite(b, { kind: 'id', idNode: node.right });
          } else {
            addWrite(b, { kind: 'other' });
          }
        }
      } else if (node.left.type !== 'MemberExpression') {
        const ids = collectPatternIdentifiers(node.left, []);
        for (let i = 0; i < ids.length; i++) {
          const b = info.resolve(ids[i]);
          if (b) addWrite(b, { kind: 'other' });
        }
      }
      return;
    }
    if (node.type === 'UpdateExpression' && node.argument && node.argument.type === 'Identifier') {
      const b = info.resolve(node.argument);
      if (b) addWrite(b, { kind: 'other' });
      return;
    }
    if ((node.type === 'ForInStatement' || node.type === 'ForOfStatement') && node.left) {
      if (node.left.type === 'Identifier') {
        const b = info.resolve(node.left);
        if (b) addWrite(b, { kind: 'other' });
      }
      return;
    }
    if (node.type === 'CallExpression' && node.callee && node.callee.type === 'Identifier') {
      const cb = info.resolve(node.callee);
      if (cb) {
        let list = callsByCalleeBinding.get(cb);
        if (!list) {
          list = [];
          callsByCalleeBinding.set(cb, list);
        }
        list.push(node);
      }
    }
  });

  const allWritesAreAliases = (b) => {
    const writes = bindingWrites.get(b);
    if (!writes || writes.length === 0) return false;
    for (let i = 0; i < writes.length; i++) {
      if (writes[i].kind !== 'id' || !isTargetRef(writes[i].idNode)) return false;
    }
    return true;
  };

  const hasNonAliasWrite = (b) => {
    const writes = bindingWrites.get(b);
    if (!writes) return false;
    for (let i = 0; i < writes.length; i++) {
      if (writes[i].kind !== 'id' || !isTargetRef(writes[i].idNode)) return true;
    }
    return false;
  };

  let changed = true;
  while (changed) {
    changed = false;
    for (const [b] of bindingWrites) {
      if (targetBindings.has(b)) continue;
      if (b.kind === 'param' || b.kind === 'catch' || b.kind === 'import' || b.kind === 'function' || b.kind === 'class') {
        continue;
      }
      if (allWritesAreAliases(b)) {
        targetBindings.add(b);
        changed = true;
      }
    }
    for (const [fnBinding, fnNodes] of fnDefsByBinding) {
      if (fnNodes.length !== 1) continue;
      const calls = callsByCalleeBinding.get(fnBinding);
      if (!calls || calls.length === 0) continue;
      if (fnBinding.refs.length !== calls.length) continue;
      const fnNode = fnNodes[0];
      const params = fnNode.params || [];
      for (let pi = 0; pi < params.length; pi++) {
        const p = params[pi];
        if (!p || p.type === 'RestElement') break;
        const pId = p.type === 'Identifier'
          ? p
          : (p.type === 'AssignmentPattern' && p.left && p.left.type === 'Identifier' ? p.left : null);
        if (!pId) continue;
        const pb = resolveDecl(pId);
        if (!pb || targetBindings.has(pb)) continue;
        if (hasNonAliasWrite(pb)) continue;
        let allCallsMatch = true;
        for (let ci = 0; ci < calls.length; ci++) {
          const args = calls[ci].arguments || [];
          if (pi >= args.length || !args[pi] || args[pi].type !== 'Identifier' || !isTargetRef(args[pi])) {
            allCallsMatch = false;
            break;
          }
        }
        if (allCallsMatch) {
          targetBindings.add(pb);
          changed = true;
        }
      }
    }
  }

  return targetBindings;
}

// findPropertyAccesses(scopeInfoOrAstOrProject, targetName, opts?) — scope-aware
// audit of every static property read, write, delete, direct call, method call,
// and destructuring read (`target.prop`, `target['prop']`, `const { prop } = target`)
// on bindings named `targetName` (and their sound lexical aliases unless
// `opts.followAliases === false`). Accepts a single AST / scopeInfo, a `Trace`
// (reusing `trace.units`), or a multi-file project input (`{ [file]: source }`).
function findPropertyAccesses(scopeInfoOrAst, targetName, opts) {
  if (typeof targetName !== 'string' || targetName.length === 0) {
    throw new TypeError('jsanalyze.ast.findPropertyAccesses: targetName must be a non-empty string');
  }
  if (isMultiUnitInput(scopeInfoOrAst)) {
    const { parsed, parseErrors } = parseUnitsForAst(scopeInfoOrAst, opts);
    const byFile = Object.create(null);
    const files = [];
    const mergedByProp = new Map();
    const allAliases = new Set();

    const getMerged = (prop) => {
      let e = mergedByProp.get(prop);
      if (!e) {
        e = { prop, reads: 0, writes: 0, deletes: 0, calls: 0, methodCalls: new Set(), sites: [] };
        mergedByProp.set(prop, e);
      }
      return e;
    };

    for (let i = 0; i < parsed.length; i++) {
      const { unit, ast } = parsed[i];
      const res = findPropertyAccesses(ast, targetName, opts);
      files.push(unit.id);
      byFile[unit.id] = res;
      for (let ai = 0; ai < res.aliases.length; ai++) allAliases.add(res.aliases[ai]);
      for (const [prop, entry] of res.properties) {
        const m = getMerged(prop);
        m.reads += entry.reads;
        m.writes += entry.writes;
        m.deletes += entry.deletes;
        m.calls += entry.calls;
        for (let mi = 0; mi < entry.methodCalls.length; mi++) m.methodCalls.add(entry.methodCalls[mi]);
        for (let si = 0; si < entry.sites.length; si++) {
          m.sites.push(Object.freeze(Object.assign({}, entry.sites[si], {
            file: unit.file,
            unitId: unit.id,
          })));
        }
      }
    }

    const summary = [];
    const properties = new Map();
    const sortedKeys = Array.from(mergedByProp.keys()).sort();
    for (let i = 0; i < sortedKeys.length; i++) {
      const k = sortedKeys[i];
      const e = mergedByProp.get(k);
      const frozenMethods = Object.freeze(Array.from(e.methodCalls).sort());
      properties.set(k, Object.freeze({
        prop: e.prop,
        reads: e.reads,
        writes: e.writes,
        deletes: e.deletes,
        calls: e.calls,
        methodCalls: frozenMethods,
        sites: Object.freeze(e.sites),
      }));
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
      files: Object.freeze(files),
      aliases: Object.freeze(Array.from(allAliases).sort()),
      byFile: Object.freeze(byFile),
      properties,
      summary: Object.freeze(summary),
      parseErrors,
    });
  }

  const info = ensureScopeInfo(scopeInfoOrAst);
  const inRange = (opts && opts.range) ? makeRangeMatcher(opts.range) : null;
  const prefix = (opts && typeof opts.prefix === 'string') ? opts.prefix : null;
  const includeUnresolved = !!(opts && opts.includeUnresolved);
  const followAliases = !(opts && opts.followAliases === false);
  const byProp = new Map();
  const aliasBindings = followAliases
    ? computeTargetAliasBindings(info, targetName, includeUnresolved)
    : null;
  const usedAliases = new Set();

  const getEntry = (prop) => {
    let e = byProp.get(prop);
    if (!e) {
      e = { prop, reads: 0, writes: 0, deletes: 0, calls: 0, methodCalls: new Set(), sites: [] };
      byProp.set(prop, e);
    }
    return e;
  };

  const matchesTargetId = (idNode) => {
    if (!idNode || idNode.type !== 'Identifier') return false;
    const binding = info.resolve(idNode);
    if (binding === undefined) return false;
    if (binding === null) {
      return includeUnresolved && idNode.name === targetName;
    }
    if (aliasBindings) {
      if (!aliasBindings.has(binding)) return false;
      if (idNode.name !== targetName) usedAliases.add(idNode.name);
      return true;
    }
    return idNode.name === targetName;
  };

  const recordObjectPatternReads = (patternNode, targetIdNode) => {
    if (!patternNode || (patternNode.type !== 'ObjectPattern' && patternNode.type !== 'ObjectExpression')) return;
    const aliasName = (targetIdNode && targetIdNode.name !== targetName) ? targetIdNode.name : null;
    const props = patternNode.properties || [];
    for (let i = 0; i < props.length; i++) {
      const propNode = props[i];
      const prop = staticPatternPropName(propNode);
      if (prop === null) continue;
      if (prefix && !prop.startsWith(prefix)) continue;
      const e = getEntry(prop);
      e.reads++;
      const site = {
        kind: 'destructure-read',
        line: nodeLine(propNode),
        start: typeof propNode.start === 'number' ? propNode.start : -1,
        end: typeof propNode.end === 'number' ? propNode.end : -1,
      };
      if (aliasName) site.alias = aliasName;
      e.sites.push(Object.freeze(site));
    }
  };

  traverse(info.ast, (node, parent, key) => {
    if (inRange && !inRange(node)) return;
    if (node.type === 'VariableDeclarator' && node.id && node.id.type === 'ObjectPattern' &&
        matchesTargetId(node.init)) {
      recordObjectPatternReads(node.id, node.init);
      return;
    }
    if (node.type === 'AssignmentExpression' && node.operator === '=' &&
        node.left && (node.left.type === 'ObjectPattern' || node.left.type === 'ObjectExpression') &&
        matchesTargetId(node.right)) {
      recordObjectPatternReads(node.left, node.right);
      return;
    }
    if (node.type !== 'MemberExpression') return;
    if (!matchesTargetId(node.object)) return;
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
    const site = {
      kind: accessKind,
      line: nodeLine(node),
      start: typeof node.start === 'number' ? node.start : -1,
      end: typeof node.end === 'number' ? node.end : -1,
    };
    if (node.object.name !== targetName) site.alias = node.object.name;
    e.sites.push(Object.freeze(site));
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
    aliases: Object.freeze(Array.from(usedAliases).sort()),
    properties,
    summary: Object.freeze(summary),
  });
}

module.exports = Object.freeze({
  isAstNode,
  childKeys,
  traverse,
  isFunctionNode,
  collectPatternIdentifiers,
  hasUseStrictDirective,
  registerTraceAst,
  parseAndAnalyze,
  analyzeScopes,
  isSingleAssignment,
  usesFunctionContext,
  isPureExpr,
  memberName,
  analyzeRegion,
  freeVariables,
  declarationGraph,
  findUnusedBindings,
  findPropertyAccesses,
  prepareUnits: prepareSyncUnits,
  scanModuleSpecifiers,
  resolveModulePath,
});
