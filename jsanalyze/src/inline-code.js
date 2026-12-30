// inline-code.js — code that is written as a string LITERAL is code.
//
// `eval("el.innerHTML = h")`, `setTimeout("tick()", 100)` and
// `new Function("h", "el.innerHTML = h")` run source text the analyser
// can read: it is right there in the program. `inlineLiteralCode` runs
// on the parsed ASTs before lowering and puts that code next to the
// call that runs it, so the IR and the engine see ordinary statements
// and functions:
//
//   eval("S1; S2");              →  { eval("S1; S2"); S1; S2 }
//   x = eval("S1; E");           →  x = (eval("S1; E"), (() => { S1; return E; })())
//   setTimeout("S", n)           →  setTimeout((queueMicrotask(function () { S }), "S"), n)
//   new Function("a", "b", "S")  →  (new Function("a", "b", "S"), function (a, b) { S })
//   Function("a,b", "S")         →  (Function("a,b", "S"), function (a, b) { S })
//
// `window.eval(…)` / `self.…` / `globalThis.…` spellings, and
// `setInterval`, are covered the same way.
//
// The ORIGINAL CALL STAYS, with its original arguments and location:
// it is how consumers learn that the page evaluates strings (a CSP
// needs `'unsafe-eval'`; a converter rewrites the call), and for the
// engine it is inert — an evaluator applied to an untainted constant.
// The code beside it is what makes the string's effects visible. A
// timer's code is handed to `queueMicrotask` so that it is analysed as
// the asynchronous callback it is, not as part of the current job.
//
// Every inlined node takes the source location of the call it came
// from, so a finding inside the string points at that call.
//
// Scope: a direct `eval` reads and writes the variables around it, and
// the block / arrow forms above do exactly that. Timer strings and
// `Function` bodies run in GLOBAL scope; the function expressions they
// become are closures of the place they are written in, so a body that
// names a variable which is local at that place resolves to the local
// where the real code would see the global of that name.
//
// What is NOT inlined — a string that is computed, concatenated or
// reaches the evaluator through an alias (`var e = eval; e(s)`), and a
// literal that does not parse — stays a bare call. The engine raises
// `code-from-data` there: code runs that it did not analyse. The set
// of call sites that WERE inlined is returned so it can tell the two
// apart.

'use strict';

const { tryParse } = require('./parse.js');
const { childKeys } = require('./ast-keys.js');

const GLOBAL_OBJECT_NAMES = new Set(['window', 'self', 'globalThis']);
const TIMER_NAMES = new Set(['setTimeout', 'setInterval']);
const FUNCTION_TYPES = new Set(['FunctionDeclaration', 'FunctionExpression', 'ArrowFunctionExpression']);

function isNode(v) {
  return v !== null && typeof v === 'object' && typeof v.type === 'string';
}

function isModuleAst(ast) {
  if (ast && ast.sourceType === 'module') return true;
  if (ast && typeof ast._jsanalyzeFilename === 'string' && /\.mjs$/i.test(ast._jsanalyzeFilename)) return true;
  const body = (ast && ast.body) || [];
  for (let i = 0; i < body.length; i++) {
    const t = body[i] && body[i].type;
    if (t === 'ImportDeclaration' || t === 'ExportNamedDeclaration' ||
        t === 'ExportDefaultDeclaration' || t === 'ExportAllDeclaration') {
      return true;
    }
  }
  return false;
}

function hasUseStrictDirective(stmts) {
  if (!Array.isArray(stmts)) return false;
  for (let i = 0; i < stmts.length; i++) {
    const s = stmts[i];
    if (!isNode(s) || s.type !== 'ExpressionStatement') break;
    const e = s.expression;
    if (!isNode(e) || e.type !== 'Literal' || typeof e.value !== 'string') break;
    const isUnescaped = e.raw == null || e.raw === "'use strict'" || e.raw === '"use strict"';
    if (e.value === 'use strict' && isUnescaped) return true;
  }
  return false;
}

function stringLiteral(node) {
  if (!isNode(node)) return null;
  if (node.type === 'Literal' && typeof node.value === 'string') return node.value;
  if (node.type === 'TemplateLiteral' &&
      Array.isArray(node.expressions) && node.expressions.length === 0 &&
      Array.isArray(node.quasis) && node.quasis.length === 1 &&
      node.quasis[0] && node.quasis[0].value &&
      typeof node.quasis[0].value.cooked === 'string') {
    return node.quasis[0].value.cooked;
  }
  return null;
}

function patternNames(pattern, out) {
  const stack = [pattern];
  while (stack.length > 0) {
    const p = stack.pop();
    if (!isNode(p)) continue;
    switch (p.type) {
      case 'Identifier': out.add(p.name); break;
      case 'ObjectPattern':
        for (const prop of p.properties || []) {
          if (!prop) continue;
          stack.push(prop.type === 'RestElement' ? prop.argument : prop.value);
        }
        break;
      case 'ArrayPattern':
        for (const el of p.elements || []) stack.push(el);
        break;
      case 'RestElement': stack.push(p.argument); break;
      case 'AssignmentPattern': stack.push(p.left); break;
      default: break;
    }
  }
}

function collectDirectLexical(stmts, out) {
  for (let i = 0; i < stmts.length; i++) {
    const s = stmts[i];
    if (!isNode(s)) continue;
    if (s.type === 'VariableDeclaration' && s.kind !== 'var') {
      for (const d of s.declarations || []) {
        if (d) patternNames(d.id, out);
      }
    } else if ((s.type === 'ClassDeclaration' || s.type === 'FunctionDeclaration') &&
        s.id && s.id.name) {
      out.add(s.id.name);
    }
  }
}

// Collect hoisted `var`, direct `FunctionDeclaration`, and direct lexical
// declarations for one Program / Function body / StaticBlock.
function collectDeclarations(roots, vars, lexical, directFns) {
  const stack = [];
  for (let i = roots.length - 1; i >= 0; i--) stack.push({ node: roots[i], direct: true });
  while (stack.length > 0) {
    const { node, direct } = stack.pop();
    if (!isNode(node)) continue;
    if (node.type === 'FunctionDeclaration') {
      if (direct && node.id && node.id.name) directFns.add(node.id.name);
      continue;
    }
    if (FUNCTION_TYPES.has(node.type) || node.type === 'StaticBlock') continue;
    if (node.type === 'VariableDeclaration') {
      if (node.kind === 'var') {
        for (const d of node.declarations || []) {
          if (d) patternNames(d.id, vars);
        }
      } else if (direct) {
        for (const d of node.declarations || []) {
          if (d) patternNames(d.id, lexical);
        }
      }
      continue;
    }
    if (node.type === 'ClassDeclaration') {
      if (direct && node.id && node.id.name) lexical.add(node.id.name);
      continue;
    }
    if (node.type === 'ImportDeclaration') {
      if (direct) {
        for (const s of node.specifiers || []) {
          if (s && s.local && s.local.name) lexical.add(s.local.name);
        }
      }
      continue;
    }
    switch (node.type) {
      case 'BlockStatement':
      case 'Program': {
        const body = node.body;
        if (Array.isArray(body)) {
          for (let i = body.length - 1; i >= 0; i--) stack.push({ node: body[i], direct: false });
        }
        break;
      }
      case 'IfStatement':
        if (isNode(node.alternate)) stack.push({ node: node.alternate, direct: false });
        if (isNode(node.consequent)) stack.push({ node: node.consequent, direct: false });
        break;
      case 'ForStatement':
        if (isNode(node.body)) stack.push({ node: node.body, direct: false });
        if (isNode(node.init)) stack.push({ node: node.init, direct: false });
        break;
      case 'ForInStatement':
      case 'ForOfStatement':
        if (isNode(node.body)) stack.push({ node: node.body, direct: false });
        if (isNode(node.left)) stack.push({ node: node.left, direct: false });
        break;
      case 'WhileStatement':
      case 'DoWhileStatement':
      case 'WithStatement':
      case 'LabeledStatement':
      case 'CatchClause':
        if (isNode(node.body)) stack.push({ node: node.body, direct: false });
        break;
      case 'SwitchStatement': {
        const cases = node.cases;
        if (Array.isArray(cases)) {
          for (let i = cases.length - 1; i >= 0; i--) stack.push({ node: cases[i], direct: false });
        }
        break;
      }
      case 'SwitchCase': {
        const cons = node.consequent;
        if (Array.isArray(cons)) {
          for (let i = cons.length - 1; i >= 0; i--) stack.push({ node: cons[i], direct: false });
        }
        break;
      }
      case 'TryStatement':
        if (isNode(node.finalizer)) stack.push({ node: node.finalizer, direct: false });
        if (isNode(node.handler)) stack.push({ node: node.handler, direct: false });
        if (isNode(node.block)) stack.push({ node: node.block, direct: false });
        break;
      case 'ExportNamedDeclaration':
        if (isNode(node.declaration)) stack.push({ node: node.declaration, direct: false });
        break;
      default:
        break;
    }
  }
}

function functionScopeInfo(fn) {
  const paramNames = new Set();
  for (const p of fn.params || []) patternNames(p, paramNames);
  if (fn.type === 'FunctionExpression' && fn.id && fn.id.name) paramNames.add(fn.id.name);
  if (fn.type !== 'ArrowFunctionExpression') paramNames.add('arguments');

  const bodyNames = new Set(paramNames);
  const existingVars = new Set(paramNames);
  const body = fn.body;
  if (isNode(body)) {
    const roots = body.type === 'BlockStatement' ? (body.body || []) : [body];
    collectDeclarations(roots, existingVars, bodyNames, existingVars);
    for (const v of existingVars) bodyNames.add(v);
  }
  return { paramNames, bodyNames, existingVars };
}

const EMPTY_SET = new Set();

function ensureFnInfo(box) {
  if (box.info === null) box.info = functionScopeInfo(box.node);
  return box.info;
}

function ensureStaticInfo(box) {
  if (box.names === null) {
    const names = new Set();
    const sbVars = new Set();
    collectDeclarations(box.node.body || [], sbVars, names, sbVars);
    for (const v of sbVars) names.add(v);
    box.names = names;
    box.sbVars = sbVars;
  }
  return box;
}

function materializeScopeNames(s) {
  if (s.names !== null) return s.names;
  const box = s.box;
  let names;
  switch (s.kind) {
    case 'fn_param':
      names = ensureFnInfo(box).paramNames;
      break;
    case 'fn_body':
      names = ensureFnInfo(box).bodyNames;
      break;
    case 'static':
      names = ensureStaticInfo(box).names;
      break;
    case 'eval_wrapper':
      if (box.names === null) {
        const ns = new Set();
        if (isNode(box.node.body) && box.node.body.type === 'BlockStatement') {
          collectDirectLexical(box.node.body.body || [], ns);
        }
        box.names = ns;
      }
      names = box.names;
      break;
    case 'class':
      if (box.names === null) box.names = new Set([box.node.id.name]);
      names = box.names;
      break;
    case 'block':
      if (box.names === null) {
        const ns = new Set();
        collectDirectLexical(box.node.body || [], ns);
        box.names = ns;
      }
      names = box.names;
      break;
    case 'switch':
      if (box.names === null) {
        const ns = new Set();
        for (const c of box.node.cases || []) {
          if (c && Array.isArray(c.consequent)) collectDirectLexical(c.consequent, ns);
        }
        box.names = ns;
      }
      names = box.names;
      break;
    case 'for':
      if (box.names === null) {
        const ns = new Set();
        for (const d of box.node.init.declarations || []) if (d) patternNames(d.id, ns);
        box.names = ns;
      }
      names = box.names;
      break;
    case 'forin':
      if (box.names === null) {
        const ns = new Set();
        for (const d of box.node.left.declarations || []) if (d) patternNames(d.id, ns);
        box.names = ns;
      }
      names = box.names;
      break;
    case 'catch':
      if (box.names === null) {
        const ns = new Set();
        patternNames(box.node.param, ns);
        box.names = ns;
      }
      names = box.names;
      break;
    default:
      names = EMPTY_SET;
      break;
  }
  s.names = names;
  return names;
}

function getVarHostExisting(varHost) {
  if (varHost.existing !== null) return varHost.existing;
  if (varHost.fnBox) {
    varHost.existing = ensureFnInfo(varHost.fnBox).existingVars;
  } else if (varHost.staticBox) {
    varHost.existing = ensureStaticInfo(varHost.staticBox).sbVars;
  } else {
    varHost.existing = new Set();
  }
  return varHost.existing;
}

function isShadowed(scope, name) {
  for (let s = scope; s; s = s.parent) {
    const names = s.names !== null ? s.names : materializeScopeNames(s);
    if (names.has(name)) return true;
  }
  return false;
}

function syntacticInlineCalleeName(callee) {
  if (!isNode(callee)) return null;
  if (callee.type === 'Identifier') {
    return INLINE_CALLEE_NAMES.has(callee.name) ? callee.name : null;
  }
  if (callee.type === 'MemberExpression' && isNode(callee.object) &&
      callee.object.type === 'Identifier' && GLOBAL_OBJECT_NAMES.has(callee.object.name)) {
    const prop = !callee.computed
      ? (isNode(callee.property) && callee.property.type === 'Identifier' ? callee.property.name : null)
      : stringLiteral(callee.property);
    return (prop !== null && INLINE_CALLEE_NAMES.has(prop)) ? prop : null;
  }
  return null;
}

// The global function a callee expression names: `eval`,
// `window.eval`, `globalThis["setTimeout"]` → `{ name, indirect }`; else null.
// Respects local/top-level shadowing of bare names and global object receivers.
function globalCalleeInfo(callee, scope) {
  if (!isNode(callee)) return null;
  if (callee.type === 'Identifier') {
    if (!INLINE_CALLEE_NAMES.has(callee.name)) return null;
    if (isShadowed(scope, callee.name)) return null;
    return { name: callee.name, indirect: false };
  }
  if (callee.type === 'MemberExpression' && isNode(callee.object) &&
      callee.object.type === 'Identifier' && GLOBAL_OBJECT_NAMES.has(callee.object.name)) {
    let prop = null;
    if (!callee.computed && isNode(callee.property) && callee.property.type === 'Identifier') {
      prop = callee.property.name;
    } else if (callee.computed) {
      prop = stringLiteral(callee.property);
    }
    if (prop === null || !INLINE_CALLEE_NAMES.has(prop)) return null;
    if (isShadowed(scope, callee.object.name)) return null;
    return { name: prop, indirect: true };
  }
  return null;
}

function located(node, at) {
  node.loc = at.loc;
  node.start = at.start;
  node.end = at.end;
  return node;
}

function relocate(nodes, at) {
  const stack = nodes.slice();
  while (stack.length > 0) {
    const n = stack.pop();
    if (!isNode(n)) continue;
    located(n, at);
    const keys = childKeys(n);
    for (let ki = 0; ki < keys.length; ki++) {
      const v = n[keys[ki]];
      if (Array.isArray(v)) { for (let i = 0; i < v.length; i++) stack.push(v[i]); }
      else if (isNode(v)) stack.push(v);
    }
  }
  return nodes;
}

function sequence(expressions, at) {
  return located({ type: 'SequenceExpression', expressions }, at);
}

function functionFromBody(params, body, at) {
  return located({
    type: 'FunctionExpression',
    id: null,
    params,
    body: located({ type: 'BlockStatement', body }, at),
    async: false,
    generator: false,
  }, at);
}

// Check whether `roots` (statements or expressions) contain any free
// identifier reference that is shadowed by `localScope`, or (when
// `checkContext` is true) top-level `this`/`arguments`/`super`/`new.target`
// or top-level `var`/`function` declarations that would mis-scope when
// indirect `window.eval` is inlined inside a local function.
function hasGlobalEvalScopeConflict(roots, localScope, extraBound, opts) {
  const checkTopVars = !!(opts && opts.checkTopVars);
  const checkThisArgs = !!(opts && opts.checkThisArgs);
  const checkSuperMeta = !!(opts && opts.checkSuperMeta);

  const rootBound = new Set(extraBound || []);
  const rootVars = new Set();
  const rootFns = new Set();
  collectDeclarations(roots, rootVars, rootBound, rootFns);
  if (checkTopVars && (rootVars.size > 0 || rootFns.size > 0)) return true;
  for (const n of rootVars) rootBound.add(n);
  for (const n of rootFns) rootBound.add(n);

  const topBound = rootBound.size > 0 ? { names: rootBound, parent: null } : null;
  const stack = [];
  for (let i = roots.length - 1; i >= 0; i--) {
    if (isNode(roots[i])) {
      stack.push({ node: roots[i], bound: topBound, inNestedNonArrow: false });
    }
  }

  while (stack.length > 0) {
    const { node, bound, inNestedNonArrow } = stack.pop();
    if (!isNode(node)) continue;

    if (node.type === 'ThisExpression') {
      if (checkThisArgs && !inNestedNonArrow) return true;
      continue;
    }
    if (node.type === 'Super' || node.type === 'MetaProperty') {
      if (checkSuperMeta && !inNestedNonArrow) return true;
      continue;
    }
    if (node.type === 'Identifier') {
      if (checkThisArgs && !inNestedNonArrow && node.name === 'arguments' && !isShadowed(bound, 'arguments')) {
        return true;
      }
      if (localScope !== null && !isShadowed(bound, node.name) && isShadowed(localScope, node.name)) {
        return true;
      }
      continue;
    }

    let childBound = bound;
    let childNonArrow = inNestedNonArrow;
    if (FUNCTION_TYPES.has(node.type)) {
      const info = functionScopeInfo(node);
      childBound = { names: info.bodyNames, parent: bound };
      if (node.type !== 'ArrowFunctionExpression') childNonArrow = true;
      // Walk params (default expressions) and body under childBound.
      const paramBound = { names: info.paramNames, parent: bound };
      for (const p of node.params || []) {
        pushPatternExprs(p, paramBound, childNonArrow, stack);
      }
      if (isNode(node.body)) stack.push({ node: node.body, bound: childBound, inNestedNonArrow: childNonArrow });
      continue;
    }
    if (node.type === 'ClassExpression' || node.type === 'ClassDeclaration') {
      if (node.type === 'ClassExpression' && node.id && node.id.name) {
        childBound = { names: new Set([node.id.name]), parent: bound };
      }
      if (isNode(node.superClass)) stack.push({ node: node.superClass, bound: childBound, inNestedNonArrow });
      if (isNode(node.body)) stack.push({ node: node.body, bound: childBound, inNestedNonArrow });
      continue;
    }
    if (node.type === 'StaticBlock') {
      const names = new Set();
      collectDeclarations(node.body || [], names, names, names);
      const sbBound = names.size > 0 ? { names, parent: bound } : bound;
      for (let i = (node.body || []).length - 1; i >= 0; i--) {
        stack.push({ node: node.body[i], bound: sbBound, inNestedNonArrow: true });
      }
      continue;
    }
    if (node.type === 'PropertyDefinition') {
      if (node.computed && isNode(node.key)) stack.push({ node: node.key, bound, inNestedNonArrow });
      if (isNode(node.value)) stack.push({ node: node.value, bound, inNestedNonArrow: true });
      continue;
    }
    if (node.type === 'MethodDefinition') {
      if (node.computed && isNode(node.key)) stack.push({ node: node.key, bound, inNestedNonArrow });
      if (isNode(node.value)) stack.push({ node: node.value, bound, inNestedNonArrow });
      continue;
    }
    if (node.type === 'BlockStatement') {
      const names = new Set();
      collectDirectLexical(node.body || [], names);
      if (names.size > 0) childBound = { names, parent: bound };
    } else if (node.type === 'SwitchStatement') {
      const names = new Set();
      for (const c of node.cases || []) {
        if (c && Array.isArray(c.consequent)) collectDirectLexical(c.consequent, names);
      }
      if (names.size > 0) childBound = { names, parent: bound };
    } else if (node.type === 'ForStatement') {
      if (isNode(node.init) && node.init.type === 'VariableDeclaration' && node.init.kind !== 'var') {
        const names = new Set();
        for (const d of node.init.declarations || []) if (d) patternNames(d.id, names);
        if (names.size > 0) childBound = { names, parent: bound };
      }
    } else if (node.type === 'ForInStatement' || node.type === 'ForOfStatement') {
      if (isNode(node.left) && node.left.type === 'VariableDeclaration' && node.left.kind !== 'var') {
        const names = new Set();
        for (const d of node.left.declarations || []) if (d) patternNames(d.id, names);
        if (names.size > 0) childBound = { names, parent: bound };
      }
    } else if (node.type === 'CatchClause') {
      if (isNode(node.param)) {
        const names = new Set();
        patternNames(node.param, names);
        if (names.size > 0) childBound = { names, parent: bound };
        pushPatternExprs(node.param, childBound, inNestedNonArrow, stack);
      }
      if (isNode(node.body)) stack.push({ node: node.body, bound: childBound, inNestedNonArrow });
      continue;
    } else if (node.type === 'VariableDeclarator') {
      pushPatternExprs(node.id, bound, inNestedNonArrow, stack);
      if (isNode(node.init)) stack.push({ node: node.init, bound, inNestedNonArrow });
      continue;
    } else if (node.type === 'MemberExpression') {
      if (isNode(node.object)) stack.push({ node: node.object, bound, inNestedNonArrow });
      if (node.computed && isNode(node.property)) stack.push({ node: node.property, bound, inNestedNonArrow });
      continue;
    } else if (node.type === 'Property') {
      if (node.computed && isNode(node.key)) stack.push({ node: node.key, bound, inNestedNonArrow });
      if (isNode(node.value)) stack.push({ node: node.value, bound, inNestedNonArrow });
      continue;
    } else if (node.type === 'LabeledStatement') {
      if (isNode(node.body)) stack.push({ node: node.body, bound, inNestedNonArrow });
      continue;
    } else if (node.type === 'BreakStatement' || node.type === 'ContinueStatement') {
      continue;
    } else if (node.type === 'ImportDeclaration') {
      continue;
    } else if (node.type === 'ExportNamedDeclaration') {
      if (isNode(node.declaration)) stack.push({ node: node.declaration, bound, inNestedNonArrow });
      continue;
    }

    const keys = childKeys(node);
    for (let ki = 0; ki < keys.length; ki++) {
      const v = node[keys[ki]];
      if (Array.isArray(v)) {
        for (let i = v.length - 1; i >= 0; i--) {
          if (isNode(v[i])) stack.push({ node: v[i], bound: childBound, inNestedNonArrow: childNonArrow });
        }
      } else if (isNode(v)) {
        stack.push({ node: v, bound: childBound, inNestedNonArrow: childNonArrow });
      }
    }
  }
  return false;
}

// Push only expression sub-nodes of a binding pattern (defaults & computed keys)
// onto `stack`, skipping the bound identifier targets themselves.
function pushPatternExprs(pattern, bound, inNestedNonArrow, outStack) {
  const pstack = [pattern];
  while (pstack.length > 0) {
    const p = pstack.pop();
    if (!isNode(p)) continue;
    switch (p.type) {
      case 'Identifier': break;
      case 'AssignmentPattern':
        if (isNode(p.right)) outStack.push({ node: p.right, bound, inNestedNonArrow });
        pstack.push(p.left);
        break;
      case 'RestElement':
        pstack.push(p.argument);
        break;
      case 'ArrayPattern':
        for (const el of p.elements || []) if (el) pstack.push(el);
        break;
      case 'ObjectPattern':
        for (const prop of p.properties || []) {
          if (!prop) continue;
          if (prop.type === 'RestElement') {
            pstack.push(prop.argument);
          } else {
            if (prop.computed && isNode(prop.key)) {
              outStack.push({ node: prop.key, bound, inNestedNonArrow });
            }
            pstack.push(prop.value);
          }
        }
        break;
      default:
        break;
    }
  }
}

// Hoist `var` and direct `FunctionDeclaration` bindings from an expression-
// position `eval` into the enclosing `varHost` (Program / function / static
// block) so they are visible in the enclosing scope instead of being trapped
// inside the arrow IIFE. Returns the rewritten statement list and whether the
// original last statement was an ExpressionStatement.
function hoistVarsFromEval(stmts, varHost, at) {
  const hoistedNames = new Set();
  const varDecls = new Set();
  const fnDecls = new Set();
  collectDeclarations(stmts, varDecls, new Set(), fnDecls);
  for (const n of varDecls) hoistedNames.add(n);
  for (const n of fnDecls) hoistedNames.add(n);

  const origLastIsExpr = stmts.length > 0 && isNode(stmts[stmts.length - 1]) &&
    stmts[stmts.length - 1].type === 'ExpressionStatement';

  if (hoistedNames.size === 0 || !varHost) {
    return { body: stmts.slice(), origLastIsExpr };
  }

  // Hoist direct top-level FunctionDeclarations to assignments at top of body,
  // and replace `var` declarations inside `stmts` (outside nested functions /
  // static blocks) with assignments to the hoisted bindings.
  const hoistedFnAssigns = [];
  const body = [];
  for (let i = 0; i < stmts.length; i++) {
    const s = stmts[i];
    if (isNode(s) && s.type === 'FunctionDeclaration' && s.id && s.id.name) {
      const fnExpr = located({
        type: 'FunctionExpression',
        id: s.id,
        params: s.params,
        body: s.body,
        async: !!s.async,
        generator: !!s.generator,
      }, s);
      hoistedFnAssigns.push(located({
        type: 'ExpressionStatement',
        expression: located({
          type: 'AssignmentExpression',
          operator: '=',
          left: located({ type: 'Identifier', name: s.id.name }, s.id),
          right: fnExpr,
        }, s),
      }, s));
    } else {
      body.push(s);
    }
  }

  const varDeclToStmt = (decl) => {
    const assigns = [];
    for (const d of decl.declarations || []) {
      if (d && d.init) {
        assigns.push(located({
          type: 'AssignmentExpression',
          operator: '=',
          left: d.id,
          right: d.init,
        }, d));
      }
    }
    if (assigns.length === 0) return located({ type: 'EmptyStatement' }, decl);
    const expr = assigns.length === 1 ? assigns[0] : sequence(assigns, decl);
    return located({ type: 'ExpressionStatement', expression: expr }, decl);
  };

  const varDeclToExpr = (decl) => {
    const assigns = [];
    for (const d of decl.declarations || []) {
      if (d && d.init) {
        assigns.push(located({
          type: 'AssignmentExpression',
          operator: '=',
          left: d.id,
          right: d.init,
        }, d));
      }
    }
    if (assigns.length === 0) return null;
    return assigns.length === 1 ? assigns[0] : sequence(assigns, decl);
  };

  // Iterative rewrite of `var` declarations within `body` (skipping nested functions/StaticBlock).
  const wstack = [];
  for (let i = 0; i < body.length; i++) {
    if (isNode(body[i]) && body[i].type === 'VariableDeclaration' && body[i].kind === 'var') {
      body[i] = varDeclToStmt(body[i]);
    }
    if (isNode(body[i])) wstack.push(body[i]);
  }
  while (wstack.length > 0) {
    const cur = wstack.pop();
    if (!isNode(cur) || FUNCTION_TYPES.has(cur.type) || cur.type === 'StaticBlock') continue;
    if (cur.type === 'ForStatement' && isNode(cur.init) &&
        cur.init.type === 'VariableDeclaration' && cur.init.kind === 'var') {
      cur.init = varDeclToExpr(cur.init);
    } else if ((cur.type === 'ForInStatement' || cur.type === 'ForOfStatement') &&
        isNode(cur.left) && cur.left.type === 'VariableDeclaration' && cur.left.kind === 'var') {
      const d = cur.left.declarations && cur.left.declarations[0];
      if (d && isNode(d.id)) {
        cur.left = d.id;
      }
    }
    const keys = childKeys(cur);
    for (let ki = 0; ki < keys.length; ki++) {
      const k = keys[ki];
      const v = cur[k];
      if (Array.isArray(v)) {
        for (let i = 0; i < v.length; i++) {
          let ch = v[i];
          if (!isNode(ch)) continue;
          if (ch.type === 'VariableDeclaration' && ch.kind === 'var') {
            ch = varDeclToStmt(ch);
            v[i] = ch;
          }
          if (childKeys(ch).length > 0) wstack.push(ch);
        }
      } else if (isNode(v)) {
        let ch = v;
        if (ch.type === 'VariableDeclaration' && ch.kind === 'var') {
          ch = varDeclToStmt(ch);
          cur[k] = ch;
        }
        if (childKeys(ch).length > 0) wstack.push(ch);
      }
    }
  }

  // Record declarations for newly-introduced var names on the enclosing varHost;
  // they are flushed onto varHost.host after the AST walk finishes so parent
  // arrays and concise arrow bodies are never mutated mid-traversal.
  const toDeclare = [];
  const existingVars = getVarHostExisting(varHost);
  for (const name of hoistedNames) {
    if (!existingVars.has(name)) {
      existingVars.add(name);
      toDeclare.push(name);
    }
  }
  if (toDeclare.length > 0) {
    const hoistedDecl = located({
      type: 'VariableDeclaration',
      kind: 'var',
      declarations: toDeclare.map(name => located({
        type: 'VariableDeclarator',
        id: located({ type: 'Identifier', name }, at),
        init: null,
      }, at)),
    }, at);
    varHost.pendingDecls.push(hoistedDecl);
    varHost.hostsToFlush.add(varHost);
  }

  return { body: hoistedFnAssigns.concat(body), origLastIsExpr };
}

// The value of `eval(lit)`: an arrow called on the spot, its last
// expression statement turned into the return value.
function evalValue(stmts, at, hoistTarget, nonInheritingStrict) {
  const { body, origLastIsExpr } = hoistTarget
    ? hoistVarsFromEval(stmts, hoistTarget, at)
    : {
      body: stmts.slice(),
      origLastIsExpr: stmts.length > 0 && isNode(stmts[stmts.length - 1]) &&
        stmts[stmts.length - 1].type === 'ExpressionStatement',
    };
  if (origLastIsExpr && body.length > 0 && body[body.length - 1].type === 'ExpressionStatement') {
    body[body.length - 1] = located({ type: 'ReturnStatement', argument: body[body.length - 1].expression }, at);
  }
  const arrow = located({
    type: 'ArrowFunctionExpression',
    id: null,
    params: [],
    body: located({ type: 'BlockStatement', body }, at),
    async: false,
    generator: false,
    expression: false,
  }, at);
  arrow._evalWrapper = true;
  if (nonInheritingStrict) arrow._nonInheritingStrict = true;
  return located({ type: 'CallExpression', callee: arrow, arguments: [], optional: false }, at);
}

// Parse `Function(p1, p2, ..., body)` using the real JS parser so empty
// param strings (`new Function("", "return 1")`) work and reserved words
// (`new Function("if", "return 1")`) or malformed parameter lists are rejected.
function parseFunctionCtor(argNodes, filename, stats) {
  if (!Array.isArray(argNodes) || argNodes.length < 1) return null;
  const texts = [];
  for (let i = 0; i < argNodes.length; i++) {
    const t = stringLiteral(argNodes[i]);
    if (t === null) return null;
    texts.push(t);
  }
  const bodySrc = texts[texts.length - 1];
  const paramSrc = texts.length > 1 ? texts.slice(0, -1).join(',') : '';

  // Validate parameter list independently first so a param string cannot
  // inject `){ ... }` to break out into the body.
  const paramAst = tryParse('(function(' + paramSrc + '\n){})', filename || '<inline>', { sourceType: 'script' });
  if (!paramAst || !Array.isArray(paramAst.body) || paramAst.body.length !== 1) return null;
  const pStmt = paramAst.body[0];
  if (!isNode(pStmt) || pStmt.type !== 'ExpressionStatement') return null;
  const pFn = pStmt.expression;
  if (!isNode(pFn) || pFn.type !== 'FunctionExpression' || !pFn.body || pFn.body.body.length !== 0) return null;

  const fullAst = tryParse('(function(' + paramSrc + '\n){\n' + bodySrc + '\n})', filename || '<inline>', { sourceType: 'script' });
  if (!fullAst || !Array.isArray(fullAst.body) || fullAst.body.length !== 1) return null;
  const fStmt = fullAst.body[0];
  if (!isNode(fStmt) || fStmt.type !== 'ExpressionStatement') return null;
  const fFn = fStmt.expression;
  if (!isNode(fFn) || fFn.type !== 'FunctionExpression' || !fFn.body || !Array.isArray(fFn.body.body)) return null;
  if ((fFn.params || []).length !== (pFn.params || []).length) return null;

  if (stats) stats.attempted++;
  return fFn;
}

// --- Failure handling ----------------------------------------------------------
//
// A code string may not parse (it would be a SyntaxError at run time
// too), or may use a construct the IR cannot lower. Neither may cost
// the analysis of the file it sits in. Parse failures are handled per
// site via `tryParse` without throwing so one unparseable literal never
// disables inlining for other valid sites. For any unexpected lowering
// failure, the driver passes `{ enabled: true, stats }` into the module
// builder, and if the build throws while `stats.attempted > 0` it rebuilds
// with `{ enabled: false }`. The sites then stay bare calls and the engine
// raises `code-from-data` at each — reported, not analysed.

// Statement nodes of `source` (of a function body when
// `asFunctionBody`), or null when it is not a statement list.
function parseStatements(source, filename, asFunctionBody, stats) {
  const text = asFunctionBody ? '(function(){' + source + '\n})' : source;
  const ast = tryParse(text, filename || '<inline>', { sourceType: 'script' });
  if (!ast || !Array.isArray(ast.body)) return null;
  if (stats) stats.attempted++;
  if (!asFunctionBody) return ast.body;
  const expr = ast.body.length === 1 && ast.body[0].type === 'ExpressionStatement' ? ast.body[0].expression : null;
  return (expr && expr.type === 'FunctionExpression' && expr.body && Array.isArray(expr.body.body))
    ? expr.body.body
    : null;
}

function siteKey(file, node) {
  return (file || '') + ':' + (node.start || 0);
}

const INLINE_CALLEE_NAMES = new Set(['eval', 'Function', 'setTimeout', 'setInterval']);

function astHasInlineCandidate(ast) {
  if (!isNode(ast)) return false;
  const stack = [ast];
  while (stack.length > 0) {
    const n = stack.pop();
    if (n.type === 'CallExpression' || n.type === 'NewExpression') {
      const args = n.arguments;
      if (!n.codeInlined && args && args.length >= 1 && stringLiteral(args[0]) !== null) {
        const c = n.callee;
        if (isNode(c)) {
          if (c.type === 'Identifier' && INLINE_CALLEE_NAMES.has(c.name)) return true;
          if (c.type === 'MemberExpression' && isNode(c.object) &&
              c.object.type === 'Identifier' && GLOBAL_OBJECT_NAMES.has(c.object.name)) {
            const prop = !c.computed
              ? (isNode(c.property) && c.property.type === 'Identifier' ? c.property.name : null)
              : stringLiteral(c.property);
            if (prop !== null && INLINE_CALLEE_NAMES.has(prop)) return true;
          }
        }
      }
    }
    const keys = childKeys(n);
    for (let ki = 0; ki < keys.length; ki++) {
      const v = n[keys[ki]];
      if (!v) continue;
      if (Array.isArray(v)) {
        for (let i = v.length - 1; i >= 0; i--) {
          const ch = v[i];
          if (isNode(ch)) stack.push(ch);
        }
      } else if (isNode(v)) {
        stack.push(v);
      }
    }
  }
  return false;
}

// inlineLiteralCode(asts, opts?) → Set of `file:pos` keys, one per call whose
// literal code was placed beside it. Mutates the ASTs in place. Does
// nothing (empty set) when `opts.enabled === false`.
function inlineLiteralCode(asts, opts) {
  const sites = new Set();
  const mutatedAsts = new Set();
  sites.mutatedAsts = mutatedAsts;
  if (opts && opts.enabled === false) return sites;
  const stats = (opts && opts.stats && typeof opts.stats === 'object') ? opts.stats : null;

  const candidateAsts = new Set();
  for (let i = 0; i < asts.length; i++) {
    const ast = asts[i];
    if (!ast) continue;
    if (ast._hasInlineCandidate === false) continue;
    if (ast._hasInlineCandidate === true || astHasInlineCandidate(ast)) candidateAsts.add(ast);
  }
  if (candidateAsts.size === 0) return sites;

  const hostsToFlush = new Set();

  // Classic scripts share a top-level global scope; modules keep their own.
  const sharedScriptTopNames = new Set();
  const sharedScriptVars = new Set();
  const astMeta = new Map();
  for (let i = 0; i < asts.length; i++) {
    const ast = asts[i];
    if (!ast || !Array.isArray(ast.body)) continue;
    const isMod = isModuleAst(ast);
    if (isMod && !candidateAsts.has(ast)) continue;
    const vars = new Set();
    const lex = new Set();
    const fns = new Set();
    collectDeclarations(ast.body, vars, lex, fns);
    if (!isMod) {
      for (const n of vars) { sharedScriptTopNames.add(n); sharedScriptVars.add(n); }
      for (const n of fns) { sharedScriptTopNames.add(n); sharedScriptVars.add(n); }
      for (const n of lex) sharedScriptTopNames.add(n);
      astMeta.set(ast, {
        isMod: false,
        topScope: { names: sharedScriptTopNames, parent: null },
        varHost: { host: ast, rootAst: ast, existing: sharedScriptVars, pendingDecls: [], hostsToFlush },
        inStrict: hasUseStrictDirective(ast.body),
      });
    } else {
      const modNames = new Set();
      const modVars = new Set();
      for (const n of vars) { modNames.add(n); modVars.add(n); }
      for (const n of fns) { modNames.add(n); modVars.add(n); }
      for (const n of lex) modNames.add(n);
      astMeta.set(ast, {
        isMod: true,
        topScope: { names: modNames, parent: null },
        varHost: { host: ast, rootAst: ast, existing: modVars, pendingDecls: [], hostsToFlush },
        inStrict: true,
      });
    }
  }

  const stack = [];
  for (let i = asts.length - 1; i >= 0; i--) {
    const ast = asts[i];
    if (!ast || !candidateAsts.has(ast)) continue;
    const m = astMeta.get(ast) || {
      isMod: false,
      topScope: { names: new Set(), parent: null },
      varHost: { host: ast, rootAst: ast, existing: new Set(), pendingDecls: [], hostsToFlush },
      inStrict: false,
    };
    stack.push({
      node: ast,
      rootAst: ast,
      file: ast._jsanalyzeFilename || null,
      scope: m.topScope,
      topScope: m.topScope,
      localScope: null,
      varHost: m.varHost,
      inFunction: false,
      inNonArrow: false,
      inStrict: m.inStrict,
      isModule: m.isMod,
    });
  }

  while (stack.length > 0) {
    const frame = stack.pop();
    const {
      node, rootAst, file, scope, topScope, localScope,
      varHost, inFunction, inNonArrow, inStrict, isModule,
    } = frame;

    let bodyScope = scope;
    let bodyLocalScope = localScope;
    let bodyVarHost = varHost;
    let bodyInFunction = inFunction;
    let bodyInNonArrow = inNonArrow;
    let bodyInStrict = inStrict;
    let paramScope = scope;
    let paramLocalScope = localScope;
    let mode = 'all';

    const nt = node.type;
    if (nt === 'FunctionDeclaration' || nt === 'FunctionExpression' || nt === 'ArrowFunctionExpression') {
      if (node._evalWrapper) {
        // An expression-position eval wrapper arrow inherits the enclosing
        // varHost so nested direct evals hoist to the real enclosing scope.
        if (isNode(node.body) && node.body.type === 'BlockStatement' &&
            Array.isArray(node.body.body) && node.body.body.length > 0) {
          const box = { node, names: null };
          bodyScope = { names: null, parent: scope, kind: 'eval_wrapper', box };
          bodyLocalScope = { names: null, parent: localScope, kind: 'eval_wrapper', box };
        }
        mode = 'fn';
      } else {
        const fnBox = { node, info: null };
        paramScope = { names: null, parent: scope, kind: 'fn_param', box: fnBox };
        paramLocalScope = { names: null, parent: localScope, kind: 'fn_param', box: fnBox };
        bodyScope = { names: null, parent: scope, kind: 'fn_body', box: fnBox };
        bodyLocalScope = { names: null, parent: localScope, kind: 'fn_body', box: fnBox };
        bodyVarHost = {
          host: isNode(node.body) && node.body.type === 'BlockStatement' ? node.body : node,
          rootAst,
          existing: null,
          fnBox,
          pendingDecls: [],
          hostsToFlush,
        };
        bodyInFunction = true;
        bodyInNonArrow = nt !== 'ArrowFunctionExpression';
        bodyInStrict = inStrict || (isNode(node.body) && node.body.type === 'BlockStatement' &&
          hasUseStrictDirective(node.body.body));
        mode = 'fn';
      }
    } else if (nt === 'ClassExpression' || nt === 'ClassDeclaration') {
      bodyInStrict = true;
      if (nt === 'ClassExpression' && node.id && node.id.name) {
        const box = { node, names: null };
        bodyScope = { names: null, parent: scope, kind: 'class', box };
        bodyLocalScope = { names: null, parent: localScope, kind: 'class', box };
      }
      mode = 'class';
    } else if (nt === 'PropertyDefinition') {
      mode = 'propdef';
    } else if (nt === 'StaticBlock') {
      const staticBox = { node, names: null, sbVars: null };
      if (Array.isArray(node.body) && node.body.length > 0) {
        bodyScope = { names: null, parent: scope, kind: 'static', box: staticBox };
        bodyLocalScope = { names: null, parent: localScope, kind: 'static', box: staticBox };
      }
      bodyVarHost = { host: node, rootAst, existing: null, staticBox, pendingDecls: [], hostsToFlush };
      bodyInFunction = true;
      bodyInNonArrow = true;
      bodyInStrict = true;
    } else if (nt === 'BlockStatement') {
      if (Array.isArray(node.body) && node.body.length > 0) {
        const box = { node, names: null };
        bodyScope = { names: null, parent: scope, kind: 'block', box };
        bodyLocalScope = { names: null, parent: localScope, kind: 'block', box };
      }
    } else if (nt === 'SwitchStatement') {
      if (Array.isArray(node.cases) && node.cases.length > 0) {
        const box = { node, names: null };
        bodyScope = { names: null, parent: scope, kind: 'switch', box };
        bodyLocalScope = { names: null, parent: localScope, kind: 'switch', box };
      }
    } else if (nt === 'ForStatement') {
      if (isNode(node.init) && node.init.type === 'VariableDeclaration' && node.init.kind !== 'var') {
        const box = { node, names: null };
        bodyScope = { names: null, parent: scope, kind: 'for', box };
        bodyLocalScope = { names: null, parent: localScope, kind: 'for', box };
      }
    } else if (nt === 'ForInStatement' || nt === 'ForOfStatement') {
      if (isNode(node.left) && node.left.type === 'VariableDeclaration' && node.left.kind !== 'var') {
        const box = { node, names: null };
        bodyScope = { names: null, parent: scope, kind: 'forin', box };
        bodyLocalScope = { names: null, parent: localScope, kind: 'forin', box };
      }
    } else if (nt === 'CatchClause') {
      if (isNode(node.param)) {
        const box = { node, names: null };
        bodyScope = { names: null, parent: scope, kind: 'catch', box };
        bodyLocalScope = { names: null, parent: localScope, kind: 'catch', box };
      }
    }

    const keys = childKeys(node);
    for (let ki = 0; ki < keys.length; ki++) {
      const k = keys[ki];
      const v = node[k];
      if (!v) continue;
      const list = Array.isArray(v) ? v : null;
      const count = list ? list.length : 1;

      let cScope = bodyScope;
      let cLocalScope = bodyLocalScope;
      let cVarHost = bodyVarHost;
      let cInFunction = bodyInFunction;
      let cInNonArrow = bodyInNonArrow;
      let cInStrict = bodyInStrict;
      if (mode === 'fn') {
        if (k === 'params') {
          cScope = paramScope;
          cLocalScope = paramLocalScope;
          cVarHost = null;
        } else if (k !== 'body') {
          cScope = scope;
          cLocalScope = localScope;
          cVarHost = varHost;
          cInFunction = inFunction;
          cInNonArrow = inNonArrow;
          cInStrict = inStrict;
        }
      } else if (mode === 'class') {
        if (k !== 'superClass' && k !== 'body') {
          cScope = scope;
          cLocalScope = localScope;
          cInStrict = inStrict;
        }
      } else if (mode === 'propdef') {
        if (k === 'value') {
          cInNonArrow = true;
          cVarHost = null;
        }
      }

      let ctx = null;
      for (let i = count - 1; i >= 0; i--) {
        let child = list ? list[i] : v;
        if (!isNode(child)) continue;
        const ct = child.type;
        let maybeInline = false;
        if (ct === 'CallExpression' || ct === 'NewExpression') {
          if (!child.codeInlined && child.arguments && child.arguments.length >= 1 &&
              syntacticInlineCalleeName(child.callee) !== null &&
              stringLiteral(child.arguments[0]) !== null) {
            maybeInline = true;
          }
        } else if (ct === 'ExpressionStatement' && isNode(child.expression) &&
            child.expression.type === 'CallExpression' && !child.expression.codeInlined) {
          const call = child.expression;
          if (call.arguments && call.arguments.length >= 1 &&
              syntacticInlineCalleeName(call.callee) === 'eval' &&
              stringLiteral(call.arguments[0]) !== null) {
            maybeInline = true;
          }
        }
        if (maybeInline) {
          if (!ctx) {
            ctx = {
              file,
              scope: cScope,
              topScope,
              localScope: cLocalScope,
              varHost: cVarHost,
              inFunction: cInFunction,
              inNonArrow: cInNonArrow,
              inStrict: cInStrict,
              isModule,
              stats,
            };
          }
          const beforeSites = sites.size;
          const replacement = inlineSite(child, ctx, sites);
          if (replacement) {
            child = replacement;
            if (list) list[i] = child; else node[k] = child;
            mutatedAsts.add(rootAst);
          } else if (sites.size !== beforeSites) {
            mutatedAsts.add(rootAst);
          }
        }
        // Inlined code is walked too: a string may evaluate a string.
        if (childKeys(child).length > 0) {
          stack.push({
            node: child,
            rootAst,
            file,
            scope: cScope,
            topScope,
            localScope: cLocalScope,
            varHost: cVarHost,
            inFunction: cInFunction,
            inNonArrow: cInNonArrow,
            inStrict: cInStrict,
            isModule,
          });
        }
      }
    }
  }

  for (const vh of hostsToFlush) {
    if (vh.pendingDecls.length === 0) continue;
    if (vh.rootAst) mutatedAsts.add(vh.rootAst);
    if (vh.host.type === 'ArrowFunctionExpression' &&
        vh.host.body && vh.host.body.type !== 'BlockStatement') {
      vh.host.body = located({
        type: 'BlockStatement',
        body: vh.pendingDecls.concat([
          located({ type: 'ReturnStatement', argument: vh.host.body }, vh.host),
        ]),
      }, vh.host);
      vh.host.expression = false;
    } else if (Array.isArray(vh.host.body)) {
      vh.host.body.unshift.apply(vh.host.body, vh.pendingDecls);
    }
  }

  return sites;
}

// Returns the node that replaces `node`, or null when it stays (a
// timer call is edited in place).
function inlineSite(node, ctx, sites) {
  const { file, scope, topScope, localScope, varHost, inFunction, inNonArrow, inStrict, isModule, stats } = ctx;

  // Statement `eval("…");` — the code, in place, in the same scope.
  if (node.type === 'ExpressionStatement' && isNode(node.expression) &&
      node.expression.type === 'CallExpression' && !node.expression.codeInlined) {
    const call = node.expression;
    const info = globalCalleeInfo(call.callee, scope);
    if (!info || info.name !== 'eval' || call.arguments.length < 1) return null;
    const src = stringLiteral(call.arguments[0]);
    const stmts = src === null ? null : parseStatements(src, file, false, stats);
    if (!stmts) return null;
    if (info.indirect) {
      if (hasGlobalEvalScopeConflict(stmts, localScope, null, {
        checkTopVars: inFunction || isModule,
        checkThisArgs: inNonArrow,
        checkSuperMeta: inFunction,
      })) {
        return null;
      }
    }
    call.codeInlined = true;
    sites.add(siteKey(file, call));
    return located({ type: 'BlockStatement', body: [node].concat(relocate(stmts, call)) }, node);
  }
  if ((node.type !== 'CallExpression' && node.type !== 'NewExpression') || node.codeInlined) return null;
  const info = globalCalleeInfo(node.callee, scope);
  if (!info) return null;
  const name = info.name;
  const args = node.arguments || [];
  if (node.type === 'CallExpression' && name === 'eval' && args.length >= 1) {
    const src = stringLiteral(args[0]);
    const stmts = src === null ? null : parseStatements(src, file, false, stats);
    if (!stmts) return null;
    if (info.indirect) {
      if (hasGlobalEvalScopeConflict(stmts, localScope, null, {
        checkTopVars: inFunction || isModule,
        checkThisArgs: inNonArrow,
        checkSuperMeta: inFunction,
      })) {
        return null;
      }
    }
    const evalStrict = hasUseStrictDirective(stmts);
    const shouldHoist = !evalStrict && (info.indirect ? (!inFunction && !isModule) : !inStrict);
    node.codeInlined = true;
    sites.add(siteKey(file, node));
    return sequence([node, evalValue(relocate(stmts, node), node, shouldHoist ? varHost : null, !!info.indirect)], node);
  }
  if (node.type === 'CallExpression' && TIMER_NAMES.has(name) && args.length >= 1) {
    const src = stringLiteral(args[0]);
    if (src === null) return null;
    // Respect shadowing of `queueMicrotask` used for timer scheduling.
    let qmCallee = null;
    if (!isShadowed(scope, 'queueMicrotask')) {
      qmCallee = located({ type: 'Identifier', name: 'queueMicrotask' }, node);
    } else if (!isShadowed(topScope, 'queueMicrotask') && !isShadowed(scope, 'globalThis')) {
      qmCallee = located({
        type: 'MemberExpression',
        object: located({ type: 'Identifier', name: 'globalThis' }, node),
        property: located({ type: 'Identifier', name: 'queueMicrotask' }, node),
        computed: false,
        optional: false,
      }, node);
    } else {
      return null;
    }
    const stmts = parseStatements(src, file, false, stats);
    if (!stmts) return null;
    if (localScope !== null && hasGlobalEvalScopeConflict(stmts, localScope, null, null)) {
      return null;
    }
    node.codeInlined = true;
    sites.add(siteKey(file, node));
    const literal = args[0];
    const timerFn = functionFromBody([], relocate(stmts, node), node);
    timerFn._nonInheritingStrict = true;
    const schedule = located({
      type: 'CallExpression',
      callee: qmCallee,
      arguments: [timerFn],
      optional: false,
    }, node);
    args[0] = sequence([schedule, literal], literal);
    return null;
  }
  if (name === 'Function' && args.length >= 1) {
    const fnExpr = parseFunctionCtor(args, file, stats);
    if (!fnExpr) return null;
    if (localScope !== null) {
      const ownParams = new Set();
      for (const p of fnExpr.params || []) patternNames(p, ownParams);
      // Check both parameter defaults and body for shadowed local references.
      const paramDefaultRoots = [];
      for (const p of fnExpr.params || []) {
        if (isNode(p) && p.type === 'AssignmentPattern' && isNode(p.right)) paramDefaultRoots.push(p.right);
      }
      if ((paramDefaultRoots.length > 0 && hasGlobalEvalScopeConflict(paramDefaultRoots, localScope, ownParams, null)) ||
          hasGlobalEvalScopeConflict(fnExpr.body.body, localScope, ownParams, null)) {
        return null;
      }
    }
    node.codeInlined = true;
    sites.add(siteKey(file, node));
    fnExpr._nonInheritingStrict = true;
    relocate([fnExpr], node);
    return sequence([node, fnExpr], node);
  }
  return null;
}

module.exports = { inlineLiteralCode };
