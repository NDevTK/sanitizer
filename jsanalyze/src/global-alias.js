// global-alias.js — the global object reflects top-level declarations.
//
// In a classic script every top-level `var` and function declaration
// is a property of the global object: after `var cfg = …`,
// `window.cfg`, `self.cfg`, `globalThis.cfg`, `window['cfg']` and
// (at the top level) `this.cfg` all name the SAME variable as the
// bare identifier `cfg`, for reads and for writes.
//
// The IR keeps top-level variables in SSA registers, not on the heap
// cell of the global object, so without help the two spellings are
// unrelated and `var g = location.hash; el.innerHTML = window.g` loses
// the value. `aliasGlobalObjectVars` runs on the parsed ASTs before
// lowering and replaces each such member expression with the
// identifier it is an alias of. Everything downstream — hoisting,
// closure capture, cross-script visibility — then treats the two
// spellings identically, because they are one node kind.
//
// What is rewritten: `<G>.name` / `<G>["name"]` where
//   * `<G>` is `window`, `self` or `globalThis`, not shadowed by any
//     enclosing declaration — or `this` outside every non-arrow
//     function and class body;
//   * `name` is declared with `var`, or as a function declaration, at
//     the top level of a classic script of the same unit;
//   * no enclosing function declares its own `name`, and no top-level
//     `let` / `const` / `class` does.
//
// What is not: `let` / `const` / `class` bindings (not properties of
// the global object), ES modules (their top level is not global),
// `delete window.name`, event-handler properties (`window.onload = f`
// installs a handler whatever variable shares the name), and access
// through an alias (`var w = window; w.name`) or a computed key
// (`window[k]`). The names are returned so the engine can flag those
// last two instead of answering silently.

'use strict';

const { childKeys } = require('./ast-keys.js');

const GLOBAL_OBJECT_NAMES = new Set(['window', 'self', 'globalThis']);
const FUNCTION_TYPES = new Set(['FunctionDeclaration', 'FunctionExpression', 'ArrowFunctionExpression']);
const EVENT_HANDLER_NAME = /^on[a-z]+$/;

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

// Identifiers bound by a binding pattern.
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

// Direct lexical bindings declared directly in a statement list (a
// block or switch body), without descending into nested blocks.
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

// Declarations made by the statements of one function body (or one
// program), not looking into nested functions or class static blocks.
// `vars` receives all hoisted `var` names; `lexical` receives only
// DIRECT lexical declarations (let / const / using / class / import)
// so block-scoped declarations in nested `{ ... }` or `catch` clauses
// do not pollute the enclosing scope; `directFns` receives function
// declarations that are direct children of `roots`.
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

// Names a function binds for its own body.
function functionScopeNames(fn) {
  const names = new Set();
  for (const p of fn.params || []) patternNames(p, names);
  if (fn.type === 'FunctionExpression' && fn.id && fn.id.name) names.add(fn.id.name);
  if (fn.type !== 'ArrowFunctionExpression') names.add('arguments');
  const body = fn.body;
  if (isNode(body)) collectDeclarations(body.type === 'BlockStatement' ? (body.body || []) : [body], names, names, names);
  return names;
}

function shadowed(scope, name) {
  for (let s = scope; s; s = s.parent) {
    if (s.names.has(name)) return true;
  }
  return false;
}

// The property name of `<G>.name` / `<G>["name"]`, or null.
function staticMemberName(node) {
  const p = node.property;
  if (!isNode(p)) return null;
  if (!node.computed) return p.type === 'Identifier' ? p.name : null;
  return (p.type === 'Literal' && typeof p.value === 'string') ? p.value : null;
}

// aliasGlobalObjectVars(asts) → Set of top-level `var` / function names
// of the classic scripts among `asts`. Mutates the ASTs in place. The
// returned set carries `.published`: the names that were assigned
// through the global object (`window.api = …`).
function aliasGlobalObjectVars(asts) {
  const globalVars = new Set();
  const topLexical = new Set();
  const scripts = [];
  for (const ast of asts) {
    if (!ast || !Array.isArray(ast.body) || isModuleAst(ast)) continue;
    scripts.push(ast);
    collectDeclarations(ast.body, globalVars, topLexical, globalVars);
  }
  for (const n of topLexical) globalVars.delete(n);
  const published = new Set();
  const mutatedAsts = new Set();
  const undoLog = [];
  globalVars.published = published;
  globalVars.mutatedAsts = mutatedAsts;
  globalVars.restore = () => {
    for (let ui = undoLog.length - 3; ui >= 0; ui -= 3) {
      undoLog[ui][undoLog[ui + 1]] = undoLog[ui + 2];
    }
    undoLog.length = 0;
  };
  if (globalVars.size === 0) return globalVars;

  // Walk every script; `scope` is the chain of enclosing function and
  // lexical scopes (the top level contributes its direct lexical names
  // only — its `var`s are the aliases themselves).
  const topScope = { names: topLexical, parent: null };
  const stack = [];
  for (let i = scripts.length - 1; i >= 0; i--) {
    stack.push({ node: scripts[i], rootAst: scripts[i], scope: topScope, thisIsGlobal: true });
  }
  while (stack.length > 0) {
    const { node, rootAst, scope, thisIsGlobal } = stack.pop();
    let childScope = scope;
    let childThis = thisIsGlobal;
    let scopeKeys = null;
    let thisKeys = null;

    if (FUNCTION_TYPES.has(node.type)) {
      childScope = { names: functionScopeNames(node), parent: scope };
      scopeKeys = 'fn';
      if (node.type !== 'ArrowFunctionExpression') {
        childThis = false;
        thisKeys = 'fn';
      }
    } else if (node.type === 'ClassExpression') {
      if (node.id && node.id.name) {
        childScope = { names: new Set([node.id.name]), parent: scope };
        scopeKeys = 'class';
      }
    } else if (node.type === 'PropertyDefinition') {
      childThis = false;
      thisKeys = 'value';
    } else if (node.type === 'StaticBlock') {
      const names = new Set();
      collectDeclarations(node.body || [], names, names, names);
      if (names.size > 0) childScope = { names, parent: scope };
      childThis = false;
    } else if (node.type === 'BlockStatement') {
      const names = new Set();
      collectDirectLexical(node.body || [], names);
      if (names.size > 0) childScope = { names, parent: scope };
    } else if (node.type === 'SwitchStatement') {
      const names = new Set();
      for (const c of node.cases || []) {
        if (c && Array.isArray(c.consequent)) collectDirectLexical(c.consequent, names);
      }
      if (names.size > 0) childScope = { names, parent: scope };
    } else if (node.type === 'ForStatement') {
      if (isNode(node.init) && node.init.type === 'VariableDeclaration' && node.init.kind !== 'var') {
        const names = new Set();
        for (const d of node.init.declarations || []) if (d) patternNames(d.id, names);
        if (names.size > 0) childScope = { names, parent: scope };
      }
    } else if (node.type === 'ForInStatement' || node.type === 'ForOfStatement') {
      if (isNode(node.left) && node.left.type === 'VariableDeclaration' && node.left.kind !== 'var') {
        const names = new Set();
        for (const d of node.left.declarations || []) if (d) patternNames(d.id, names);
        if (names.size > 0) childScope = { names, parent: scope };
      }
    } else if (node.type === 'CatchClause') {
      if (isNode(node.param)) {
        const names = new Set();
        patternNames(node.param, names);
        if (names.size > 0) childScope = { names, parent: scope };
      }
    }

    const keys = childKeys(node);
    for (let ki = 0; ki < keys.length; ki++) {
      const k = keys[ki];
      const v = node[k];
      if (!v) continue;
      const list = Array.isArray(v) ? v : null;
      const count = list ? list.length : 1;
      for (let i = count - 1; i >= 0; i--) {
        const child = list ? list[i] : v;
        if (!isNode(child)) continue;
        // Function params/body belong to the function's scope; named
        // ClassExpression id shadows inside superClass and body.
        let useChildScope = childScope !== scope;
        if (scopeKeys === 'fn') useChildScope = (k === 'params' || k === 'body');
        else if (scopeKeys === 'class') useChildScope = (k === 'superClass' || k === 'body');
        const cScope = useChildScope ? childScope : scope;

        let useChildThis = childThis !== thisIsGlobal;
        if (thisKeys === 'fn') useChildThis = (k === 'params' || k === 'body');
        else if (thisKeys === 'value') useChildThis = (k === 'value');
        const cThis = useChildThis ? childThis : thisIsGlobal;

        if (child.type === 'MemberExpression' &&
            !(node.type === 'UnaryExpression' && node.operator === 'delete')) {
          const alias = aliasFor(child, cScope, cThis, globalVars);
          if (alias) {
            if (list) {
              undoLog.push(list, i, child);
              list[i] = alias;
            } else {
              undoLog.push(node, k, child);
              node[k] = alias;
            }
            mutatedAsts.add(rootAst);
            // `window.api = …` is how a script publishes something for
            // other scripts; remember that it was spelled that way.
            if (node.type === 'AssignmentExpression' && k === 'left') published.add(alias.name);
            continue;
          }
        }
        if (childKeys(child).length > 0) {
          stack.push({ node: child, rootAst, scope: cScope, thisIsGlobal: cThis });
        }
      }
    }
  }
  return globalVars;
}

function aliasFor(member, scope, thisIsGlobal, globalVars) {
  const obj = member.object;
  if (!isNode(obj)) return null;
  const viaGlobal = obj.type === 'Identifier' && GLOBAL_OBJECT_NAMES.has(obj.name) &&
    !shadowed(scope, obj.name) && !globalVars.has(obj.name);
  const viaThis = obj.type === 'ThisExpression' && thisIsGlobal;
  if (!viaGlobal && !viaThis) return null;
  const name = staticMemberName(member);
  if (name === null || !globalVars.has(name) || EVENT_HANDLER_NAME.test(name)) return null;
  if (shadowed(scope, name)) return null;
  return {
    type: 'Identifier', name,
    loc: member.loc, start: member.start, end: member.end,
    globalObjectAlias: true,
  };
}

module.exports = { aliasGlobalObjectVars };
