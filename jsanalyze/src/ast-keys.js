// ast-keys.js — Zero-dependency static ESTree child-key lookup table.
//
// Shared by parse.js, inline-code.js, global-alias.js, ast-scope.js, and
// ir/* so every AST traversal avoids `for (const k in node)` / `Object.keys`
// allocations and skips non-child metadata keys in canonical ESTree order.

'use strict';

const AST_SKIP_KEYS = new Set([
  'type', 'start', 'end', 'loc', 'range', 'raw', 'regex', 'comments', 'tokens', 'parent',
]);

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
    const k = raw[i];
    if (!AST_SKIP_KEYS.has(k) && k.charCodeAt(0) !== 95) out.push(k);
  }
  return out;
}

module.exports = Object.freeze({
  ESTREE_CHILD_KEYS,
  childKeys,
});
