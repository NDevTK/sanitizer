// html-templates/scopes.js — Static expression value & markup-freedom
// inference for HTML-template extraction.
//
// Delegates AST traversal, lexical scope analysis, and purity checks to the
// engine-owned `ast` namespace on `../../src/index.js` (zero duplication).
// Strictly iterative, zero external dependencies.

'use strict';

const { ast: AST } = require('../../src/index.js');
const {
  traverse,
  analyzeScopes,
  isSingleAssignment,
  isFunctionNode,
  usesFunctionContext,
  isPureExpr,
  memberName,
} = AST;

// --- Static value inference --------------------------------------------------
//
// staticValue(node, env) answers "what can this expression evaluate to?" for
// the cases the conversion needs: fold constants into the HTML template and
// prove that an interpolated piece can never contain markup.
//
//   { values: [primitive, …] }  — the complete set of possible values
//   { plain: true, type }       — unknown value, but its string form can never
//                                 contain `<` or `&` (numbers, booleans, …)
//   null                        — nothing is known
//
// env: { scopes, mayBe?, budget }.

const MAX_STATIC_VALUES = 24;
const NUMERIC_BINARY_OPS = new Set(['-', '*', '/', '%', '**', '|', '&', '^', '<<', '>>', '>>>']);
const BOOLEAN_BINARY_OPS = new Set(['==', '!=', '===', '!==', '<', '>', '<=', '>=', 'in', 'instanceof']);
const NUMERIC_GLOBAL_CALLS = new Set(['Number', 'parseInt', 'parseFloat']);
const PLAIN_STRING_CALLS = new Set(['escape']);
const PLAIN_RESULT_NUMBER_METHODS = new Set(['toFixed', 'toPrecision', 'toExponential']);
const PLAIN_PRESERVING_METHODS = new Set(['toUpperCase', 'toLowerCase', 'trim', 'trimStart',
  'trimEnd', 'toString', 'slice', 'substring', 'substr', 'charAt']);
const ARRAY_ELEMENT_CALLBACK_METHODS = new Set(['map', 'forEach', 'filter', 'some', 'every',
  'find', 'findIndex', 'findLast', 'findLastIndex', 'flatMap']);
const ARRAY_READONLY_METHODS = new Set(['map', 'forEach', 'filter', 'some', 'every', 'find',
  'findIndex', 'findLast', 'findLastIndex', 'flatMap', 'join', 'slice', 'indexOf', 'lastIndexOf',
  'includes', 'concat', 'reduce', 'reduceRight', 'keys', 'values', 'entries', 'at', 'toString']);
const ARRAY_PRODUCING_METHODS = new Set(['map', 'filter', 'slice', 'concat', 'flat', 'flatMap',
  'splice', 'toReversed', 'toSorted', 'toSpliced', 'with']);
const TYPED_ARRAY_CTORS = new Set(['Int8Array', 'Uint8Array', 'Uint8ClampedArray', 'Int16Array',
  'Uint16Array', 'Int32Array', 'Uint32Array', 'Float32Array', 'Float64Array', 'BigInt64Array', 'BigUint64Array']);
const ARRAY_NUMERIC_PROTO_METHODS = new Set(['indexOf', 'lastIndexOf', 'findIndex', 'findLastIndex', 'push', 'unshift']);
const STRING_NUMERIC_PROTO_METHODS = new Set(['indexOf', 'lastIndexOf', 'charCodeAt', 'localeCompare']);

function blockDefinitelyExits(rootStmt) {
  if (!rootStmt) return false;
  // Iterative conservative check: returns true iff every control-flow path
  // through `rootStmt` ends in `return` or `throw` (no fall-through to `undefined`).
  const stack = [rootStmt];
  while (stack.length > 0) {
    const stmt = stack.pop();
    if (!stmt) return false;
    if (stmt.type === 'ReturnStatement' || stmt.type === 'ThrowStatement') continue;
    if (stmt.type === 'BlockStatement') {
      const body = stmt.body || [];
      let found = null;
      for (let i = body.length - 1; i >= 0; i--) {
        const s = body[i];
        if (!s || s.type === 'EmptyStatement' || s.type === 'FunctionDeclaration') continue;
        found = s;
        break;
      }
      if (!found) return false;
      stack.push(found);
      continue;
    }
    if (stmt.type === 'IfStatement') {
      if (!stmt.alternate) return false;
      stack.push(stmt.consequent, stmt.alternate);
      continue;
    }
    return false;
  }
  return true;
}

function isMarkupFree(v) {
  const s = typeof v === 'symbol' ? '' : String(v);
  return s.indexOf('<') < 0 && s.indexOf('&') < 0;
}



function isKnownStringExpr(node, env) {
  let cur = node;
  const visited = new Set();
  while (cur && !visited.has(cur)) {
    visited.add(cur);
    if (cur.type === 'Literal') return typeof cur.value === 'string';
    if (cur.type === 'TemplateLiteral') return true;
    if (cur.type === 'CallExpression' && !cur.optional && cur.callee) {
      if (cur.callee.type === 'Identifier' && cur.callee.name === 'String' && env.scopes.resolve(cur.callee) === null) {
        return true;
      }
      if (cur.callee.type === 'MemberExpression' && !cur.callee.optional) {
        const m = memberName(cur.callee);
        if (m && PLAIN_PRESERVING_METHODS.has(m)) {
          cur = cur.callee.object;
          continue;
        }
      }
    }
    if (cur.type === 'Identifier') {
      const b = env.scopes.resolve(cur);
      if (b && isSingleAssignment(b) && b.initNode) {
        cur = b.initNode;
        continue;
      }
    }
    return false;
  }
  return false;
}

// True iff `node` is statically proven to evaluate to a JS Array (not a Map,
// Set, URLSearchParams, FormData, Headers, or arbitrary object).
function isKnownArrayExpr(node, env) {
  let cur = node;
  const visited = new Set();
  while (cur && !visited.has(cur)) {
    visited.add(cur);
    if (cur.type === 'ArrayExpression') return true;
    if (cur.type === 'NewExpression' && cur.callee && cur.callee.type === 'Identifier' &&
        cur.callee.name === 'Array' && env.scopes.resolve(cur.callee) === null) {
      return true;
    }
    if (cur.type === 'Identifier') {
      const b = env.scopes.resolve(cur);
      if (b && isSingleAssignment(b) && b.initNode) {
        cur = b.initNode;
        continue;
      }
      return false;
    }
    if (cur.type === 'CallExpression' && !cur.optional && cur.callee) {
      const c = cur.callee;
      if (c.type === 'Identifier' && c.name === 'Array' && env.scopes.resolve(c) === null) return true;
      if (c.type === 'MemberExpression' && !c.optional) {
        const m = memberName(c);
        if (c.object && c.object.type === 'Identifier' && env.scopes.resolve(c.object) === null) {
          if (c.object.name === 'Array' && (m === 'from' || m === 'of')) return true;
          if (c.object.name === 'Object' && (m === 'keys' || m === 'values' || m === 'entries' || m === 'getOwnPropertyNames')) return true;
        }
        if (m && ARRAY_PRODUCING_METHODS.has(m)) {
          cur = c.object;
          continue;
        }
        if (m === 'split') return isKnownStringExpr(c.object, env);
      }
    }
    return false;
  }
  return false;
}

// True iff `node.length` is statically proven to be a non-attacker-controlled number
// (proven Array, String, TypedArray, or `arguments`).
function isKnownLengthNumericExpr(node, env) {
  let cur = node;
  const visited = new Set();
  while (cur && !visited.has(cur)) {
    visited.add(cur);
    if (isKnownArrayExpr(cur, env)) return true;
    if (isKnownStringExpr(cur, env)) return true;
    if (cur.type === 'Identifier' && cur.name === 'arguments' && env.scopes.resolve(cur) === null) {
      return true;
    }
    if (cur.type === 'NewExpression' && cur.callee && cur.callee.type === 'Identifier' &&
        TYPED_ARRAY_CTORS.has(cur.callee.name) && env.scopes.resolve(cur.callee) === null) {
      return true;
    }
    if (cur.type === 'Identifier') {
      const b = env.scopes.resolve(cur);
      if (b && isSingleAssignment(b) && b.initNode) {
        cur = b.initNode;
        continue;
      }
    }
    return false;
  }
  return false;
}

// Elements of a literal array that is never mutated and never escapes, or null.
function staticArrayElements(node, env) {
  let cur = node;
  const visited = new Set();
  while (cur && !visited.has(cur)) {
    visited.add(cur);
    if (cur.type === 'ArrayExpression') {
      const out = [];
      for (const el of cur.elements || []) {
        if (!el || el.type === 'SpreadElement') return null;
        out.push(el);
      }
      return out;
    }
    if (cur.type !== 'Identifier') return null;
    const b = env.scopes.resolve(cur);
    if (!isSingleAssignment(b) || !b.initNode || b.initNode.type !== 'ArrayExpression') return null;
    for (const ref of b.refs) {
      const p = ref.parent;
      if (!p) return null;
      if (p.type === 'MemberExpression' && ref.key === 'object') {
        const up = env.scopes.link(p);
        const gp = up && up.parent;
        // Any write through the array (`a[i] = …`, `a.length = 0`, `a[i]++`).
        if (gp && ((gp.type === 'AssignmentExpression' && up.key === 'left') ||
            gp.type === 'UpdateExpression' ||
            (gp.type === 'UnaryExpression' && gp.operator === 'delete'))) return null;
        if (gp && gp.type === 'CallExpression' && up.key === 'callee') {
          const m = memberName(p);
          if (!m || !ARRAY_READONLY_METHODS.has(m)) return null;
        }
        continue;
      }
      if ((p.type === 'ForOfStatement' || p.type === 'ForInStatement') && ref.key === 'right') continue;
      if (p.type === 'SpreadElement') continue;
      return null;
    }
    cur = b.initNode;
  }
  return null;
}

function isNonStringStatic(r) {
  if (!r) return false;
  if (r.values) return r.values.every(v => typeof v !== 'string');
  return !!(r.plain && (r.nonString || r.type === 'number' || r.type === 'boolean' || r.type === 'bigint'));
}

function unionStatic(list) {
  let values = [];
  let allPlain = true;
  let allNonString = true;
  let type = null;
  let first = true;
  for (const r of list) {
    if (!r) return null;
    if (!isNonStringStatic(r)) allNonString = false;
    if (r.values) {
      if (values) {
        for (const v of r.values) if (values.indexOf(v) < 0) values.push(v);
        if (values.length > MAX_STATIC_VALUES) values = null;
      }
      if (!r.values.every(isMarkupFree)) allPlain = false;
      const t = r.values.every(v => typeof v === 'number') ? 'number' : null;
      type = first ? t : (type === t ? t : null);
    } else {
      values = null;
      if (!r.plain) return null;
      type = first ? (r.type || null) : (type === r.type ? type : null);
    }
    first = false;
  }
  if (values) return { values };
  if (!allPlain) return null;
  return allNonString ? { plain: true, type, nonString: true } : { plain: true, type };
}

function isPlainStatic(r) {
  if (!r) return false;
  if (r.values) return r.values.every(isMarkupFree);
  return !!r.plain;
}

function isNumericStatic(r) {
  if (!r) return false;
  if (r.values) return r.values.length > 0 && r.values.every(v => typeof v === 'number');
  return r.type === 'number';
}

function isPrimitiveValue(v) {
  return v === null || typeof v === 'string' || typeof v === 'number' || typeof v === 'boolean';
}

function lookupMayBeBinding(b, env) {
  if (env.mayBe && b.scope === env.scopes.rootScope &&
      Object.prototype.hasOwnProperty.call(env.mayBe, b.name)) {
    const mv = env.mayBe[b.name];
    const tainted = mv && mv.labels && (mv.labels.size > 0 || mv.labels.length > 0);
    if (mv && !tainted && mv.kind === 'concrete' && isPrimitiveValue(mv.value)) {
      return { values: [mv.value] };
    }
    if (mv && !tainted && mv.kind === 'oneOf' && Array.isArray(mv.values) &&
        mv.values.length <= MAX_STATIC_VALUES && mv.values.every(isPrimitiveValue)) {
      return { values: mv.values.slice() };
    }
  }
  return null;
}

// Strictly iterative static expression evaluator using an explicit frame stack.
// Guards binding cycles via local `activeBindings` / `numericBusy` sets (never
// mutates scope bindings) and bounds total work via `env.budget` when provided.
function staticValue(rootNode, env) {
  if (!rootNode || !env) return null;

  const stack = [{ kind: 'EVAL', node: rootNode }];
  const activeBindings = new Set();
  const numericBusy = new Set();
  let result = null;

  function popFrame(val) {
    const popped = stack.pop();
    if (popped && popped.releaseBinding) activeBindings.delete(popped.releaseBinding);
    if (popped && popped.ownsNumericBusy) numericBusy.delete(popped.binding);
    result = val;
  }

  function replaceTop(frame) {
    stack[stack.length - 1] = frame;
  }

  while (stack.length > 0) {
    const frame = stack[stack.length - 1];

    switch (frame.kind) {
      case 'EVAL': {
        const node = frame.node;
        if (!node) { popFrame(null); break; }
        if (env.budget !== undefined) {
          if (env.budget <= 0) { popFrame(null); break; }
          env.budget--;
        }
        switch (node.type) {
          case 'Literal': {
            if (node.regex || (node.value && typeof node.value === 'object')) {
              popFrame(null);
              break;
            }
            const t = typeof node.value;
            if (t === 'string' || t === 'number' || t === 'boolean' || node.value === null) {
              popFrame({ values: [node.value] });
            } else if (t === 'bigint') {
              popFrame({ plain: true, type: 'bigint' });
            } else {
              popFrame(null);
            }
            break;
          }
          case 'TemplateLiteral': {
            replaceTop({
              kind: 'TEMPLATE',
              quasis: node.quasis || [],
              exprs: node.expressions || [],
              idx: 0,
              acc: [''],
              plain: true,
              waitingExpr: false,
            });
            break;
          }
          case 'Identifier': {
            const b = env.scopes.resolve(node);
            if (b === undefined) { popFrame(null); break; }
            if (b === null) {
              if (node.name === 'undefined') popFrame({ values: [undefined] });
              else if (node.name === 'NaN') popFrame({ values: [NaN] });
              else if (node.name === 'Infinity') popFrame({ values: [Infinity] });
              else popFrame(null);
              break;
            }
            if (b.dynamic) { popFrame(null); break; }
            // Loop variable over a literal array.
            if (b.loopStmt && b.loopStmt.type === 'ForOfStatement' && b.writes === 0 && b.declCount === 1) {
              if (activeBindings.has(b)) { popFrame(null); break; }
              const els = staticArrayElements(b.loopStmt.right, env);
              if (!els) { popFrame(null); break; }
              activeBindings.add(b);
              replaceTop({
                kind: 'UNION',
                nodes: els,
                idx: 0,
                results: [],
                waiting: false,
                appendUndefined: false,
                releaseBinding: b,
              });
              break;
            }
            if (b.loopStmt && b.loopStmt.type === 'ForInStatement') { popFrame(null); break; }
            // Callback parameter of `<known array>.map(cb)` and friends.
            // Never assume paramIndex === 1 is numeric for non-Array receivers such as
            // URLSearchParams, Map, Set, FormData, Headers, or unknown objects.
            if (b.kind === 'param' && b.writes === 0 && b.paramIndex >= 0 && b.paramOf) {
              const fl = env.scopes.link(b.paramOf);
              const call = fl && fl.parent;
              if (call && call.type === 'CallExpression' && fl.key === 'arguments' && fl.index === 0 &&
                  call.callee && call.callee.type === 'MemberExpression' &&
                  ARRAY_ELEMENT_CALLBACK_METHODS.has(memberName(call.callee))) {
                if (b.paramIndex === 1) {
                  popFrame(isKnownArrayExpr(call.callee.object, env) ? { plain: true, type: 'number' } : null);
                  break;
                }
                if (b.paramIndex === 0) {
                  if (activeBindings.has(b)) { popFrame(null); break; }
                  const els = staticArrayElements(call.callee.object, env);
                  if (!els) { popFrame(null); break; }
                  activeBindings.add(b);
                  replaceTop({
                    kind: 'UNION',
                    nodes: els,
                    idx: 0,
                    results: [],
                    waiting: false,
                    appendUndefined: false,
                    releaseBinding: b,
                  });
                  break;
                }
              }
              popFrame(null);
              break;
            }
            if (isSingleAssignment(b) && b.kind !== 'function') {
              if (!b.initNode) {
                popFrame((b.kind === 'var' || b.kind === 'let') ? { values: [undefined] } : null);
                break;
              }
              // A `var` read textually before its initialiser in the same function,
              // or whose initialiser sits inside a conditional/branching construct
              // that does not enclose this read, may still hold `undefined`.
              if (b.kind === 'var' && b.declarator &&
                  env.scopes.enclosingFunction(node) === env.scopes.enclosingFunction(b.declarator)) {
                if (node.start < b.declarator.end) {
                  popFrame(null);
                  break;
                }
                const fnNode = env.scopes.enclosingFunction(b.declarator);
                let conditionalDecl = false;
                let cur = b.declarator;
                while (cur && cur !== fnNode) {
                  const lk = env.scopes.link(cur);
                  const par = lk && lk.parent;
                  if (!par) break;
                  const isBranching =
                    (par.type === 'IfStatement' && (lk.key === 'consequent' || lk.key === 'alternate')) ||
                    (par.type === 'SwitchCase' && lk.key === 'consequent') ||
                    (par.type === 'ForStatement' && (lk.key === 'body' || lk.key === 'update')) ||
                    ((par.type === 'ForInStatement' || par.type === 'ForOfStatement' ||
                      par.type === 'WhileStatement') && lk.key === 'body') ||
                    (par.type === 'CatchClause' && lk.key === 'body') ||
                    (par.type === 'TryStatement' && lk.key === 'block') ||
                    (par.type === 'ConditionalExpression' && (lk.key === 'consequent' || lk.key === 'alternate')) ||
                    (par.type === 'LogicalExpression' && lk.key === 'right');
                  if (isBranching && !(node.start >= cur.start && node.end <= cur.end)) {
                    conditionalDecl = true;
                    break;
                  }
                  cur = par;
                }
                if (conditionalDecl) {
                  popFrame(null);
                  break;
                }
              }
              if (activeBindings.has(b)) {
                popFrame(lookupMayBeBinding(b, env));
                break;
              }
              activeBindings.add(b);
              replaceTop({ kind: 'SINGLE_BINDING', binding: b, releaseBinding: b });
              stack.push({ kind: 'EVAL', node: b.initNode });
              break;
            }
            // Counter-style variable: every write keeps it numeric.
            if ((b.kind === 'var' || b.kind === 'let') && b.declCount === 1 && b.declarator) {
              replaceTop({ kind: 'NUMERIC_CHECK_RESULT' });
              stack.push({
                kind: 'NUMERIC_BINDING',
                binding: b,
                phase: 'start',
                refIdx: 0,
                waitingRight: false,
                ownsNumericBusy: false,
              });
              break;
            }
            popFrame(null);
            break;
          }
          case 'MemberExpression': {
            const name = memberName(node);
            if (name === 'length' && !node.optional && isKnownLengthNumericExpr(node.object, env)) {
              popFrame({ plain: true, type: 'number' });
              break;
            }
            if (node.computed) {
              const propSv = node.property ? staticValue(node.property, env) : null;
              const propIsNumeric = !!(propSv && (
                propSv.type === 'number' ||
                (Array.isArray(propSv.values) && propSv.values.length > 0 &&
                  propSv.values.every(v => typeof v === 'number'))
              ));
              const els = propIsNumeric ? staticArrayElements(node.object, env) : null;
              if (els) {
                replaceTop({
                  kind: 'UNION',
                  nodes: els,
                  idx: 0,
                  results: [],
                  waiting: false,
                  appendUndefined: true,
                  releaseBinding: null,
                });
                break;
              }
            }
            popFrame(null);
            break;
          }
          case 'UnaryExpression': {
            if (node.operator === '-' || node.operator === '+' || node.operator === '~') {
              replaceTop({ kind: 'UNARY_NUM', operator: node.operator });
              stack.push({ kind: 'EVAL', node: node.argument });
            } else if (node.operator === '!') {
              popFrame({ plain: true, type: 'boolean' });
            } else if (node.operator === 'typeof') {
              popFrame({ plain: true, type: 'string' });
            } else if (node.operator === 'void') {
              popFrame({ values: [undefined] });
            } else {
              popFrame(null);
            }
            break;
          }
          case 'UpdateExpression':
            popFrame({ plain: true, type: 'number' });
            break;
          case 'BinaryExpression': {
            if (NUMERIC_BINARY_OPS.has(node.operator)) {
              popFrame({ plain: true, type: 'number' });
            } else if (BOOLEAN_BINARY_OPS.has(node.operator)) {
              popFrame({ plain: true, type: 'boolean' });
            } else if (node.operator === '+') {
              replaceTop({ kind: 'BIN_ADD', rightNode: node.right, phase: 'left', leftVal: null });
              stack.push({ kind: 'EVAL', node: node.left });
            } else {
              popFrame(null);
            }
            break;
          }
          case 'ConditionalExpression':
            replaceTop({
              kind: 'UNION',
              nodes: [node.consequent, node.alternate],
              idx: 0,
              results: [],
              waiting: false,
              appendUndefined: false,
              releaseBinding: null,
            });
            break;
          case 'LogicalExpression':
            replaceTop({
              kind: 'UNION',
              nodes: [node.left, node.right],
              idx: 0,
              results: [],
              waiting: false,
              appendUndefined: false,
              releaseBinding: null,
            });
            break;
          case 'SequenceExpression': {
            const ex = node.expressions || [];
            if (ex.length) {
              replaceTop({ kind: 'EVAL', node: ex[ex.length - 1] });
            } else {
              popFrame(null);
            }
            break;
          }
          case 'CallExpression': {
            const callee = node.callee;
            if (!callee || node.optional) { popFrame(null); break; }
            if (callee.type === 'Identifier') {
              const b = env.scopes.resolve(callee);
              if (b === null) {
                if (NUMERIC_GLOBAL_CALLS.has(callee.name)) {
                  popFrame({ plain: true, type: 'number' });
                } else if (PLAIN_STRING_CALLS.has(callee.name)) {
                  popFrame({ plain: true, type: 'string' });
                } else if ((callee.name === 'encodeURI' || callee.name === 'encodeURIComponent') && node.arguments.length === 1) {
                  replaceTop({ kind: 'CALL_URI_ENCODE', fnName: callee.name });
                  stack.push({ kind: 'EVAL', node: node.arguments[0] });
                } else if (callee.name === 'String' && node.arguments.length === 1) {
                  replaceTop({ kind: 'CALL_STRING' });
                  stack.push({ kind: 'EVAL', node: node.arguments[0] });
                } else if (callee.name === 'Boolean') {
                  popFrame({ plain: true, type: 'boolean' });
                } else {
                  popFrame(null);
                }
                break;
              }
              if (b && isSingleAssignment(b) && b.fnNode && !b.dynamic &&
                  !b.fnNode.async && !b.fnNode.generator && !activeBindings.has(b)) {
                const fnBody = b.fnNode.body;
                if (fnBody && fnBody.type !== 'BlockStatement') {
                  activeBindings.add(b);
                  replaceTop({
                    kind: 'UNION',
                    nodes: [fnBody],
                    idx: 0,
                    results: [],
                    waiting: false,
                    appendUndefined: false,
                    nonStringOnly: true,
                    releaseBinding: b,
                  });
                  break;
                }
                if (fnBody && fnBody.type === 'BlockStatement') {
                  const retArgs = [];
                  let hasBareReturn = false;
                  const walkSt = [fnBody];
                  while (walkSt.length > 0) {
                    const cur = walkSt.pop();
                    if (!cur || typeof cur !== 'object') continue;
                    if (cur !== fnBody && (isFunctionNode(cur) || cur.type === 'ClassDeclaration' || cur.type === 'ClassExpression')) {
                      continue;
                    }
                    if (cur.type === 'ReturnStatement') {
                      if (cur.argument) retArgs.push(cur.argument);
                      else hasBareReturn = true;
                      continue;
                    }
                    for (const k in cur) {
                      if (k === 'type' || k === 'start' || k === 'end' || k === 'loc' || k === 'range') continue;
                      const ch = cur[k];
                      if (Array.isArray(ch)) {
                        for (let ci = ch.length - 1; ci >= 0; ci--) {
                          if (ch[ci] && typeof ch[ci] === 'object' && ch[ci].type) walkSt.push(ch[ci]);
                        }
                      } else if (ch && typeof ch === 'object' && ch.type) {
                        walkSt.push(ch);
                      }
                    }
                  }
                  const definitelyExits = blockDefinitelyExits(fnBody);
                  if (retArgs.length === 0) {
                    popFrame(definitelyExits && !hasBareReturn ? null : { values: [undefined] });
                    break;
                  }
                  activeBindings.add(b);
                  replaceTop({
                    kind: 'UNION',
                    nodes: retArgs,
                    idx: 0,
                    results: [],
                    waiting: false,
                    appendUndefined: hasBareReturn || !definitelyExits,
                    nonStringOnly: true,
                    releaseBinding: b,
                  });
                  break;
                }
              }
              popFrame(null);
              break;
            }
            if (callee.type === 'MemberExpression') {
              const m = memberName(callee);
              const obj = callee.object;
              if (obj && obj.type === 'Identifier' && env.scopes.resolve(obj) === null) {
                if (obj.name === 'Math') { popFrame({ plain: true, type: 'number' }); break; }
                if (obj.name === 'Date' && m === 'now') { popFrame({ plain: true, type: 'number' }); break; }
                if (obj.name === 'Number' && (m === 'parseInt' || m === 'parseFloat')) {
                  popFrame({ plain: true, type: 'number' });
                  break;
                }
              }
              if ((m === 'call' || m === 'apply') && obj && obj.type === 'MemberExpression' && !obj.optional) {
                const protoMethod = memberName(obj);
                const protoExpr = obj.object;
                if (protoMethod && protoExpr && protoExpr.type === 'MemberExpression' && !protoExpr.optional &&
                    memberName(protoExpr) === 'prototype' &&
                    protoExpr.object && protoExpr.object.type === 'Identifier' &&
                    env.scopes.resolve(protoExpr.object) === null) {
                  const ctorName = protoExpr.object.name;
                  if ((ctorName === 'Array' && ARRAY_NUMERIC_PROTO_METHODS.has(protoMethod)) ||
                      (ctorName === 'String' && STRING_NUMERIC_PROTO_METHODS.has(protoMethod))) {
                    popFrame({ plain: true, type: 'number' });
                    break;
                  }
                }
              }
              if (m && PLAIN_RESULT_NUMBER_METHODS.has(m)) {
                replaceTop({ kind: 'CALL_NUM_METHOD' });
                stack.push({ kind: 'EVAL', node: obj });
                break;
              }
              if (m === 'replace' && node.arguments.length === 2) {
                replaceTop({ kind: 'CALL_STR_REPLACE', phase: 'recv', arg0: node.arguments[0], arg1: node.arguments[1] });
                stack.push({ kind: 'EVAL', node: obj });
                break;
              }
              if (m && PLAIN_PRESERVING_METHODS.has(m)) {
                replaceTop({ kind: 'CALL_PLAIN_METHOD' });
                stack.push({ kind: 'EVAL', node: obj });
                break;
              }
            }
            popFrame(null);
            break;
          }
          default:
            popFrame(null);
            break;
        }
        break;
      }

      case 'TEMPLATE': {
        if (frame.waitingExpr) {
          frame.waitingExpr = false;
          const r = result;
          if (!r) { popFrame(null); break; }
          if (!isPlainStatic(r)) frame.plain = false;
          if (r.values && frame.acc && frame.acc.length * r.values.length <= MAX_STATIC_VALUES &&
              r.values.every(v => typeof v !== 'symbol')) {
            const next = [];
            for (const a of frame.acc) for (const v of r.values) next.push(a + String(v));
            frame.acc = next;
          } else {
            frame.acc = null;
          }
          if (!frame.acc && !frame.plain) { popFrame(null); break; }
          frame.idx++;
        }
        let aborted = false;
        while (frame.idx < frame.quasis.length) {
          const cooked = frame.quasis[frame.idx].value ? frame.quasis[frame.idx].value.cooked : '';
          if (cooked == null) { popFrame(null); aborted = true; break; }
          if (!isMarkupFree(cooked)) frame.plain = false;
          if (frame.acc) frame.acc = frame.acc.map(a => a + cooked);
          if (frame.idx < frame.exprs.length) {
            frame.waitingExpr = true;
            stack.push({ kind: 'EVAL', node: frame.exprs[frame.idx] });
            break;
          }
          frame.idx++;
        }
        if (!aborted && !frame.waitingExpr) {
          if (frame.acc) popFrame({ values: Array.from(new Set(frame.acc)) });
          else popFrame(frame.plain ? { plain: true, type: 'string' } : null);
        }
        break;
      }

      case 'UNION': {
        if (frame.waiting) {
          frame.waiting = false;
          if (!result || (frame.nonStringOnly && !isNonStringStatic(result))) { popFrame(null); break; }
          frame.results.push(result);
        }
        if (frame.idx < frame.nodes.length) {
          frame.waiting = true;
          stack.push({ kind: 'EVAL', node: frame.nodes[frame.idx++] });
        } else {
          if (frame.appendUndefined) frame.results.push({ values: [undefined] });
          const u = unionStatic(frame.results);
          popFrame(frame.nonStringOnly && !isNonStringStatic(u) ? null : u);
        }
        break;
      }

      case 'SINGLE_BINDING': {
        if (result) popFrame(result);
        else popFrame(lookupMayBeBinding(frame.binding, env));
        break;
      }

      case 'UNARY_NUM': {
        const r = result;
        if (r && r.values && r.values.length === 1 && typeof r.values[0] !== 'bigint' &&
            typeof r.values[0] !== 'symbol') {
          const v = r.values[0];
          popFrame({ values: [frame.operator === '-' ? -v : (frame.operator === '+' ? +v : ~v)] });
        } else {
          popFrame({ plain: true, type: 'number' });
        }
        break;
      }

      case 'BIN_ADD': {
        if (frame.phase === 'left') {
          if (!result) { popFrame(null); break; }
          frame.leftVal = result;
          frame.phase = 'right';
          stack.push({ kind: 'EVAL', node: frame.rightNode });
        } else {
          const l = frame.leftVal;
          const r = result;
          if (!l || !r) { popFrame(null); break; }
          if (l.values && r.values && l.values.length * r.values.length <= MAX_STATIC_VALUES) {
            const out = [];
            let hasSym = false;
            for (const a of l.values) {
              for (const b2 of r.values) {
                if (typeof a === 'symbol' || typeof b2 === 'symbol') { hasSym = true; break; }
                const v = a + b2;
                if (out.indexOf(v) < 0) out.push(v);
              }
              if (hasSym) break;
            }
            popFrame(hasSym ? null : { values: out });
          } else if (isNumericStatic(l) && isNumericStatic(r)) {
            popFrame({ plain: true, type: 'number' });
          } else if (isPlainStatic(l) && isPlainStatic(r)) {
            popFrame({ plain: true, type: 'string' });
          } else {
            popFrame(null);
          }
        }
        break;
      }

      case 'CALL_URI_ENCODE': {
        const r = result;
        if (r && r.values && r.values.length <= MAX_STATIC_VALUES &&
            r.values.every(v => typeof v !== 'symbol')) {
          const fn = frame.fnName === 'encodeURI' ? encodeURI : encodeURIComponent;
          const out = [];
          let ok = true;
          for (let i = 0; i < r.values.length; i++) {
            try {
              const enc = fn(String(r.values[i]));
              if (out.indexOf(enc) < 0) out.push(enc);
            } catch (_) {
              ok = false;
              break;
            }
          }
          if (ok) { popFrame({ values: out }); break; }
        }
        popFrame(frame.fnName === 'encodeURIComponent' ? { plain: true, type: 'string' } : null);
        break;
      }

      case 'CALL_STR_REPLACE': {
        if (frame.phase === 'recv') {
          if (!result || !result.values || !result.values.every(v => typeof v === 'string')) {
            popFrame(null);
            break;
          }
          frame.recvVals = result.values;
          frame.phase = 'arg0';
          stack.push({ kind: 'EVAL', node: frame.arg0 });
        } else if (frame.phase === 'arg0') {
          if (!result || !result.values || !result.values.every(v => typeof v === 'string')) {
            popFrame(null);
            break;
          }
          frame.searchVals = result.values;
          frame.phase = 'arg1';
          stack.push({ kind: 'EVAL', node: frame.arg1 });
        } else {
          if (!result || !result.values || !result.values.every(v => typeof v === 'string') ||
              frame.recvVals.length * frame.searchVals.length * result.values.length > MAX_STATIC_VALUES) {
            popFrame(null);
            break;
          }
          const out = [];
          for (const rv of frame.recvVals) {
            for (const sv of frame.searchVals) {
              for (const rep of result.values) {
                const next = rv.replace(sv, rep);
                if (out.indexOf(next) < 0) out.push(next);
              }
            }
          }
          popFrame({ values: out });
        }
        break;
      }

      case 'CALL_STRING': {
        const r = result;
        if (r && r.values) popFrame({ values: r.values.map(v => String(v)) });
        else popFrame(isPlainStatic(r) ? { plain: true, type: 'string' } : null);
        break;
      }

      case 'CALL_NUM_METHOD': {
        popFrame(isNumericStatic(result) ? { plain: true, type: 'string' } : null);
        break;
      }

      case 'CALL_PLAIN_METHOD': {
        popFrame(isPlainStatic(result) ? { plain: true, type: 'string' } : null);
        break;
      }

      case 'NUMERIC_CHECK_RESULT': {
        popFrame(result ? { plain: true, type: 'number' } : null);
        break;
      }

      case 'NUMERIC_BINDING': {
        const b = frame.binding;
        if (frame.phase === 'start') {
          if (b.dynamic || b.loopStmt || !b.initNode) { popFrame(false); break; }
          if (numericBusy.has(b)) { popFrame(true); break; }
          numericBusy.add(b);
          frame.ownsNumericBusy = true;
          frame.phase = 'init';
          stack.push({ kind: 'EVAL', node: b.initNode });
          break;
        }
        if (frame.phase === 'init') {
          numericBusy.delete(b);
          frame.ownsNumericBusy = false;
          if (!isNumericStatic(result)) { popFrame(false); break; }
          frame.phase = 'refs';
          frame.refIdx = 0;
          frame.waitingRight = false;
        }
        if (frame.phase === 'refs') {
          if (frame.waitingRight) {
            frame.waitingRight = false;
            numericBusy.delete(b);
            frame.ownsNumericBusy = false;
            if (!isNumericStatic(result)) { popFrame(false); break; }
          }
          let pushed = false;
          let failed = false;
          while (frame.refIdx < b.refs.length) {
            const ref = b.refs[frame.refIdx++];
            if (!ref.write) continue;
            const p = ref.parent;
            if (!p) { failed = true; break; }
            if (p.type === 'UpdateExpression') continue;
            if (p.type === 'AssignmentExpression' && ref.key === 'left') {
              if (NUMERIC_BINARY_OPS.has(p.operator.slice(0, -1))) continue;
              if (p.operator === '=' || p.operator === '+=') {
                if (numericBusy.has(b)) { failed = true; break; }
                numericBusy.add(b);
                frame.ownsNumericBusy = true;
                frame.waitingRight = true;
                stack.push({ kind: 'EVAL', node: p.right });
                pushed = true;
                break;
              }
              failed = true;
              break;
            }
            failed = true;
            break;
          }
          if (failed) popFrame(false);
          else if (!pushed) popFrame(true);
        }
        break;
      }

      default:
        popFrame(null);
        break;
    }
  }

  return result;
}

module.exports = {
  traverse,
  analyzeScopes,
  isSingleAssignment,
  isFunctionNode,
  usesFunctionContext,
  isPureExpr,
  staticValue,
  isPlainStatic,
  isMarkupFree,
  memberName,
};
