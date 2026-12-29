// html-templates/ast-utils.js — AST parsing/caching, DOM-vs-plain receiver
// checks, assignment/sink/style site finders, and AST syntax-span extraction.
//
// Uses only the public `../../src/index.js` entry point and `./scopes.js`.

'use strict';

const { parse: parseModule, ast: AST } = require('../../src/index.js');
const { traverse, analyzeScopes, isSingleAssignment } = require('./scopes.js');
const childKeys = AST.childKeys;

// --- AST source resolution ---
//
// Uses the public `parse` entry point (`src/parse.js` — iterative, zero
// external dependencies, exact `start`/`end` byte offsets on every ESTree node).
function parseAst(source, filename, cache) {
  if (cache && cache.ast) return cache.ast;
  const ast = parseModule(source, filename || '<input>.js');
  if (cache) cache.ast = ast;
  return ast;
}

// findAllAssignments(jsSource, filename, astCache?) →
//   Array<{ kind, pos, endPos, line, col, file }>
//
// Walks the AST for `jsSource` and returns every
// syntactically-present innerHTML / outerHTML /
// insertAdjacentHTML / document.write / document.writeln
// site, INCLUDING ones inside:
//
//   * dead branches (`if (false) { el.innerHTML = … }`)
//   * never-called functions
//   * nested closures / class methods
//
// This is the "completeness" half of the completeness /
// precision split: DOM conversion is a source-to-source
// rewrite and must handle every syntactic sink regardless
// of the engine's reachability verdict, because the
// rewrite preserves runtime behaviour and the engine's
// reachability may disagree with what the runtime actually
// executes (refutation is sound w.r.t. a specific model;
// a real execution may take a path the model excluded).
//
// Taint-flow emission, by contrast, is reachability-gated:
// flows behind an SMT-refuted branch are dropped at Layer 5
// or by the post-pass (refuteTrace). That's the precision
// half — false positives matter.
//
// Each record's `pos` / `endPos` match the location the
// transfer function records on innerHtmlAssignments when
// the block IS walked, so the consumer can match records
// by position and merge taint / template info from the
// trace when available.
// True iff `initNode` definitely evaluates to a plain non-DOM JS object/array/primitive.
// Never classify `null` as non-DOM (`let el = null; el = document.body;`).
function isPlainNonDomInit(initNode) {
  if (!initNode) return false;
  if (initNode.type === 'Literal') {
    if (initNode.value === null) return false;
    return true;
  }
  if (initNode.type === 'ObjectExpression' || initNode.type === 'ArrayExpression' ||
      initNode.type === 'TemplateLiteral' ||
      initNode.type === 'ArrowFunctionExpression' || initNode.type === 'FunctionExpression') {
    return true;
  }
  if (initNode.type === 'CallExpression' && initNode.callee &&
      initNode.callee.type === 'MemberExpression' && !initNode.callee.computed &&
      initNode.callee.object && initNode.callee.object.type === 'Identifier' &&
      initNode.callee.object.name === 'Object' &&
      initNode.callee.property && initNode.callee.property.type === 'Identifier' &&
      (initNode.callee.property.name === 'create' || initNode.callee.property.name === 'fromEntries')) {
    return true;
  }
  return false;
}

function getScopes(ast, cache) {
  if (!ast) return null;
  if (cache && cache.scopes && cache.scopes.ast === ast) return cache.scopes;
  const sc = analyzeScopes(ast);
  if (cache) cache.scopes = sc;
  return sc;
}

// Check whether a receiver expression is statically known to be a plain non-DOM
// object via full lexical scope analysis (only truly single-assignment non-null
// plain JS variables are skipped; logical/destructuring/closure reassignments
// invalidate `isSingleAssignment`).
function isKnownNonDomReceiver(recvNode, scopes) {
  if (!recvNode) return false;
  if (isPlainNonDomInit(recvNode)) return true;
  if (recvNode.type !== 'Identifier' || !scopes) return false;
  const b = scopes.resolve(recvNode);
  if (!b || !isSingleAssignment(b)) return false;
  return isPlainNonDomInit(b.initNode);
}

function makeSiteContext(node, parent, grandparent) {
  if (parent && parent.type === 'ExpressionStatement') {
    return {
      parentType: 'ExpressionStatement',
      enclosingStmtType: grandparent ? grandparent.type : null,
      stmtStart: parent.start,
      stmtEnd: parent.end,
    };
  }
  return {
    parentType: parent ? parent.type : null,
    enclosingStmtType: null,
    stmtStart: node.start,
    stmtEnd: node.end,
  };
}

function findAllAssignments(jsSource, filename, astCache, candidateNodes) {
  const ast = getAst(jsSource, filename, astCache);
  if (!ast) return [];
  const scopes = getScopes(ast, astCache);
  const sites = [];
  if (Array.isArray(candidateNodes)) {
    for (let i = 0; i < candidateNodes.length; i++) {
      const node = candidateNodes[i];
      if (!node || typeof node.type !== 'string') continue;
      const pLink = scopes ? scopes.link(node) : null;
      const parent = pLink ? pLink.parent : null;
      const gpLink = (parent && scopes) ? scopes.link(parent) : null;
      const grandparent = gpLink ? gpLink.parent : null;
      const t = node.type;
      if (t === 'AssignmentExpression' && (node.operator === '=' || node.operator === '+=')) {
        const lhs = node.left;
        if (lhs && lhs.type === 'MemberExpression' &&
            !lhs.computed && lhs.property && lhs.property.type === 'Identifier') {
          const name = lhs.property.name;
          if ((name === 'innerHTML' || name === 'outerHTML') && !isKnownNonDomReceiver(lhs.object, scopes)) {
            sites.push(Object.assign(locOf(node, name, filename), makeSiteContext(node, parent, grandparent), {
              receiver: { start: lhs.object.start, end: lhs.object.end },
            }));
          }
        }
      } else if (t === 'CallExpression') {
        const callee = node.callee;
        if (callee && callee.type === 'MemberExpression' &&
            !callee.computed && callee.property && callee.property.type === 'Identifier') {
          const m = callee.property.name;
          if ((m === 'insertAdjacentHTML' || m === 'setHTMLUnsafe' || m === 'write' || m === 'writeln') &&
              !isKnownNonDomReceiver(callee.object, scopes)) {
            sites.push(Object.assign(locOf(node, m, filename), makeSiteContext(node, parent, grandparent)));
          }
        }
      }
    }
    return sites;
  }
  const nodeStack = [ast];
  const parentStack = [null];
  const gpStack = [null];
  let sp = 1;
  while (sp > 0) {
    sp--;
    const node = nodeStack[sp];
    const parent = parentStack[sp];
    const grandparent = gpStack[sp];
    const t = node.type;
    if (t === 'AssignmentExpression' &&
        (node.operator === '=' || node.operator === '+=')) {
      const lhs = node.left;
      if (lhs && lhs.type === 'MemberExpression' &&
          !lhs.computed && lhs.property && lhs.property.type === 'Identifier') {
        const name = lhs.property.name;
        if (name === 'innerHTML' || name === 'outerHTML') {
          if (!isKnownNonDomReceiver(lhs.object, scopes)) {
            sites.push(Object.assign(locOf(node, name, filename), makeSiteContext(node, parent, grandparent), {
              receiver: { start: lhs.object.start, end: lhs.object.end },
            }));
          }
        }
      }
    } else if (t === 'CallExpression') {
      const callee = node.callee;
      if (callee && callee.type === 'MemberExpression' &&
          !callee.computed && callee.property &&
          callee.property.type === 'Identifier') {
        const m = callee.property.name;
        if (m === 'insertAdjacentHTML' || m === 'setHTMLUnsafe' || m === 'write' || m === 'writeln') {
          if (!isKnownNonDomReceiver(callee.object, scopes)) {
            sites.push(Object.assign(locOf(node, m, filename), makeSiteContext(node, parent, grandparent)));
          }
        }
      }
    }

    const keys = childKeys(node);
    for (let ki = keys.length - 1; ki >= 0; ki--) {
      const child = node[keys[ki]];
      if (!child || typeof child !== 'object') continue;
      if (Array.isArray(child)) {
        for (let ci = child.length - 1; ci >= 0; ci--) {
          const c = child[ci];
          if (c && typeof c === 'object' && typeof c.type === 'string') {
            nodeStack[sp] = c;
            parentStack[sp] = node;
            gpStack[sp] = parent;
            sp++;
          }
        }
      } else if (typeof child.type === 'string') {
        nodeStack[sp] = child;
        parentStack[sp] = node;
        gpStack[sp] = parent;
        sp++;
      }
    }
  }
  return sites;
}

// walkAll(node, visitor) — iterative O(1)-stack pre-order AST walker
// covering every child node kind the template extractor cares about.
function walkAll(root, visitor) {
  if (!root || typeof root.type !== 'string') return;
  const nodeStack = [root];
  const parentStack = [null];
  const gpStack = [null];
  let sp = 1;
  while (sp > 0) {
    sp--;
    const node = nodeStack[sp];
    const parent = parentStack[sp];
    const grandparent = gpStack[sp];
    visitor(node, parent, grandparent);
    const keys = childKeys(node);
    for (let ki = keys.length - 1; ki >= 0; ki--) {
      const child = node[keys[ki]];
      if (!child || typeof child !== 'object') continue;
      if (Array.isArray(child)) {
        for (let ci = child.length - 1; ci >= 0; ci--) {
          const c = child[ci];
          if (c && typeof c === 'object' && typeof c.type === 'string') {
            nodeStack[sp] = c;
            parentStack[sp] = node;
            gpStack[sp] = parent;
            sp++;
          }
        }
      } else if (typeof child.type === 'string') {
        nodeStack[sp] = child;
        parentStack[sp] = node;
        gpStack[sp] = parent;
        sp++;
      }
    }
  }
}

// Iterative check whether `root` (node or array of nodes) contains any
// free identifier reference to `name` (ignoring non-computed property keys,
// object literal non-computed keys, and labels). Conservative when uncertain.
function referencesIdentifier(root, name) {
  if (!root || !name) return false;
  const stack = Array.isArray(root) ? root.slice() : [root];
  let sp = stack.length;
  while (sp > 0) {
    sp--;
    const node = stack[sp];
    if (!node || typeof node.type !== 'string') continue;
    const t = node.type;
    if (t === 'Identifier') {
      if (node.name === name) return true;
      continue;
    }
    if (t === 'MemberExpression') {
      if (node.object) stack[sp++] = node.object;
      if (node.computed && node.property) stack[sp++] = node.property;
      continue;
    }
    if (t === 'Property') {
      if (node.computed && node.key) stack[sp++] = node.key;
      if (node.value) stack[sp++] = node.value;
      continue;
    }
    if (t === 'MethodDefinition' || t === 'PropertyDefinition') {
      if (node.computed && node.key) stack[sp++] = node.key;
      if (node.value) stack[sp++] = node.value;
      continue;
    }
    if (t === 'LabeledStatement') {
      if (node.body) stack[sp++] = node.body;
      continue;
    }
    if (t === 'BreakStatement' || t === 'ContinueStatement') {
      continue;
    }
    const keys = childKeys(node);
    for (let ki = 0; ki < keys.length; ki++) {
      const child = node[keys[ki]];
      if (!child || typeof child !== 'object') continue;
      if (Array.isArray(child)) {
        for (let i = 0; i < child.length; i++) {
          const c = child[i];
          if (c && typeof c === 'object' && typeof c.type === 'string') stack[sp++] = c;
        }
      } else if (typeof child.type === 'string') {
        stack[sp++] = child;
      }
    }
  }
  return false;
}

function isSideEffectFreeInit(init) {
  if (!init) return true;
  if (init.type === 'Literal') return true;
  if (init.type === 'Identifier' && init.name === 'undefined') return true;
  if (init.type === 'TemplateLiteral' && init.expressions.length === 0) return true;
  return false;
}

function isPureStringLiteral(node) {
  if (!node) return null;
  if (node.type === 'Literal' && typeof node.value === 'string') return node.value;
  if (node.type === 'TemplateLiteral' && node.expressions.length === 0) {
    return node.quasis.map(q => q.value.cooked).join('');
  }
  return null;
}

function locOf(node, kind, filename) {
  const startLoc = node.loc && node.loc.start;
  return {
    kind,
    pos: node.start,
    endPos: node.end,
    line: startLoc ? startLoc.line : 0,
    col:  startLoc ? startLoc.column + 1 : 0,
    file: filename,
  };
}

// Iterative O(1)-stack walk looking for the innermost statement list
// that contains `pos`. Returns `{ stmts, index }` where `stmts[index]`
// is the ExpressionStatement containing the site, or null.
function findEnclosingStmtList(root, pos) {
  if (!root || typeof root.type !== 'string') return null;
  let bestMatch = null;
  const nodeStack = [root];
  const stmtStack = [Array.isArray(root.body) ? root.body : null];
  let sp = 1;
  while (sp > 0) {
    sp--;
    const n = nodeStack[sp];
    const currentStmts = stmtStack[sp];
    if (!n || typeof n.type !== 'string') continue;
    if (n.start > pos || n.end <= pos) continue;

    let listHere = currentStmts;
    const t = n.type;
    if ((t === 'Program' || t === 'BlockStatement' ||
         t === 'StaticBlock') && Array.isArray(n.body)) {
      listHere = n.body;
    } else if (t === 'SwitchCase' && Array.isArray(n.consequent)) {
      listHere = n.consequent;
    } else if ((t === 'FunctionDeclaration' ||
                t === 'FunctionExpression' ||
                t === 'ArrowFunctionExpression') &&
               n.body && n.body.type === 'BlockStatement' && Array.isArray(n.body.body)) {
      listHere = n.body.body;
    }

    if (t === 'ExpressionStatement') {
      if (n.start <= pos && n.end > pos) {
        const idx = currentStmts ? currentStmts.indexOf(n) : -1;
        if (idx >= 0) bestMatch = { stmts: currentStmts, index: idx };
        else bestMatch = { stmts: [n], index: 0 };
      }
    }

    const keys = childKeys(n);
    for (let ki = keys.length - 1; ki >= 0; ki--) {
      const child = n[keys[ki]];
      if (!child || typeof child !== 'object') continue;
      if (Array.isArray(child)) {
        for (let ci = child.length - 1; ci >= 0; ci--) {
          const c = child[ci];
          if (c && typeof c === 'object' && typeof c.type === 'string' &&
              c.start <= pos && c.end > pos) {
            nodeStack[sp] = c;
            stmtStack[sp] = listHere;
            sp++;
          }
        }
      } else if (typeof child.type === 'string' &&
                 child.start <= pos && child.end > pos) {
        nodeStack[sp] = child;
        stmtStack[sp] = listHere;
        sp++;
      }
    }
  }
  return bestMatch;
}

function getAst(jsSource, filename, astCache) {
  return parseAst(jsSource, filename, astCache);
}

// findAllHtmlSinkCalls — O(1)-stack AST scan locating every
// `*.insertAdjacentHTML(...)`, `*.setHTMLUnsafe(...)`, and
// `*.createContextualFragment(...)` call expression in `jsSource` (including
// inside uncalled/exported helper functions that `trace.calls` did not execute).
function matchHtmlSinkCallNode(n, filename, scopes) {
  if (!n || n.type !== 'CallExpression' || !n.callee || n.callee.type !== 'MemberExpression' ||
      n.callee.computed || !n.callee.property || n.callee.property.type !== 'Identifier') return null;
  const mName = n.callee.property.name;
  if ((mName !== 'insertAdjacentHTML' && mName !== 'setHTMLUnsafe' && mName !== 'createContextualFragment') ||
      isKnownNonDomReceiver(n.callee.object, scopes)) return null;
  const posLit = (mName === 'insertAdjacentHTML' && Array.isArray(n.arguments) && n.arguments.length >= 2)
    ? isPureStringLiteral(n.arguments[0])
    : null;
  return {
    file: filename || '<input>.js',
    methodName: mName,
    pos: n.start,
    endPos: n.end,
    posLit,
    syntax: {
      kind: 'call',
      start: n.start,
      end: n.end,
      callee: { start: n.callee.start, end: n.callee.end, isSeq: n.callee.type === 'SequenceExpression' },
      receiver: { start: n.callee.object.start, end: n.callee.object.end, isSeq: n.callee.object.type === 'SequenceExpression' },
      method: mName,
      args: Array.isArray(n.arguments)
        ? n.arguments.map(a => ({ start: a.start, end: a.end, isSeq: a.type === 'SequenceExpression' }))
        : [],
    },
  };
}

function findAllHtmlSinkCalls(jsSource, filename, cache, candidateNodes) {
  const ast = parseAst(jsSource, filename, cache);
  if (!ast) return [];
  const scopes = getScopes(ast, cache);
  const out = [];
  if (Array.isArray(candidateNodes)) {
    for (let i = 0; i < candidateNodes.length; i++) {
      const rec = matchHtmlSinkCallNode(candidateNodes[i], filename, scopes);
      if (rec) out.push(rec);
    }
    return out;
  }
  const stack = [ast];
  let sp = 1;
  while (sp > 0) {
    sp--;
    const n = stack[sp];
    const rec = matchHtmlSinkCallNode(n, filename, scopes);
    if (rec) out.push(rec);
    const keys = childKeys(n);
    for (let ki = keys.length - 1; ki >= 0; ki--) {
      const v = n[keys[ki]];
      if (!v || typeof v !== 'object') continue;
      if (Array.isArray(v)) {
        for (let i = v.length - 1; i >= 0; i--) {
          const c = v[i];
          if (c && typeof c === 'object' && typeof c.type === 'string') stack[sp++] = c;
        }
      } else if (typeof v.type === 'string') {
        stack[sp++] = v;
      }
    }
  }
  return out;
}

function buildSyntaxSpanRecord(node) {
  if (node.type === 'CallExpression' || node.type === 'NewExpression') {
    const callee = node.callee;
    const isMember = !!(callee && callee.type === 'MemberExpression' &&
      !callee.computed && callee.property && callee.property.type === 'Identifier');
    return {
      kind: node.type === 'NewExpression' ? 'new' : 'call',
      start: node.start,
      end: node.end,
      callee: callee ? { start: callee.start, end: callee.end, isSeq: callee.type === 'SequenceExpression' } : null,
      receiver: isMember ? { start: callee.object.start, end: callee.object.end, isSeq: callee.object.type === 'SequenceExpression' } : null,
      method: isMember ? callee.property.name : null,
      args: Array.isArray(node.arguments)
        ? node.arguments.map(a => ({ start: a.start, end: a.end, isSeq: a.type === 'SequenceExpression' }))
        : [],
    };
  }
  if (node.type === 'ImportExpression') {
    const args = [];
    if (node.source) {
      args.push({ start: node.source.start, end: node.source.end, isSeq: node.source.type === 'SequenceExpression' });
    }
    if (node.options) {
      args.push({ start: node.options.start, end: node.options.end, isSeq: node.options.type === 'SequenceExpression' });
    }
    return {
      kind: 'import',
      start: node.start,
      end: node.end,
      callee: null,
      receiver: null,
      method: 'import',
      args,
    };
  }
  const isStrLit = !!(node.right && node.right.type === 'Literal' && typeof node.right.value === 'string');
  return {
    kind: 'assign',
    start: node.start,
    end: node.end,
    operator: node.operator,
    left: node.left ? { start: node.left.start, end: node.left.end, isSeq: node.left.type === 'SequenceExpression' } : null,
    right: node.right ? { start: node.right.start, end: node.right.end, isSeq: node.right.type === 'SequenceExpression' } : null,
    rightIsStringLiteral: isStrLit,
    rightStringValue: isStrLit ? node.right.value : null,
  };
}

// extractSyntaxSpans(jsSource, filename, astCache, wantedSpans, nodeBySpan?) —
// Iterative AST lookup returning exact `{ start, end }` spans for
// `CallExpression`, `NewExpression`, `ImportExpression`, and `AssignmentExpression`
// nodes matching the requested `wantedSpans` (Map<number, Set<number>> mapping
// `pos -> Set<endPos>`). When the caller already indexed nodes into `nodeBySpan`
// (`Map<"start:end", Node>`), resolves in O(|wantedSpans|) without walking the AST again.
function extractSyntaxSpans(jsSource, filename, astCache, wantedSpans, nodeBySpan) {
  const bySpan = Object.create(null);
  if (!wantedSpans || wantedSpans.size === 0) return bySpan;
  const isSyntaxSpanNode = (n) => !!(n && (
    n.type === 'CallExpression' || n.type === 'NewExpression' ||
    n.type === 'ImportExpression' || n.type === 'AssignmentExpression'
  ));
  if (nodeBySpan && typeof nodeBySpan.get === 'function') {
    for (const [reqStart, endSet] of wantedSpans) {
      for (const reqEnd of endSet) {
        let node = nodeBySpan.get(reqStart + ':' + reqEnd);
        if (!node && reqEnd > reqStart && jsSource[reqEnd - 1] === ';' && !endSet.has(reqEnd - 1)) {
          node = nodeBySpan.get(reqStart + ':' + (reqEnd - 1));
        }
        if (isSyntaxSpanNode(node)) {
          bySpan[reqStart + ':' + reqEnd] = buildSyntaxSpanRecord(node);
        }
      }
    }
    return bySpan;
  }
  const ast = getAst(jsSource, filename, astCache);
  if (!ast) return bySpan;

  const stack = [ast];
  let sp = 1;
  while (sp > 0) {
    sp--;
    const node = stack[sp];
    if (isSyntaxSpanNode(node) && wantedSpans.has(node.start)) {
      const endSet = wantedSpans.get(node.start);
      let matchedEnd = null;
      if (endSet.has(node.end)) {
        matchedEnd = node.end;
      } else {
        for (const reqEnd of endSet) {
          if (reqEnd === node.end + 1 && jsSource[node.end] === ';') {
            matchedEnd = reqEnd;
            break;
          }
        }
      }
      if (matchedEnd !== null) {
        bySpan[node.start + ':' + matchedEnd] = buildSyntaxSpanRecord(node);
      }
    }

    const keys = childKeys(node);
    for (let ki = keys.length - 1; ki >= 0; ki--) {
      const child = node[keys[ki]];
      if (!child || typeof child !== 'object') continue;
      if (Array.isArray(child)) {
        for (let ci = child.length - 1; ci >= 0; ci--) {
          const c = child[ci];
          if (c && typeof c === 'object' && typeof c.type === 'string') stack[sp++] = c;
        }
      } else if (typeof child.type === 'string') {
        stack[sp++] = child;
      }
    }
  }
  return bySpan;
}

function matchStyleSetAttrCallNode(n, filename, scopes) {
  if (!n || n.type !== 'CallExpression' || !n.callee || n.callee.type !== 'MemberExpression' ||
      n.callee.computed || !n.callee.property || n.callee.property.type !== 'Identifier') return null;
  const mName = n.callee.property.name;
  if ((mName !== 'setAttribute' && mName !== 'setAttributeNS') ||
      isKnownNonDomReceiver(n.callee.object, scopes)) return null;
  const isNS = mName === 'setAttributeNS';
  const attrIdx = isNS ? 1 : 0;
  const valIdx = isNS ? 2 : 1;
  if (!Array.isArray(n.arguments) || n.arguments.length <= valIdx) return null;
  const attrLit = isPureStringLiteral(n.arguments[attrIdx]);
  if (attrLit === null) return null;
  const lowerAttr = attrLit.toLowerCase();
  const normAttr = isNS && lowerAttr.indexOf(':') >= 0
    ? lowerAttr.slice(lowerAttr.indexOf(':') + 1)
    : lowerAttr;
  if (normAttr !== 'style') return null;
  return {
    file: filename || '<input>.js',
    methodName: mName,
    pos: n.start,
    endPos: n.end,
    valIdx,
    valLit: isPureStringLiteral(n.arguments[valIdx]),
    syntax: {
      kind: 'call',
      start: n.start,
      end: n.end,
      callee: { start: n.callee.start, end: n.callee.end, isSeq: n.callee.type === 'SequenceExpression' },
      receiver: { start: n.callee.object.start, end: n.callee.object.end, isSeq: n.callee.object.type === 'SequenceExpression' },
      method: mName,
      args: n.arguments.map(a => ({ start: a.start, end: a.end, isSeq: a.type === 'SequenceExpression' })),
    },
  };
}

// findAllStyleSetAttrCalls(jsSource, filename, cache, candidateNodes?) —
// iterative AST walker locating `el.setAttribute('style', ...)` and
// `el.setAttributeNS(ns, 'style', ...)` calls across the file (including
// uncalled/exported helper functions) so dom-convert can rewrite them to
// CSP-safe `style.setProperty` / `style.cssText`.
function findAllStyleSetAttrCalls(jsSource, filename, cache, candidateNodes) {
  const ast = parseAst(jsSource, filename, cache);
  if (!ast) return [];
  const scopes = getScopes(ast, cache);
  const out = [];
  if (Array.isArray(candidateNodes)) {
    for (let i = 0; i < candidateNodes.length; i++) {
      const rec = matchStyleSetAttrCallNode(candidateNodes[i], filename, scopes);
      if (rec) out.push(rec);
    }
    return out;
  }
  const stack = [ast];
  let sp = 1;
  while (sp > 0) {
    sp--;
    const n = stack[sp];
    const rec = matchStyleSetAttrCallNode(n, filename, scopes);
    if (rec) out.push(rec);
    const keys = childKeys(n);
    for (let ki = keys.length - 1; ki >= 0; ki--) {
      const v = n[keys[ki]];
      if (!v || typeof v !== 'object') continue;
      if (Array.isArray(v)) {
        for (let i = v.length - 1; i >= 0; i--) {
          const c = v[i];
          if (c && typeof c === 'object' && typeof c.type === 'string') stack[sp++] = c;
        }
      } else if (typeof v.type === 'string') {
        stack[sp++] = v;
      }
    }
  }
  return out;
}

// TypeDB-first helper predicates for `findAllStyleElementInjections`.
// When a call site was walked by the engine (`typeInfo.walkedCallSpans`), the
// TypeDB resolution from `trace.calls` is authoritative — aliased `Document`
// receivers (`const d = document; d.createElement(tag)`) match by type, while
// shadowed plain JS objects (`const document = { createElement() {} }`) are
// rejected. Pure syntactic matching is used ONLY as an uncalled-function fallback.
function callSpanKey(node) {
  return node ? (node.start + ':' + node.end) : '';
}

function isCreateStyleElementCall(node, typeInfo, scopes) {
  if (!node || node.type !== 'CallExpression') return false;
  const key = callSpanKey(node);
  if (typeInfo) {
    if (typeInfo.styleCreateSpans && typeInfo.styleCreateSpans.has(key)) return true;
    if (typeInfo.walkedCallSpans && typeInfo.walkedCallSpans.has(key)) return false;
  }
  // Uncalled-function fallback: require non-shadowed `createElement("style")` on a non-plain receiver.
  const c = node.callee;
  if (!c || c.type !== 'MemberExpression' || c.computed) return false;
  if (scopes && isKnownNonDomReceiver(c.object, scopes)) return false;
  if (!c.property || c.property.type !== 'Identifier' || c.property.name !== 'createElement') return false;
  if (!Array.isArray(node.arguments) || node.arguments.length < 1) return false;
  const tagLit = isPureStringLiteral(node.arguments[0]);
  return tagLit !== null && tagLit.toLowerCase() === 'style';
}

function isCreateTextNodeCall(node, typeInfo) {
  if (!node || node.type !== 'CallExpression') return false;
  if (!Array.isArray(node.arguments) || node.arguments.length !== 1) return false;
  const key = callSpanKey(node);
  if (typeInfo) {
    if (typeInfo.textNodeCreateSpans && typeInfo.textNodeCreateSpans.has(key)) return true;
    if (typeInfo.walkedCallSpans && typeInfo.walkedCallSpans.has(key)) return false;
  }
  const c = node.callee;
  if (!c || c.type !== 'MemberExpression' || c.computed) return false;
  if (!c.property || c.property.type !== 'Identifier' || c.property.name !== 'createTextNode') return false;
  return true;
}

function isDomAppendCall(callNode, typeInfo) {
  if (!callNode || callNode.type !== 'CallExpression') return false;
  const key = callSpanKey(callNode);
  if (typeInfo) {
    if (typeInfo.domAppendSpans && typeInfo.domAppendSpans.has(key)) return true;
    if (typeInfo.walkedCallSpans && typeInfo.walkedCallSpans.has(key)) return false;
  }
  return !!(callNode.callee && callNode.callee.type === 'MemberExpression' && !callNode.callee.computed &&
    callNode.callee.property && callNode.callee.property.type === 'Identifier' &&
    (callNode.callee.property.name === 'appendChild' || callNode.callee.property.name === 'append'));
}

// findAllStyleElementInjections(jsSource, filename, cache, typeInfo?) —
// iterative AST + TypeDB finder locating self-contained `HTMLStyleElement`
// injection blocks (`const s = doc.createElement(tag); s.textContent = ...;
// parent.appendChild(s);`) whose binding `s` is used exclusively for CSS text
// injection and DOM appending, so dom-convert can replace them with CSP-safe
// Constructable Stylesheets (`new CSSStyleSheet()` + `replaceSync` +
// `adoptedStyleSheets`).
function findAllStyleElementInjections(jsSource, filename, cache, typeInfo) {
  const ast = parseAst(jsSource, filename, cache);
  if (!ast) return [];
  const scopes = getScopes(ast, cache);
  if (!scopes) return [];

  // Pass 1: find candidate single-assignment local declarations initialized by
  // a TypeDB-proven `HTMLStyleElement` creation (or uncalled `createElement('style')` fallback).
  const bindingByIdNode = new Map();
  for (const b of scopes.bindings) {
    if (b && b.idNode) bindingByIdNode.set(b.idNode, b);
  }
  const candidates = [];
  traverse(ast, (n) => {
    if (n.type !== 'VariableDeclaration' || !Array.isArray(n.declarations)) return;
    for (const d of n.declarations) {
      if (d && d.id && d.id.type === 'Identifier' && isCreateStyleElementCall(d.init, typeInfo, scopes)) {
        const b = bindingByIdNode.get(d.id);
        if (b && isSingleAssignment(b)) {
          candidates.push({
            varName: d.id.name,
            binding: b,
            createNode: d.init,
          });
        }
      }
    }
  });

  if (candidates.length === 0) return [];

  // Pass 2: using scope-resolved `binding.refs` (automatically excluding all
  // `catch`, `for`, `class`, destructuring, and inner-block shadows), verify
  // EVERY reference to the binding is either a CSS write or a single-arg DOM append.
  const out = [];
  for (const cand of candidates) {
    const targetName = cand.varName;
    const writes = [];
    const appends = [];
    let textNodeAppends = 0;
    let valid = true;

    for (const ref of cand.binding.refs) {
      const n = ref.node;
      const parent = ref.parent;
      const propKey = ref.key;
      const gpLink = parent ? scopes.link(parent) : null;
      const gp = gpLink ? gpLink.parent : null;
      const gpKey = gpLink ? gpLink.key : null;

      // Allowed use 1: `s.textContent = expr` / `s.innerHTML = expr` / `s.innerText = expr`
      // or `s.appendChild(doc.createTextNode(expr))`.
      if (parent && parent.type === 'MemberExpression' && propKey === 'object' && !parent.computed &&
          parent.property && parent.property.type === 'Identifier') {
        const pName = parent.property.name;
        if ((pName === 'textContent' || pName === 'innerHTML' || pName === 'innerText') &&
            gp && gp.type === 'AssignmentExpression' && gp.operator === '=' && gpKey === 'left') {
          writes.push({
            kind: pName,
            start: gp.start,
            end: gp.end,
            exprStart: gp.right.start,
            exprEnd: gp.right.end,
            exprIsSeq: gp.right.type === 'SequenceExpression',
          });
          continue;
        }
        if (pName === 'appendChild' && gp && gp.type === 'CallExpression' && gpKey === 'callee' &&
            Array.isArray(gp.arguments) && gp.arguments.length === 1 &&
            isCreateTextNodeCall(gp.arguments[0], typeInfo)) {
          const textArg = gp.arguments[0].arguments[0];
          textNodeAppends++;
          writes.push({
            kind: 'appendChildText',
            start: gp.start,
            end: gp.end,
            exprStart: textArg.start,
            exprEnd: textArg.end,
            exprIsSeq: textArg.type === 'SequenceExpression',
          });
          continue;
        }
      }
      // Allowed use 2: `parent.appendChild(s)` or `parent.append(s)` (TypeDB-verified when walked)
      if (parent && parent.type === 'CallExpression' && propKey === 'arguments' &&
          Array.isArray(parent.arguments) && parent.arguments.length === 1 &&
          parent.arguments[0] === n &&
          isDomAppendCall(parent, typeInfo)) {
        const pObj = parent.callee.object;
        appends.push({
          start: parent.start,
          end: parent.end,
          parentStart: pObj.start,
          parentEnd: pObj.end,
          parentIsSeq: pObj.type === 'SequenceExpression',
        });
        continue;
      }
      valid = false;
      break;
    }

    if (valid && writes.length > 0 && appends.length > 0 && textNodeAppends <= 1) {
      out.push({
        varName: targetName,
        createSpan: { start: cand.createNode.start, end: cand.createNode.end },
        writes,
        appends,
      });
    }
  }

  return out;
}

module.exports = {
  parseAst,
  getAst,
  findAllAssignments,
  walkAll,
  referencesIdentifier,
  isSideEffectFreeInit,
  isPureStringLiteral,
  locOf,
  findEnclosingStmtList,
  findAllHtmlSinkCalls,
  extractSyntaxSpans,
  findAllStyleSetAttrCalls,
  findAllStyleElementInjections,
};
