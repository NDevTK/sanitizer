// dead-code.js — Assumption-aware semantic & lexical dead-code analyzer.
//
// Combines the engine's whole-program `trace.reachability` (SMT-refuted
// branches, type-narrowing contradictions, constant folding, and uninvoked
// functions) with `api.ast` lexical scope analysis (`findUnusedBindings`,
// `hasDirectEval`, `hasWith`) to report:
//
//   * `unreachable-function`  — functions/methods whose body is never reached
//   * `unreachable-branch`    — dead `if` branches, `switch` cases, `catch`
//                               clauses, and loop bodies inside reachable code
//   * `unreachable-statement` — dead statements inside reachable blocks (e.g.
//                               after `return`/`throw` or proved-false guards)
//   * `unused-binding`        — unreferenced local bindings and unused
//                               destructured parameter keys (`{ used, dead }`)
//
// Every finding carries an explicit soundness verdict (`provably-dead` vs
// `assumed-dead`) backed by `trace.assumptions`:
//   - Value-uncertainty assumptions (`attacker-input`, `network`,
//     `ui-interaction`, `environmental`, `runtime-time`, etc.) do NOT weaken
//     reachability proofs because the engine explores all feasible values.
//   - Soundness / missed-path assumptions (`opaque-call`, `code-from-data`,
//     `external-module`, `unimplemented`, `budget-exceeded`,
//     `unsolvable-math`, `heap-escape`) or `trace.partial === true` downgrade
//     reachability findings to `assumed-dead` with exact `blockingAssumptionIds`.
//   - Local lexical `unused-binding` findings remain `provably-dead` unless
//     the script uses direct `eval` or `with`.
//
// Public API (exposed via `api.analysis.deadCode` / `jsanalyze/analysis`):
//   const report = await deadCode.analyze(input, options?);
//   const report = deadCode.analyzeTrace(trace, input, options?);
//
// Strictly iterative; imports only the public core API (`../src/index.js`).

'use strict';

const { analyze: runAnalyze, ast, html, defaultTypeDB: TDB, REASONS } = require('../src/index.js');

// Assumptions that can cause a concrete execution to reach code the analyzer
// marked unreachable (missed call targets, unmodeled syntax, dynamic code,
// stopped budgets, or unresolved SMT branches).
const REACHABILITY_BLOCKING_REASONS = Object.freeze([
  REASONS.OPAQUE_CALL,
  REASONS.CODE_FROM_DATA,
  REASONS.EXTERNAL_MODULE,
  REASONS.UNIMPLEMENTED,
  REASONS.BUDGET_EXCEEDED,
  REASONS.UNSOLVABLE_MATH,
  REASONS.HEAP_ESCAPE,
]);
const BLOCKING_REASON_SET = new Set(REACHABILITY_BLOCKING_REASONS);

const NON_JS_ASSET_RE = /\.(css|scss|less|sass|svg|json|txt|md|xml|map|wasm|png|jpe?g|gif|webp|ico|woff2?|ttf|otf|eot)$/i;
const HTML_FILE_RE = /\.html?$/i;

const JS_SCRIPT_MIME_RE = /^(?:text\/javascript|application\/javascript|application\/ecmascript|text\/ecmascript|module|text\/jscript|text\/livescript|text\/x-javascript|application\/x-javascript|text\/javascript1\.[0-5])$/i;

function isExecutableScriptAttrs(attrs) {
  if (!Array.isArray(attrs)) return true;
  for (let i = 0; i < attrs.length; i++) {
    const a = attrs[i];
    if (!a || !a.name) continue;
    const n = a.name.toLowerCase();
    if (n === 'type') {
      const val = String(a.value || '').trim().split(';')[0].trim();
      if (val && !JS_SCRIPT_MIME_RE.test(val)) return false;
    }
  }
  return true;
}

function isModuleScriptAttrs(attrs) {
  if (!Array.isArray(attrs)) return false;
  for (let i = 0; i < attrs.length; i++) {
    const a = attrs[i];
    if (a && a.name && a.name.toLowerCase() === 'type') {
      return String(a.value || '').trim().toLowerCase() === 'module';
    }
  }
  return false;
}

function countNewlines(src, from, to) {
  let n = 0;
  for (let i = from; i < to; i++) {
    if (src.charCodeAt(i) === 10) n++;
  }
  return n;
}

// Extract inline <script> bodies from an HTML document, padded with leading
// newlines so line/column coordinates match `trace.reachability` 1-to-1.
function extractInlineHtmlScripts(htmlSource, filename) {
  const out = [];
  const toks = html.tokenize(htmlSource);
  for (let i = 0; i < toks.length; i++) {
    const t = toks[i];
    if (t.type !== 'start' || t.ignored || t.inert) continue;
    if (t.tagName !== 'script' || t.ns === 'mathml') continue;
    const attrs = t.attrs || [];
    const hasSrc = attrs.some(a => a && a.name && (a.name === 'src' || (t.ns === 'svg' && (a.name === 'href' || a.name === 'xlink:href'))));
    if (hasSrc || !isExecutableScriptAttrs(attrs)) continue;
    // Collect raw text until matching </script>
    let body = '';
    let bodyStart = -1;
    for (let j = i + 1; j < toks.length; j++) {
      const nt = toks[j];
      if (nt.type === 'end' && nt.tagName === 'script') { i = j; break; }
      if (nt.type === 'text') {
        if (bodyStart < 0 && typeof nt.start === 'number') bodyStart = nt.start;
        body += nt.value || '';
      }
    }
    if (bodyStart >= 0 && body.trim().length > 0) {
      const padLines = countNewlines(htmlSource, 0, bodyStart);
      out.push({
        file: filename,
        source: '\n'.repeat(padLines) + body,
        isModule: isModuleScriptAttrs(attrs),
      });
    }
  }
  return out;
}

// Normalize `input` (string or `{ [file]: source }` project map) into a list
// of JS parse units `{ file, source, isModule }` matching how `analyze()` names
// files in `trace.reachability`.
function collectScriptUnits(input, options) {
  const units = [];
  const forcedType = options && options.inputType;
  const forcedSourceType = options && options.sourceType;

  if (typeof input === 'string') {
    const isHtml = forcedType === 'html' || (forcedType !== 'js' && html.sniffHtml(input));
    if (isHtml) {
      const scripts = extractInlineHtmlScripts(input, '<input>.html');
      for (let i = 0; i < scripts.length; i++) units.push(scripts[i]);
    } else {
      units.push({
        file: '<input>.js',
        source: input,
        isModule: forcedSourceType === 'module',
      });
    }
    return units;
  }

  if (input && typeof input === 'object' && !Array.isArray(input)) {
    const names = Object.keys(input).sort();
    for (let i = 0; i < names.length; i++) {
      const file = names[i];
      const src = input[file];
      if (typeof src !== 'string' || NON_JS_ASSET_RE.test(file)) continue;
      if (HTML_FILE_RE.test(file)) {
        const scripts = extractInlineHtmlScripts(src, file);
        for (let si = 0; si < scripts.length; si++) units.push(scripts[si]);
      } else {
        units.push({
          file,
          source: src,
          isModule: forcedSourceType === 'module' || /\.mjs$/i.test(file),
        });
      }
    }
  }
  return units;
}

function cmpPos(lineA, colA, lineB, colB) {
  if (lineA !== lineB) return lineA - lineB;
  return colA - colB;
}

function locContainsPoint(node, line, col) {
  if (!node || !node.loc || !node.loc.start || !node.loc.end) return false;
  const s = node.loc.start;
  const e = node.loc.end;
  return cmpPos(s.line, s.column, line, col) <= 0 && cmpPos(line, col, e.line, e.column) <= 0;
}

function locContainsNode(outer, inner) {
  if (!outer || !inner || !outer.loc || !inner.loc) return false;
  return cmpPos(outer.loc.start.line, outer.loc.start.column, inner.loc.start.line, inner.loc.start.column) <= 0 &&
    cmpPos(inner.loc.end.line, inner.loc.end.column, outer.loc.end.line, outer.loc.end.column) <= 0;
}

function nodeLocation(file, node) {
  const s = (node && node.loc && node.loc.start) || { line: 0, column: 0 };
  const e = (node && node.loc && node.loc.end) || s;
  return Object.freeze({
    file,
    line: s.line,
    col: s.column,
    endLine: e.line,
    endCol: e.column,
    pos: (node && typeof node.start === 'number') ? node.start : -1,
    endPos: (node && typeof node.end === 'number') ? node.end : -1,
  });
}

function snippetForNode(source, node) {
  if (typeof source !== 'string' || !node) return '';
  let raw = '';
  if (typeof node.start === 'number' && typeof node.end === 'number' && node.start >= 0 && node.end >= node.start) {
    raw = source.slice(node.start, Math.min(node.end, node.start + 140));
  } else if (node.loc && node.loc.start) {
    const lines = source.split('\n');
    raw = lines[node.loc.start.line - 1] || '';
  }
  const firstLine = raw.split(/\r?\n/)[0].trim();
  return firstLine.length > 100 ? firstLine.slice(0, 97) + '...' : firstLine;
}

function inferFunctionName(fnNode, parent) {
  if (fnNode && fnNode.id && fnNode.id.name) return fnNode.id.name;
  if (!parent) return null;
  if (parent.type === 'VariableDeclarator' && parent.id && parent.id.type === 'Identifier') {
    return parent.id.name;
  }
  if (parent.type === 'MethodDefinition' || parent.type === 'Property' || parent.type === 'PropertyDefinition') {
    if (parent.key && !parent.computed && parent.key.type === 'Identifier') return parent.key.name;
    if (parent.key && parent.key.type === 'Literal') return String(parent.key.value);
  }
  if (parent.type === 'AssignmentExpression' && parent.right === fnNode && parent.left) {
    if (parent.left.type === 'Identifier') return parent.left.name;
    if (parent.left.type === 'MemberExpression') {
      const m = ast.memberName(parent.left);
      if (m) return m;
    }
  }
  return null;
}

// Group `trace.reachability` by file, coalescing duplicate entries at the same
// `(line, col)` so any `'reachable'` observation wins over `'unreachable'`.
function indexTraceReachability(trace) {
  const byFile = new Map(); // file -> Map<"line:col", { line, col, reachable }>
  if (!trace || !(trace.reachability instanceof Map)) return byFile;
  for (const [loc, status] of trace.reachability) {
    if (!loc || !loc.file || typeof loc.line !== 'number') continue;
    let fileMap = byFile.get(loc.file);
    if (!fileMap) {
      fileMap = new Map();
      byFile.set(loc.file, fileMap);
    }
    const col = typeof loc.col === 'number' ? loc.col : 0;
    const key = loc.line + ':' + col;
    const prev = fileMap.get(key);
    const isReach = status === 'reachable';
    if (!prev) {
      fileMap.set(key, { line: loc.line, col, reachable: isReach });
    } else if (isReach && !prev.reachable) {
      prev.reachable = true;
    }
  }
  return byFile;
}

// Inspect `trace.assumptions` and classify reachability soundness.
function computeSoundness(trace) {
  const all = (trace && Array.isArray(trace.assumptions)) ? trace.assumptions : [];
  const blocking = [];
  const counts = Object.create(null);
  for (let i = 0; i < all.length; i++) {
    const a = all[i];
    if (!a || !a.reason) continue;
    if (BLOCKING_REASON_SET.has(a.reason)) {
      blocking.push(a);
      counts[a.reason] = (counts[a.reason] || 0) + 1;
    }
  }
  const partial = !!(trace && trace.partial);
  const provablyComplete = !partial && blocking.length === 0;
  return Object.freeze({
    provablyComplete,
    partial,
    blockingAssumptions: Object.freeze(blocking),
    blockingReasonCounts: Object.freeze(counts),
    blockingIds: Object.freeze(blocking.map(a => a.id).filter(id => id != null)),
  });
}

// Compute per-AST-node reachability counts strictly within each function scope
// (a nested function's body counts stay isolated inside that nested function
// rather than polluting the enclosing function's counts).
function analyzeScriptUnit(unit, fileReachPoints, soundness, opts) {
  const findings = [];
  const parseOpts = unit.isModule ? { sourceType: 'module' } : undefined;
  let tree = null;
  // Parse without catch: check if source is non-empty; `ast.parse` throws only
  // on invalid syntax (already parsed during `analyze()`, so valid JS units
  // parse cleanly; skip empty units up front).
  if (!unit.source || unit.source.trim().length === 0) return findings;
  tree = ast.parse(unit.source, unit.file, parseOpts);
  const scopeInfo = ast.analyzeScopes(tree);

  const reachConfidence = soundness.provablyComplete ? 'provably-dead' : 'assumed-dead';
  const reachBlockingIds = soundness.provablyComplete ? Object.freeze([]) : soundness.blockingIds;

  // Map each AST node to { reach: number, unreach: number } for its own
  // function-scope execution (stopping propagation across nested function bodies).
  const nodeCounts = new Map();
  const addCount = (node, isReach) => {
    let c = nodeCounts.get(node);
    if (!c) { c = { reach: 0, unreach: 0 }; nodeCounts.set(node, c); }
    if (isReach) c.reach++;
    else c.unreach++;
  };

  // Collect all AST nodes with valid source locations for point matching,
  // partitioned by owning function body so nested functions stay cleanly scoped.
  const allNodes = [];
  ast.traverse(tree, (node, parent, key) => {
    if (node.loc && node.loc.start && node.loc.end) {
      allNodes.push({ node, parent, key });
    }
  });

  // For each reachability point in this file, find the innermost AST node
  // enclosing `(line, col)` and accumulate counts up to the enclosing function's
  // body (NOT across a nested function boundary into the outer function!).
  const points = fileReachPoints ? Array.from(fileReachPoints.values()) : [];
  // Filter points falling inside this unit's Program span (important when an
  // HTML file contains multiple inline <script> blocks).
  for (let pi = 0; pi < points.length; pi++) {
    const pt = points[pi];
    if (!locContainsPoint(tree, pt.line, pt.col)) continue;
    let best = null;
    let bestSpanLines = Infinity;
    let bestSpanCols = Infinity;
    for (let ni = 0; ni < allNodes.length; ni++) {
      const cand = allNodes[ni].node;
      if (cand === tree) continue;
      if (!locContainsPoint(cand, pt.line, pt.col)) continue;
      const dLine = cand.loc.end.line - cand.loc.start.line;
      const dCol = dLine === 0 ? (cand.loc.end.column - cand.loc.start.column) : Infinity;
      if (dLine < bestSpanLines || (dLine === bestSpanLines && dCol <= bestSpanCols)) {
        best = cand;
        bestSpanLines = dLine;
        bestSpanCols = dCol;
      }
    }
    if (!best) continue;
    // Propagate from `best` up to the root of its owning function body (stopping
    // once we hit a function node's `body` so nested function body instructions
    // only belong to that nested function, never to the enclosing function).
    for (let cur = best; cur; ) {
      addCount(cur, pt.reachable);
      const link = scopeInfo.link(cur);
      if (!link || !link.parent) break;
      if (ast.isFunctionNode(link.parent) && link.key === 'body') {
        break;
      }
      cur = link.parent;
    }
  }

  const getCounts = (n) => nodeCounts.get(n) || { reach: 0, unreach: 0 };
  const isDeadNode = (n) => {
    const c = getCounts(n);
    return c.unreach > 0 && c.reach === 0;
  };

  // Track AST nodes whose entire subtree is already covered by a reported
  // unreachable-function / unreachable-branch / unreachable-statement finding
  // so we never double-report inner statements or inner unused locals.
  const coveredNodes = [];
  const deadFnBindings = new Set();

  const isInsideCovered = (node) => {
    for (let i = 0; i < coveredNodes.length; i++) {
      if (locContainsNode(coveredNodes[i], node)) return true;
    }
    return false;
  };

  // Pass 1: Walk AST top-down (iterative) to find maximal dead functions,
  // maximal dead branches, and maximal dead statements.
  const stack = [{ node: tree, parent: null, key: null }];
  while (stack.length > 0) {
    const fr = stack.pop();
    const node = fr.node;
    const parent = fr.parent;
    if (!ast.isAstNode(node)) continue;

    // 1a. Unreachable function / method body.
    if (ast.isFunctionNode(node) && node.body) {
      if (opts.includeUnreachableFunctions && isDeadNode(node.body)) {
        const fnName = inferFunctionName(node, parent);
        // Record the function's own declaration binding so Pass 2 doesn't
        // double-report it as an `unused-binding`.
        if (node.id) {
          const b = scopeInfo.resolve(node.id);
          if (b) deadFnBindings.add(b);
        } else if (parent && parent.type === 'VariableDeclarator' && parent.id && parent.id.type === 'Identifier') {
          const b = scopeInfo.resolve(parent.id);
          if (b) deadFnBindings.add(b);
        }
        findings.push(Object.freeze({
          kind: 'unreachable-function',
          name: fnName,
          detail: fnName
            ? 'function `' + fnName + '` is never called'
            : 'anonymous function is never called',
          confidence: reachConfidence,
          blockingAssumptionIds: reachBlockingIds,
          location: nodeLocation(unit.file, node),
          snippet: snippetForNode(unit.source, node),
        }));
        coveredNodes.push(node);
        continue; // Do not descend into dead function body
      }
      // Reachable (or empty) function: descend into its body.
      stack.push({ node: node.body, parent: node, key: 'body' });
      continue;
    }

    // 1b. Dead branches on IfStatement / SwitchCase / CatchClause / loops.
    if (opts.includeUnreachableBranches) {
      if (node.type === 'IfStatement') {
        const consDead = node.consequent && isDeadNode(node.consequent);
        const altDead = node.alternate && isDeadNode(node.alternate);
        // Push children in reverse order (alternate first, consequent second)
        if (node.alternate) {
          if (altDead) {
            findings.push(Object.freeze({
              kind: 'unreachable-branch',
              name: null,
              detail: 'else branch of `if` is never reached',
              confidence: reachConfidence,
              blockingAssumptionIds: reachBlockingIds,
              location: nodeLocation(unit.file, node.alternate),
              snippet: snippetForNode(unit.source, node.alternate),
            }));
            coveredNodes.push(node.alternate);
          } else {
            stack.push({ node: node.alternate, parent: node, key: 'alternate' });
          }
        }
        if (node.consequent) {
          if (consDead) {
            findings.push(Object.freeze({
              kind: 'unreachable-branch',
              name: null,
              detail: 'consequent branch of `if` is never reached',
              confidence: reachConfidence,
              blockingAssumptionIds: reachBlockingIds,
              location: nodeLocation(unit.file, node.consequent),
              snippet: snippetForNode(unit.source, node.consequent),
            }));
            coveredNodes.push(node.consequent);
          } else {
            stack.push({ node: node.consequent, parent: node, key: 'consequent' });
          }
        }
        if (node.test) stack.push({ node: node.test, parent: node, key: 'test' });
        continue;
      }

      if (node.type === 'SwitchCase') {
        const cons = node.consequent || [];
        let caseReach = 0;
        let caseUnreach = 0;
        for (let ci = 0; ci < cons.length; ci++) {
          const c = getCounts(cons[ci]);
          caseReach += c.reach;
          caseUnreach += c.unreach;
        }
        if (cons.length > 0 && caseUnreach > 0 && caseReach === 0) {
          findings.push(Object.freeze({
            kind: 'unreachable-branch',
            name: null,
            detail: node.test ? '`switch` case branch is never reached' : '`switch` default branch is never reached',
            confidence: reachConfidence,
            blockingAssumptionIds: reachBlockingIds,
            location: nodeLocation(unit.file, node),
            snippet: snippetForNode(unit.source, node),
          }));
          coveredNodes.push(node);
          continue;
        }
      }

      if (node.type === 'CatchClause' && node.body && isDeadNode(node.body)) {
        findings.push(Object.freeze({
          kind: 'unreachable-branch',
          name: null,
          detail: '`catch` handler is never reached',
          confidence: reachConfidence,
          blockingAssumptionIds: reachBlockingIds,
          location: nodeLocation(unit.file, node),
          snippet: snippetForNode(unit.source, node),
        }));
        coveredNodes.push(node);
        continue;
      }

      if ((node.type === 'WhileStatement' || node.type === 'ForStatement' ||
           node.type === 'ForInStatement' || node.type === 'ForOfStatement') &&
          node.body && isDeadNode(node.body)) {
        findings.push(Object.freeze({
          kind: 'unreachable-branch',
          name: null,
          detail: 'loop body is never executed',
          confidence: reachConfidence,
          blockingAssumptionIds: reachBlockingIds,
          location: nodeLocation(unit.file, node.body),
          snippet: snippetForNode(unit.source, node.body),
        }));
        coveredNodes.push(node.body);
        // Still inspect loop header expressions (e.g. init/test/right) for nested functions.
        if (node.init) stack.push({ node: node.init, parent: node, key: 'init' });
        if (node.test) stack.push({ node: node.test, parent: node, key: 'test' });
        if (node.right) stack.push({ node: node.right, parent: node, key: 'right' });
        continue;
      }
    }

    // 1c. Unreachable statements inside a reachable Program / BlockStatement / SwitchCase.
    if (opts.includeUnreachableBranches &&
        (node.type === 'BlockStatement' || node.type === 'Program' || node.type === 'SwitchCase')) {
      const list = node.type === 'SwitchCase' ? (node.consequent || []) : (node.body || []);
      for (let i = list.length - 1; i >= 0; i--) {
        const stmt = list[i];
        if (!ast.isAstNode(stmt)) continue;
        // Skip FunctionDeclaration here so 1a handles it as `unreachable-function`.
        if (stmt.type !== 'FunctionDeclaration' && isDeadNode(stmt)) {
          findings.push(Object.freeze({
            kind: 'unreachable-statement',
            name: null,
            detail: 'statement is never reached',
            confidence: reachConfidence,
            blockingAssumptionIds: reachBlockingIds,
            location: nodeLocation(unit.file, stmt),
            snippet: snippetForNode(unit.source, stmt),
          }));
          coveredNodes.push(stmt);
          continue;
        }
        stack.push({ node: stmt, parent: node, key: node.type === 'SwitchCase' ? 'consequent' : 'body' });
      }
      continue;
    }

    // Generic child traversal (reverse order so DFS visits left-to-right).
    const keys = Object.keys(node);
    for (let ki = keys.length - 1; ki >= 0; ki--) {
      const k = keys[ki];
      if (k === 'type' || k === 'start' || k === 'end' || k === 'loc' || k === 'range' || k === 'parent') continue;
      const child = node[k];
      if (!child || typeof child !== 'object') continue;
      if (Array.isArray(child)) {
        for (let ci = child.length - 1; ci >= 0; ci--) {
          if (ast.isAstNode(child[ci])) stack.push({ node: child[ci], parent: node, key: k });
        }
      } else if (ast.isAstNode(child)) {
        stack.push({ node: child, parent: node, key: k });
      }
    }
  }

  // Pass 2: Unused lexical bindings & dead destructured parameter keys.
  if (opts.includeUnusedBindings) {
    const dynamicScopeRisk = !!(scopeInfo.hasDirectEval || scopeInfo.hasWith);
    const unused = ast.findUnusedBindings(scopeInfo, {
      includeParams: false,
      includeDestructuredParams: true,
    });
    // Build a set of exported top-level names (for ES modules) so `export const x = 1;`
    // or `export function f() {}` isn't misclassified as unused.
    const exportedNames = new Set();
    for (let i = 0; i < (tree.body || []).length; i++) {
      const st = tree.body[i];
      if (st.type === 'ExportNamedDeclaration') {
        if (st.declaration) {
          if (st.declaration.id && st.declaration.id.name) exportedNames.add(st.declaration.id.name);
          if (Array.isArray(st.declaration.declarations)) {
            for (const d of st.declaration.declarations) {
              for (const id of ast.collectPatternIdentifiers(d.id, [])) exportedNames.add(id.name);
            }
          }
        }
        if (Array.isArray(st.specifiers)) {
          for (const sp of st.specifiers) {
            if (sp.local && sp.local.name) exportedNames.add(sp.local.name);
          }
        }
      } else if (st.type === 'ExportDefaultDeclaration' && st.declaration && st.declaration.id && st.declaration.id.name) {
        exportedNames.add(st.declaration.id.name);
      }
    }

    for (let i = 0; i < unused.length; i++) {
      const u = unused[i];
      if (opts.ignoreUnderscore && u.name.startsWith('_')) continue;
      if (u.kind === 'fn-name') continue; // Named function expression self-label (`const f = function myName() {}`)
      // Locate the underlying binding object to check scope & deadFnBindings.
      let bindingObj = null;
      for (let bi = 0; bi < scopeInfo.bindings.length; bi++) {
        const cand = scopeInfo.bindings[bi];
        if (cand.name === u.name && cand.idNode &&
            cand.idNode.start === u.start && cand.idNode.end === u.end) {
          bindingObj = cand;
          break;
        }
      }
      if (!bindingObj) continue;
      if (deadFnBindings.has(bindingObj)) continue;
      const isTopLevel = bindingObj.scope === scopeInfo.rootScope;
      if (isTopLevel) {
        if (exportedNames.has(u.name)) continue;
        if (!opts.includeTopLevelUnused && !unit.isModule) continue;
      }
      if (bindingObj.idNode && isInsideCovered(bindingObj.idNode)) continue;

      const label = u.isDestructuredParam
        ? 'unused destructured parameter `' + u.name + '`'
        : 'unused `' + u.kind + '` binding `' + u.name + '`';
      const detail = dynamicScopeRisk
        ? label + ' (enclosing script uses direct eval/with)'
        : label;

      findings.push(Object.freeze({
        kind: 'unused-binding',
        name: u.name,
        detail,
        confidence: dynamicScopeRisk ? 'assumed-dead' : 'provably-dead',
        blockingAssumptionIds: Object.freeze([]),
        location: nodeLocation(unit.file, bindingObj.idNode),
        snippet: snippetForNode(unit.source, bindingObj.declarator || bindingObj.fnNode || bindingObj.idNode),
      }));
    }
  }

  return findings;
}

function normalizeOptions(options) {
  if (options !== undefined && (typeof options !== 'object' || options === null || Array.isArray(options))) {
    throw new TypeError('dead-code: options must be a plain object');
  }
  const o = options || {};
  return {
    includeUnusedBindings: o.includeUnusedBindings !== false,
    includeTopLevelUnused: !!o.includeTopLevelUnused,
    includeUnreachableFunctions: o.includeUnreachableFunctions !== false,
    includeUnreachableBranches: o.includeUnreachableBranches !== false,
    ignoreUnderscore: o.ignoreUnderscore !== false,
  };
}

function analyzeTrace(trace, input, options) {
  if (!trace || typeof trace !== 'object') {
    throw new TypeError('dead-code.analyzeTrace: trace must be a Trace returned by analyze()');
  }
  const opts = normalizeOptions(options);
  const soundness = computeSoundness(trace);
  const byFile = indexTraceReachability(trace);
  const units = collectScriptUnits(input, options);

  const findings = [];
  for (let i = 0; i < units.length; i++) {
    const unit = units[i];
    const unitFindings = analyzeScriptUnit(unit, byFile.get(unit.file), soundness, opts);
    for (let j = 0; j < unitFindings.length; j++) findings.push(unitFindings[j]);
  }

  findings.sort((a, b) => {
    if (a.location.file !== b.location.file) return a.location.file < b.location.file ? -1 : 1;
    if (a.location.line !== b.location.line) return a.location.line - b.location.line;
    if (a.location.col !== b.location.col) return a.location.col - b.location.col;
    return a.kind < b.kind ? -1 : (a.kind > b.kind ? 1 : 0);
  });

  const unreachableFunctions = findings.filter(f => f.kind === 'unreachable-function');
  const unreachableStatements = findings.filter(f => f.kind === 'unreachable-branch' || f.kind === 'unreachable-statement');
  const unusedBindings = findings.filter(f => f.kind === 'unused-binding');

  let provablyDead = 0;
  let assumedDead = 0;
  for (let i = 0; i < findings.length; i++) {
    if (findings[i].confidence === 'provably-dead') provablyDead++;
    else assumedDead++;
  }

  return Object.freeze({
    findings: Object.freeze(findings),
    unreachableFunctions: Object.freeze(unreachableFunctions),
    unreachableStatements: Object.freeze(unreachableStatements),
    unusedBindings: Object.freeze(unusedBindings),
    soundness: Object.freeze({
      provablyComplete: soundness.provablyComplete,
      partial: soundness.partial,
      blockingAssumptions: soundness.blockingAssumptions,
      blockingReasonCounts: soundness.blockingReasonCounts,
    }),
    summary: Object.freeze({
      total: findings.length,
      unreachableFunctions: unreachableFunctions.length,
      unreachableStatements: unreachableStatements.length,
      unusedBindings: unusedBindings.length,
      provablyDead,
      assumedDead,
    }),
    trace,
  });
}

async function analyze(input, options) {
  if (options !== undefined && (typeof options !== 'object' || options === null || Array.isArray(options))) {
    throw new TypeError('dead-code.analyze: options must be a plain object');
  }
  const o = options || {};
  const trace = o.trace || await runAnalyze(input, {
    typeDB: o.typeDB || TDB,
    accept: o.accept,
    watchers: o.watchers,
    smtTimeoutMs: o.smtTimeoutMs,
    z3: o.z3,
    solver: o.solver,
    signal: o.signal,
    sourceType: o.sourceType,
    inputType: o.inputType,
    project: o.project,
    contextUrl: o.contextUrl,
    fetchExternal: o.fetchExternal,
    loadExternal: o.loadExternal,
    logger: o.logger,
    budget: o.budget,
    profile: o.profile,
  });
  return analyzeTrace(trace, input, o);
}

module.exports = Object.freeze({
  analyze,
  analyzeTrace,
  REACHABILITY_BLOCKING_REASONS,
});
