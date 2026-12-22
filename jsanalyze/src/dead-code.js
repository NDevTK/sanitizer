// dead-code.js — Assumption-aware semantic & lexical dead-code query over Trace.
//
// Core module exposed on `api.query.deadCode(trace, options?)`. Reads the
// engine's pre-normalized `trace.units` (single files, multi-file projects,
// line-aligned HTML inline <script> / srcdoc units, and fetched external
// scripts) together with `trace.reachability`, `trace.assumptions`, and
// `ast-scope.js` — zero HTML re-tokenization, zero external-fetching
// duplication, strictly iterative, zero catch clauses (uses `tryParse`).

'use strict';

const { tryParse } = require('./parse.js');
const AST = require('./ast-scope.js');
const { REASONS } = require('./assumptions.js');

// Assumptions that can cause concrete runtime execution to reach code the
// analyzer marked unreachable (missed callees, dynamic code, unloaded external
// modules, unmodeled syntax, stopped budgets, or unresolved SMT branches).
const DEAD_CODE_BLOCKING_REASONS = Object.freeze([
  REASONS.OPAQUE_CALL,
  REASONS.CODE_FROM_DATA,
  REASONS.EXTERNAL_MODULE,
  REASONS.UNIMPLEMENTED,
  REASONS.BUDGET_EXCEEDED,
  REASONS.UNSOLVABLE_MATH,
  REASONS.HEAP_ESCAPE,
]);
const BLOCKING_REASON_SET = new Set(DEAD_CODE_BLOCKING_REASONS);

function cmpPos(lineA, colA, lineB, colB) {
  if (lineA !== lineB) return lineA - lineB;
  return colA - colB;
}

function lowerBoundPoint(points, lo, hi, line, col) {
  let l = lo;
  let r = hi;
  while (l < r) {
    const mid = (l + r) >>> 1;
    if (cmpPos(points[mid].line, points[mid].col, line, col) < 0) l = mid + 1;
    else r = mid;
  }
  return l;
}

function upperBoundPoint(points, lo, hi, line, col) {
  let l = lo;
  let r = hi;
  while (l < r) {
    const mid = (l + r) >>> 1;
    if (cmpPos(points[mid].line, points[mid].col, line, col) <= 0) l = mid + 1;
    else r = mid;
  }
  return l;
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
      const m = AST.memberName(parent.left);
      if (m) return m;
    }
  }
  return null;
}

// Group `trace.reachability` by file, coalescing duplicate entries at the same
// `(line, col)` so any `'reachable'` observation wins over `'unreachable'`.
function indexTraceReachability(trace) {
  const byFile = new Map();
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

// Read normalized JS units directly from `trace.units` (populated once by
// `pipeline/prepare.js`). Falls back to `trace.files` for minimal synthetic
// traces created without `prepareAnalysis`.
function resolveUnitsFromTrace(trace, opts) {
  if (trace && Array.isArray(trace.units) && trace.units.length > 0) {
    const out = [];
    for (let i = 0; i < trace.units.length; i++) {
      const u = trace.units[i];
      if (!u || typeof u.source !== 'string') continue;
      if (u.isHandler && !opts.includeHandlers) continue;
      if (u.isExternal && !opts.includeExternal) continue;
      out.push(u);
    }
    return out;
  }
  // Fallback for unit-less synthetic traces: use plain JS files on trace.files.
  const out = [];
  if (trace && trace.files && typeof trace.files === 'object') {
    const names = Object.keys(trace.files).sort();
    for (let i = 0; i < names.length; i++) {
      const file = names[i];
      const src = trace.files[file];
      if (typeof src !== 'string' || /\.html?$/i.test(file)) continue;
      const isExternal = /^https?:\/\//i.test(file);
      if (isExternal && !opts.includeExternal) continue;
      out.push({
        id: file,
        file,
        source: src,
        isModule: /\.mjs$/i.test(file),
        isInline: false,
        isHandler: false,
        isExternal,
      });
    }
  }
  return out;
}

function analyzeUnit(unit, fileReachPoints, soundness, opts) {
  const findings = [];
  if (!unit.source || unit.source.trim().length === 0) return findings;
  const parseOpts = unit.isModule ? { sourceType: 'module' } : undefined;
  const tree = tryParse(unit.source, unit.file, parseOpts);
  if (!tree) return findings;
  const scopeInfo = AST.analyzeScopes(tree);

  const reachConfidence = soundness.provablyComplete ? 'provably-dead' : 'assumed-dead';
  const reachBlockingIds = soundness.provablyComplete ? Object.freeze([]) : soundness.blockingIds;
  const isExternal = !!unit.isExternal;

  const nodeCounts = new Map();
  const addCount = (node, isReach) => {
    let c = nodeCounts.get(node);
    if (!c) { c = { reach: 0, unreach: 0 }; nodeCounts.set(node, c); }
    if (isReach) c.reach++;
    else c.unreach++;
  };

  // Iterative interval-sliced DFS claiming each reachability point by its
  // exact innermost AST node in O(N log P + P * depth) time.
  const points = fileReachPoints ? Array.from(fileReachPoints.values()) : [];
  if (points.length > 0 && tree.loc && tree.loc.start && tree.loc.end) {
    points.sort((a, b) => cmpPos(a.line, a.col, b.line, b.col));
    const rootLo = lowerBoundPoint(points, 0, points.length, tree.loc.start.line, tree.loc.start.column);
    const rootHi = upperBoundPoint(points, rootLo, points.length, tree.loc.end.line, tree.loc.end.column);
    if (rootLo < rootHi) {
      const claimed = new Uint8Array(points.length);
      const dfs = [{ node: tree, lo: rootLo, hi: rootHi, phase: 0 }];
      while (dfs.length > 0) {
        const fr = dfs.pop();
        const node = fr.node;
        if (fr.phase === 1) {
          if (node !== tree) {
            for (let pi = fr.lo; pi < fr.hi; pi++) {
              if (claimed[pi]) continue;
              claimed[pi] = 1;
              const isReach = points[pi].reachable;
              for (let cur = node; cur; ) {
                addCount(cur, isReach);
                const link = scopeInfo.link(cur);
                if (!link || !link.parent) break;
                if (AST.isFunctionNode(link.parent) && link.key === 'body') break;
                cur = link.parent;
              }
            }
          }
          continue;
        }
        dfs.push({ node, lo: fr.lo, hi: fr.hi, phase: 1 });
        const keys = Object.keys(node);
        for (let ki = keys.length - 1; ki >= 0; ki--) {
          const k = keys[ki];
          if (k === 'type' || k === 'start' || k === 'end' || k === 'loc' || k === 'range' || k === 'parent') continue;
          const child = node[k];
          if (!child || typeof child !== 'object') continue;
          if (Array.isArray(child)) {
            for (let ci = child.length - 1; ci >= 0; ci--) {
              const cn = child[ci];
              if (!AST.isAstNode(cn) || !cn.loc || !cn.loc.start || !cn.loc.end) continue;
              const cLo = lowerBoundPoint(points, fr.lo, fr.hi, cn.loc.start.line, cn.loc.start.column);
              const cHi = upperBoundPoint(points, cLo, fr.hi, cn.loc.end.line, cn.loc.end.column);
              if (cLo < cHi) dfs.push({ node: cn, lo: cLo, hi: cHi, phase: 0 });
            }
          } else if (AST.isAstNode(child) && child.loc && child.loc.start && child.loc.end) {
            const cLo = lowerBoundPoint(points, fr.lo, fr.hi, child.loc.start.line, child.loc.start.column);
            const cHi = upperBoundPoint(points, cLo, fr.hi, child.loc.end.line, child.loc.end.column);
            if (cLo < cHi) dfs.push({ node: child, lo: cLo, hi: cHi, phase: 0 });
          }
        }
      }
    }
  }

  const getCounts = (n) => nodeCounts.get(n) || { reach: 0, unreach: 0 };
  const isDeadNode = (n) => {
    const c = getCounts(n);
    return c.unreach > 0 && c.reach === 0;
  };

  const coveredNodes = [];
  const deadFnBindings = new Set();
  const isInsideCovered = (node) => {
    for (let i = 0; i < coveredNodes.length; i++) {
      if (locContainsNode(coveredNodes[i], node)) return true;
    }
    return false;
  };

  const pushFinding = (kind, name, detail, confidence, blockingAssumptionIds, locNode, snipNode) => {
    findings.push(Object.freeze({
      kind,
      name,
      detail,
      confidence,
      blockingAssumptionIds,
      isExternal,
      location: nodeLocation(unit.file, locNode),
      snippet: snippetForNode(unit.source, snipNode || locNode),
    }));
  };

  // Pass 1: Top-down iterative walk for maximal unreachable functions, branches, and statements.
  const stack = [{ node: tree, parent: null }];
  while (stack.length > 0) {
    const fr = stack.pop();
    const node = fr.node;
    const parent = fr.parent;
    if (!AST.isAstNode(node)) continue;

    if (AST.isFunctionNode(node) && node.body) {
      if (opts.includeUnreachableFunctions && isDeadNode(node.body)) {
        const fnName = inferFunctionName(node, parent);
        if (node.id) {
          const b = scopeInfo.resolve(node.id);
          if (b) deadFnBindings.add(b);
        } else if (parent && parent.type === 'VariableDeclarator' && parent.id && parent.id.type === 'Identifier') {
          const b = scopeInfo.resolve(parent.id);
          if (b) deadFnBindings.add(b);
        }
        pushFinding(
          'unreachable-function',
          fnName,
          fnName ? 'function `' + fnName + '` is never called' : 'anonymous function is never called',
          reachConfidence,
          reachBlockingIds,
          node
        );
        coveredNodes.push(node);
        continue;
      }
      stack.push({ node: node.body, parent: node });
      continue;
    }

    if (opts.includeUnreachableBranches) {
      if (node.type === 'IfStatement') {
        const consDead = node.consequent && isDeadNode(node.consequent);
        const altDead = node.alternate && isDeadNode(node.alternate);
        if (node.alternate) {
          if (altDead) {
            pushFinding('unreachable-branch', null, 'else branch of `if` is never reached', reachConfidence, reachBlockingIds, node.alternate);
            coveredNodes.push(node.alternate);
          } else {
            stack.push({ node: node.alternate, parent: node });
          }
        }
        if (node.consequent) {
          if (consDead) {
            pushFinding('unreachable-branch', null, 'consequent branch of `if` is never reached', reachConfidence, reachBlockingIds, node.consequent);
            coveredNodes.push(node.consequent);
          } else {
            stack.push({ node: node.consequent, parent: node });
          }
        }
        if (node.test) stack.push({ node: node.test, parent: node });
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
          pushFinding(
            'unreachable-branch',
            null,
            node.test ? '`switch` case branch is never reached' : '`switch` default branch is never reached',
            reachConfidence,
            reachBlockingIds,
            node
          );
          coveredNodes.push(node);
          continue;
        }
      }

      if (node.type === 'CatchClause' && node.body && isDeadNode(node.body)) {
        pushFinding('unreachable-branch', null, '`catch` handler is never reached', reachConfidence, reachBlockingIds, node);
        coveredNodes.push(node);
        continue;
      }

      if ((node.type === 'WhileStatement' || node.type === 'ForStatement' ||
           node.type === 'ForInStatement' || node.type === 'ForOfStatement') &&
          node.body && isDeadNode(node.body)) {
        pushFinding('unreachable-branch', null, 'loop body is never executed', reachConfidence, reachBlockingIds, node.body);
        coveredNodes.push(node.body);
        if (node.init) stack.push({ node: node.init, parent: node });
        if (node.test) stack.push({ node: node.test, parent: node });
        if (node.right) stack.push({ node: node.right, parent: node });
        continue;
      }
    }

    if (opts.includeUnreachableBranches &&
        (node.type === 'BlockStatement' || node.type === 'Program' || node.type === 'SwitchCase')) {
      const list = node.type === 'SwitchCase' ? (node.consequent || []) : (node.body || []);
      for (let i = list.length - 1; i >= 0; i--) {
        const stmt = list[i];
        if (!AST.isAstNode(stmt)) continue;
        if (stmt.type !== 'FunctionDeclaration' && isDeadNode(stmt)) {
          pushFinding('unreachable-statement', null, 'statement is never reached', reachConfidence, reachBlockingIds, stmt);
          coveredNodes.push(stmt);
          continue;
        }
        stack.push({ node: stmt, parent: node });
      }
      continue;
    }

    const keys = Object.keys(node);
    for (let ki = keys.length - 1; ki >= 0; ki--) {
      const k = keys[ki];
      if (k === 'type' || k === 'start' || k === 'end' || k === 'loc' || k === 'range' || k === 'parent') continue;
      const child = node[k];
      if (!child || typeof child !== 'object') continue;
      if (Array.isArray(child)) {
        for (let ci = child.length - 1; ci >= 0; ci--) {
          if (AST.isAstNode(child[ci])) stack.push({ node: child[ci], parent: node });
        }
      } else if (AST.isAstNode(child)) {
        stack.push({ node: child, parent: node });
      }
    }
  }

  // Pass 2: Unused lexical bindings & dead destructured parameter keys.
  if (opts.includeUnusedBindings) {
    const dynamicScopeRisk = !!(scopeInfo.hasDirectEval || scopeInfo.hasWith);
    const unused = AST.findUnusedBindings(scopeInfo, {
      includeParams: false,
      includeDestructuredParams: true,
    });
    const exportedNames = new Set();
    for (let i = 0; i < (tree.body || []).length; i++) {
      const st = tree.body[i];
      if (st.type === 'ExportNamedDeclaration') {
        if (st.declaration) {
          if (st.declaration.id && st.declaration.id.name) exportedNames.add(st.declaration.id.name);
          if (Array.isArray(st.declaration.declarations)) {
            for (const d of st.declaration.declarations) {
              for (const id of AST.collectPatternIdentifiers(d.id, [])) exportedNames.add(id.name);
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
      if (u.kind === 'fn-name') continue;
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

      pushFinding(
        'unused-binding',
        u.name,
        detail,
        dynamicScopeRisk ? 'assumed-dead' : 'provably-dead',
        Object.freeze([]),
        bindingObj.idNode,
        bindingObj.declarator || bindingObj.fnNode || bindingObj.idNode
      );
    }
  }

  return findings;
}

function normalizeOptions(options) {
  if (options !== undefined && (typeof options !== 'object' || options === null || Array.isArray(options))) {
    throw new TypeError('query.deadCode: options must be a plain object');
  }
  const o = options || {};
  return {
    includeUnusedBindings: o.includeUnusedBindings !== false,
    includeTopLevelUnused: !!o.includeTopLevelUnused,
    includeUnreachableFunctions: o.includeUnreachableFunctions !== false,
    includeUnreachableBranches: o.includeUnreachableBranches !== false,
    includeExternal: o.includeExternal !== false,
    includeHandlers: !!o.includeHandlers,
    ignoreUnderscore: o.ignoreUnderscore !== false,
  };
}

function deadCode(trace, options) {
  if (!trace || typeof trace !== 'object') {
    throw new TypeError('query.deadCode: trace must be a Trace returned by analyze()');
  }
  const opts = normalizeOptions(options);
  const soundness = computeSoundness(trace);
  const byFile = indexTraceReachability(trace);
  const units = resolveUnitsFromTrace(trace, opts);

  const findings = [];
  for (let i = 0; i < units.length; i++) {
    const unit = units[i];
    const unitFindings = analyzeUnit(unit, byFile.get(unit.file), soundness, opts);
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
  });
}

module.exports = Object.freeze({
  deadCode,
  DEAD_CODE_BLOCKING_REASONS,
});
