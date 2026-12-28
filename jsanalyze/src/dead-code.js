// dead-code.js — Assumption-aware semantic & lexical dead-code query over Trace.
//
// Core module exposed on `api.query.deadCode(trace, options?)`. Reads the
// engine's pre-normalized `trace.units` (single files, multi-file projects,
// line-aligned HTML inline <script> / srcdoc units, and fetched external
// scripts) together with `trace.reachability`, `trace.assumptions`, and
// `ast-scope.js` — zero HTML re-tokenization, zero external-fetching
// duplication, strictly iterative, zero catch clauses (uses `tryParse`).

'use strict';

const AST = require('./ast-scope.js');
const {
  SOUNDNESS_BLOCKING_REASONS: DEAD_CODE_BLOCKING_REASONS,
  cmpPos,
  lowerBoundPoint,
  upperBoundPoint,
  nodeLocation,
  snippetForNode,
  inferFunctionName,
  computeSoundness,
  resolveUnitsFromTrace,
} = require('./unit-ast-helpers.js');

const STATEMENT_TYPES = new Set([
  'BlockStatement', 'ExpressionStatement', 'IfStatement', 'ReturnStatement',
  'VariableDeclaration', 'ForStatement', 'ForInStatement', 'ForOfStatement',
  'WhileStatement', 'DoWhileStatement', 'SwitchStatement', 'SwitchCase',
  'TryStatement', 'CatchClause', 'ThrowStatement', 'BreakStatement',
  'ContinueStatement', 'LabeledStatement', 'WithStatement',
  'DebuggerStatement', 'EmptyStatement', 'ClassDeclaration',
  'FunctionDeclaration', 'ImportDeclaration', 'ExportNamedDeclaration',
  'ExportDefaultDeclaration', 'ExportAllDeclaration',
]);

const REACHABILITY_INDEX_CACHE = new WeakMap();

// Group `trace.reachability` by file, coalescing duplicate entries at the same
// `(line, col)` so any `'reachable'` observation wins over `'unreachable'`,
// and pre-sort each file's point array once per Trace.
function indexTraceReachability(trace) {
  if (!trace || !(trace.reachability instanceof Map)) {
    return { byFile: new Map(), countsByUnit: new Map() };
  }
  const reachMap = trace.reachability;
  const reachSize = reachMap.size;
  const cached = REACHABILITY_INDEX_CACHE.get(reachMap);
  if (cached && cached.size === reachSize) return cached;

  const byFileMaps = new Map();
  for (const [loc, status] of reachMap) {
    if (!loc || !loc.file || typeof loc.line !== 'number') continue;
    let fileMap = byFileMaps.get(loc.file);
    if (!fileMap) {
      fileMap = new Map();
      byFileMaps.set(loc.file, fileMap);
    }
    const col = typeof loc.col === 'number' ? loc.col : 0;
    const key = (col >= 0 && col < 4194304) ? (loc.line * 4194304 + col) : (loc.line + ':' + col);
    const prev = fileMap.get(key);
    const isReach = status === 'reachable';
    if (!prev) {
      fileMap.set(key, { line: loc.line, col, reachable: isReach });
    } else if (isReach && !prev.reachable) {
      prev.reachable = true;
    }
  }
  const byFile = new Map();
  for (const [file, fileMap] of byFileMaps) {
    const pts = Array.from(fileMap.values());
    pts.sort((a, b) => cmpPos(a.line, a.col, b.line, b.col));
    byFile.set(file, pts);
  }
  const entry = { size: reachSize, byFile, countsByUnit: new Map() };
  REACHABILITY_INDEX_CACHE.set(reachMap, entry);
  return entry;
}

const LEAF_EXPR_TYPES = new Set([
  'Identifier', 'Literal', 'ThisExpression', 'Super', 'PrivateIdentifier',
  'TemplateElement', 'MetaProperty', 'ImportSpecifier', 'ImportDefaultSpecifier',
  'ImportNamespaceSpecifier', 'ExportSpecifier',
]);

function computeUnitNodeCounts(tree, points) {
  const nodeCounts = new Map();
  if (!points || points.length === 0 || !tree.loc || !tree.loc.start || !tree.loc.end) {
    return nodeCounts;
  }
  const rootLo = lowerBoundPoint(points, 0, points.length, tree.loc.start.line, tree.loc.start.column);
  const rootHi = upperBoundPoint(points, rootLo, points.length, tree.loc.end.line, tree.loc.end.column);
  if (rootLo >= rootHi) return nodeCounts;

  const nPts = points.length;
  const nextUnclaimed = new Int32Array(nPts + 1);
  for (let i = 0; i <= nPts; i++) nextUnclaimed[i] = i;
  const findNext = (idx) => {
    let r = idx;
    while (nextUnclaimed[r] !== r) r = nextUnclaimed[r];
    let c = idx;
    while (c !== r) {
      const nxt = nextUnclaimed[c];
      nextUnclaimed[c] = r;
      c = nxt;
    }
    return r;
  };
  const dfsNode = [tree];
  const dfsParentFrame = [-1];
  const dfsStop = [1];
  const dfsLo = [rootLo];
  const dfsHi = [rootHi];
  const dfsPhase = [0];
  const dfsReach = [0];
  const dfsUnreach = [0];
  let sp = 1;
  while (sp > 0) {
    sp--;
    const node = dfsNode[sp];
    const pFrame = dfsParentFrame[sp];
    const stop = dfsStop[sp];
    const lo = dfsLo[sp];
    const hi = dfsHi[sp];
    const phase = dfsPhase[sp];
    if (phase === 1) {
      if (node !== tree) {
        let totR = dfsReach[sp];
        let totU = dfsUnreach[sp];
        for (let pi = findNext(lo); pi < hi; pi = findNext(pi)) {
          if (points[pi].reachable) totR++;
          else totU++;
          nextUnclaimed[pi] = pi + 1;
        }
        if (totR > 0 || totU > 0) {
          if (stop === 1 || STATEMENT_TYPES.has(node.type)) {
            let c = nodeCounts.get(node);
            if (!c) { c = { reach: totR, unreach: totU }; nodeCounts.set(node, c); }
            else { c.reach += totR; c.unreach += totU; }
          }
          if (!stop && pFrame >= 0) {
            dfsReach[pFrame] += totR;
            dfsUnreach[pFrame] += totU;
          }
        }
      }
      continue;
    }
    const curFrame = sp;
    dfsNode[sp] = node;
    dfsParentFrame[sp] = pFrame;
    dfsStop[sp] = stop;
    dfsLo[sp] = lo;
    dfsHi[sp] = hi;
    dfsPhase[sp] = 1;
    dfsReach[sp] = 0;
    dfsUnreach[sp] = 0;
    sp++;
    const isFn = AST.isFunctionNode(node);
    const keys = AST.childKeys(node);
    const pFirst = points[lo];
    const pLast = points[hi - 1];
    for (let ki = keys.length - 1; ki >= 0; ki--) {
      const k = keys[ki];
      const child = node[k];
      if (!child || typeof child !== 'object') continue;
      const stopChild = (isFn && k === 'body') ? 1 : 0;
      if (Array.isArray(child)) {
        let arrHi = hi;
        let prevSLine = 0x7fffffff;
        let prevSCol = 0x7fffffff;
        for (let ci = child.length - 1; ci >= 0; ci--) {
          const cn = child[ci];
          if (!cn || typeof cn !== 'object' || typeof cn.type !== 'string' || !cn.loc || !cn.loc.start || !cn.loc.end) continue;
          if (!stopChild && LEAF_EXPR_TYPES.has(cn.type)) continue;
          const s = cn.loc.start;
          const e = cn.loc.end;
          const effHi = (e.line < prevSLine || (e.line === prevSLine && e.column < prevSCol)) ? arrHi : hi;
          if (effHi <= lo) {
            prevSLine = s.line;
            prevSCol = s.column;
            arrHi = lo;
            continue;
          }
          if (e.line < pFirst.line || (e.line === pFirst.line && e.column < pFirst.col)) continue;
          const pHi = points[effHi - 1];
          if (s.line > pHi.line || (s.line === pHi.line && s.column > pHi.col)) {
            prevSLine = s.line;
            prevSCol = s.column;
            arrHi = effHi;
            continue;
          }
          const cHi = (e.line > pHi.line || (e.line === pHi.line && e.column >= pHi.col))
            ? effHi
            : upperBoundPoint(points, lo, effHi, e.line, e.column);
          let cLo = cHi;
          if (cHi > lo) {
            if (s.line < pFirst.line || (s.line === pFirst.line && s.column <= pFirst.col)) {
              cLo = lo;
            } else {
              let probe = cHi - 1;
              let lim = cHi - 5;
              if (lim < lo) lim = lo;
              while (probe >= lim) {
                const pt = points[probe];
                if (pt.line < s.line || (pt.line === s.line && pt.col < s.column)) break;
                probe--;
              }
              cLo = (probe >= lim) ? (probe + 1) : lowerBoundPoint(points, lo, probe + 1, s.line, s.column);
            }
          }
          prevSLine = s.line;
          prevSCol = s.column;
          arrHi = cLo;
          if (cLo < cHi) {
            dfsNode[sp] = cn;
            dfsParentFrame[sp] = curFrame;
            dfsStop[sp] = stopChild;
            dfsLo[sp] = cLo;
            dfsHi[sp] = cHi;
            dfsPhase[sp] = 0;
            dfsReach[sp] = 0;
            dfsUnreach[sp] = 0;
            sp++;
          }
        }
      } else if (typeof child.type === 'string' && child.loc && child.loc.start && child.loc.end) {
        if (!stopChild && LEAF_EXPR_TYPES.has(child.type)) continue;
        const s = child.loc.start;
        const e = child.loc.end;
        if (e.line < pFirst.line || (e.line === pFirst.line && e.column < pFirst.col)) continue;
        if (s.line > pLast.line || (s.line === pLast.line && s.column > pLast.col)) continue;
        const cLo = (s.line < pFirst.line || (s.line === pFirst.line && s.column <= pFirst.col))
          ? lo
          : lowerBoundPoint(points, lo, hi, s.line, s.column);
        const cHi = (e.line > pLast.line || (e.line === pLast.line && e.column >= pLast.col))
          ? hi
          : upperBoundPoint(points, cLo, hi, e.line, e.column);
        if (cLo < cHi) {
          dfsNode[sp] = child;
          dfsParentFrame[sp] = curFrame;
          dfsStop[sp] = stopChild;
          dfsLo[sp] = cLo;
          dfsHi[sp] = cHi;
          dfsPhase[sp] = 0;
          dfsReach[sp] = 0;
          dfsUnreach[sp] = 0;
          sp++;
        }
      }
    }
  }
  return nodeCounts;
}

function analyzeUnit(unit, reachIndex, soundness, opts, trace) {
  const findings = [];
  if (!unit.source || !/\S/.test(unit.source)) return findings;
  const parsed = AST.parseAndAnalyze(unit.source, unit.file, {
    trace,
    sourceType: unit.isModule ? 'module' : 'script',
  });
  if (!parsed) return findings;
  const tree = parsed.ast;
  const scopeInfo = parsed.scopes;

  const reachConfidence = soundness.provablyComplete ? 'provably-dead' : 'assumed-dead';
  const reachBlockingIds = soundness.provablyComplete ? Object.freeze([]) : soundness.blockingIds;
  const isExternal = !!unit.isExternal;
  const needReach = !!(opts.includeUnreachableFunctions || opts.includeUnreachableBranches);

  let nodeCounts = null;
  if (needReach && reachIndex) {
    const cacheKey = unit.file + '\0' + (unit.isModule ? 'm' : 's') + '\0' + unit.source.length;
    const cachedCounts = reachIndex.countsByUnit.get(cacheKey);
    if (cachedCounts && cachedCounts.tree === tree) {
      nodeCounts = cachedCounts.counts;
    } else {
      nodeCounts = computeUnitNodeCounts(tree, reachIndex.byFile.get(unit.file));
      reachIndex.countsByUnit.set(cacheKey, { tree, counts: nodeCounts });
    }
  }

  const ZERO_COUNTS = { reach: 0, unreach: 0 };
  const getCounts = (n) => (nodeCounts ? nodeCounts.get(n) : null) || ZERO_COUNTS;
  const isDeadNode = (n) => {
    if (!nodeCounts) return false;
    const c = nodeCounts.get(n);
    return !!c && c.unreach > 0 && c.reach === 0;
  };

  const coveredNodeSet = new Set();
  const deadFnBindings = new Set();
  const isInsideCovered = (node) => {
    if (coveredNodeSet.size === 0) return false;
    for (let cur = node; cur; cur = scopeInfo.parentOf(cur)) {
      if (coveredNodeSet.has(cur)) return true;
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
  if (needReach && nodeCounts && nodeCounts.size > 0) {
    const stNode = [tree];
    const stParent = [null];
    let stSp = 1;
    while (stSp > 0) {
      stSp--;
      const node = stNode[stSp];
      const parent = stParent[stSp];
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
          coveredNodeSet.add(node);
          continue;
        }
        stNode[stSp] = node.body;
        stParent[stSp] = node;
        stSp++;
        continue;
      }

      if (opts.includeUnreachableBranches) {
        if (node.type === 'IfStatement') {
          const consDead = node.consequent && isDeadNode(node.consequent);
          const altDead = node.alternate && isDeadNode(node.alternate);
          if (node.alternate) {
            if (altDead) {
              pushFinding('unreachable-branch', null, 'else branch of `if` is never reached', reachConfidence, reachBlockingIds, node.alternate);
              coveredNodeSet.add(node.alternate);
            } else {
              stNode[stSp] = node.alternate;
              stParent[stSp] = node;
              stSp++;
            }
          }
          if (node.consequent) {
            if (consDead) {
              pushFinding('unreachable-branch', null, 'consequent branch of `if` is never reached', reachConfidence, reachBlockingIds, node.consequent);
              coveredNodeSet.add(node.consequent);
            } else {
              stNode[stSp] = node.consequent;
              stParent[stSp] = node;
              stSp++;
            }
          }
          if (node.test && !LEAF_EXPR_TYPES.has(node.test.type)) {
            stNode[stSp] = node.test;
            stParent[stSp] = node;
            stSp++;
          }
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
            coveredNodeSet.add(node);
            continue;
          }
        }

        if (node.type === 'CatchClause' && node.body && isDeadNode(node.body)) {
          pushFinding('unreachable-branch', null, '`catch` handler is never reached', reachConfidence, reachBlockingIds, node);
          coveredNodeSet.add(node);
          continue;
        }

        if ((node.type === 'WhileStatement' || node.type === 'ForStatement' ||
             node.type === 'ForInStatement' || node.type === 'ForOfStatement') &&
            node.body && isDeadNode(node.body)) {
          pushFinding('unreachable-branch', null, 'loop body is never executed', reachConfidence, reachBlockingIds, node.body);
          coveredNodeSet.add(node.body);
          if (node.init && !LEAF_EXPR_TYPES.has(node.init.type)) { stNode[stSp] = node.init; stParent[stSp] = node; stSp++; }
          if (node.test && !LEAF_EXPR_TYPES.has(node.test.type)) { stNode[stSp] = node.test; stParent[stSp] = node; stSp++; }
          if (node.right && !LEAF_EXPR_TYPES.has(node.right.type)) { stNode[stSp] = node.right; stParent[stSp] = node; stSp++; }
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
            coveredNodeSet.add(stmt);
            continue;
          }
          stNode[stSp] = stmt;
          stParent[stSp] = node;
          stSp++;
        }
        continue;
      }

      const keys = AST.childKeys(node);
      for (let ki = keys.length - 1; ki >= 0; ki--) {
        const child = node[keys[ki]];
        if (!child || typeof child !== 'object') continue;
        if (Array.isArray(child)) {
          for (let ci = child.length - 1; ci >= 0; ci--) {
            const c = child[ci];
            if (c && typeof c === 'object' && typeof c.type === 'string' && !LEAF_EXPR_TYPES.has(c.type)) {
              stNode[stSp] = c;
              stParent[stSp] = node;
              stSp++;
            }
          }
        } else if (typeof child.type === 'string' && !LEAF_EXPR_TYPES.has(child.type)) {
          stNode[stSp] = child;
          stParent[stSp] = node;
          stSp++;
        }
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
    const bindingBySpan = new Map();
    for (let bi = 0; bi < scopeInfo.bindings.length; bi++) {
      const cand = scopeInfo.bindings[bi];
      if (cand && cand.idNode && typeof cand.idNode.start === 'number') {
        const spanKey = cand.idNode.start + ':' + cand.idNode.end + ':' + cand.name;
        if (!bindingBySpan.has(spanKey)) bindingBySpan.set(spanKey, cand);
      }
    }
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
      const bindingObj = bindingBySpan.get(u.start + ':' + u.end + ':' + u.name) || null;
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
  const needReach = !!(opts.includeUnreachableFunctions || opts.includeUnreachableBranches);
  const reachIndex = needReach ? indexTraceReachability(trace) : null;
  const units = resolveUnitsFromTrace(trace, opts);

  const findings = [];
  for (let i = 0; i < units.length; i++) {
    const unit = units[i];
    const unitFindings = analyzeUnit(unit, reachIndex, soundness, opts, trace);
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
