// attacker-slice.js — Forward attacker-affected code slicing over Trace.
//
// Core module exposed on `api.query.attackerSlice(trace, options?)`. Consumes
// the engine's pre-normalized `trace.units` together with `trace.taintSites`,
// `trace.taintFlows`, `trace.taintEscapes`, `trace.assumptions`, and
// `ast-scope.js` to extract every function, statement, line range, and
// readable source slice reachable from attacker-controlled sources (both
// data-flow and CFG post-dominator control-flow dependence).
//
// Zero HTML/multi-file/external duplication, strictly iterative, zero catch
// clauses (uses `tryParse`).

'use strict';

const AST = require('./ast-scope.js');
const {
  cmpPos,
  lowerBoundPoint,
  upperBoundPoint,
  nodeLocation,
  snippetForNode,
  inferFunctionName,
  computeSoundness,
  resolveUnitsFromTrace,
} = require('./unit-ast-helpers.js');

const LEAF_STATEMENT_TYPES = new Set([
  'ExpressionStatement',
  'VariableDeclaration',
  'ReturnStatement',
  'ThrowStatement',
  'BreakStatement',
  'ContinueStatement',
  'DebuggerStatement',
  'ImportDeclaration',
  'ExportNamedDeclaration',
  'ExportDefaultDeclaration',
  'ExportAllDeclaration',
  'ClassDeclaration',
  'FunctionDeclaration',
  'MethodDefinition',
  'PropertyDefinition',
]);

const COMPOUND_STATEMENT_TYPES = new Set([
  'IfStatement',
  'SwitchStatement',
  'WhileStatement',
  'DoWhileStatement',
  'ForStatement',
  'ForInStatement',
  'ForOfStatement',
  'TryStatement',
  'WithStatement',
  'LabeledStatement',
  'SwitchCase',
]);

const NON_STATEMENT_CONTAINERS = new Set([
  'Program',
  'BlockStatement',
  'ClassBody',
  'FunctionDeclaration',
  'FunctionExpression',
  'ArrowFunctionExpression',
  'ClassDeclaration',
  'ClassExpression',
]);

const NESTED_BODY_NODE_TYPES = new Set([
  'FunctionDeclaration',
  'FunctionExpression',
  'ArrowFunctionExpression',
  'ClassDeclaration',
  'ClassExpression',
]);

const MINIFIED_LINE_CHARS = 400;
const MINIFIED_AVG_LINE_CHARS = 200;
const MINIFIED_FILE_LINE_CHARS = 500;

function normalizeOptions(options) {
  if (options !== undefined && (typeof options !== 'object' || options === null || Array.isArray(options))) {
    throw new TypeError('query.attackerSlice: options must be a plain object');
  }
  const o = options || {};
  let sources = null;
  if (o.sources !== undefined && o.sources !== null) {
    if (!Array.isArray(o.sources) || !o.sources.every(s => typeof s === 'string')) {
      throw new TypeError('query.attackerSlice: options.sources must be an array of strings');
    }
    sources = new Set(o.sources);
  }
  let files = null;
  if (o.files !== undefined && o.files !== null) {
    if (!Array.isArray(o.files) || !o.files.every(f => typeof f === 'string')) {
      throw new TypeError('query.attackerSlice: options.files must be an array of strings');
    }
    files = new Set(o.files);
  }
  let contextLines = 0;
  if (o.contextLines !== undefined) {
    if (typeof o.contextLines !== 'number' || !Number.isInteger(o.contextLines) || o.contextLines < 0) {
      throw new TypeError('query.attackerSlice: options.contextLines must be a non-negative integer');
    }
    contextLines = o.contextLines;
  }
  return {
    sources,
    files,
    includeExternal: o.includeExternal !== false,
    includeHandlers: o.includeHandlers !== false,
    includeControlFlow: o.includeControlFlow !== false,
    excludeMinified: o.excludeMinified === true,
    contextLines,
  };
}

function dependenceLabel(hasData, hasControl) {
  if (hasData && hasControl) return 'both';
  return hasData ? 'data' : 'control';
}

function indexTraceTaintPoints(trace, opts) {
  const byFile = new Map();
  const addPoint = (loc, hasData, hasControl, labels, sinkFlowId, escapeId) => {
    if (!loc || !loc.file || typeof loc.line !== 'number' || loc.line <= 0) return;
    if (opts.files && !opts.files.has(loc.file)) return;
    const matched = [];
    for (let i = 0; i < labels.length; i++) {
      const lbl = labels[i];
      if (!lbl) continue;
      if (opts.sources && !opts.sources.has(lbl)) continue;
      matched.push(lbl);
    }
    if (matched.length === 0) return;
    let fileMap = byFile.get(loc.file);
    if (!fileMap) {
      fileMap = new Map();
      byFile.set(loc.file, fileMap);
    }
    const col = typeof loc.col === 'number' ? loc.col : 0;
    const key = loc.line + ':' + col;
    let pt = fileMap.get(key);
    if (!pt) {
      pt = {
        line: loc.line,
        col,
        hasData: !!hasData,
        hasControl: !!hasControl,
        labels: new Set(matched),
        sinkFlowIds: new Set(),
        escapeIds: new Set(),
      };
      fileMap.set(key, pt);
    } else {
      if (hasData) pt.hasData = true;
      if (hasControl) pt.hasControl = true;
      for (let i = 0; i < matched.length; i++) pt.labels.add(matched[i]);
    }
    if (sinkFlowId != null) pt.sinkFlowIds.add(sinkFlowId);
    if (escapeId != null) pt.escapeIds.add(escapeId);
  };

  const sites = (trace && Array.isArray(trace.taintSites)) ? trace.taintSites : [];
  for (let i = 0; i < sites.length; i++) {
    const s = sites[i];
    if (!s || !s.location || !Array.isArray(s.labels) || s.labels.length === 0) continue;
    const hasData = s.kind === 'data' || s.kind === 'both';
    const hasControl = opts.includeControlFlow && (s.kind === 'control' || s.kind === 'both');
    if (!hasData && !hasControl) continue;
    addPoint(s.location, hasData, hasControl, s.labels, null, null);
  }

  const flows = (trace && Array.isArray(trace.taintFlows)) ? trace.taintFlows : [];
  for (let i = 0; i < flows.length; i++) {
    const f = flows[i];
    if (!f) continue;
    const flowLabels = [];
    if (Array.isArray(f.source)) {
      for (let j = 0; j < f.source.length; j++) {
        const src = f.source[j];
        if (!src || !src.label) continue;
        flowLabels.push(src.label);
        if (src.location) addPoint(src.location, true, false, [src.label], null, null);
      }
    }
    if (f.sink && f.sink.location && flowLabels.length > 0) {
      addPoint(f.sink.location, true, false, flowLabels, f.id, null);
    }
  }

  const escapes = (trace && Array.isArray(trace.taintEscapes)) ? trace.taintEscapes : [];
  for (let i = 0; i < escapes.length; i++) {
    const e = escapes[i];
    if (!e || !e.site) continue;
    const escLabels = [];
    if (Array.isArray(e.source)) {
      for (let j = 0; j < e.source.length; j++) {
        const src = e.source[j];
        if (src && src.label) escLabels.push(src.label);
      }
    }
    if (escLabels.length > 0) {
      addPoint(e.site, true, false, escLabels, null, e.id);
    }
  }

  return byFile;
}

function headerEndLineForCompound(stmt) {
  if (!stmt || !stmt.loc || !stmt.loc.start) return 0;
  const startLine = stmt.loc.start.line;
  const pickEnd = (n) => (n && n.loc && n.loc.end && n.loc.end.line >= startLine) ? n.loc.end.line : startLine;
  if (stmt.type === 'IfStatement' || stmt.type === 'WhileStatement') return pickEnd(stmt.test);
  if (stmt.type === 'SwitchStatement') return pickEnd(stmt.discriminant);
  if (stmt.type === 'SwitchCase') return stmt.test ? pickEnd(stmt.test) : startLine;
  if (stmt.type === 'ForStatement') return Math.max(pickEnd(stmt.init), pickEnd(stmt.test), pickEnd(stmt.update));
  if (stmt.type === 'ForInStatement' || stmt.type === 'ForOfStatement') return Math.max(pickEnd(stmt.left), pickEnd(stmt.right));
  if (stmt.type === 'WithStatement') return pickEnd(stmt.object);
  return startLine;
}

function headerEndPosForCompound(stmt, startPos) {
  if (!stmt) return startPos;
  const pickPos = (n) => (n && typeof n.end === 'number' && n.end >= startPos) ? n.end : startPos;
  if (stmt.type === 'IfStatement' || stmt.type === 'WhileStatement') return pickPos(stmt.test);
  if (stmt.type === 'SwitchStatement') return pickPos(stmt.discriminant);
  if (stmt.type === 'SwitchCase') return stmt.test ? pickPos(stmt.test) : startPos;
  if (stmt.type === 'ForStatement') return Math.max(pickPos(stmt.init), pickPos(stmt.test), pickPos(stmt.update));
  if (stmt.type === 'ForInStatement' || stmt.type === 'ForOfStatement') return Math.max(pickPos(stmt.left), pickPos(stmt.right));
  if (stmt.type === 'WithStatement') return pickPos(stmt.object);
  return startPos;
}

// Compute effective line and character bounds for a matched statement,
// clamping before any nested multi-line or large minified function/class body
// so an outer call/IIFE/event-registration statement never swallows hundreds
// of untouched lines inside an inner callback.
function effectiveStatementBounds(stmtNode, loc, isCompoundHeader) {
  const startLine = loc.line > 0 ? loc.line : 1;
  let endLine = isCompoundHeader
    ? headerEndLineForCompound(stmtNode)
    : (loc.endLine >= startLine ? loc.endLine : startLine);
  const pos = typeof loc.pos === 'number' ? loc.pos : -1;
  let endPos = typeof loc.endPos === 'number' ? loc.endPos : pos;
  if (isCompoundHeader && pos >= 0) {
    const hp = headerEndPosForCompound(stmtNode, pos);
    if (hp > pos) endPos = Math.min(endPos, hp + 1);
  }
  if (!isCompoundHeader && stmtNode && (endLine > startLine || (pos >= 0 && endPos - pos > 300))) {
    let earliestBodyLine = Infinity;
    let earliestBodyPos = Infinity;
    const stack = [stmtNode];
    while (stack.length > 0) {
      const cur = stack.pop();
      if (!cur || typeof cur !== 'object') continue;
      if (cur !== stmtNode && NESTED_BODY_NODE_TYPES.has(cur.type)) {
        const cStart = cur.loc && cur.loc.start ? cur.loc.start.line : 0;
        const cEnd = cur.loc && cur.loc.end ? cur.loc.end.line : 0;
        const cLen = (typeof cur.start === 'number' && typeof cur.end === 'number') ? (cur.end - cur.start) : 0;
        if (cEnd > cStart || cLen > 240) {
          const bodyNode = cur.body || cur;
          const bLine = (bodyNode.loc && bodyNode.loc.start && bodyNode.loc.start.line >= startLine)
            ? bodyNode.loc.start.line
            : (cStart >= startLine ? cStart : startLine);
          if (bLine < earliestBodyLine) earliestBodyLine = bLine;
          if (typeof bodyNode.start === 'number' && bodyNode.start > pos && bodyNode.start < earliestBodyPos) {
            earliestBodyPos = bodyNode.start;
          }
        }
        continue;
      }
      const keys = AST.childKeys(cur);
      for (let ki = keys.length - 1; ki >= 0; ki--) {
        const child = cur[keys[ki]];
        if (!child || typeof child !== 'object') continue;
        if (Array.isArray(child)) {
          for (let ci = child.length - 1; ci >= 0; ci--) {
            if (AST.isAstNode(child[ci])) stack.push(child[ci]);
          }
        } else if (AST.isAstNode(child)) {
          stack.push(child);
        }
      }
    }
    if (earliestBodyLine < endLine) endLine = Math.max(startLine, earliestBodyLine);
    if (pos >= 0 && earliestBodyPos < endPos) endPos = Math.max(pos + 1, earliestBodyPos);
  }
  return {
    startLine,
    endLine: Math.max(startLine, endLine),
    pos,
    endPos: pos >= 0 ? Math.max(pos, endPos) : endPos,
    clamped: pos >= 0 && typeof loc.endPos === 'number' && endPos < loc.endPos,
  };
}

function isMinifiedLine(lines, lineNum) {
  if (!lines || lineNum < 1 || lineNum > lines.length) return false;
  return lines[lineNum - 1].length > MINIFIED_LINE_CHARS;
}

function sliceLines(lines, startLine, endLine) {
  const s = Math.max(1, startLine);
  const e = Math.min(lines.length, Math.max(s, endLine));
  return lines.slice(s - 1, e).join('\n');
}

function mergeCharSpans(spans, source) {
  if (spans.length === 0) return [];
  const sorted = spans.slice().sort((a, b) => (a.pos - b.pos) || (a.endPos - b.endPos));
  const merged = [{
    pos: sorted[0].pos,
    endPos: sorted[0].endPos,
    startLine: sorted[0].startLine,
    endLine: sorted[0].endLine,
    col: sorted[0].col,
    clamped: !!sorted[0].clamped,
  }];
  for (let i = 1; i < sorted.length; i++) {
    const cur = sorted[i];
    const last = merged[merged.length - 1];
    if (cur.pos <= last.endPos + 2) {
      if (cur.endPos > last.endPos) {
        last.endPos = cur.endPos;
        last.endLine = Math.max(last.endLine, cur.endLine);
        last.clamped = !!cur.clamped;
      }
    } else {
      merged.push({
        pos: cur.pos,
        endPos: cur.endPos,
        startLine: cur.startLine,
        endLine: cur.endLine,
        col: cur.col,
        clamped: !!cur.clamped,
      });
    }
  }
  return merged.map((sp) => {
    let chunk = source.slice(sp.pos, sp.endPos).replace(/\s+$/, '');
    if (sp.clamped) chunk += ' { /* ... */ }';
    return {
      startLine: sp.startLine,
      endLine: sp.endLine,
      col: sp.col,
      pos: sp.pos,
      endPos: sp.endPos,
      code: chunk,
      isCharSpan: true,
    };
  });
}

function mergeLineSpans(spans, maxLine, contextLines) {
  if (spans.length === 0) return [];
  const expanded = spans.map((sp) => ({
    startLine: Math.max(1, sp.startLine - contextLines),
    endLine: Math.min(maxLine, sp.endLine + contextLines),
  }));
  expanded.sort((a, b) => (a.startLine - b.startLine) || (a.endLine - b.endLine));
  const merged = [expanded[0]];
  for (let i = 1; i < expanded.length; i++) {
    const cur = expanded[i];
    const last = merged[merged.length - 1];
    if (cur.startLine <= last.endLine + 1) {
      if (cur.endLine > last.endLine) last.endLine = cur.endLine;
    } else {
      merged.push({ startLine: cur.startLine, endLine: cur.endLine });
    }
  }
  return merged;
}

function findEnclosingStatementAndFn(node, scopeInfo) {
  let stmtNode = null;
  let stmtIsCompoundHeader = false;
  let fnNode = null;
  let cur = node;
  let prevChild = null;
  let prevKey = null;
  let crossedFnBody = false;

  while (cur) {
    if (!stmtNode && !crossedFnBody) {
      if (LEAF_STATEMENT_TYPES.has(cur.type)) {
        // Avoid collapsing an entire FunctionDeclaration or ClassDeclaration when
        // the point came from inside a statement/method inside its body.
        if ((cur.type === 'FunctionDeclaration' || cur.type === 'ClassDeclaration') &&
            prevKey === 'body') {
          // Skip — keep walking to find enclosing function only.
        } else {
          stmtNode = cur;
        }
      } else if (COMPOUND_STATEMENT_TYPES.has(cur.type)) {
        // Only treat a compound control statement as the matched statement if
        // the point sits in its header (e.g. `if (cond)`, `switch (x)`, `for (...)`).
        const inBodyChild =
          prevKey === 'body' || prevKey === 'consequent' || prevKey === 'alternate' ||
          prevKey === 'block' || prevKey === 'handler' || prevKey === 'finalizer' ||
          prevKey === 'cases';
        if (!inBodyChild) {
          stmtNode = cur;
          stmtIsCompoundHeader = true;
        }
      }
    }
    if (!fnNode && AST.isFunctionNode(cur)) {
      if (prevChild === null || prevKey === 'body' || prevKey === 'params') {
        fnNode = cur;
      }
    }
    const link = scopeInfo.link(cur);
    if (!link || !link.parent) break;
    if (AST.isFunctionNode(link.parent) && link.key === 'body') {
      crossedFnBody = true;
    }
    prevChild = cur;
    prevKey = link.key;
    cur = link.parent;
  }
  return { stmtNode, stmtIsCompoundHeader, fnNode };
}

function measureSourceLines(source) {
  if (!source || source.length === 0) return { totalLines: 0, isMinified: false };
  let totalLines = 1;
  let longLineBytes = 0;
  let start = 0;
  const n = source.length;
  for (;;) {
    const nl = source.indexOf('\n', start);
    const end = nl === -1 ? n : nl;
    let lineLen = end - start;
    if (lineLen > 0 && source.charCodeAt(end - 1) === 13) lineLen--;
    if (lineLen > MINIFIED_FILE_LINE_CHARS) longLineBytes += lineLen;
    if (nl === -1) break;
    totalLines++;
    start = nl + 1;
  }
  const isMinified = (n / totalLines > MINIFIED_AVG_LINE_CHARS) ||
    (longLineBytes > 0 && (longLineBytes / n) >= 0.4);
  return { totalLines, isMinified };
}

function analyzeUnitForSlice(unit, filePointMap, opts, trace, sharedLines) {
  const source = unit.source || '';
  if (!filePointMap || filePointMap.size === 0 || !/\S/.test(source)) {
    return {
      functions: [],
      statements: [],
      lineSpans: [],
      charRanges: [],
      sources: new Set(),
      sinkFlowIds: new Set(),
      escapeIds: new Set(),
    };
  }
  const parsed = AST.parseAndAnalyze(source, unit.file, {
    trace,
    sourceType: unit.isModule ? 'module' : 'script',
  });
  const tree = parsed ? parsed.ast : null;
  if (!tree || !tree.loc || !tree.loc.start || !tree.loc.end) {
    return {
      functions: [],
      statements: [],
      lineSpans: [],
      charRanges: [],
      sources: new Set(),
      sinkFlowIds: new Set(),
      escapeIds: new Set(),
    };
  }
  const lines = sharedLines || (source.length > 0 ? source.split(/\r?\n/) : []);
  const scopeInfo = parsed.scopes;
  const points = Array.from(filePointMap.values());
  points.sort((a, b) => cmpPos(a.line, a.col, b.line, b.col));

  const stmtMap = new Map();
  const fnMap = new Map();
  const unitSources = new Set();
  const unitSinkFlowIds = new Set();
  const unitEscapeIds = new Set();

  const recordMatch = (node, pt) => {
    const { stmtNode, stmtIsCompoundHeader, fnNode } = findEnclosingStatementAndFn(node, scopeInfo);
    const skipStmt = !stmtNode && NON_STATEMENT_CONTAINERS.has(node.type);
    const targetStmt = skipStmt ? null : (stmtNode || node);
    if (targetStmt) {
      let sAcc = stmtMap.get(targetStmt);
      if (!sAcc) {
        sAcc = {
          node: targetStmt,
          isCompoundHeader: stmtNode ? stmtIsCompoundHeader : false,
          fnNode,
          hasData: false,
          hasControl: false,
          labels: new Set(),
          sinkFlowIds: new Set(),
          escapeIds: new Set(),
        };
        stmtMap.set(targetStmt, sAcc);
      }
      if (pt.hasData) sAcc.hasData = true;
      if (pt.hasControl) sAcc.hasControl = true;
      for (const l of pt.labels) { sAcc.labels.add(l); unitSources.add(l); }
      for (const fid of pt.sinkFlowIds) { sAcc.sinkFlowIds.add(fid); unitSinkFlowIds.add(fid); }
      for (const eid of pt.escapeIds) { sAcc.escapeIds.add(eid); unitEscapeIds.add(eid); }
    }

    if (fnNode) {
      let fAcc = fnMap.get(fnNode);
      if (!fAcc) {
        const link = scopeInfo.link(fnNode);
        fAcc = {
          node: fnNode,
          name: inferFunctionName(fnNode, link ? link.parent : null),
          hasData: false,
          hasControl: false,
          labels: new Set(),
          sinkFlowIds: new Set(),
          escapeIds: new Set(),
          stmtNodes: new Set(),
        };
        fnMap.set(fnNode, fAcc);
      }
      if (pt.hasData) fAcc.hasData = true;
      if (pt.hasControl) fAcc.hasControl = true;
      for (const l of pt.labels) { fAcc.labels.add(l); unitSources.add(l); }
      for (const fid of pt.sinkFlowIds) { fAcc.sinkFlowIds.add(fid); unitSinkFlowIds.add(fid); }
      for (const eid of pt.escapeIds) { fAcc.escapeIds.add(eid); unitEscapeIds.add(eid); }
      if (targetStmt) fAcc.stmtNodes.add(targetStmt);
    }
  };

  // Iterative interval-sliced DFS claiming each taint point by its exact
  // innermost AST node in O(N log P + P * depth) time using flat stacks and
  // pFirst/pLast early-exit pruning.
  const rootLo = lowerBoundPoint(points, 0, points.length, tree.loc.start.line, tree.loc.start.column);
  const rootHi = upperBoundPoint(points, rootLo, points.length, tree.loc.end.line, tree.loc.end.column);
  if (rootLo < rootHi) {
    const claimed = new Uint8Array(points.length);
    const dfsNode = [tree];
    const dfsLo = [rootLo];
    const dfsHi = [rootHi];
    const dfsPhase = [0];
    let sp = 1;
    while (sp > 0) {
      sp--;
      const node = dfsNode[sp];
      const lo = dfsLo[sp];
      const hi = dfsHi[sp];
      const phase = dfsPhase[sp];
      if (phase === 1) {
        if (node !== tree) {
          for (let pi = lo; pi < hi; pi++) {
            if (claimed[pi]) continue;
            claimed[pi] = 1;
            recordMatch(node, points[pi]);
          }
        }
        continue;
      }
      dfsNode[sp] = node;
      dfsLo[sp] = lo;
      dfsHi[sp] = hi;
      dfsPhase[sp] = 1;
      sp++;
      const keys = AST.childKeys(node);
      const pFirst = points[lo];
      const pLast = points[hi - 1];
      for (let ki = keys.length - 1; ki >= 0; ki--) {
        const child = node[keys[ki]];
        if (!child || typeof child !== 'object') continue;
        if (Array.isArray(child)) {
          let arrHi = hi;
          let prevSLine = 0x7fffffff;
          let prevSCol = 0x7fffffff;
          for (let ci = child.length - 1; ci >= 0; ci--) {
            const cn = child[ci];
            if (!cn || typeof cn !== 'object' || typeof cn.type !== 'string' || !cn.loc || !cn.loc.start || !cn.loc.end) continue;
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
                cLo = lowerBoundPoint(points, lo, cHi, s.line, s.column);
              }
            }
            prevSLine = s.line;
            prevSCol = s.column;
            arrHi = cLo;
            if (cLo < cHi) {
              dfsNode[sp] = cn;
              dfsLo[sp] = cLo;
              dfsHi[sp] = cHi;
              dfsPhase[sp] = 0;
              sp++;
            }
          }
        } else if (typeof child.type === 'string' && child.loc && child.loc.start && child.loc.end) {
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
            dfsLo[sp] = cLo;
            dfsHi[sp] = cHi;
            dfsPhase[sp] = 0;
            sp++;
          }
        }
      }
    }
  }

  const isExternal = !!unit.isExternal;
  const lineSpans = [];
  const rawCharSpans = [];
  const statements = [];
  for (const sAcc of stmtMap.values()) {
    const loc = nodeLocation(unit.file, sAcc.node);
    const bounds = effectiveStatementBounds(sAcc.node, loc, sAcc.isCompoundHeader);
    const startLine = bounds.startLine;
    const endLine = bounds.endLine;
    const touchesMinified = isMinifiedLine(lines, startLine) || isMinifiedLine(lines, endLine);
    let stmtCode;
    if (touchesMinified && bounds.pos >= 0 && bounds.endPos > bounds.pos) {
      rawCharSpans.push({
        pos: bounds.pos,
        endPos: bounds.endPos,
        startLine,
        endLine,
        col: loc.col,
        clamped: bounds.clamped,
      });
      stmtCode = source.slice(bounds.pos, bounds.endPos).replace(/\s+$/, '');
      if (bounds.clamped) stmtCode += ' { /* ... */ }';
    } else {
      lineSpans.push({ startLine, endLine });
      stmtCode = sliceLines(lines, startLine, endLine);
    }
    const fnEntry = sAcc.fnNode ? fnMap.get(sAcc.fnNode) : null;
    statements.push(Object.freeze({
      file: unit.file,
      functionName: fnEntry ? fnEntry.name : null,
      isExternal,
      isMinified: touchesMinified,
      dependence: dependenceLabel(sAcc.hasData, sAcc.hasControl),
      sources: Object.freeze(Array.from(sAcc.labels).sort()),
      hasSink: sAcc.sinkFlowIds.size > 0,
      hasEscape: sAcc.escapeIds.size > 0,
      sinkFlowIds: Object.freeze(Array.from(sAcc.sinkFlowIds).sort((a, b) => a - b)),
      escapeIds: Object.freeze(Array.from(sAcc.escapeIds).sort((a, b) => a - b)),
      location: Object.freeze({
        file: loc.file,
        line: startLine,
        col: loc.col,
        endLine,
        endCol: loc.endCol,
        pos: bounds.pos,
        endPos: bounds.endPos,
      }),
      snippet: snippetForNode(source, sAcc.node),
      code: stmtCode,
    }));
  }

  const functions = [];
  for (const fAcc of fnMap.values()) {
    const loc = nodeLocation(unit.file, fAcc.node);
    const startLine = loc.line > 0 ? loc.line : 1;
    const endLine = loc.endLine >= startLine ? loc.endLine : startLine;
    const fnMinified = isMinifiedLine(lines, startLine) || isMinifiedLine(lines, endLine);
    // Include each affected function's declaration header line on non-minified
    // files so extracted slices retain enclosing function signature context.
    if (!fnMinified) {
      lineSpans.push({ startLine, endLine: startLine });
    }
    let fnCode;
    if (fnMinified && typeof loc.pos === 'number' && typeof loc.endPos === 'number' && loc.endPos > loc.pos) {
      const capEnd = Math.min(loc.endPos, loc.pos + MINIFIED_LINE_CHARS);
      fnCode = source.slice(loc.pos, capEnd) + (capEnd < loc.endPos ? ' …' : '');
    } else {
      fnCode = sliceLines(lines, startLine, endLine);
    }
    functions.push(Object.freeze({
      name: fAcc.name,
      file: unit.file,
      isExternal,
      isMinified: fnMinified,
      dependence: dependenceLabel(fAcc.hasData, fAcc.hasControl),
      sources: Object.freeze(Array.from(fAcc.labels).sort()),
      statementCount: fAcc.stmtNodes.size,
      sinkFlowIds: Object.freeze(Array.from(fAcc.sinkFlowIds).sort((a, b) => a - b)),
      escapeIds: Object.freeze(Array.from(fAcc.escapeIds).sort((a, b) => a - b)),
      location: loc,
      snippet: snippetForNode(source, fAcc.node),
      code: fnCode,
    }));
  }

  const charRanges = rawCharSpans.length > 0 ? mergeCharSpans(rawCharSpans, source) : [];
  return {
    functions,
    statements,
    lineSpans,
    charRanges,
    sources: unitSources,
    sinkFlowIds: unitSinkFlowIds,
    escapeIds: unitEscapeIds,
  };
}

function sortByLocation(a, b) {
  if (a.location.file !== b.location.file) return a.location.file < b.location.file ? -1 : 1;
  if (a.location.line !== b.location.line) return a.location.line - b.location.line;
  if (a.location.col !== b.location.col) return a.location.col - b.location.col;
  return (a.location.pos || 0) - (b.location.pos || 0);
}

function attackerSlice(trace, options) {
  if (!trace || typeof trace !== 'object') {
    throw new TypeError('query.attackerSlice: trace must be a Trace returned by analyze()');
  }
  const opts = normalizeOptions(options);
  const soundness = computeSoundness(trace);
  const byFilePoints = indexTraceTaintPoints(trace, opts);
  const units = resolveUnitsFromTrace(trace, opts);

  const allFunctions = [];
  const allStatements = [];
  const allSources = new Set();
  const perFileAcc = new Map();

  for (let i = 0; i < units.length; i++) {
    const unit = units[i];
    if (opts.files && !opts.files.has(unit.file)) continue;
    let fAcc = perFileAcc.get(unit.file);
    if (!fAcc) {
      const fullSource = (trace.files && typeof trace.files[unit.file] === 'string')
        ? trace.files[unit.file]
        : (unit.source || '');
      const measured = measureSourceLines(fullSource);
      if (opts.excludeMinified && measured.isMinified) continue;
      fAcc = {
        file: unit.file,
        isExternal: !!unit.isExternal,
        isMinified: measured.isMinified,
        fullSource,
        lines: null,
        totalLines: measured.totalLines,
        totalChars: fullSource.length,
        lineSpans: [],
        charRanges: [],
        sources: new Set(),
        functionCount: 0,
        statementCount: 0,
        sinkFlowIds: new Set(),
        escapeIds: new Set(),
      };
      perFileAcc.set(unit.file, fAcc);
    }
    const unitPoints = byFilePoints.get(unit.file);
    if (!unitPoints || unitPoints.size === 0) continue;
    if (fAcc.lines === null) {
      fAcc.lines = fAcc.fullSource.length > 0 ? fAcc.fullSource.split(/\r?\n/) : [];
    }
    const sharedLines = unit.source === fAcc.fullSource ? fAcc.lines : null;
    const res = analyzeUnitForSlice(unit, unitPoints, opts, trace, sharedLines);
    for (let j = 0; j < res.functions.length; j++) {
      allFunctions.push(res.functions[j]);
      fAcc.functionCount++;
    }
    for (let j = 0; j < res.statements.length; j++) {
      allStatements.push(res.statements[j]);
      fAcc.statementCount++;
    }
    for (let j = 0; j < res.lineSpans.length; j++) fAcc.lineSpans.push(res.lineSpans[j]);
    for (let j = 0; j < res.charRanges.length; j++) fAcc.charRanges.push(res.charRanges[j]);
    for (const l of res.sources) { fAcc.sources.add(l); allSources.add(l); }
    for (const fid of res.sinkFlowIds) fAcc.sinkFlowIds.add(fid);
    for (const eid of res.escapeIds) fAcc.escapeIds.add(eid);
  }

  allFunctions.sort(sortByLocation);
  allStatements.sort(sortByLocation);

  const fileEntries = [];
  const codeSections = [];
  let totalLinesAll = 0;
  let affectedLinesAll = 0;
  let totalCharsAll = 0;
  let affectedCharsAll = 0;
  let affectedFilesCount = 0;

  const sortedFileNames = Array.from(perFileAcc.keys()).sort();
  for (let i = 0; i < sortedFileNames.length; i++) {
    const fAcc = perFileAcc.get(sortedFileNames[i]);
    totalLinesAll += fAcc.totalLines;
    totalCharsAll += fAcc.totalChars;
    if (fAcc.lineSpans.length === 0 && fAcc.charRanges.length === 0) continue;
    affectedFilesCount++;
    const mergedLines = mergeLineSpans(fAcc.lineSpans, fAcc.totalLines, opts.contextLines);
    const ranges = [];
    const touchedLineSet = new Set();
    let affectedChars = 0;
    const rangeBlocks = [];

    const combined = [];
    for (let ri = 0; ri < mergedLines.length; ri++) {
      combined.push({ kind: 'line', startLine: mergedLines[ri].startLine, endLine: mergedLines[ri].endLine, col: 0 });
    }
    for (let ci = 0; ci < fAcc.charRanges.length; ci++) {
      const cr = fAcc.charRanges[ci];
      combined.push({ kind: 'char', startLine: cr.startLine, endLine: cr.endLine, col: cr.col, code: cr.code });
    }
    combined.sort((a, b) => (a.startLine - b.startLine) || (a.col - b.col));

    for (let ri = 0; ri < combined.length; ri++) {
      const item = combined[ri];
      if (item.kind === 'line') {
        for (let ln = item.startLine; ln <= item.endLine; ln++) touchedLineSet.add(ln);
        const chunk = sliceLines(fAcc.lines, item.startLine, item.endLine);
        affectedChars += chunk.length;
        ranges.push(Object.freeze({
          startLine: item.startLine,
          endLine: item.endLine,
          code: chunk,
        }));
        rangeBlocks.push('// lines ' + item.startLine + '-' + item.endLine + '\n' + chunk);
      } else {
        for (let ln = item.startLine; ln <= item.endLine; ln++) touchedLineSet.add(ln);
        const chunk = item.code || '';
        affectedChars += chunk.length;
        ranges.push(Object.freeze({
          startLine: item.startLine,
          endLine: item.endLine,
          col: item.col,
          isCharSpan: true,
          code: chunk,
        }));
        rangeBlocks.push('// line ' + item.startLine + ' (col ' + item.col + ', minified excerpt)\n' + chunk);
      }
    }
    const affectedLines = touchedLineSet.size;
    affectedLinesAll += affectedLines;
    affectedCharsAll += Math.min(fAcc.totalChars, affectedChars);
    const fileCode = rangeBlocks.join('\n\n');
    const fileSources = Object.freeze(Array.from(fAcc.sources).sort());
    const ratio = fAcc.totalLines > 0 ? Number((affectedLines / fAcc.totalLines).toFixed(4)) : 0;
    const charRatio = fAcc.totalChars > 0
      ? Number((Math.min(fAcc.totalChars, affectedChars) / fAcc.totalChars).toFixed(4))
      : 0;
    fileEntries.push(Object.freeze({
      file: fAcc.file,
      isExternal: fAcc.isExternal,
      isMinified: fAcc.isMinified,
      totalLines: fAcc.totalLines,
      affectedLines,
      ratio,
      totalChars: fAcc.totalChars,
      affectedChars: Math.min(fAcc.totalChars, affectedChars),
      charRatio,
      sources: fileSources,
      functionCount: fAcc.functionCount,
      statementCount: fAcc.statementCount,
      sinkCount: fAcc.sinkFlowIds.size,
      escapeCount: fAcc.escapeIds.size,
      ranges: Object.freeze(ranges),
      code: fileCode,
    }));
    const headerMetric = fAcc.isMinified
      ? (Math.min(fAcc.totalChars, affectedChars) + '/' + fAcc.totalChars + ' chars [minified]')
      : (affectedLines + '/' + fAcc.totalLines + ' lines');
    codeSections.push(
      '// === ' + fAcc.file + ' (' + headerMetric +
      ' | sources: ' + fileSources.join(', ') + ') ===\n' + fileCode
    );
  }

  let dataOnly = 0;
  let controlOnly = 0;
  let both = 0;
  const totalSinks = new Set();
  const totalEscapes = new Set();
  for (let i = 0; i < allStatements.length; i++) {
    const st = allStatements[i];
    if (st.dependence === 'both') both++;
    else if (st.dependence === 'data') dataOnly++;
    else controlOnly++;
    for (let j = 0; j < st.sinkFlowIds.length; j++) totalSinks.add(st.sinkFlowIds[j]);
    for (let j = 0; j < st.escapeIds.length; j++) totalEscapes.add(st.escapeIds[j]);
  }

  const sortedSources = Object.freeze(Array.from(allSources).sort());
  const reductionRatio = totalLinesAll > 0
    ? Number((1 - (affectedLinesAll / totalLinesAll)).toFixed(4))
    : 0;
  const charReductionRatio = totalCharsAll > 0
    ? Number((1 - (affectedCharsAll / totalCharsAll)).toFixed(4))
    : 0;

  return Object.freeze({
    functions: Object.freeze(allFunctions),
    statements: Object.freeze(allStatements),
    files: Object.freeze(fileEntries),
    code: codeSections.join('\n\n'),
    sources: sortedSources,
    soundness: Object.freeze({
      provablyComplete: soundness.provablyComplete,
      partial: soundness.partial,
      blockingAssumptions: soundness.blockingAssumptions,
      blockingReasonCounts: soundness.blockingReasonCounts,
    }),
    summary: Object.freeze({
      totalFiles: perFileAcc.size,
      affectedFiles: affectedFilesCount,
      totalLines: totalLinesAll,
      affectedLines: affectedLinesAll,
      reductionRatio,
      totalChars: totalCharsAll,
      affectedChars: affectedCharsAll,
      charReductionRatio,
      functions: allFunctions.length,
      statements: allStatements.length,
      dataOnly,
      controlOnly,
      both,
      sinks: totalSinks.size,
      escapes: totalEscapes.size,
      sources: sortedSources.length,
    }),
  });
}

module.exports = Object.freeze({
  attackerSlice,
});
