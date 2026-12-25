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

const { tryParse } = require('./parse.js');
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

function sliceLines(lines, startLine, endLine) {
  const s = Math.max(1, startLine);
  const e = Math.min(lines.length, Math.max(s, endLine));
  return lines.slice(s - 1, e).join('\n');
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

function analyzeUnitForSlice(unit, filePointMap, opts) {
  const source = unit.source || '';
  const lines = source.length > 0 ? source.split(/\r?\n/) : [];
  const totalLines = lines.length;
  if (!filePointMap || filePointMap.size === 0 || source.trim().length === 0) {
    return { totalLines, functions: [], statements: [], lineSpans: [], sources: new Set(), sinkFlowIds: new Set(), escapeIds: new Set() };
  }
  const parseOpts = unit.isModule ? { sourceType: 'module' } : undefined;
  const tree = tryParse(source, unit.file, parseOpts);
  if (!tree || !tree.loc || !tree.loc.start || !tree.loc.end) {
    return { totalLines, functions: [], statements: [], lineSpans: [], sources: new Set(), sinkFlowIds: new Set(), escapeIds: new Set() };
  }
  const scopeInfo = AST.analyzeScopes(tree);
  const points = Array.from(filePointMap.values());
  points.sort((a, b) => cmpPos(a.line, a.col, b.line, b.col));

  const stmtMap = new Map();
  const fnMap = new Map();
  const unitSources = new Set();
  const unitSinkFlowIds = new Set();
  const unitEscapeIds = new Set();

  const recordMatch = (node, pt) => {
    const { stmtNode, stmtIsCompoundHeader, fnNode } = findEnclosingStatementAndFn(node, scopeInfo);
    const targetStmt = stmtNode || node;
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
      for (const l of pt.labels) fAcc.labels.add(l);
      for (const fid of pt.sinkFlowIds) fAcc.sinkFlowIds.add(fid);
      for (const eid of pt.escapeIds) fAcc.escapeIds.add(eid);
      fAcc.stmtNodes.add(targetStmt);
    }
  };

  // Iterative interval-sliced DFS claiming each taint point by its exact
  // innermost AST node in O(N log P + P * depth) time.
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
            recordMatch(node, points[pi]);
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

  const isExternal = !!unit.isExternal;
  const lineSpans = [];
  const statements = [];
  for (const sAcc of stmtMap.values()) {
    const loc = nodeLocation(unit.file, sAcc.node);
    const startLine = loc.line > 0 ? loc.line : 1;
    const endLine = sAcc.isCompoundHeader
      ? headerEndLineForCompound(sAcc.node)
      : (loc.endLine >= startLine ? loc.endLine : startLine);
    lineSpans.push({ startLine, endLine });
    const fnEntry = sAcc.fnNode ? fnMap.get(sAcc.fnNode) : null;
    statements.push(Object.freeze({
      file: unit.file,
      functionName: fnEntry ? fnEntry.name : null,
      isExternal,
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
        pos: loc.pos,
        endPos: loc.endPos,
      }),
      snippet: snippetForNode(source, sAcc.node),
      code: sliceLines(lines, startLine, endLine),
    }));
  }

  const functions = [];
  for (const fAcc of fnMap.values()) {
    const loc = nodeLocation(unit.file, fAcc.node);
    const startLine = loc.line > 0 ? loc.line : 1;
    const endLine = loc.endLine >= startLine ? loc.endLine : startLine;
    // Include each affected function's declaration header line so extracted
    // file slices retain enclosing function signature context.
    lineSpans.push({ startLine, endLine: startLine });
    functions.push(Object.freeze({
      name: fAcc.name,
      file: unit.file,
      isExternal,
      dependence: dependenceLabel(fAcc.hasData, fAcc.hasControl),
      sources: Object.freeze(Array.from(fAcc.labels).sort()),
      statementCount: fAcc.stmtNodes.size,
      sinkFlowIds: Object.freeze(Array.from(fAcc.sinkFlowIds).sort((a, b) => a - b)),
      escapeIds: Object.freeze(Array.from(fAcc.escapeIds).sort((a, b) => a - b)),
      location: loc,
      snippet: snippetForNode(source, fAcc.node),
      code: sliceLines(lines, startLine, endLine),
    }));
  }

  return {
    totalLines,
    functions,
    statements,
    lineSpans,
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
    const res = analyzeUnitForSlice(unit, byFilePoints.get(unit.file), opts);
    let fAcc = perFileAcc.get(unit.file);
    if (!fAcc) {
      const fullSource = (trace.files && typeof trace.files[unit.file] === 'string')
        ? trace.files[unit.file]
        : unit.source;
      const fullLines = fullSource && fullSource.length > 0 ? fullSource.split(/\r?\n/) : [];
      fAcc = {
        file: unit.file,
        isExternal: !!unit.isExternal,
        lines: fullLines,
        totalLines: fullLines.length,
        lineSpans: [],
        sources: new Set(),
        functionCount: 0,
        statementCount: 0,
        sinkFlowIds: new Set(),
        escapeIds: new Set(),
      };
      perFileAcc.set(unit.file, fAcc);
    }
    for (let j = 0; j < res.functions.length; j++) {
      allFunctions.push(res.functions[j]);
      fAcc.functionCount++;
    }
    for (let j = 0; j < res.statements.length; j++) {
      allStatements.push(res.statements[j]);
      fAcc.statementCount++;
    }
    for (let j = 0; j < res.lineSpans.length; j++) fAcc.lineSpans.push(res.lineSpans[j]);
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
  let affectedFilesCount = 0;

  const sortedFileNames = Array.from(perFileAcc.keys()).sort();
  for (let i = 0; i < sortedFileNames.length; i++) {
    const fAcc = perFileAcc.get(sortedFileNames[i]);
    totalLinesAll += fAcc.totalLines;
    if (fAcc.lineSpans.length === 0) continue;
    affectedFilesCount++;
    const merged = mergeLineSpans(fAcc.lineSpans, fAcc.totalLines, opts.contextLines);
    const ranges = [];
    let affectedLines = 0;
    const rangeBlocks = [];
    for (let ri = 0; ri < merged.length; ri++) {
      const r = merged[ri];
      affectedLines += (r.endLine - r.startLine + 1);
      const chunk = sliceLines(fAcc.lines, r.startLine, r.endLine);
      ranges.push(Object.freeze({
        startLine: r.startLine,
        endLine: r.endLine,
        code: chunk,
      }));
      rangeBlocks.push('// lines ' + r.startLine + '-' + r.endLine + '\n' + chunk);
    }
    affectedLinesAll += affectedLines;
    const fileCode = rangeBlocks.join('\n\n');
    const fileSources = Object.freeze(Array.from(fAcc.sources).sort());
    const ratio = fAcc.totalLines > 0 ? Number((affectedLines / fAcc.totalLines).toFixed(4)) : 0;
    fileEntries.push(Object.freeze({
      file: fAcc.file,
      isExternal: fAcc.isExternal,
      totalLines: fAcc.totalLines,
      affectedLines,
      ratio,
      sources: fileSources,
      functionCount: fAcc.functionCount,
      statementCount: fAcc.statementCount,
      sinkCount: fAcc.sinkFlowIds.size,
      escapeCount: fAcc.escapeIds.size,
      ranges: Object.freeze(ranges),
      code: fileCode,
    }));
    codeSections.push(
      '// === ' + fAcc.file + ' (' + affectedLines + '/' + fAcc.totalLines +
      ' lines | sources: ' + fileSources.join(', ') + ') ===\n' + fileCode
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
