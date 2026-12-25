// unit-ast-helpers.js — Shared AST interval-query, unit-resolution, and
// soundness helpers used by both `dead-code.js` and `attacker-slice.js`.
//
// Strictly iterative, zero catch clauses, zero external dependencies.

'use strict';

const AST = require('./ast-scope.js');
const { REASONS } = require('./assumptions.js');

// Assumptions that can cause concrete runtime execution to reach code or taint
// propagation paths outside what the static trace observed.
const SOUNDNESS_BLOCKING_REASONS = Object.freeze([
  REASONS.OPAQUE_CALL,
  REASONS.CODE_FROM_DATA,
  REASONS.EXTERNAL_MODULE,
  REASONS.UNIMPLEMENTED,
  REASONS.BUDGET_EXCEEDED,
  REASONS.UNSOLVABLE_MATH,
  REASONS.HEAP_ESCAPE,
]);
const BLOCKING_REASON_SET = new Set(SOUNDNESS_BLOCKING_REASONS);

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

module.exports = Object.freeze({
  SOUNDNESS_BLOCKING_REASONS,
  cmpPos,
  lowerBoundPoint,
  upperBoundPoint,
  locContainsNode,
  nodeLocation,
  snippetForNode,
  inferFunctionName,
  computeSoundness,
  resolveUnitsFromTrace,
});
