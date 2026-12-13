// dom-convert/edit-tree.js — composable hierarchical EditTree and
// precedence-aware parenthesization for source-preserving JS rewrites.
//
// Replaces flat range-overlap pruning with an explicit containment forest
// resolved strictly bottom-up:
//   * Nested edits inside a `compose` parent are rendered first and spliced
//     into the parent's sub-spans before the parent builds its final text.
//   * Nested edits inside a `blocksAll` parent are cleanly superseded (their
//     diagnostics are removed rather than downgraded as unconverted).
//   * Nested edits inside an opaque parent replacement are checked for
//     preservation; any dropped inner edit is reported via `onPruned`.
//   * Partial (crossing) overlaps are isolated into `conflicts` and reported
//     via `onConflict` / `onPruned`.
//
// Strictly iterative, zero silent catches, zero external dependencies.

'use strict';

// Centralized precedence-aware parenthesization for AST expressions emitted
// into a target syntactic slot:
//   * 'seq'    — argument / comma-separated list (only SequenceExpression)
//   * 'expr'   — operand of binary/unary/member/assignment (default)
//   * 'member' — receiver of `.prop` / `[idx]` (also unary/update/new/number)
//   * 'call'   — callee of `f(...)`
function exprNeedsParens(node) {
  if (!node) return false;
  return node.type === 'SequenceExpression' ||
    node.type === 'AssignmentExpression' ||
    node.type === 'ConditionalExpression' ||
    node.type === 'BinaryExpression' ||
    node.type === 'LogicalExpression' ||
    node.type === 'YieldExpression' ||
    node.type === 'AwaitExpression' ||
    node.type === 'ArrowFunctionExpression';
}

function parenthesizeIfSeq(node, text) {
  return (node && node.type === 'SequenceExpression') ? '(' + text + ')' : text;
}

function parenthesizeForSlot(node, text, slotKind) {
  if (!node) return text;
  const kind = slotKind || 'expr';
  if (kind === 'seq') {
    return parenthesizeIfSeq(node, text);
  }
  if (kind === 'member' || kind === 'call') {
    if (exprNeedsParens(node) ||
        node.type === 'UnaryExpression' ||
        node.type === 'UpdateExpression' ||
        node.type === 'NewExpression' ||
        (node.type === 'Literal' && typeof node.value === 'number')) {
      return '(' + text + ')';
    }
    return text;
  }
  return exprNeedsParens(node) ? '(' + text + ')' : text;
}

/**
 * @typedef {object} EditRecord
 * @property {number} start
 * @property {number} end
 * @property {string} [replacement]
 * @property {boolean} [blocksAll]
 * @property {boolean} [insert]
 * @property {Array<object>} [diags]
 * @property {(childEdits: Array<{ start: number, end: number, replacement: string, edit: EditRecord }>, sliceSpan: (s: number, e: number) => string) => string} [compose]
 */

/**
 * @typedef {object} EditTreeNode
 * @property {EditRecord} edit
 * @property {number} start
 * @property {number} end
 * @property {EditTreeNode[]} children
 * @property {string} rendered
 */

/**
 * Build a hierarchical containment forest from a flat list of `EditRecord`s.
 *
 * @param {readonly EditRecord[]} edits
 * @returns {{ roots: EditTreeNode[], conflicts: EditRecord[] }}
 */
function buildEditTree(edits) {
  if (!Array.isArray(edits) || edits.length === 0) {
    return { roots: [], conflicts: [] };
  }
  const indexed = new Array(edits.length);
  for (let i = 0; i < edits.length; i++) {
    indexed[i] = { edit: edits[i], idx: i };
  }
  // Outermost first: smaller `start`, then larger `end`, then original order.
  indexed.sort((a, b) =>
    (a.edit.start - b.edit.start) ||
    (b.edit.end - a.edit.end) ||
    (a.idx - b.idx)
  );

  const roots = [];
  const conflicts = [];
  const stack = []; // open ancestor nodes

  for (let i = 0; i < indexed.length; i++) {
    const edit = indexed[i].edit;
    if (!edit || typeof edit.start !== 'number' || typeof edit.end !== 'number') continue;
    while (stack.length > 0 && edit.start >= stack[stack.length - 1].end) {
      stack.pop();
    }
    const node = {
      edit,
      start: edit.start,
      end: edit.end,
      children: [],
      rendered: typeof edit.replacement === 'string' ? edit.replacement : '',
    };
    if (stack.length === 0) {
      roots.push(node);
      stack.push(node);
      continue;
    }
    const parent = stack[stack.length - 1];
    if (edit.end <= parent.end) {
      parent.children.push(node);
      stack.push(node);
    } else {
      // Partial crossing overlap (`edit.start < parent.end < edit.end`).
      conflicts.push(edit);
    }
  }
  return { roots, conflicts };
}

// Splice a list of edits strictly contained within `[start, end)` into
// `source.slice(start, end)`. Composes nested `compose` edits bottom-up.
function applyEditsToSpan(source, start, end, edits) {
  if (!Array.isArray(edits) || edits.length === 0) {
    return source.slice(start, end);
  }
  const inside = [];
  for (let i = 0; i < edits.length; i++) {
    const r = edits[i];
    if (r && r.start >= start && r.end <= end) inside.push(r);
  }
  if (inside.length === 0) return source.slice(start, end);
  const { roots } = buildEditTree(inside);
  renderForestBottomUp(source, roots, null);
  let out = '';
  let cur = start;
  for (let i = 0; i < roots.length; i++) {
    const r = roots[i];
    if (r.start < cur) continue;
    out += source.slice(cur, r.start) + r.rendered;
    cur = r.end;
  }
  return out + source.slice(cur, end);
}

// Collect all descendants of `node` (excluding `node` itself) iteratively.
function collectDescendants(node) {
  const out = [];
  const stack = [];
  for (let i = node.children.length - 1; i >= 0; i--) stack.push(node.children[i]);
  while (stack.length > 0) {
    const cur = stack.pop();
    out.push(cur);
    for (let i = cur.children.length - 1; i >= 0; i--) stack.push(cur.children[i]);
  }
  return out;
}

// Resolve every node in `roots` strictly bottom-up (iterative post-order).
function renderForestBottomUp(source, roots, opts) {
  const onSupersededByBlock = opts && typeof opts.onSupersededByBlock === 'function'
    ? opts.onSupersededByBlock : null;
  const onPruned = opts && typeof opts.onPruned === 'function'
    ? opts.onPruned : null;

  // Iterative post-order traversal across the forest.
  const order = [];
  const work = [];
  for (let i = roots.length - 1; i >= 0; i--) work.push(roots[i]);
  while (work.length > 0) {
    const cur = work.pop();
    order.push(cur);
    for (let i = 0; i < cur.children.length; i++) {
      work.push(cur.children[i]);
    }
  }

  // Track nodes already superseded/pruned so nested notifications fire once.
  const settled = new Set();

  for (let i = order.length - 1; i >= 0; i--) {
    const node = order[i];
    if (node.children.length === 0) continue;

    if (node.edit.blocksAll) {
      const descs = collectDescendants(node);
      for (let j = 0; j < descs.length; j++) {
        const d = descs[j];
        if (settled.has(d)) continue;
        settled.add(d);
        if (onSupersededByBlock) onSupersededByBlock(d.edit, node.edit);
      }
      continue;
    }

    if (typeof node.edit.compose === 'function') {
      // Child edits are already rendered bottom-up; supply them and a span
      // slicer so the parent builds its composed text cleanly.
      const childEdits = node.children.map(c => ({
        start: c.start,
        end: c.end,
        replacement: c.rendered,
        edit: c.edit,
      }));
      const sliceSpan = (s, e) => {
        let out = '';
        let cur = s;
        for (let ci = 0; ci < childEdits.length; ci++) {
          const ce = childEdits[ci];
          if (ce.start < s || ce.end > e || ce.start < cur) continue;
          out += source.slice(cur, ce.start) + ce.replacement;
          cur = ce.end;
        }
        return out + source.slice(cur, e);
      };
      node.rendered = node.edit.compose(childEdits, sliceSpan);
      // Mark composed children as preserved so no ancestor treats them as pruned.
      const descs = collectDescendants(node);
      for (let j = 0; j < descs.length; j++) settled.add(descs[j]);
      continue;
    }

    // Opaque replacement string (e.g. a DOM fragment replacing an HTML sink):
    // nested edits survive iff the parent already incorporated their rendered
    // text (e.g. via `fc.text()`), otherwise report them via `onPruned`.
    const descs = collectDescendants(node);
    for (let j = 0; j < descs.length; j++) {
      const d = descs[j];
      if (settled.has(d)) continue;
      settled.add(d);
      const kept = !!(d.rendered && node.rendered.indexOf(d.rendered) >= 0);
      if (!kept && onPruned) {
        onPruned(d.edit, node.edit);
      }
    }
  }
}

// Build, resolve bottom-up, and apply an EditTree + optional zero-width
// insertions to `source`.
//
// `opts`:
//   * `onSupersededByBlock(innerEdit, outerEdit)`
//   * `onPruned(innerEdit, outerEdit | null)`
//   * `onConflict(conflictEdit)` (defaults to `onPruned(conflictEdit, null)`)
//   * `getInserts(topEdits)` -> array of `{ start, end, replacement, insert: true }`
//   * `onInsertSwallowed(insertEdit, topEdits)`
//   * `elideTrailingSemicolon`: boolean (default true)
function applyEditTree(source, edits, opts) {
  opts = opts || {};
  const { roots, conflicts } = buildEditTree(edits);

  const onConflict = typeof opts.onConflict === 'function'
    ? opts.onConflict
    : (typeof opts.onPruned === 'function' ? (e) => opts.onPruned(e, null) : null);
  if (onConflict) {
    for (let i = 0; i < conflicts.length; i++) onConflict(conflicts[i]);
  }

  renderForestBottomUp(source, roots, opts);

  const topEdits = roots.map(r => Object.assign({}, r.edit, {
    start: r.start,
    end: r.end,
    replacement: r.rendered,
  }));

  const inserts = typeof opts.getInserts === 'function'
    ? (opts.getInserts(topEdits) || [])
    : [];
  if (typeof opts.onInsertSwallowed === 'function') {
    for (let i = 0; i < inserts.length; i++) {
      const ins = inserts[i];
      if (topEdits.some(r => ins.start > r.start && ins.start < r.end)) {
        opts.onInsertSwallowed(ins, topEdits);
      }
    }
  }

  if (topEdits.length === 0 && inserts.length === 0) {
    return { code: source, applied: [], inserts: [], conflicts };
  }

  const all = topEdits.concat(inserts).sort((a, b) => (a.start - b.start) || (a.end - b.end));
  const elideSemi = opts.elideTrailingSemicolon !== false;
  let result = '';
  let cursor = 0;
  for (let i = 0; i < all.length; i++) {
    const r = all[i];
    if (r.start < cursor) continue;
    result += source.slice(cursor, r.start) + r.replacement;
    cursor = r.end;
    if (elideSemi && !r.insert && r.replacement.endsWith(';') && source[cursor] === ';') {
      cursor++;
    }
  }
  result += source.slice(cursor);
  return { code: result, applied: topEdits, inserts, conflicts };
}

module.exports = Object.freeze({
  exprNeedsParens,
  parenthesizeIfSeq,
  parenthesizeForSlot,
  applyEditsToSpan,
  applyEditTree,
});
