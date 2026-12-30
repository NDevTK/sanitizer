// query.js — pure query functions over a Trace
//
// Every function here is a simple read of precomputed trace
// arrays. No re-walking, no mutation. Safe to call arbitrarily.

'use strict';

function calls(trace, filter) {
  const out = [];
  for (const c of (trace && trace.calls) || []) {
    if (filter && !matchCallFilter(c, filter)) continue;
    out.push(c);
  }
  return out;
}

function matchEffectFilter(eff, filter) {
  if (!eff) return false;
  if (typeof filter === 'string') return eff.kind === filter;
  if (typeof filter === 'function') return !!filter(eff);
  if (filter && typeof filter === 'object') {
    for (const k of Object.keys(filter)) {
      if (eff[k] !== filter[k]) return false;
    }
    return true;
  }
  return true;
}

// Query calls by semantic effect descriptor (e.g. `query.effects(trace, 'network-request')`
// or `query.effects(trace, { kind: 'code-eval', form: 'eval' })`).
function effects(trace, filter) {
  const out = [];
  for (const c of (trace && trace.calls) || []) {
    const eff = c && c.resolved && c.resolved.effect;
    if (!eff) continue;
    if (filter !== undefined && !matchEffectFilter(eff, filter)) continue;
    out.push(c);
  }
  return out;
}

function matchCallFilter(c, filter) {
  if (!c) return false;
  if (filter.excludeUserClosures && c.resolved && c.resolved.isUserClosure) return false;
  if (filter.effect !== undefined && !matchEffectFilter(c.resolved && c.resolved.effect, filter.effect)) return false;
  if (filter.targetType && (!c.resolved || c.resolved.targetType !== filter.targetType)) return false;
  if (filter.prop && (!c.resolved || c.resolved.prop !== filter.prop)) return false;
  if (filter.targets && !filter.targets.some(t => ((c.callee && c.callee.text) || '').startsWith(t))) return false;
  if (filter.reached && c.reachability !== 'reachable') return false;
  if (filter.site && !filter.site(c.site)) return false;
  return true;
}

function taintFlows(trace, filter) {
  const out = [];
  for (const f of (trace && trace.taintFlows) || []) {
    if (filter && !matchFlowFilter(f, filter)) continue;
    out.push(f);
  }
  return out;
}

function matchFlowFilter(f, filter) {
  if (!f) return false;
  if (filter.severity && f.severity !== filter.severity) return false;
  if (filter.source) {
    if (!Array.isArray(f.source) || !f.source.some(s => s && s.label === filter.source)) {
      return false;
    }
  }
  if (filter.sinkKind && (!f.sink || f.sink.kind !== filter.sinkKind)) return false;
  if (filter.phase && f.phase !== filter.phase) return false;
  return true;
}

// Taint escapes: tainted values handed to code outside the analysis
// (an unresolved callee, an external module, a property of an object
// of unknown origin). These are NOT findings — nothing is known about
// what the receiving code does — but each one marks a place where a
// real flow may continue unseen.
//
//   filter.source   — only escapes carrying this source label
//   filter.reason   — reason code (or array): 'opaque-call',
//                     'external-module', 'heap-escape'
//   filter.role     — 'argument' | 'receiver' | 'property'
//   filter.callee   — exact callee name, or a predicate over it
function taintEscapes(trace, filter) {
  const out = [];
  for (const e of (trace && trace.taintEscapes) || []) {
    if (filter && !matchEscapeFilter(e, filter)) continue;
    out.push(e);
  }
  return out;
}

function matchEscapeFilter(e, filter) {
  if (!e) return false;
  if (filter.source) {
    if (!Array.isArray(e.source) || !e.source.some(s => s && s.label === filter.source)) return false;
  }
  if (filter.reason) {
    const reasons = Array.isArray(filter.reason) ? filter.reason : [filter.reason];
    if (!reasons.includes(e.reason)) return false;
  }
  if (filter.role && e.role !== filter.role) return false;
  if (filter.callee !== undefined) {
    if (typeof filter.callee === 'function') {
      if (!filter.callee(e.callee)) return false;
    } else if (e.callee !== filter.callee) {
      return false;
    }
  }
  return true;
}

function innerHtmlAssignments(trace) {
  return ((trace && trace.innerHtmlAssignments) || []).slice();
}

function matchDomMutationFilter(m, filter) {
  if (!m) return false;
  if (filter.kind && m.kind !== filter.kind) return false;
  if (filter.category && m.category !== filter.category) return false;
  if (filter.targetType && m.targetType !== filter.targetType) return false;
  if (filter.file && (!m.site || m.site.file !== filter.file)) return false;
  if (typeof filter.site === 'function' && !filter.site(m.site)) return false;
  return true;
}

function domMutations(trace, filter) {
  const out = [];
  for (const m of (trace && trace.domMutations) || []) {
    if (filter && !matchDomMutationFilter(m, filter)) continue;
    out.push(m);
  }
  return out;
}

function stringLiterals(trace, filter) {
  const out = [];
  for (const l of (trace && trace.stringLiterals) || []) {
    if (filter && filter.context && (!l || l.context !== filter.context)) continue;
    out.push(l);
  }
  return out;
}

function valueSetOf(trace, path) {
  if (!trace || !trace.mayBe || !Object.prototype.hasOwnProperty.call(trace.mayBe, path)) {
    return null;
  }
  return trace.mayBe[path] || null;
}

function callGraph(trace) {
  const cg = trace && trace.callGraph;
  return {
    nodes: ((cg && cg.nodes) || []).slice(),
    edges: ((cg && cg.edges) || []).slice(),
  };
}

function assumptions(trace, filter) {
  const out = [];
  for (const a of (trace && trace.assumptions) || []) {
    if (filter && !matchAssumptionFilter(a, filter)) continue;
    out.push(a);
  }
  return out;
}

function matchAssumptionFilter(a, filter) {
  if (!a) return false;
  if (filter.reason) {
    const reasons = Array.isArray(filter.reason) ? filter.reason : [filter.reason];
    if (!reasons.includes(a.reason)) return false;
  }
  if (filter.severity && a.severity !== filter.severity) return false;
  if (filter.file && (!a.location || a.location.file !== filter.file)) return false;
  if (filter.affectsPath && a.affects !== filter.affectsPath) return false;
  return true;
}

// Lazy O(1) index over `trace.reachability` combining overlapping source-site
// entries with the sound lattice precedence: `'reachable' > 'unknown' > 'unreachable'`.
const _reachIndexMemo = new WeakMap();

function combineReachVerdict(prev, next) {
  const norm = (next === 'reachable' || next === 'unreachable') ? next : 'unknown';
  if (!prev) return norm;
  if (prev === 'reachable' || norm === 'reachable') return 'reachable';
  if (prev === 'unknown' || norm === 'unknown') return 'unknown';
  return 'unreachable';
}

function getReachabilityIndex(rMap) {
  const isArr = Array.isArray(rMap);
  const size = isArr ? rMap.length : (typeof rMap.size === 'number' ? rMap.size : -1);
  let cached = _reachIndexMemo.get(rMap);
  if (cached && cached.size === size) return cached;
  const byPos = new Map();
  const byFilePos = new Map();
  const byFileLineCol = new Map();
  const byLineCol = new Map();
  const recordEntry = (loc, v) => {
    if (!loc) return;
    const f = loc.file !== undefined ? String(loc.file) : '';
    if (typeof loc.pos === 'number') {
      byPos.set(loc.pos, combineReachVerdict(byPos.get(loc.pos), v));
      const fpk = f + '\0' + loc.pos;
      byFilePos.set(fpk, combineReachVerdict(byFilePos.get(fpk), v));
    }
    if (loc.line !== undefined && loc.col !== undefined) {
      const lck = loc.line + ':' + loc.col;
      byLineCol.set(lck, combineReachVerdict(byLineCol.get(lck), v));
      const flck = f + '\0' + lck;
      byFileLineCol.set(flck, combineReachVerdict(byFileLineCol.get(flck), v));
    }
  };
  if (isArr) {
    for (let i = 0; i < rMap.length; i++) {
      const e = rMap[i];
      if (e) recordEntry(e.location, e.status);
    }
  } else {
    for (const [loc, v] of rMap) recordEntry(loc, v);
  }
  cached = { size, byPos, byFilePos, byFileLineCol, byLineCol };
  _reachIndexMemo.set(rMap, cached);
  return cached;
}

function reachability(trace, location, file) {
  // Location may be passed by pos (optionally with `file`), by `{ file, pos }`,
  // or by `{ file, line, col }`.
  // When multiple IR instructions map to the same source site, verdicts combine
  // using the sound lattice precedence: `'reachable' > 'unknown' > 'unreachable'`.
  if (!trace || !trace.reachability || location == null) return 'unknown';
  const idx = getReachabilityIndex(trace.reachability);

  if (typeof location === 'number') {
    const v = file === undefined
      ? idx.byPos.get(location)
      : idx.byFilePos.get(String(file) + '\0' + location);
    return v || 'unknown';
  }

  if (typeof location !== 'object') return 'unknown';
  const targetFile = location.file !== undefined ? location.file : file;
  const hasPos = typeof location.pos === 'number';
  const hasLineCol = location.line !== undefined && location.col !== undefined;
  if (!hasPos && !hasLineCol) return 'unknown';

  let verdict = null;
  if (hasPos) {
    verdict = targetFile === undefined
      ? idx.byPos.get(location.pos)
      : idx.byFilePos.get(String(targetFile) + '\0' + location.pos);
  }
  if (!verdict && hasLineCol) {
    const lck = location.line + ':' + location.col;
    verdict = targetFile === undefined
      ? idx.byLineCol.get(lck)
      : idx.byFileLineCol.get(String(targetFile) + '\0' + lck);
  }
  return verdict || 'unknown';
}

// Reconstruct an ordered source-to-sink provenance path for a taint
// flow (or flow id), following assumption dependency chains from
// source reads through intermediate derivations to the sink.
function pathTo(trace, finding) {
  if (!trace) return null;
  let flow = finding;
  if (typeof finding === 'number') {
    flow = (trace.taintFlows || []).find(f => f && f.id === finding) || null;
  }
  if (!flow) return null;

  const byId = Object.create(null);
  for (const a of trace.assumptions || []) {
    if (a) byId[a.id] = a;
  }

  // Topological traversal of flow.assumptionIds following `a.chain`
  // dependencies so root source assumptions appear before derived steps.
  const orderedAssumptions = [];
  const visited = new Set();
  const stack = [];
  const roots = Array.isArray(flow.assumptionIds) ? flow.assumptionIds : [];
  for (let i = roots.length - 1; i >= 0; i--) {
    stack.push({ id: roots[i], expanded: false });
  }
  while (stack.length > 0) {
    const item = stack.pop();
    const a = byId[item.id];
    if (!a) continue;
    if (item.expanded) {
      if (!visited.has('done:' + a.id)) {
        visited.add('done:' + a.id);
        orderedAssumptions.push(a);
      }
      continue;
    }
    if (visited.has('seen:' + a.id)) continue;
    visited.add('seen:' + a.id);
    stack.push({ id: a.id, expanded: true });
    if (Array.isArray(a.chain)) {
      for (let j = a.chain.length - 1; j >= 0; j--) {
        if (!visited.has('seen:' + a.chain[j])) {
          stack.push({ id: a.chain[j], expanded: false });
        }
      }
    }
  }

  const steps = [];
  for (const s of flow.source || []) {
    if (!s) continue;
    steps.push({
      kind: 'source',
      label: s.label || null,
      delivery: s.delivery || null,
      location: s.location || null,
      detail: 'source `' + (s.label || 'unknown') + '`' +
        (s.delivery ? ' (' + s.delivery + ')' : ''),
    });
  }
  for (const a of orderedAssumptions) {
    steps.push({
      kind: 'assumption',
      id: a.id,
      reason: a.reason,
      severity: a.severity,
      location: a.location || null,
      detail: a.details || '',
    });
  }
  if (Array.isArray(flow.callStack) && flow.callStack.length > 0) {
    const sinkFile = flow.sink && flow.sink.location ? flow.sink.location.file : null;
    const sinkLine = flow.sink && flow.sink.location ? flow.sink.location.line : null;
    const seenCalls = new Set();
    for (let ci = 0; ci < flow.callStack.length; ci++) {
      const fr = flow.callStack[ci];
      const cs = fr && fr.callSite;
      if (!cs || !cs.file || !cs.line) continue;
      if (cs.file === sinkFile && cs.line === sinkLine) continue;
      const ck = cs.file + ':' + cs.line;
      if (seenCalls.has(ck)) continue;
      seenCalls.add(ck);
      steps.push({
        kind: 'call',
        fnId: fr.fnId || null,
        fnName: fr.name || null,
        location: cs,
        detail: 'calls `' + (fr.name || fr.fnId || 'function') + '`',
      });
    }
  }
  if (flow.sink) {
    steps.push({
      kind: 'sink',
      sinkKind: flow.sink.kind || null,
      prop: flow.sink.prop || null,
      elementTag: flow.sink.elementTag || null,
      location: flow.sink.location || null,
      detail: 'sink `' + (flow.sink.prop || flow.sink.kind || 'unknown') + '`',
    });
  }

  return {
    flowId: flow.id != null ? flow.id : null,
    sources: (flow.source || []).slice(),
    sink: flow.sink || null,
    steps,
    assumptions: orderedAssumptions,
    pathFormula: flow.pathFormula || null,
    valueFormula: flow.valueFormula || null,
  };
}

const valueView = require('./value-view.js');

// Helper: accept a Value and return the single concrete primitive
// across `concrete`, single-element `oneOf`, or deduplicated `disjunct`,
// else null. Delegates to `ValueView` so `query.*` never diverges from `query.value`.
function asConcrete(value) {
  const res = valueView.concretePrimitives(value);
  if (res.complete && res.values.length === 1) return res.values[0];
  return null;
}

// Helper: enumerate every concrete primitive a Value can take across
// `concrete`, `oneOf`, and `disjunct`, or null if unenumerable.
function enumerate(value) {
  const res = valueView.concretePrimitives(value);
  return res.complete && res.values.length > 0 ? res.values : null;
}

// Helper: resolve the flow-sensitively attached TypeDB typeName on
// the Value (supporting covariant `typeNames` and single-type `disjunct`), or null.
function typeName(value) {
  if (value && value.typeName) return value.typeName;
  const names = valueView.typeNames(value);
  return names.length === 1 ? names[0] : null;
}

// Strictly iterative, cycle-safe JSON projection of a Trace (also invoked by
// `trace.toJSON()`). Converts `reachability` Maps into deterministic sorted
// `{ location, status }[]` arrays, string-keyed Maps (e.g. `Formula.sorts`)
// into plain objects, `Set`s (`Value.labels`, `typeNames`, `sanitizedFor`)
// into sorted arrays, and omits functions (`solveWitness`).
function serializeTrace(trace) {
  if (trace == null || typeof trace !== 'object') return trace;

  const rootHolder = { out: null };
  const inProgress = new WeakSet();
  const stack = [{ val: trace, target: rootHolder, key: 'out', propName: null, phase: 0, out: null }];

  function setSerializedProp(target, key, val) {
    if (Array.isArray(target)) {
      target[key] = val;
    } else {
      Object.defineProperty(target, key, {
        value: val,
        enumerable: true,
        writable: true,
        configurable: true,
      });
    }
  }

  while (stack.length > 0) {
    const fr = stack[stack.length - 1];
    const v = fr.val;

    if (fr.phase === 1) {
      if (v && typeof v === 'object') inProgress.delete(v);
      setSerializedProp(fr.target, fr.key, fr.out);
      stack.pop();
      continue;
    }

    if (v === null || v === undefined) {
      setSerializedProp(fr.target, fr.key, v);
      stack.pop();
      continue;
    }
    const t = typeof v;
    if (t === 'string' || t === 'number' || t === 'boolean') {
      setSerializedProp(fr.target, fr.key, v);
      stack.pop();
      continue;
    }
    if (t === 'bigint') {
      setSerializedProp(fr.target, fr.key, String(v));
      stack.pop();
      continue;
    }
    if (t !== 'object') {
      // Omit functions / symbols.
      stack.pop();
      continue;
    }
    if (inProgress.has(v)) {
      setSerializedProp(fr.target, fr.key, null);
      stack.pop();
      continue;
    }

    if (v instanceof Set) {
      const items = Array.from(v);
      if (items.every(x => typeof x === 'string' || typeof x === 'number' || typeof x === 'boolean')) {
        items.sort();
        setSerializedProp(fr.target, fr.key, items);
        stack.pop();
      } else {
        inProgress.add(v);
        fr.phase = 1;
        fr.out = new Array(items.length);
        for (let i = items.length - 1; i >= 0; i--) {
          stack.push({ val: items[i], target: fr.out, key: i, propName: null, phase: 0, out: null });
        }
      }
      continue;
    }

    if (v instanceof Map) {
      if (fr.propName === 'reachability') {
        const entries = [];
        for (const [loc, status] of v) {
          entries.push({ location: loc, status });
        }
        entries.sort((a, b) => {
          const fa = (a.location && a.location.file) || '';
          const fb = (b.location && b.location.file) || '';
          if (fa !== fb) return fa < fb ? -1 : 1;
          const pa = (a.location && typeof a.location.pos === 'number') ? a.location.pos : -1;
          const pb = (b.location && typeof b.location.pos === 'number') ? b.location.pos : -1;
          if (pa !== pb) return pa - pb;
          const la = (a.location && typeof a.location.line === 'number') ? a.location.line : -1;
          const lb = (b.location && typeof b.location.line === 'number') ? b.location.line : -1;
          if (la !== lb) return la - lb;
          const ca = (a.location && typeof a.location.col === 'number') ? a.location.col : -1;
          const cb = (b.location && typeof b.location.col === 'number') ? b.location.col : -1;
          return ca - cb;
        });
        inProgress.add(v);
        fr.phase = 1;
        fr.out = new Array(entries.length);
        for (let i = entries.length - 1; i >= 0; i--) {
          stack.push({ val: entries[i], target: fr.out, key: i, propName: null, phase: 0, out: null });
        }
        continue;
      }
      let allStrKeys = true;
      for (const k of v.keys()) {
        if (typeof k !== 'string') { allStrKeys = false; break; }
      }
      inProgress.add(v);
      fr.phase = 1;
      if (allStrKeys) {
        const obj = {};
        const keys = Array.from(v.keys()).sort();
        fr.out = obj;
        for (let i = keys.length - 1; i >= 0; i--) {
          const k = keys[i];
          stack.push({ val: v.get(k), target: obj, key: k, propName: k, phase: 0, out: null });
        }
      } else {
        const entries = Array.from(v.entries());
        fr.out = new Array(entries.length);
        for (let i = entries.length - 1; i >= 0; i--) {
          stack.push({ val: entries[i], target: fr.out, key: i, propName: null, phase: 0, out: null });
        }
      }
      continue;
    }

    if (v instanceof RegExp) {
      setSerializedProp(fr.target, fr.key, String(v));
      stack.pop();
      continue;
    }

    if (Array.isArray(v)) {
      inProgress.add(v);
      fr.phase = 1;
      fr.out = new Array(v.length);
      for (let i = v.length - 1; i >= 0; i--) {
        const elem = v[i];
        if (typeof elem === 'function' || typeof elem === 'symbol' || elem === undefined) {
          fr.out[i] = null;
        } else {
          stack.push({ val: elem, target: fr.out, key: i, propName: null, phase: 0, out: null });
        }
      }
      continue;
    }

    inProgress.add(v);
    fr.phase = 1;
    const obj = {};
    fr.out = obj;
    const keys = Object.keys(v);
    for (let i = keys.length - 1; i >= 0; i--) {
      const k = keys[i];
      const child = v[k];
      if (child === undefined || typeof child === 'function' || typeof child === 'symbol') continue;
      stack.push({ val: child, target: obj, key: k, propName: k, phase: 0, out: null });
    }
  }

  return rootHolder.out;
}

function probes(trace, filter) {
  const out = [];
  for (const p of (trace && Array.isArray(trace.probes) ? trace.probes : [])) {
    if (filter) {
      if (filter.probeIndex != null && p.probeIndex !== filter.probeIndex) continue;
      if (filter.kind && p.kind !== filter.kind) continue;
      if (filter.op && (!p.op || p.op.replace(/_/g, '').toLowerCase() !== String(filter.op).replace(/_/g, '').toLowerCase())) continue;
      if (filter.fnId && p.fnId !== filter.fnId) continue;
      if (filter.fnName && p.fnName !== filter.fnName) continue;
      if (filter.file && (!p.location || p.location.file !== filter.file)) continue;
      if (filter.pos != null && (!p.location || p.location.pos !== filter.pos)) continue;
      if (filter.line != null && (!p.location || p.location.line !== filter.line)) continue;
    }
    out.push(p);
  }
  return out;
}

const { deadCode, DEAD_CODE_BLOCKING_REASONS } = require('./dead-code.js');
const { attackerSlice } = require('./attacker-slice.js');

module.exports = Object.freeze({
  calls, effects, taintFlows, taintEscapes, innerHtmlAssignments, domMutations, stringLiterals,
  valueSetOf, callGraph, assumptions, reachability, pathTo, probes,
  asConcrete, enumerate, typeName, serializeTrace,
  deadCode, DEAD_CODE_BLOCKING_REASONS,
  attackerSlice,
  value: valueView,
});
