// generations.js — a mutable source read denotes "the value at this
// moment"; values an earlier job left behind are not that value.
//
// The whole-program fixpoint (src/index.js) walks each registered
// callback as a JOB against the state persisted by the module top level
// and by earlier callback walks. A per-invocation SMT symbol — the
// `data` / `origin` of the event a handler was invoked with, a
// `location.hash` read inside a handler — therefore shows up in two
// roles:
//
//   * CURRENT: the read happening in the job being walked;
//   * STORED:  a value some earlier invocation computed from "its" read
//     and left in a global, a closure cell or the heap.
//
// Identifying the two (one symbol per source for the whole page) makes
// "has it changed?" guards such as `if (location.hash !== last)` or
// `if (prev !== e.data)` unsatisfiable and silently refutes real flows.
//
// Design
// ------
//
//   * A per-invocation symbol `X` is registered here as CURRENT
//     (`markCurrent`). The persisted state only ever holds current
//     names, so the fixpoint over callbacks converges on a finite name
//     set.
//   * When a job STARTS (`enterJob`), every current-family symbol found
//     in a heap cell that some callback has written is renamed to an
//     INSTANCE `X@prev:<cell>.<field>`: "the value an earlier invocation
//     stored at that location". The job's own fresh reads keep the name
//     `X`, so they are independent of everything stored, and values
//     stored in different locations are independent of each other (they
//     may come from different invocations). Two reads of the same
//     location inside one job see the same instance, which is correct.
//   * When the job ENDS (`leaveJob`), instances are renamed back to their
//     base name in the exit state (cells the job did not touch are put
//     back identically), so a constraint a handler established on stored
//     state is still carried — over the stored value's symbol — into
//     whichever handler reads that state next. That is what keeps
//     cross-handler path-condition prerequisites working.
//
// Instance symbols get a `symbolTable` entry copied from their base
// (plus `generation: 'previous'`, `instanceOf`), and the parent / child
// links of symbolic object fields are mirrored, so a consumer that maps
// a Z3 witness back to deliveries treats them like any other symbol.
//
// Strictly iterative, catch-free.

'use strict';

const D = require('./domain.js');
const SMT = require('./smt.js');

const INSTANCE_MARK = '@prev:';

function gen(ctx) {
  return ctx.gens;
}

function markCurrent(ctx, name) {
  const g = ctx.gens;
  if (!g.current.has(name)) {
    g.current.add(name);
    g.clean = new WeakSet();
  }
}

function isCurrent(ctx, name) {
  return !!(ctx && ctx.gens && ctx.gens.current.has(name));
}

function isInstance(ctx, name) {
  return !!(ctx && ctx.gens && ctx.gens.instances.has(name));
}

// Base (current) name of a family symbol, or null.
function baseOf(ctx, name) {
  const g = ctx && ctx.gens;
  if (!g) return null;
  if (g.current.has(name)) return name;
  const b = g.instances.get(name);
  return b === undefined ? null : b;
}

// Location suffix of an instance name, or null.
function locationOf(name) {
  const i = name.lastIndexOf(INSTANCE_MARK);
  return i < 0 ? null : name.slice(i + INSTANCE_MARK.length);
}

// The instance of base symbol `base` stored at `loc`, registering its
// symbol-table entry (and those of its ancestors) on first use.
function instanceFor(ctx, base, loc) {
  const g = gen(ctx);
  const name = base + INSTANCE_MARK + loc;
  if (g.instances.has(name)) return name;
  // Register the whole ancestor chain iteratively (child first on the
  // stack, parents resolved before their children are finalised).
  const pending = [base];
  const order = [];
  const seen = new Set();
  const table = (ctx.symbols && ctx.symbols.table) || null;
  while (pending.length > 0) {
    const b = pending.pop();
    if (seen.has(b)) continue;
    seen.add(b);
    order.push(b);
    const meta = table ? table[b] : null;
    if (meta && meta.parent && g.current.has(meta.parent)) pending.push(meta.parent);
    if (meta) {
      // A virtual decoder root (split / regex / JSON) refers to its
      // source expression's symbols.
      for (const k in meta) {
        if (k.length > 11 && k.endsWith('SourceSorts') && meta[k]) {
          for (const s in meta[k]) if (g.current.has(s)) pending.push(s);
        }
      }
    }
  }
  for (let i = 0; i < order.length; i++) g.instances.set(order[i] + INSTANCE_MARK + loc, order[i]);
  if (order.length > 0) g.cleanLeave = new WeakSet();
  if (table) {
    for (let i = order.length - 1; i >= 0; i--) {
      const b = order[i];
      const inst = b + INSTANCE_MARK + loc;
      const meta = table[b];
      if (!meta || table[inst]) continue;
      const copy = Object.assign(Object.create(null), meta, { name: inst, generation: 'previous', instanceOf: b });
      if (meta.parent && g.current.has(meta.parent)) copy.parent = meta.parent + INSTANCE_MARK + loc;
      for (const k in meta) {
        if (!(k.length > 11 && k.endsWith('SourceSorts')) || !meta[k]) continue;
        const exprKey = k.slice(0, -'Sorts'.length) + 'Expr';
        const sorts = Object.create(null);
        const pipedRename = new Map();
        const unpipedRename = new Map();
        for (const s in meta[k]) {
          if (g.current.has(s)) {
            const to = s + INSTANCE_MARK + loc;
            sorts[to] = meta[k][s];
            const toEnc = SMT._internals.quoteName(to).slice(1, -1);
            pipedRename.set(SMT._internals.quoteName(s).slice(1, -1), toEnc);
            unpipedRename.set(s, toEnc);
          } else {
            sorts[s] = meta[k][s];
          }
        }
        copy[k] = sorts;
        if (typeof meta[exprKey] === 'string') {
          if (pipedRename.size > 0) {
            const parsed = SMT.parseSmtExpr(meta[exprKey]);
            if (parsed) {
              const rewritten = SMT.rewriteSmtAst(parsed, (n) => {
                if (!n || n.sym === undefined) return n;
                if (n.piped && pipedRename.has(n.sym)) {
                  return { sym: pipedRename.get(n.sym), piped: true };
                }
                if (!n.piped && unpipedRename.has(n.sym)) {
                  return { sym: unpipedRename.get(n.sym), piped: true };
                }
                return n;
              });
              copy[exprKey] = SMT.serializeSmtAst(rewritten);
            }
          } else {
            copy[exprKey] = meta[exprKey];
          }
        }
      }
      table[inst] = copy;
      // Only attach instance children under an instance parent (never push
      // duplicate `@prev:` children onto a non-instance base parent).
      if (copy.parent && copy.parent !== meta.parent && meta.prop != null) {
        const children = ctx.symbols.children;
        if (!children[copy.parent]) children[copy.parent] = [];
        const list = children[copy.parent];
        let dup = false;
        for (let ci = 0; ci < list.length; ci++) {
          if (list[ci].name === inst && list[ci].prop === meta.prop) { dup = true; break; }
        }
        if (!dup) list.push({ name: inst, prop: meta.prop });
      }
    }
  }
  return name;
}

// --- Value / cell rewriting ------------------------------------------------

// Apply `fmap(formula) -> formula` to every formula reachable inside an
// abstract Value (disjunct variants, closure captures, promise payloads,
// and refinedProps). Returns the same object when nothing changed.
function mapValueFormulas(root, fmap, ctx) {
  if (!root || typeof root !== 'object') return root;
  if (!root.formula && root.kind !== D.V.DISJUNCT && root.kind !== D.V.CLOSURE &&
      !root.resolutionValue && !root.rejectionValue && !root.refinedProps) {
    return root;
  }
  const done = new Map();
  const stack = [root];
  while (stack.length > 0) {
    const v = stack[stack.length - 1];
    if (!v || typeof v !== 'object' || done.has(v)) { stack.pop(); continue; }
    const kids = [];
    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      for (let i = 0; i < v.variants.length; i++) kids.push(v.variants[i]);
    }
    if (v.kind === D.V.CLOSURE && Array.isArray(v.captures)) {
      for (let i = 0; i < v.captures.length; i++) if (v.captures[i]) kids.push(v.captures[i].value);
    }
    if (v.resolutionValue) kids.push(v.resolutionValue);
    if (v.rejectionValue) kids.push(v.rejectionValue);
    if (v.refinedProps && typeof v.refinedProps === 'object') {
      for (const pk in v.refinedProps) kids.push(v.refinedProps[pk]);
    }
    let pending = false;
    for (let i = 0; i < kids.length; i++) {
      const k = kids[i];
      if (k && typeof k === 'object' && !done.has(k)) { stack.push(k); pending = true; }
    }
    if (pending) continue;
    stack.pop();
    const m = (k) => (k && typeof k === 'object' && done.has(k)) ? done.get(k) : k;
    let out = v;
    const nf = v.formula ? fmap(v.formula) : v.formula;
    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      let changed = nf !== v.formula;
      const nv = v.variants.map((x) => { const y = m(x); if (y !== x) changed = true; return y; });
      if (changed) {
        out = D.disjunct(nv, v.provenance);
        if (nf) out = D.withFormula(out, nf);
      }
    } else {
      const patch = {};
      let changed = false;
      if (nf !== v.formula) { patch.formula = nf || null; changed = true; }
      if (v.kind === D.V.CLOSURE && Array.isArray(v.captures)) {
        let capChanged = false;
        const caps = v.captures.map((c) => {
          if (!c) return c;
          const y = m(c.value);
          if (y === c.value) return c;
          capChanged = true;
          return Object.freeze(Object.assign({}, c, { value: y }));
        });
        if (capChanged) { patch.captures = Object.freeze(caps); changed = true; }
      }
      if (v.resolutionValue) {
        const y = m(v.resolutionValue);
        if (y !== v.resolutionValue) { patch.resolutionValue = y; changed = true; }
      }
      if (v.rejectionValue) {
        const y = m(v.rejectionValue);
        if (y !== v.rejectionValue) { patch.rejectionValue = y; changed = true; }
      }
      if (v.refinedProps && typeof v.refinedProps === 'object') {
        let rpChanged = false;
        const nrp = Object.create(null);
        for (const pk in v.refinedProps) {
          const origPv = v.refinedProps[pk];
          const nextPv = m(origPv);
          nrp[pk] = nextPv;
          if (nextPv !== origPv) rpChanged = true;
        }
        if (rpChanged) {
          const frozenRp = Object.freeze(nrp);
          const g = ctx && ctx.gens;
          const epMap = g && g.refinementEpoch;
          if (epMap && epMap.has(v.refinedProps)) {
            epMap.set(frozenRp, epMap.get(v.refinedProps));
          }
          const scopeMap = g && g.refinementScope;
          if (scopeMap && scopeMap.has(v.refinedProps)) {
            const sc = scopeMap.get(v.refinedProps);
            scopeMap.set(frozenRp, sc);
            if (g.liveMaps && g.liveMaps.has(v.refinedProps)) {
              g.liveMaps.add(frozenRp);
            }
          }
          patch.refinedProps = frozenRp;
          changed = true;
        }
      }
      if (changed) out = Object.freeze(Object.assign({}, v, patch));
    }
    done.set(v, out);
  }
  return done.has(root) ? done.get(root) : root;
}

// Rewrite every value across all compartments of a heap cell; `fmapFor(key)`
// yields the formula map for that slot. Returns the same cell when unchanged.
function mapCell(cell, fmapFor, ctx) {
  if (!cell) return cell;
  return D.mapCellValues(cell, (v, mapName, k) => {
    if (!v || typeof v !== 'object') return v;
    const slotKey = mapName === 'fields' ? k : (mapName + ':' + k);
    return mapValueFormulas(v, fmapFor(slotKey), ctx);
  });
}

function toInstances(ctx, loc) {
  return (f) => {
    if (!f || !f.sorts) return f;
    let map = null;
    for (const k in f.sorts) {
      const b = baseOf(ctx, k);
      if (b === null) continue;
      const to = instanceFor(ctx, b, loc);
      if (to !== k) { if (!map) map = new Map(); map.set(k, to); }
    }
    return map ? SMT.renameSymbols(f, map) : f;
  };
}

// Find base names that appear in `sorts` under >= 2 distinct generation symbols
// (e.g. both `X` and `X@prev:loc`, or `X@prev:loc1` and `X@prev:loc2`).
function _findCollidingBases(ctx, sorts) {
  const g = gen(ctx);
  let seenBase = null;
  let colliding = null;
  for (const k in sorts) {
    const b = g.current.has(k) ? k : g.instances.get(k);
    if (b === undefined) continue;
    if (!seenBase) seenBase = new Map();
    const prev = seenBase.get(b);
    if (prev !== undefined && prev !== k) {
      if (!colliding) colliding = new Set();
      colliding.add(b);
    } else {
      seenBase.set(b, k);
    }
  }
  return colliding;
}

function _astMentionsAnySym(root, badPiped, badUnpiped) {
  const stack = [root];
  while (stack.length > 0) {
    const n = stack.pop();
    if (!n) continue;
    if (n.sym !== undefined) {
      if (n.piped ? badPiped.has(n.sym) : badUnpiped.has(n.sym)) return true;
      continue;
    }
    if (Array.isArray(n.args)) {
      for (let i = 0; i < n.args.length; i++) stack.push(n.args[i]);
    }
  }
  return false;
}

function _collectAstSorts(root, origSorts) {
  const out = Object.create(null);
  const stack = [root];
  while (stack.length > 0) {
    const n = stack.pop();
    if (!n) continue;
    if (n.sym !== undefined) {
      const orig = n.piped ? SMT._internals.unquoteName(n.sym) : n.sym;
      if (Object.prototype.hasOwnProperty.call(origSorts, orig)) {
        out[orig] = origSorts[orig];
      }
      continue;
    }
    if (Array.isArray(n.args)) {
      for (let i = 0; i < n.args.length; i++) stack.push(n.args[i]);
    }
  }
  return out;
}

function _renameInstancesToBases(ctx, f) {
  if (!f || !f.sorts) return f;
  const g = gen(ctx);
  let map = null;
  for (const k in f.sorts) {
    const b = g.instances.get(k);
    if (b !== undefined) { if (!map) map = new Map(); map.set(k, b); }
  }
  return map ? SMT.renameSymbols(f, map) : f;
}

// Revert `@prev:` instances in a heap value's formula. When two distinct
// generations of the same base symbol co-occur, drop the formula (`null`)
// rather than equating distinct invocations (sound in both polarities).
function toBasesForValue(ctx) {
  return (f) => {
    if (!f || !f.sorts) return f;
    if (_findCollidingBases(ctx, f.sorts)) return null;
    return _renameInstancesToBases(ctx, f);
  };
}

// Revert `@prev:` instances in a job exit path formula (positive polarity).
// When two distinct generations of the same base symbol co-occur (e.g.
// `(not (= |X@prev:loc| |X|))`), existentially drop every top-level conjunct
// mentioning a `@prev:` instance of a colliding base while preserving all
// non-colliding conjuncts and cross-handler prerequisites.
function toBasesForPath(ctx) {
  const g = gen(ctx);
  return (f) => {
    if (!f || !f.sorts) return f;
    const colliding = _findCollidingBases(ctx, f.sorts);
    if (!colliding) return _renameInstancesToBases(ctx, f);
    if (f.incompatible) return null;
    const root = SMT.astOf(f);
    if (!root) return null;

    const badPiped = new Set();
    const badUnpiped = new Set();
    for (const k in f.sorts) {
      const b = g.instances.get(k);
      if (b !== undefined && colliding.has(b)) {
        badPiped.add(SMT._internals.quoteName(k).slice(1, -1));
        badUnpiped.add(k);
      }
    }

    // Flatten top-level `and` conjuncts iteratively.
    const conjuncts = [];
    const stk = [root];
    while (stk.length > 0) {
      const n = stk.pop();
      if (!n) continue;
      if (n.op === 'and' && Array.isArray(n.args)) {
        for (let i = n.args.length - 1; i >= 0; i--) stk.push(n.args[i]);
      } else {
        conjuncts.push(n);
      }
    }

    const kept = [];
    for (let i = 0; i < conjuncts.length; i++) {
      if (!_astMentionsAnySym(conjuncts[i], badPiped, badUnpiped)) {
        kept.push(conjuncts[i]);
      }
    }
    if (kept.length === 0) return null;

    let ast = kept[0];
    for (let i = 1; i < kept.length; i++) {
      ast = { op: 'and', args: [ast, kept[i]] };
    }
    const keptSorts = _collectAstSorts(ast, f.sorts);
    const rebuilt = { ast, expr: SMT.serializeSmtAst(ast), sorts: keptSorts, isBool: true };
    return _renameInstancesToBases(ctx, rebuilt);
  };
}

// Job start: instantiate stored per-invocation symbols in `state`.
function enterJob(ctx, state) {
  const g = ctx.gens;
  if (!g || g.cells.size === 0 || g.current.size === 0 || !state || !state.heap) return state;
  let heap = state.heap;
  for (const id of g.cells) {
    const cell = D.overlayGetRaw(heap, id);
    if (!cell || g.clean.has(cell)) continue;
    const next = mapCell(cell, (field) => toInstances(ctx, String(id) + '.' + field), ctx);
    if (next === cell) { g.clean.add(cell); continue; }
    g.renamed.set(next, cell);
    heap = D.overlaySet(heap, id, next);
  }
  return heap === state.heap ? state : D.withHeap(state, heap);
}

// Job end: rename instances back to their base names in the job's exit
// state (or a thrown exit state) and remember which cells callback jobs write.
function leaveJob(ctx, entryState, exitState) {
  if (!exitState || !exitState.heap || !entryState || !entryState.heap) return exitState;
  const g = gen(ctx);
  const delta = D.overlaysDelta(entryState.heap, exitState.heap);
  const ids = new Set(g.cells);
  for (const id of delta.keys) { ids.add(id); g.cells.add(id); }
  if (g.instances.size === 0) return exitState;
  let heap = exitState.heap;
  const backVal = toBasesForValue(ctx);
  const backPath = toBasesForPath(ctx);
  const cleanLeave = g.cleanLeave || (g.cleanLeave = new WeakSet());
  for (const id of ids) {
    const cell = D.overlayGetRaw(heap, id);
    if (!cell || cleanLeave.has(cell)) continue;
    const original = g.renamed.get(cell);
    if (original) { heap = D.overlaySet(heap, id, original); continue; }
    const next = mapCell(cell, () => backVal, ctx);
    if (next === cell) { cleanLeave.add(cell); continue; }
    heap = D.overlaySet(heap, id, next);
  }
  let out = heap === exitState.heap ? exitState : D.withHeap(exitState, heap);
  if (out.path) {
    const np = backPath(out.path);
    if (np !== out.path) out = D.withPath(out, np);
  }
  return out;
}

// Clean a thrown exit state on callback job exit so `@prev:` instances never
// leak into persisted state through uncaught throws.
function leaveThrownState(ctx, entryState, thrownState) {
  return leaveJob(ctx, entryState, thrownState);
}

// Clean both `result.exitState` and every state in `result.thrownStates` when
// leaving a callback job.
function leaveJobResult(ctx, entryState, result) {
  if (!result) return result;
  const exitState = leaveJob(ctx, entryState, result.exitState);
  let thrownStates = result.thrownStates;
  let thrownChanged = false;
  if (Array.isArray(thrownStates) && thrownStates.length > 0) {
    const nextThrown = new Array(thrownStates.length);
    for (let i = 0; i < thrownStates.length; i++) {
      const cleaned = leaveThrownState(ctx, entryState, thrownStates[i]);
      nextThrown[i] = cleaned;
      if (cleaned !== thrownStates[i]) thrownChanged = true;
    }
    if (thrownChanged) thrownStates = nextThrown;
  }
  if (exitState === result.exitState && !thrownChanged) return result;
  return Object.assign({}, result, { exitState, thrownStates });
}

// --- Jobs and source mutation ----------------------------------------------
//
// `ctx.gens.jobKey`          key of the callback job being walked (null at the
//                            module top level)
// `ctx.gens.jobInvalidated`  source labels the current job has (possibly)
//                            mutated so far: `location.hash = …`,
//                            `history.pushState`, `localStorage.setItem`, an
//                            opaque call for the labels the TypeDB lists
// `ctx.walk.fnStack`             functions currently being walked
// `ctx.gens.jobSensitiveFns` functions whose walk read a mutable source:
//                            their call summaries are valid for the job they
//                            were computed in only. Functions that only
//                            invalidate a source replay their `invDelta` via
//                            summary `ctxSideEffects` instead.

// Called by the worklist when a job starts. Job-sensitive summaries are
// stamped with `requiredJobKey` and validated in `mutCountOk`, so summaries
// from other jobs stay cached across cooperative slice switches without
// ever matching across jobs.
function beginJob(ctx, jobKey) {
  const g = ctx.gens;
  g.jobKey = jobKey;
  g.jobInvalidated = new Set();
}

function markStackJobSensitive(ctx) {
  const stack = ctx.walk.fnStack;
  if (!stack || stack.length === 0) return;
  const sens = ctx.gens.jobSensitiveFns;
  for (let i = 0; i < stack.length; i++) sens.add(stack[i]);
}

// A read of a mutable (page-scoped) source happened.
function noteSourceRead(ctx) {
  markStackJobSensitive(ctx);
}

// The source carrying `label` may have been mutated at this point of the
// current job: later reads are no longer the value earlier reads saw.
function invalidateSource(ctx, label) {
  if (!label) return;
  const g = ctx.gens;
  if (!g.jobInvalidated) g.jobInvalidated = new Set();
  if (!g.jobInvalidated.has(label)) ctx.epochs.mutSeq = (ctx.epochs.mutSeq || 0) + 1;
  g.jobInvalidated.add(label);
}

// --- Versions of symbolic object fields -------------------------------------
//
// A field read of an opaque object (`d.k` for `d = JSON.parse(…)`,
// `ev.data.type`) is denoted by a child symbol of the object's symbol.
// That symbol means "the field's value", so a path condition
// `d.k == "a"` established before a write to `d.k` must not constrain a
// read made after it. The engine cannot track writes to opaque objects,
// so once the object denoted by a symbol MAY have been mutated — a
// property write / delete through it, passing it to a callee the engine
// cannot see into, a TypeDB-declared argument mutator — every later
// field read of that symbol gets a fresh symbol per read site (an
// SSA-style new version), independent of all earlier tests.
//
// Aliases. Once `d` is marked, two reads of `d.a` are two symbols that
// may still denote the same object. Every field symbol therefore belongs
// to an ALIAS GROUP named by its access path from the root symbol
// (`root::a::k`, read-site versions ignored); marking one member marks
// the whole group.
//
// Two counters record the events:
//   `ctx.epochs.mutSeq`   a symbol / source label was marked for the first
//                    time — the worklist stamps the state so code after
//                    the event is re-walked with the new versions;
//   `ctx.epochs.mutCount` an object that carries (or may alias one that
//                    carries) a value-level refinement (`refinedProps`)
//                    may have been written — refinements made before the
//                    event are dead (`refinementLive`).
function aliasGroupKey(ctx, name) {
  return ctx.gens.aliasGroupOf.get(name) || name;
}

// A field symbol `name` was allocated for `parentName.prop`.
function noteFieldSymbol(ctx, parentName, prop, name) {
  const g = ctx.gens;
  const parentGroup = aliasGroupKey(ctx, parentName);
  const key = parentGroup + '::' + prop;
  g.aliasGroupOf.set(name, key);
  let members = g.aliasGroups.get(key);
  if (!members) { members = new Set(); g.aliasGroups.set(key, members); }
  members.add(name);
  // A new version of a field whose own group, parent group, or parent symbol
  // is already marked mutated is marked mutated too.
  const parentMutated = !!(
    g.mutatedGroups.has(key) ||
    g.mutatedGroups.has(parentGroup) ||
    g.mutatedSyms.has(parentName)
  );
  if (parentMutated) {
    g.mutatedGroups.add(key);
    g.mutatedSyms.add(name);
  }
}

// Classify an abstract value into a disjoint runtime alias domain:
//   'obj'  — heap-allocated concrete JS object (`D.V.OBJECT`, own heap cell)
//   'dom'  — host DOM / Web / Node platform exotic object (`domCell` or a
//            non-plain-JS single-type TypeDB interface), which can never alias
//            a freshly JSON-decoded ordinary Object/Array
//   'json' — ECMA-262 §25.5.1 JSON-decoded plain Object/Array (`jsonDecoded`
//            while `ctx.opaque.jsonPropMutated` is false)
//   'any'  — untyped / generic JS value (conservatively aliases every domain)
const PLAIN_JS_TYPE_NAMES = new Set([
  'Object', 'Array', 'Function', 'String', 'Number', 'Boolean', 'BigInt', 'Symbol', 'Any',
]);

function valueAliasDomain(ctx, v) {
  if (!v || v.kind === D.V.TOP) return 'any';
  if (v.kind === D.V.OBJECT) return 'obj';
  if (v.domCell) return 'dom';
  if (v.jsonDecoded && !(ctx && ctx.opaque && ctx.opaque.jsonPropMutated)) return 'json';
  if (v.typeName && !PLAIN_JS_TYPE_NAMES.has(v.typeName) &&
      !(v.typeNames && v.typeNames.size > 1) &&
      ctx && ctx.typeDB && ctx.typeDB.types &&
      Object.prototype.hasOwnProperty.call(ctx.typeDB.types, v.typeName)) {
    return 'dom';
  }
  return 'any';
}

// Reconcile any unscoped `ctx.epochs.mutCount` bumps (external callers that
// mutated `ctx.epochs.mutCount` directly without advancing `scopedMutBumps`).
// Every live map is stamped with the exact `mutCount` of the first unscoped
// bump (`curMc - delta + 1`) so historical `refinementLiveAt` queries stay exact.
function syncUnscopedMutCount(ctx) {
  const g = ctx && ctx.gens;
  if (!g) return;
  const curMc = (ctx.epochs && ctx.epochs.mutCount) || 0;
  const curGlobal = curMc - (g.scopedMutBumps || 0);
  if (curGlobal === g.lastGlobalMut) return;
  const delta = curGlobal - g.lastGlobalMut;
  g.lastGlobalMut = curGlobal;
  if (g.liveMaps.size > 0) {
    const killedAt = delta > 0 ? (curMc - delta + 1) : curMc;
    for (const m of g.liveMaps) {
      const sc = g.refinementScope.get(m);
      if (sc && killedAt < sc.diedAt) sc.diedAt = killedAt;
    }
    g.liveMaps.clear();
  }
}

// Concrete heap-object mutation (`D.V.OBJECT`): invalidates live refinements on
// concrete heap objects and untyped `'any'` values, without killing disjoint
// opaque JSON or DOM refinements.
function markObjHeapMutated(ctx) {
  if (!ctx || !ctx.gens || !ctx.gens.refinedObj) return;
  syncUnscopedMutCount(ctx);
  const g = ctx.gens;
  const nextMc = (ctx.epochs.mutCount || 0) + 1;
  if (g.liveMaps.size > 0) {
    for (const m of g.liveMaps) {
      const sc = g.refinementScope.get(m);
      if (!sc || sc.domain === 'obj' || sc.domain === 'any') {
        if (sc && nextMc < sc.diedAt) sc.diedAt = nextMc;
        g.liveMaps.delete(m);
      }
    }
  }
  g.scopedMutBumps++;
  g.objMutBumps++;
  ctx.epochs.mutCount = nextMc;
}

function markOpaqueMutated(ctx, value) {
  if (!value) return false;
  syncUnscopedMutCount(ctx);
  const g = ctx.gens;
  let any = false;
  let touchesRefinement = false;
  let bumpedAny = false;
  let bumpedDom = false;
  let bumpedJson = false;
  let bumpedNamedAny = false;
  let bumpedNamedDom = false;
  let bumpedNamedJson = false;
  let bumpedGroups = null;
  let directDead = null;
  const variants = D.disjunctVariants(value);
  for (let i = 0; i < variants.length; i++) {
    const v = variants[i];
    if (!v || (v.kind !== D.V.OPAQUE && v.kind !== D.V.TOP)) continue;
    if (v.refinedProps) {
      if (!directDead) directDead = new Set();
      directDead.add(v.refinedProps);
      touchesRefinement = true;
    }
    if (v.kind === D.V.TOP) {
      if (g.hasRefinements) {
        touchesRefinement = true;
        bumpedAny = true;
      }
      continue;
    }
    const dom = valueAliasDomain(ctx, v);
    if (!v.formula || !v.formula.sorts) {
      if (dom === 'json') {
        if (g.refinedUnnamed || g.refinedUnnamedJson || g.refinedNamedAny || g.refinedNamedJson) {
          touchesRefinement = true;
          bumpedJson = true;
        }
      } else if (dom === 'dom') {
        if (g.refinedUnnamed || g.refinedUnnamedDom || g.refinedNamedAny || g.refinedNamedDom) {
          touchesRefinement = true;
          bumpedDom = true;
        }
      } else {
        if (g.hasRefinements) {
          touchesRefinement = true;
          bumpedAny = true;
        }
      }
      continue;
    }
    if (dom === 'json') {
      if (g.refinedUnnamed || g.refinedUnnamedJson) {
        touchesRefinement = true;
        bumpedNamedJson = true;
      }
    } else if (dom === 'dom') {
      if (g.refinedUnnamed || g.refinedUnnamedDom) {
        touchesRefinement = true;
        bumpedNamedDom = true;
      }
    } else if (g.refinedUnnamed || g.refinedUnnamedJson || g.refinedUnnamedDom) {
      touchesRefinement = true;
      bumpedNamedAny = true;
    }
    for (const s in v.formula.sorts) {
      const group = aliasGroupKey(ctx, s);
      const descPrefix = group + '::';
      g.mutatedGroups.add(group);
      if (g.refinedGroups.size > 0) {
        if (g.refinedGroups.has(group)) {
          touchesRefinement = true;
          if (!bumpedGroups) bumpedGroups = new Set();
          bumpedGroups.add(group);
        }
        for (const rg of g.refinedGroups) {
          if (rg.startsWith(descPrefix)) {
            touchesRefinement = true;
            if (!bumpedGroups) bumpedGroups = new Set();
            bumpedGroups.add(rg);
          }
        }
      }
      if (!g.mutatedSyms.has(s)) { g.mutatedSyms.add(s); any = true; }
      if (g.aliasGroups.size > 0) {
        for (const [gk, members] of g.aliasGroups) {
          if (gk !== group && !gk.startsWith(descPrefix)) continue;
          g.mutatedGroups.add(gk);
          for (const m of members) {
            if (!g.mutatedSyms.has(m)) { g.mutatedSyms.add(m); any = true; }
          }
        }
      }
    }
  }
  // Only a NEWLY marked symbol is a re-walk event: afterwards its reads
  // are per-site anyway.
  if (any) ctx.epochs.mutSeq = (ctx.epochs.mutSeq || 0) + 1;
  if (touchesRefinement) {
    const nextMc = (ctx.epochs.mutCount || 0) + 1;
    if (g.liveMaps.size > 0) {
      for (const m of g.liveMaps) {
        const sc = g.refinementScope.get(m);
        let kill = !sc || bumpedAny || !!(directDead && directDead.has(m));
        if (!kill) {
          const md = sc.domain;
          if (md === 'json') {
            if (bumpedJson) kill = true;
          } else if (md === 'dom') {
            if (bumpedDom) kill = true;
          } else if (md === 'any') {
            if (bumpedDom || bumpedJson) kill = true;
          }
        }
        if (!kill) {
          if (sc.groups) {
            if (bumpedGroups) {
              for (let gi = 0; gi < sc.groups.length; gi++) {
                if (bumpedGroups.has(sc.groups[gi])) { kill = true; break; }
              }
            }
          } else {
            const md = sc.domain;
            if (bumpedNamedAny ||
                (md === 'json' && bumpedNamedJson) ||
                (md === 'dom' && bumpedNamedDom) ||
                (md === 'any' && (bumpedNamedDom || bumpedNamedJson))) {
              kill = true;
            }
          }
        }
        if (kill) {
          if (sc && nextMc < sc.diedAt) sc.diedAt = nextMc;
          g.liveMaps.delete(m);
        }
      }
    }
    g.scopedMutBumps++;
    ctx.epochs.mutCount = nextMc;
  }
  return any;
}

// The branch refinement attached the field map `map` to the receiver `recv`.
function noteRefinement(ctx, recv, map) {
  if (!ctx) return;
  syncUnscopedMutCount(ctx);
  const g = ctx.gens;
  const mc = ctx.epochs.mutCount || 0;
  g.refinementEpoch.set(map, mc);
  g.hasRefinements = true;
  const dom = valueAliasDomain(ctx, recv);
  let groups = null;
  if (recv && recv.formula && recv.formula.sorts) {
    const gSet = new Set();
    for (const s in recv.formula.sorts) {
      const gk = aliasGroupKey(ctx, s);
      g.refinedGroups.add(gk);
      gSet.add(gk);
    }
    if (gSet.size > 0) {
      groups = Array.from(gSet);
      if (dom === 'json') g.refinedNamedJson = true;
      else if (dom === 'dom') g.refinedNamedDom = true;
      else if (dom !== 'obj') g.refinedNamedAny = true;
    }
  }
  if (!groups) {
    if (dom === 'json') g.refinedUnnamedJson = true;
    else if (dom === 'dom') g.refinedUnnamedDom = true;
    else if (dom !== 'obj') g.refinedUnnamed = true;
  }
  g.refinementScope.set(map, {
    domain: dom,
    groups,
    diedAt: Infinity,
  });
  g.liveMaps.add(map);
}

// A field map is live while no object that may alias its receiver has been
// mutated since it was made — wherever the value carrying it has travelled
// (register, callee parameter, heap cell).
function refinementLive(ctx, map) {
  if (!map) return false;
  const g = ctx && ctx.gens;
  if (!g) return true;
  const ep = g.refinementEpoch;
  if (!ep || !ep.has(map)) return true;
  const curMc = ctx.epochs.mutCount || 0;
  if (ep.get(map) === curMc) return true;
  syncUnscopedMutCount(ctx);
  const sc = g.refinementScope && g.refinementScope.get(map);
  return !!(sc && sc.diedAt > curMc);
}

// Exact historical liveness predicate: true iff epoch-bound `map` was stamped
// at or before `atMutCount` and had not yet been invalidated at `atMutCount`.
// Permanent maps (absent from `refinementEpoch`) return `false` because they
// do not depend on `requiredMutCount`.
function refinementLiveAt(ctx, map, atMutCount) {
  if (!map) return false;
  const g = ctx && ctx.gens;
  if (!g) return false;
  const ep = g.refinementEpoch;
  if (!ep) return false;
  const createdAt = ep.get(map);
  if (createdAt === undefined || createdAt > atMutCount) return false;
  if (createdAt === atMutCount) return true;
  syncUnscopedMutCount(ctx);
  const sc = g.refinementScope && g.refinementScope.get(map);
  return !!(sc && sc.diedAt > atMutCount);
}

function copyRefinementMeta(ctx, oldMap, newMap) {
  if (!ctx || !ctx.gens || !oldMap || !newMap || oldMap === newMap) return;
  const g = ctx.gens;
  if (g.refinementEpoch && g.refinementEpoch.has(oldMap)) {
    g.refinementEpoch.set(newMap, g.refinementEpoch.get(oldMap));
  }
  if (g.refinementScope && g.refinementScope.has(oldMap)) {
    const sc = g.refinementScope.get(oldMap);
    g.refinementScope.set(newMap, sc);
    if (g.liveMaps && g.liveMaps.has(oldMap)) {
      g.liveMaps.add(newMap);
    }
  }
}

function isMutatedSym(ctx, name) {
  return !!(ctx && ctx.gens && ctx.gens.mutatedSyms.has(name));
}

module.exports = {
  INSTANCE_MARK,
  beginJob, noteSourceRead, invalidateSource, markOpaqueMutated, markObjHeapMutated, isMutatedSym,
  noteFieldSymbol, noteRefinement, copyRefinementMeta, refinementLive, refinementLiveAt,
  markCurrent, isCurrent, isInstance, baseOf, locationOf, instanceFor,
  enterJob, leaveJob, leaveJobResult,
};
