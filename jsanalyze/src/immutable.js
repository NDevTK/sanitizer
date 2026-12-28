// immutable.js — genuinely immutable Set (`FrozenSet`) for lattice values and
// public API constants.
//
// Plain `Object.freeze(new Set(...))` in JavaScript does NOT prevent `.add()`,
// `.delete()`, or `.clear()` from mutating internal `[[SetData]]`. `FrozenSet`
// subclasses `Set`, populates itself via `Set.prototype.add`, freezes its
// prototype and instances, and throws `TypeError` on any mutation attempt while
// keeping `instanceof Set === true` and native `.has()` / iteration speed.
//
// Zero dependencies; strictly iterative; zero catch clauses.

'use strict';

class FrozenSet extends Set {
  constructor(iterable) {
    super();
    if (iterable != null) {
      if (iterable instanceof Set) {
        iterable.forEach((v) => { Set.prototype.add.call(this, v); });
      } else {
        for (const v of iterable) Set.prototype.add.call(this, v);
      }
    }
    Object.freeze(this);
  }
  add() {
    throw new TypeError('Cannot mutate a frozen Set');
  }
  delete() {
    throw new TypeError('Cannot mutate a frozen Set');
  }
  clear() {
    throw new TypeError('Cannot mutate a frozen Set');
  }
}
Object.freeze(FrozenSet.prototype);

class FrozenMap extends Map {
  constructor(entries) {
    super();
    if (entries != null) {
      if (entries instanceof Map) {
        entries.forEach((v, k) => { Map.prototype.set.call(this, k, v); });
      } else {
        for (const [k, v] of entries) Map.prototype.set.call(this, k, v);
      }
    }
    Object.freeze(this);
  }
  set() {
    throw new TypeError('Cannot mutate a frozen Map');
  }
  delete() {
    throw new TypeError('Cannot mutate a frozen Map');
  }
  clear() {
    throw new TypeError('Cannot mutate a frozen Map');
  }
}
Object.freeze(FrozenMap.prototype);

// Return a genuinely immutable `FrozenSet`. When `fresh` is true, always
// allocates a distinct copy (for public API exports isolated from engine
// internals).
function freezeSet(iterable, fresh) {
  if (!fresh && iterable instanceof FrozenSet) return iterable;
  return new FrozenSet(iterable);
}

// Return a genuinely immutable `FrozenMap`.
function freezeMap(entries, fresh) {
  if (!fresh && entries instanceof FrozenMap) return entries;
  return new FrozenMap(entries);
}

// Objects verified to have been deeply frozen by `deepFreeze` (every reachable
// own data property is frozen and all mutable Set/Map values have been replaced
// by FrozenSet/FrozenMap). Because frozen own data properties are permanently
// immutable, skipping already-deep-frozen subtrees is 100% observationally
// equivalent while avoiding repeated O(N) walks over shared IR/TypeDB/Value DAGs.
const _deepFrozen = new WeakSet();

// Strictly iterative deep freeze for public output trees (`Trace`, reports, etc.).
// - Converts mutable `Set`/`Map` properties on unfrozen parents into `FrozenSet`/`FrozenMap`.
// - Skips accessor descriptors (e.g. lazy `Formula.expr` getters) without triggering them.
// - Descends through already-frozen containers so unfrozen nested children are still frozen.
// - Handles arbitrary cyclic graphs via a `WeakSet` visited guard.
function deepFreeze(root) {
  if (!root || typeof root !== 'object') return root;
  if (root instanceof Set && !(root instanceof FrozenSet)) return freezeSet(root);
  if (root instanceof Map && !(root instanceof FrozenMap)) return freezeMap(root);
  if (_deepFrozen.has(root)) return root;

  const seen = new WeakSet();
  const completed = [];
  const stack = [root];
  while (stack.length > 0) {
    const cur = stack.pop();
    if (!cur || typeof cur !== 'object' || seen.has(cur) || _deepFrozen.has(cur)) continue;
    seen.add(cur);

    if (cur instanceof FrozenSet) {
      completed.push(cur);
      for (const item of cur) {
        if (item && typeof item === 'object' && !seen.has(item) && !_deepFrozen.has(item)) stack.push(item);
      }
      continue;
    }
    if (cur instanceof FrozenMap) {
      completed.push(cur);
      for (const [mk, mv] of cur) {
        if (mk && typeof mk === 'object' && !seen.has(mk) && !_deepFrozen.has(mk)) stack.push(mk);
        if (mv && typeof mv === 'object' && !seen.has(mv) && !_deepFrozen.has(mv)) stack.push(mv);
      }
      continue;
    }
    if (cur instanceof Set || cur instanceof Map || ArrayBuffer.isView(cur) || cur instanceof ArrayBuffer) {
      continue;
    }

    const frozenAlready = Object.isFrozen(cur);
    if (Array.isArray(cur)) {
      for (let i = 0; i < cur.length; i++) {
        let v = cur[i];
        if (!frozenAlready) {
          if (v instanceof Set && !(v instanceof FrozenSet)) { v = freezeSet(v); cur[i] = v; }
          else if (v instanceof Map && !(v instanceof FrozenMap)) { v = freezeMap(v); cur[i] = v; }
        }
        if (v && typeof v === 'object' && !seen.has(v) && !_deepFrozen.has(v)) stack.push(v);
      }
    } else {
      const keys = Object.keys(cur);
      for (let i = 0; i < keys.length; i++) {
        const k = keys[i];
        const desc = Object.getOwnPropertyDescriptor(cur, k);
        if (!desc || desc.get || desc.set) continue;
        let v = desc.value;
        if (!frozenAlready && desc.writable) {
          if (v instanceof Set && !(v instanceof FrozenSet)) { v = freezeSet(v); cur[k] = v; }
          else if (v instanceof Map && !(v instanceof FrozenMap)) { v = freezeMap(v); cur[k] = v; }
        }
        if (v && typeof v === 'object' && !seen.has(v) && !_deepFrozen.has(v)) stack.push(v);
      }
    }
    if (!frozenAlready) Object.freeze(cur);
    completed.push(cur);
  }
  for (let i = 0; i < completed.length; i++) _deepFrozen.add(completed[i]);
  return root;
}

function markDeepFrozen(obj) {
  if (!obj || typeof obj !== 'object') return obj;
  if (!Object.isFrozen(obj)) Object.freeze(obj);
  _deepFrozen.add(obj);
  return obj;
}

module.exports = Object.freeze({
  FrozenSet,
  freezeSet,
  FrozenMap,
  freezeMap,
  deepFreeze,
  markDeepFrozen,
});
