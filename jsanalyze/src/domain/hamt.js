// domain/hamt.js — Persistent 32-way Hash Array Mapped Trie (HAMT) for
// abstract state overlays (registers and heap cells).
//
// Design properties (DESIGN-DECISIONS §D3):
//   * 32-bit FNV-1a key hash, 5-bit branching factor (32-way), popcount
//     bitmap-indexed dense child arrays, collision leaves for hash collisions.
//   * Strictly bounded trie depth: ceil(32 / 5) = 7 levels unconditionally
//     (zero depth heuristics or flattening thresholds).
//   * 100% iterative algorithms (explicit heap stacks, zero recursion).
//   * Zero catch clauses.
//   * Structural subtree sharing (`nodeA === nodeB`) makes `overlaysDelta`,
//     `trieForEachDiff`, and `trieEqual` O(changed keys * log_32 N).
//   * Intra-block unfrozen states accumulate local writes in a small mutable
//     `own` Map layered over a frozen HAMT root and flush into the persistent
//     trie on `freezeOverlay`, preserving full compatibility with callers
//     inspecting `{ own, parent, _trie, _ver, _mutable }`.

'use strict';

const TAG_LEAF = 0;
const TAG_COLLISION = 1;
const TAG_BRANCH = 2;

const EMPTY_KEY_SET = new Set();

// --- Hashing & bit manipulation -------------------------------------------

function hashOverlayKey(k) {
  const s = typeof k === 'string' ? k : String(k);
  let h = 2166136261;
  for (let i = 0; i < s.length; i++) {
    h = Math.imul(h ^ s.charCodeAt(i), 16777619);
  }
  return h >>> 0;
}

function popcount32(x) {
  x = x - ((x >>> 1) & 0x55555555);
  x = (x & 0x33333333) + ((x >>> 2) & 0x33333333);
  return Math.imul((x + (x >>> 4)) & 0x0f0f0f0f, 0x01010101) >>> 24;
}

// Return the dense child index for `bit` (a single-bit mask `1 << frag`,
// frag in 0..31) inside a branch with `bitmap`.
function bitIndex(bitmap, bit) {
  return popcount32(bitmap & ((bit >>> 0) - 1));
}

function nodeSize(node) {
  if (!node) return 0;
  if (node.tag === TAG_LEAF) return 1;
  if (node.tag === TAG_COLLISION) return node.entries.length;
  return node.size;
}

/**
 * @typedef {object} TrieNode
 * @property {0 | 1 | 2} tag
 * @property {number} [hash]
 * @property {string} [key]
 * @property {*} [val]
 * @property {Array<[string, *]>} [entries]
 * @property {number} [bitmap]
 * @property {TrieNode[]} [children]
 * @property {number} [size]
 */

/**
 * @typedef {object} Overlay
 * @property {Map<string, *> | null} own
 * @property {Overlay | null} parent
 * @property {TrieNode | null} _trie
 * @property {number} _ver
 * @property {boolean} _mutable
 */

function trieGetHashed(root, key, h) {
  let node = root;
  if (!node) return undefined;
  let shift = 0;
  while (node) {
    if (node.tag === TAG_LEAF) {
      return node.key === key ? node.val : undefined;
    }
    if (node.tag === TAG_COLLISION) {
      const entries = node.entries;
      for (let i = 0; i < entries.length; i++) {
        if (entries[i][0] === key) return entries[i][1];
      }
      return undefined;
    }
    const bit = 1 << ((h >>> shift) & 31);
    if ((node.bitmap & bit) === 0) return undefined;
    node = node.children[bitIndex(node.bitmap, bit)];
    shift += 5;
  }
  return undefined;
}

/**
 * Look up `key` in persistent 32-way HAMT `root` in O(log_32 N) (at most 7 steps).
 * @param {TrieNode | null} root
 * @param {string} key
 * @returns {*}
 */
function trieGet(root, key) {
  if (!root) return undefined;
  return trieGetHashed(root, key, hashOverlayKey(key));
}

function trieHasHashed(root, key, h) {
  let node = root;
  if (!node) return false;
  let shift = 0;
  while (node) {
    if (node.tag === TAG_LEAF) return node.key === key;
    if (node.tag === TAG_COLLISION) {
      const entries = node.entries;
      for (let i = 0; i < entries.length; i++) {
        if (entries[i][0] === key) return true;
      }
      return false;
    }
    const bit = 1 << ((h >>> shift) & 31);
    if ((node.bitmap & bit) === 0) return false;
    node = node.children[bitIndex(node.bitmap, bit)];
    shift += 5;
  }
  return false;
}

function trieHas(root, key) {
  if (!root) return false;
  return trieHasHashed(root, key, hashOverlayKey(key));
}

// Lockstep lookup of pre-hashed `key` across two persistent HAMTs.
// Short-circuits immediately (`return false`) the moment `a === b` at any
// shared subtree or both branches omit `bit`. When the values differ
// (`va !== vb`), stores `[va, vb]` into caller-supplied `out` and returns true.
function trieGetDiffPairHashed(rootA, rootB, key, h, out) {
  if (rootA === rootB) return false;
  let a = rootA;
  let b = rootB;
  let shift = 0;
  while (a && b) {
    if (a === b) return false;
    if (a.tag === TAG_BRANCH && b.tag === TAG_BRANCH) {
      const bit = 1 << ((h >>> shift) & 31);
      const hasA = (a.bitmap & bit) !== 0;
      const hasB = (b.bitmap & bit) !== 0;
      if (!hasA && !hasB) return false;
      if (!hasA) {
        const vb = trieGetFromNode(b.children[bitIndex(b.bitmap, bit)], key, h, shift + 5);
        if (vb === undefined) return false;
        out[0] = undefined;
        out[1] = vb;
        return true;
      }
      if (!hasB) {
        const va = trieGetFromNode(a.children[bitIndex(a.bitmap, bit)], key, h, shift + 5);
        if (va === undefined) return false;
        out[0] = va;
        out[1] = undefined;
        return true;
      }
      a = a.children[bitIndex(a.bitmap, bit)];
      b = b.children[bitIndex(b.bitmap, bit)];
      shift += 5;
      continue;
    }
    break;
  }
  const va = a ? trieGetFromNode(a, key, h, shift) : undefined;
  const vb = b ? trieGetFromNode(b, key, h, shift) : undefined;
  if (va === vb) return false;
  out[0] = va;
  out[1] = vb;
  return true;
}

// Build a pre-hashed `{ keys, hashes }` descriptor for a static key Set/iterable.
function compileKeyList(keyIterable) {
  if (!keyIterable) return { keys: [], hashes: new Uint32Array(0) };
  const keys = Array.isArray(keyIterable) ? keyIterable : Array.from(keyIterable);
  const len = keys.length;
  const hashes = new Uint32Array(len);
  for (let i = 0; i < len; i++) hashes[i] = hashOverlayKey(keys[i]);
  return { keys, hashes };
}

function trieSize(root) {
  return nodeSize(root);
}

// Build the minimal branch chain splitting two distinct-hash leaf/collision
// nodes `existing` and `newLeaf` starting at `startShift`.
function splitTwoNodes(existing, newLeaf, startShift) {
  const hA = existing.hash;
  const hB = newLeaf.hash;
  const totalSize = nodeSize(existing) + nodeSize(newLeaf);
  let curShift = startShift;
  let fragA = (hA >>> curShift) & 31;
  let fragB = (hB >>> curShift) & 31;
  const splitFrags = [];
  while (fragA === fragB && curShift < 32) {
    splitFrags.push(fragA);
    curShift += 5;
    fragA = (hA >>> curShift) & 31;
    fragB = (hB >>> curShift) & 31;
  }
  let sub;
  if (curShift >= 32) {
    // Fallback if two nodes ever reached >=32 bits without diverging.
    const entries = existing.tag === TAG_COLLISION
      ? existing.entries.concat([[newLeaf.key, newLeaf.val]])
      : [[existing.key, existing.val], [newLeaf.key, newLeaf.val]];
    sub = { tag: TAG_COLLISION, hash: hB, entries };
  } else {
    const bitA = 1 << fragA;
    const bitB = 1 << fragB;
    const children = fragA < fragB ? [existing, newLeaf] : [newLeaf, existing];
    sub = { tag: TAG_BRANCH, bitmap: (bitA | bitB) | 0, children, size: totalSize };
  }
  for (let si = splitFrags.length - 1; si >= 0; si--) {
    sub = { tag: TAG_BRANCH, bitmap: (1 << splitFrags[si]) | 0, children: [sub], size: totalSize };
  }
  return sub;
}

// Non-reentrant 2-slot scratch array used by `overlayPruneKeys` lockstep diffs.
const _pruneDiffPair = [undefined, undefined];

// Fixed-size non-reentrant path buffers for `trieSet` and `trieDelete`
// (32-bit hash / 5-bit branching => max depth strictly ceil(32 / 5) = 7).
// Slots are nulled immediately on exit so no trie nodes are retained.
const _setPathNodes = new Array(8);
const _setPathIdx = new Int32Array(8);
const _delPathNodes = new Array(8);
const _delPathBits = new Int32Array(8);
const _delPathIdx = new Int32Array(8);

// Reentrant cursor-indexed traversal stacks for `trieForEachDiff`,
// `trieDeltaKeys`, `collectSubtreeKeys`, `trieForEach`, and `trieSome`.
// Callers record `base = _diffTop` / `_subTop`, sync the integer cursor before
// invoking any user callback so nested reentrant calls partition above `top`,
// and null out slots `[base..top)` + restore the cursor in `finally` (zero
// `catch`, zero GC retention, zero JSArray `.length` shrinking per leaf).
const _diffStack = [];
let _diffTop = 0;
const _subStack = [];
let _subTop = 0;

function trieSet(root, key, val) {
  const h = hashOverlayKey(key);
  if (!root) return { tag: TAG_LEAF, hash: h, key, val };

  let depth = 0;
  let node = root;
  let shift = 0;
  let replacement = null;
  let deltaSize = 0;
  let insertAtBottom = false;
  let insertBit = 0;
  let insertIdx = 0;

  while (true) {
    if (node.tag === TAG_LEAF) {
      if (node.key === key) {
        if (node.val === val) {
          for (let ci = 0; ci < depth; ci++) _setPathNodes[ci] = null;
          return root;
        }
        replacement = { tag: TAG_LEAF, hash: h, key, val };
        deltaSize = 0;
        break;
      }
      deltaSize = 1;
      if (node.hash === h) {
        replacement = { tag: TAG_COLLISION, hash: h, entries: [[node.key, node.val], [key, val]] };
        break;
      }
      replacement = splitTwoNodes(node, { tag: TAG_LEAF, hash: h, key, val }, shift);
      break;
    }
    if (node.tag === TAG_COLLISION) {
      if (node.hash === h) {
        const entries = node.entries;
        let found = -1;
        for (let i = 0; i < entries.length; i++) {
          if (entries[i][0] === key) { found = i; break; }
        }
        if (found >= 0 && entries[found][1] === val) {
          for (let ci = 0; ci < depth; ci++) _setPathNodes[ci] = null;
          return root;
        }
        const next = entries.slice();
        if (found >= 0) {
          next[found] = [key, val];
          deltaSize = 0;
        } else {
          next.push([key, val]);
          deltaSize = 1;
        }
        replacement = { tag: TAG_COLLISION, hash: h, entries: next };
        break;
      }
      deltaSize = 1;
      replacement = splitTwoNodes(node, { tag: TAG_LEAF, hash: h, key, val }, shift);
      break;
    }

    const frag = (h >>> shift) & 31;
    const bit = 1 << frag;
    const idx = bitIndex(node.bitmap, bit);
    if ((node.bitmap & bit) === 0) {
      // Empty slot in this branch: insert leaf into dense children array.
      replacement = { tag: TAG_LEAF, hash: h, key, val };
      deltaSize = 1;
      insertAtBottom = true;
      insertBit = bit;
      insertIdx = idx;
      _setPathNodes[depth] = node;
      _setPathIdx[depth] = idx;
      depth++;
      break;
    }
    _setPathNodes[depth] = node;
    _setPathIdx[depth] = idx;
    depth++;
    node = node.children[idx];
    shift += 5;
  }

  let cur = replacement;
  let start = depth - 1;
  if (insertAtBottom && start >= 0) {
    const bottom = _setPathNodes[start];
    _setPathNodes[start] = null;
    const oldCh = bottom.children;
    const len = oldCh.length;
    const nextCh = new Array(len + 1);
    for (let j = 0; j < insertIdx; j++) nextCh[j] = oldCh[j];
    nextCh[insertIdx] = cur;
    for (let j = insertIdx; j < len; j++) nextCh[j + 1] = oldCh[j];
    cur = {
      tag: TAG_BRANCH,
      bitmap: (bottom.bitmap | insertBit) | 0,
      children: nextCh,
      size: bottom.size + 1,
    };
    start--;
  }
  for (let i = start; i >= 0; i--) {
    const parent = _setPathNodes[i];
    _setPathNodes[i] = null;
    const nextCh = parent.children.slice();
    nextCh[_setPathIdx[i]] = cur;
    cur = {
      tag: TAG_BRANCH,
      bitmap: parent.bitmap,
      children: nextCh,
      size: parent.size + deltaSize,
    };
  }
  return cur;
}

function trieDelete(root, key) {
  if (!root) return null;
  const h = hashOverlayKey(key);
  let depth = 0;
  let node = root;
  let shift = 0;
  let replacement = null;

  while (true) {
    if (node.tag === TAG_LEAF) {
      if (node.key !== key) {
        for (let ci = 0; ci < depth; ci++) _delPathNodes[ci] = null;
        return root;
      }
      replacement = null;
      break;
    }
    if (node.tag === TAG_COLLISION) {
      if (node.hash !== h) {
        for (let ci = 0; ci < depth; ci++) _delPathNodes[ci] = null;
        return root;
      }
      const entries = node.entries;
      let found = -1;
      for (let i = 0; i < entries.length; i++) {
        if (entries[i][0] === key) { found = i; break; }
      }
      if (found < 0) {
        for (let ci = 0; ci < depth; ci++) _delPathNodes[ci] = null;
        return root;
      }
      if (entries.length === 2) {
        const keep = entries[found === 0 ? 1 : 0];
        replacement = { tag: TAG_LEAF, hash: h, key: keep[0], val: keep[1] };
      } else {
        const next = new Array(entries.length - 1);
        for (let i = 0; i < found; i++) next[i] = entries[i];
        for (let i = found + 1; i < entries.length; i++) next[i - 1] = entries[i];
        replacement = { tag: TAG_COLLISION, hash: h, entries: next };
      }
      break;
    }
    const bit = 1 << ((h >>> shift) & 31);
    if ((node.bitmap & bit) === 0) {
      for (let ci = 0; ci < depth; ci++) _delPathNodes[ci] = null;
      return root;
    }
    const idx = bitIndex(node.bitmap, bit);
    _delPathNodes[depth] = node;
    _delPathBits[depth] = bit;
    _delPathIdx[depth] = idx;
    depth++;
    node = node.children[idx];
    shift += 5;
  }

  let cur = replacement;
  for (let i = depth - 1; i >= 0; i--) {
    const parent = _delPathNodes[i];
    _delPathNodes[i] = null;
    const bit = _delPathBits[i];
    const idx = _delPathIdx[i];
    const oldCh = parent.children;
    if (cur === null) {
      const nextBitmap = (parent.bitmap ^ bit) | 0;
      if (nextBitmap === 0) {
        cur = null;
      } else if (oldCh.length === 2) {
        const sole = oldCh[idx === 0 ? 1 : 0];
        if (sole.tag !== TAG_BRANCH) {
          cur = sole;
        } else {
          cur = { tag: TAG_BRANCH, bitmap: nextBitmap, children: [sole], size: parent.size - 1 };
        }
      } else {
        const len = oldCh.length;
        const nextCh = new Array(len - 1);
        for (let j = 0; j < idx; j++) nextCh[j] = oldCh[j];
        for (let j = idx + 1; j < len; j++) nextCh[j - 1] = oldCh[j];
        cur = { tag: TAG_BRANCH, bitmap: nextBitmap, children: nextCh, size: parent.size - 1 };
      }
    } else if (oldCh.length === 1 && cur.tag !== TAG_BRANCH) {
      // Canonical leaf/collision compression across single-child branch chains.
      continue;
    } else {
      const nextCh = oldCh.slice();
      nextCh[idx] = cur;
      cur = { tag: TAG_BRANCH, bitmap: parent.bitmap, children: nextCh, size: parent.size - 1 };
    }
  }
  return cur;
}

function trieSetMany(root, mapOrEntries) {
  let cur = root;
  if (!mapOrEntries) return cur;
  if (mapOrEntries instanceof Map) {
    for (const [k, v] of mapOrEntries) {
      cur = trieSet(cur, k, v);
    }
    return cur;
  }
  if (typeof mapOrEntries[Symbol.iterator] === 'function') {
    for (const entry of mapOrEntries) {
      cur = trieSet(cur, entry[0], entry[1]);
    }
    return cur;
  }
  const keys = Object.keys(mapOrEntries);
  for (let i = 0; i < keys.length; i++) {
    const k = keys[i];
    cur = trieSet(cur, k, mapOrEntries[k]);
  }
  return cur;
}

function collectSubtreeKeys(node, out) {
  if (!node) return;
  if (node.tag === TAG_LEAF) { out.add(node.key); return; }
  const base = _subTop;
  let top = base;
  _subStack[top++] = node;
  try {
    while (top > base) {
      const n = _subStack[--top];
      _subStack[top] = null;
      if (!n) continue;
      if (n.tag === TAG_LEAF) {
        out.add(n.key);
      } else if (n.tag === TAG_COLLISION) {
        const entries = n.entries;
        for (let i = 0; i < entries.length; i++) out.add(entries[i][0]);
      } else {
        const ch = n.children;
        for (let i = 0; i < ch.length; i++) _subStack[top++] = ch[i];
      }
    }
  } finally {
    for (let i = base; i < top; i++) _subStack[i] = null;
    _subTop = base;
  }
}

function trieDeltaKeys(rootA, rootB, out) {
  if (rootA === rootB) return;
  const base = _diffTop;
  let top = base;
  _diffStack[top++] = rootA;
  _diffStack[top++] = rootB;
  try {
    while (top > base) {
      const b = _diffStack[--top];
      _diffStack[top] = null;
      const a = _diffStack[--top];
      _diffStack[top] = null;
      if (a === b) continue;
      if (!a) { collectSubtreeKeys(b, out); continue; }
      if (!b) { collectSubtreeKeys(a, out); continue; }
      if (a.tag === TAG_BRANCH && b.tag === TAG_BRANCH) {
        const bmA = a.bitmap;
        const bmB = b.bitmap;
        const ca = a.children;
        const cb = b.children;
        if (bmA === bmB) {
          for (let i = 0; i < ca.length; i++) {
            const childA = ca[i];
            const childB = cb[i];
            if (childA === childB) continue;
            if (childA.tag === TAG_LEAF && childB.tag === TAG_LEAF) {
              if (childA.key === childB.key) {
                if (childA.val !== childB.val) out.add(childA.key);
              } else {
                out.add(childA.key);
                out.add(childB.key);
              }
            } else {
              _diffStack[top++] = childA;
              _diffStack[top++] = childB;
            }
          }
          continue;
        }
        let mask = (bmA | bmB) | 0;
        let ia = 0;
        let ib = 0;
        while (mask !== 0) {
          const bit = mask & -mask;
          mask ^= bit;
          const inA = (bmA & bit) !== 0;
          const inB = (bmB & bit) !== 0;
          const childA = inA ? ca[ia++] : null;
          const childB = inB ? cb[ib++] : null;
          if (childA === childB) continue;
          if (childA && childB && childA.tag === TAG_LEAF && childB.tag === TAG_LEAF) {
            if (childA.key === childB.key) {
              if (childA.val !== childB.val) out.add(childA.key);
            } else {
              out.add(childA.key);
              out.add(childB.key);
            }
          } else if (!childA && childB.tag === TAG_LEAF) {
            out.add(childB.key);
          } else if (!childB && childA.tag === TAG_LEAF) {
            out.add(childA.key);
          } else {
            _diffStack[top++] = childA;
            _diffStack[top++] = childB;
          }
        }
        continue;
      }
      if (a.tag === TAG_LEAF && b.tag === TAG_LEAF) {
        if (a.key === b.key) {
          if (a.val !== b.val) out.add(a.key);
        } else {
          out.add(a.key);
          out.add(b.key);
        }
        continue;
      }
      if (a.tag === TAG_LEAF && b.tag === TAG_BRANCH) {
        const aKey = a.key;
        const aVal = a.val;
        let matchedA = false;
        const subBase = _subTop;
        let subTop = subBase;
        _subStack[subTop++] = b;
        try {
          while (subTop > subBase) {
            const n = _subStack[--subTop];
            _subStack[subTop] = null;
            if (!n) continue;
            if (n.tag === TAG_LEAF) {
              if (n.key === aKey) {
                matchedA = true;
                if (aVal !== n.val) out.add(aKey);
              } else {
                out.add(n.key);
              }
            } else if (n.tag === TAG_COLLISION) {
              const entries = n.entries;
              for (let i = 0; i < entries.length; i++) {
                const ek = entries[i][0];
                if (ek === aKey) {
                  matchedA = true;
                  if (aVal !== entries[i][1]) out.add(aKey);
                } else {
                  out.add(ek);
                }
              }
            } else {
              const ch = n.children;
              for (let i = 0; i < ch.length; i++) _subStack[subTop++] = ch[i];
            }
          }
        } finally {
          for (let i = subBase; i < subTop; i++) _subStack[i] = null;
          _subTop = subBase;
        }
        if (!matchedA) out.add(aKey);
        continue;
      }
      if (b.tag === TAG_LEAF && a.tag === TAG_BRANCH) {
        const bKey = b.key;
        const bVal = b.val;
        let matchedB = false;
        const subBase = _subTop;
        let subTop = subBase;
        _subStack[subTop++] = a;
        try {
          while (subTop > subBase) {
            const n = _subStack[--subTop];
            _subStack[subTop] = null;
            if (!n) continue;
            if (n.tag === TAG_LEAF) {
              if (n.key === bKey) {
                matchedB = true;
                if (n.val !== bVal) out.add(bKey);
              } else {
                out.add(n.key);
              }
            } else if (n.tag === TAG_COLLISION) {
              const entries = n.entries;
              for (let i = 0; i < entries.length; i++) {
                const ek = entries[i][0];
                if (ek === bKey) {
                  matchedB = true;
                  if (entries[i][1] !== bVal) out.add(bKey);
                } else {
                  out.add(ek);
                }
              }
            } else {
              const ch = n.children;
              for (let i = 0; i < ch.length; i++) _subStack[subTop++] = ch[i];
            }
          }
        } finally {
          for (let i = subBase; i < subTop; i++) _subStack[i] = null;
          _subTop = subBase;
        }
        if (!matchedB) out.add(bKey);
        continue;
      }
      const cand = new Set();
      collectSubtreeKeys(a, cand);
      collectSubtreeKeys(b, cand);
      for (const k of cand) {
        if (trieGet(rootA, k) !== trieGet(rootB, k) || trieHas(rootA, k) !== trieHas(rootB, k)) {
          out.add(k);
        }
      }
    }
  } finally {
    for (let i = base; i < top; i++) _diffStack[i] = null;
    _diffTop = base;
  }
}

function visitSubtreeDiff(node, isRightOnly, visitor) {
  if (node.tag === TAG_LEAF) {
    return isRightOnly
      ? visitor(node.key, undefined, node.val) !== false
      : visitor(node.key, node.val, undefined) !== false;
  }
  const subBase = _subTop;
  let subTop = subBase;
  _subStack[subTop++] = node;
  try {
    while (subTop > subBase) {
      const n = _subStack[--subTop];
      _subStack[subTop] = null;
      if (!n) continue;
      if (n.tag === TAG_LEAF) {
        _subTop = subTop;
        if ((isRightOnly ? visitor(n.key, undefined, n.val) : visitor(n.key, n.val, undefined)) === false) {
          return false;
        }
      } else if (n.tag === TAG_COLLISION) {
        const entries = n.entries;
        _subTop = subTop;
        for (let i = 0; i < entries.length; i++) {
          if ((isRightOnly
            ? visitor(entries[i][0], undefined, entries[i][1])
            : visitor(entries[i][0], entries[i][1], undefined)) === false) {
            return false;
          }
        }
      } else {
        const ch = n.children;
        for (let i = 0; i < ch.length; i++) _subStack[subTop++] = ch[i];
      }
    }
    return true;
  } finally {
    for (let i = subBase; i < subTop; i++) _subStack[i] = null;
    _subTop = subBase;
  }
}

// trieForEachDiff(rootA, rootB, visitor) — visit every key where `rootA`
// and `rootB` differ (skipping shared subtrees in O(1)). Stops early as
// soon as `visitor(key, valA, valB)` returns `false`.
function trieForEachDiff(rootA, rootB, visitor) {
  if (rootA === rootB) return true;
  const base = _diffTop;
  let top = base;
  _diffStack[top++] = rootA;
  _diffStack[top++] = rootB;
  try {
    while (top > base) {
      const b = _diffStack[--top];
      _diffStack[top] = null;
      const a = _diffStack[--top];
      _diffStack[top] = null;
      if (a === b) continue;
      if (!a) {
        _diffTop = top;
        if (!visitSubtreeDiff(b, true, visitor)) return false;
        continue;
      }
      if (!b) {
        _diffTop = top;
        if (!visitSubtreeDiff(a, false, visitor)) return false;
        continue;
      }
      if (a.tag === TAG_BRANCH && b.tag === TAG_BRANCH) {
        const bmA = a.bitmap;
        const bmB = b.bitmap;
        const ca = a.children;
        const cb = b.children;
        if (bmA === bmB) {
          for (let i = 0; i < ca.length; i++) {
            const childA = ca[i];
            const childB = cb[i];
            if (childA === childB) continue;
            if (childA.tag === TAG_LEAF && childB.tag === TAG_LEAF) {
              if (childA.key === childB.key) {
                if (childA.val !== childB.val) {
                  _diffTop = top;
                  if (visitor(childA.key, childA.val, childB.val) === false) return false;
                }
              } else {
                _diffTop = top;
                if (visitor(childA.key, childA.val, undefined) === false) return false;
                if (visitor(childB.key, undefined, childB.val) === false) return false;
              }
            } else {
              _diffStack[top++] = childA;
              _diffStack[top++] = childB;
            }
          }
          continue;
        }
        let mask = (bmA | bmB) | 0;
        let ia = 0;
        let ib = 0;
        while (mask !== 0) {
          const bit = mask & -mask;
          mask ^= bit;
          const inA = (bmA & bit) !== 0;
          const inB = (bmB & bit) !== 0;
          const childA = inA ? ca[ia++] : null;
          const childB = inB ? cb[ib++] : null;
          if (childA === childB) continue;
          if (childA && childB && childA.tag === TAG_LEAF && childB.tag === TAG_LEAF) {
            if (childA.key === childB.key) {
              if (childA.val !== childB.val) {
                _diffTop = top;
                if (visitor(childA.key, childA.val, childB.val) === false) return false;
              }
            } else {
              _diffTop = top;
              if (visitor(childA.key, childA.val, undefined) === false) return false;
              if (visitor(childB.key, undefined, childB.val) === false) return false;
            }
          } else if (!childA && childB.tag === TAG_LEAF) {
            _diffTop = top;
            if (visitor(childB.key, undefined, childB.val) === false) return false;
          } else if (!childB && childA.tag === TAG_LEAF) {
            _diffTop = top;
            if (visitor(childA.key, childA.val, undefined) === false) return false;
          } else {
            _diffStack[top++] = childA;
            _diffStack[top++] = childB;
          }
        }
        continue;
      }
      if (a.tag === TAG_LEAF && b.tag === TAG_LEAF) {
        _diffTop = top;
        if (a.key === b.key) {
          if (a.val !== b.val && visitor(a.key, a.val, b.val) === false) return false;
        } else {
          if (visitor(a.key, a.val, undefined) === false) return false;
          if (visitor(b.key, undefined, b.val) === false) return false;
        }
        continue;
      }
      if (a.tag === TAG_LEAF && b.tag === TAG_BRANCH) {
        _diffTop = top;
        const aKey = a.key;
        const aVal = a.val;
        let matchedA = false;
        const subBase = _subTop;
        let subTop = subBase;
        _subStack[subTop++] = b;
        try {
          while (subTop > subBase) {
            const n = _subStack[--subTop];
            _subStack[subTop] = null;
            if (!n) continue;
            if (n.tag === TAG_LEAF) {
              _subTop = subTop;
              if (n.key === aKey) {
                matchedA = true;
                if (aVal !== n.val && visitor(aKey, aVal, n.val) === false) return false;
              } else {
                if (visitor(n.key, undefined, n.val) === false) return false;
              }
            } else if (n.tag === TAG_COLLISION) {
              _subTop = subTop;
              const entries = n.entries;
              for (let i = 0; i < entries.length; i++) {
                const ek = entries[i][0];
                const ev = entries[i][1];
                if (ek === aKey) {
                  matchedA = true;
                  if (aVal !== ev && visitor(aKey, aVal, ev) === false) return false;
                } else {
                  if (visitor(ek, undefined, ev) === false) return false;
                }
              }
            } else {
              const ch = n.children;
              for (let i = 0; i < ch.length; i++) _subStack[subTop++] = ch[i];
            }
          }
        } finally {
          for (let i = subBase; i < subTop; i++) _subStack[i] = null;
          _subTop = subBase;
        }
        if (!matchedA && visitor(aKey, aVal, undefined) === false) return false;
        continue;
      }
      if (b.tag === TAG_LEAF && a.tag === TAG_BRANCH) {
        _diffTop = top;
        const bKey = b.key;
        const bVal = b.val;
        let matchedB = false;
        const subBase = _subTop;
        let subTop = subBase;
        _subStack[subTop++] = a;
        try {
          while (subTop > subBase) {
            const n = _subStack[--subTop];
            _subStack[subTop] = null;
            if (!n) continue;
            if (n.tag === TAG_LEAF) {
              _subTop = subTop;
              if (n.key === bKey) {
                matchedB = true;
                if (n.val !== bVal && visitor(bKey, n.val, bVal) === false) return false;
              } else {
                if (visitor(n.key, n.val, undefined) === false) return false;
              }
            } else if (n.tag === TAG_COLLISION) {
              _subTop = subTop;
              const entries = n.entries;
              for (let i = 0; i < entries.length; i++) {
                const ek = entries[i][0];
                const ev = entries[i][1];
                if (ek === bKey) {
                  matchedB = true;
                  if (ev !== bVal && visitor(bKey, ev, bVal) === false) return false;
                } else {
                  if (visitor(ek, ev, undefined) === false) return false;
                }
              }
            } else {
              const ch = n.children;
              for (let i = 0; i < ch.length; i++) _subStack[subTop++] = ch[i];
            }
          }
        } finally {
          for (let i = subBase; i < subTop; i++) _subStack[i] = null;
          _subTop = subBase;
        }
        if (!matchedB && visitor(bKey, undefined, bVal) === false) return false;
        continue;
      }
      // Mixed collision vs branch/collision: collect keys of both subtrees and
      // compare exact values in both roots.
      _diffTop = top;
      const keys = new Set();
      collectSubtreeKeys(a, keys);
      collectSubtreeKeys(b, keys);
      for (const k of keys) {
        const va = trieGet(rootA, k);
        const vb = trieGet(rootB, k);
        if (va !== vb && visitor(k, va, vb) === false) return false;
      }
    }
    return true;
  } finally {
    for (let i = base; i < top; i++) _diffStack[i] = null;
    _diffTop = base;
  }
}

// Look up `key` (with precomputed 32-bit FNV-1a hash `h`) starting at subtrie
// `node` located at bit depth `shift` in O(log_32 N) with zero string hashing.
function trieGetFromNode(node, key, h, shift) {
  let cur = node;
  let sh = shift;
  while (cur) {
    if (cur.tag === TAG_LEAF) return cur.key === key ? cur.val : undefined;
    if (cur.tag === TAG_COLLISION) {
      const entries = cur.entries;
      for (let i = 0; i < entries.length; i++) {
        if (entries[i][0] === key) return entries[i][1];
      }
      return undefined;
    }
    const bit = 1 << ((h >>> sh) & 31);
    if ((cur.bitmap & bit) === 0) return undefined;
    cur = cur.children[bitIndex(cur.bitmap, bit)];
    sh += 5;
  }
  return undefined;
}

// trieForEachLeftDiff(rootA, rootB, visitor) — asymmetric HAMT diff visiting
// ONLY keys present in `rootA` whose value differs from `rootB` (`valA !== valB`,
// where `valB` may be `undefined`). Skips every `rootB`-only subtree in O(1)
// via `bmA` bitmask iteration and resolves `LEAF vs BRANCH` via a single
// O(log_32 N) `trieGetFromNode` without walking `rootB`.
function trieForEachLeftDiff(rootA, rootB, visitor) {
  if (!rootA || rootA === rootB) return true;
  if (!rootB) return visitSubtreeDiff(rootA, false, visitor);
  if (rootA.tag === TAG_LEAF) {
    const vb = trieGetFromNode(rootB, rootA.key, rootA.hash, 0);
    return rootA.val === vb || visitor(rootA.key, rootA.val, vb) !== false;
  }
  const base = _diffTop;
  let top = base;
  if (rootA.tag === TAG_BRANCH && rootB.tag === TAG_BRANCH && rootA.bitmap === rootB.bitmap) {
    const ca = rootA.children;
    const cb = rootB.children;
    for (let i = 0; i < ca.length; i++) {
      const childA = ca[i];
      const childB = cb[i];
      if (childA === childB) continue;
      if (childA.tag === TAG_LEAF) {
        if (childB.tag === TAG_LEAF) {
          if (childA.key === childB.key) {
            if (childA.val !== childB.val && visitor(childA.key, childA.val, childB.val) === false) return false;
          } else {
            if (visitor(childA.key, childA.val, undefined) === false) return false;
          }
        } else {
          const vb = trieGetFromNode(childB, childA.key, childA.hash, 5);
          if (childA.val !== vb && visitor(childA.key, childA.val, vb) === false) return false;
        }
      } else {
        for (let j = i; j < ca.length; j++) {
          const ja = ca[j];
          const jb = cb[j];
          if (ja !== jb) {
            _diffStack[top++] = ja;
            _diffStack[top++] = jb;
            _diffStack[top++] = 5;
          }
        }
        break;
      }
    }
    if (top === base) return true;
  } else {
    _diffStack[top++] = rootA;
    _diffStack[top++] = rootB;
    _diffStack[top++] = 0;
  }
  try {
    while (top > base) {
      const shift = _diffStack[--top];
      _diffStack[top] = null;
      const b = _diffStack[--top];
      _diffStack[top] = null;
      const a = _diffStack[--top];
      _diffStack[top] = null;
      if (!a || a === b) continue;
      if (!b) {
        _diffTop = top;
        if (!visitSubtreeDiff(a, false, visitor)) return false;
        continue;
      }
      if (a.tag === TAG_BRANCH && b.tag === TAG_BRANCH) {
        const bmA = a.bitmap;
        const bmB = b.bitmap;
        const ca = a.children;
        const cb = b.children;
        const nextShift = shift + 5;
        if (bmA === bmB) {
          for (let i = 0; i < ca.length; i++) {
            const childA = ca[i];
            const childB = cb[i];
            if (childA === childB) continue;
            if (childA.tag === TAG_LEAF) {
              if (childB.tag === TAG_LEAF) {
                if (childA.key === childB.key) {
                  if (childA.val !== childB.val) {
                    _diffTop = top;
                    if (visitor(childA.key, childA.val, childB.val) === false) return false;
                  }
                } else {
                  _diffTop = top;
                  if (visitor(childA.key, childA.val, undefined) === false) return false;
                }
              } else {
                const vb = trieGetFromNode(childB, childA.key, childA.hash, nextShift);
                if (childA.val !== vb) {
                  _diffTop = top;
                  if (visitor(childA.key, childA.val, vb) === false) return false;
                }
              }
            } else {
              _diffStack[top++] = childA;
              _diffStack[top++] = childB;
              _diffStack[top++] = nextShift;
            }
          }
          continue;
        }
        let mask = bmA | 0;
        let ia = 0;
        while (mask !== 0) {
          const bit = mask & -mask;
          mask ^= bit;
          const childA = ca[ia++];
          if ((bmB & bit) === 0) {
            if (childA.tag === TAG_LEAF) {
              _diffTop = top;
              if (visitor(childA.key, childA.val, undefined) === false) return false;
            } else {
              _diffTop = top;
              if (!visitSubtreeDiff(childA, false, visitor)) return false;
            }
            continue;
          }
          const childB = cb[bitIndex(bmB, bit)];
          if (childA === childB) continue;
          if (childA.tag === TAG_LEAF) {
            if (childB.tag === TAG_LEAF) {
              if (childA.key === childB.key) {
                if (childA.val !== childB.val) {
                  _diffTop = top;
                  if (visitor(childA.key, childA.val, childB.val) === false) return false;
                }
              } else {
                _diffTop = top;
                if (visitor(childA.key, childA.val, undefined) === false) return false;
              }
            } else {
              const vb = trieGetFromNode(childB, childA.key, childA.hash, nextShift);
              if (childA.val !== vb) {
                _diffTop = top;
                if (visitor(childA.key, childA.val, vb) === false) return false;
              }
            }
          } else {
            _diffStack[top++] = childA;
            _diffStack[top++] = childB;
            _diffStack[top++] = nextShift;
          }
        }
        continue;
      }
      if (a.tag === TAG_LEAF) {
        const vb = trieGetFromNode(b, a.key, a.hash, shift);
        if (a.val !== vb) {
          _diffTop = top;
          if (visitor(a.key, a.val, vb) === false) return false;
        }
        continue;
      }
      if (a.tag === TAG_BRANCH && b.tag === TAG_LEAF) {
        _diffTop = top;
        const bKey = b.key;
        const bVal = b.val;
        const subBase = _subTop;
        let subTop = subBase;
        _subStack[subTop++] = a;
        try {
          while (subTop > subBase) {
            const n = _subStack[--subTop];
            _subStack[subTop] = null;
            if (!n) continue;
            if (n.tag === TAG_LEAF) {
              _subTop = subTop;
              if (n.key === bKey) {
                if (n.val !== bVal && visitor(bKey, n.val, bVal) === false) return false;
              } else {
                if (visitor(n.key, n.val, undefined) === false) return false;
              }
            } else if (n.tag === TAG_COLLISION) {
              _subTop = subTop;
              const entries = n.entries;
              for (let i = 0; i < entries.length; i++) {
                const ek = entries[i][0];
                const ev = entries[i][1];
                if (ek === bKey) {
                  if (ev !== bVal && visitor(bKey, ev, bVal) === false) return false;
                } else {
                  if (visitor(ek, ev, undefined) === false) return false;
                }
              }
            } else {
              const ch = n.children;
              for (let i = 0; i < ch.length; i++) _subStack[subTop++] = ch[i];
            }
          }
        } finally {
          for (let i = subBase; i < subTop; i++) _subStack[i] = null;
          _subTop = subBase;
        }
        continue;
      }
      // Collision node on either side: collect only keys present in `a`.
      _diffTop = top;
      const keys = new Set();
      collectSubtreeKeys(a, keys);
      for (const k of keys) {
        const va = trieGet(rootA, k);
        const vb = trieGet(rootB, k);
        if (va !== vb && visitor(k, va, vb) === false) return false;
      }
    }
    return true;
  } finally {
    for (let i = base; i < top; i++) _diffStack[i] = null;
    _diffTop = base;
  }
}

function trieEqual(rootA, rootB, valEq) {
  if (rootA === rootB) return true;
  if (nodeSize(rootA) !== nodeSize(rootB)) return false;
  const eq = valEq || null;
  return trieForEachDiff(rootA, rootB, (k, va, vb) => {
    if (va === undefined || vb === undefined) return false;
    return eq ? !!eq(va, vb) : va === vb;
  });
}

function trieForEach(root, fn) {
  if (!root) return;
  if (root.tag === TAG_LEAF) { fn(root.val, root.key); return; }
  const base = _subTop;
  let top = base;
  _subStack[top++] = root;
  try {
    while (top > base) {
      const n = _subStack[--top];
      _subStack[top] = null;
      if (!n) continue;
      if (n.tag === TAG_LEAF) {
        _subTop = top;
        fn(n.val, n.key);
      } else if (n.tag === TAG_COLLISION) {
        _subTop = top;
        const entries = n.entries;
        for (let i = 0; i < entries.length; i++) fn(entries[i][1], entries[i][0]);
      } else {
        const ch = n.children;
        for (let i = ch.length - 1; i >= 0; i--) _subStack[top++] = ch[i];
      }
    }
  } finally {
    for (let i = base; i < top; i++) _subStack[i] = null;
    _subTop = base;
  }
}

function trieSome(root, pred) {
  if (!root) return false;
  if (root.tag === TAG_LEAF) return !!pred(root.key, root.val);
  const base = _subTop;
  let top = base;
  _subStack[top++] = root;
  try {
    while (top > base) {
      const n = _subStack[--top];
      _subStack[top] = null;
      if (!n) continue;
      if (n.tag === TAG_LEAF) {
        _subTop = top;
        if (pred(n.key, n.val)) return true;
      } else if (n.tag === TAG_COLLISION) {
        _subTop = top;
        const entries = n.entries;
        for (let i = 0; i < entries.length; i++) {
          if (pred(entries[i][0], entries[i][1])) return true;
        }
      } else {
        const ch = n.children;
        for (let i = ch.length - 1; i >= 0; i--) _subStack[top++] = ch[i];
      }
    }
    return false;
  } finally {
    for (let i = base; i < top; i++) _subStack[i] = null;
    _subTop = base;
  }
}

function* trieEntries(root) {
  if (!root) return;
  const stack = [root];
  while (stack.length > 0) {
    const n = stack.pop();
    if (!n) continue;
    if (n.tag === TAG_LEAF) {
      yield [n.key, n.val];
    } else if (n.tag === TAG_COLLISION) {
      const entries = n.entries;
      for (let i = 0; i < entries.length; i++) yield entries[i];
    } else {
      const ch = n.children;
      for (let i = ch.length - 1; i >= 0; i--) stack.push(ch[i]);
    }
  }
}

// --- Overlay facade over persistent HAMT trie ---

class Overlay {
  constructor(own, parent, trie, mutable, readLog) {
    this.own = own;
    this.parent = parent;
    this._trie = trie;
    this._ver = 0;
    this._mutable = mutable;
    this._readLog = readLog;
  }
}

const EMPTY_FROZEN_OVERLAY = new Overlay(null, null, null, false, undefined);

function makeFrozenOverlay(trie, readLog) {
  if (!trie && readLog === undefined) return EMPTY_FROZEN_OVERLAY;
  return new Overlay(null, null, trie || null, false, readLog);
}

function overlayWithReadLog(overlay, readLog) {
  return makeFrozenOverlay(overlayToTrie(overlay), readLog);
}

function overlayWithoutReadLog(overlay) {
  if (!overlay) return EMPTY_FROZEN_OVERLAY;
  if (overlay._readLog === undefined) return freezeOverlay(overlay);
  return makeFrozenOverlay(overlayToTrie(overlay), undefined);
}

function overlayToTrie(overlay) {
  if (!overlay) return null;
  const own = overlay.own;
  if (!own || own.size === 0) return overlay._trie;
  return trieSetMany(overlay._trie, own);
}

function overlayTrieOrNull(overlay) {
  if (!overlay) return null;
  const own = overlay.own;
  return (!own || own.size === 0) ? (overlay._trie || null) : null;
}

function freezeOverlay(overlay) {
  if (!overlay) return EMPTY_FROZEN_OVERLAY;
  const own = overlay.own;
  if (!overlay._mutable && (!own || own.size === 0)) {
    return overlay;
  }
  if (overlay._mutable && (!own || own.size === 0) && overlay.parent && overlay.parent._readLog === overlay._readLog) {
    return overlay.parent;
  }
  return makeFrozenOverlay(overlayToTrie(overlay), overlay._readLog);
}

function createEmptyOverlay() {
  return EMPTY_FROZEN_OVERLAY;
}

function overlayChild(parent) {
  const frozen = freezeOverlay(parent);
  return new Overlay(null, frozen, frozen._trie, true, frozen._readLog);
}

function flushMutableOverlayInPlace(overlay) {
  if (!overlay) return EMPTY_FROZEN_OVERLAY;
  const own = overlay.own;
  if (overlay._mutable && own && own.size > 0) {
    overlay._trie = trieSetMany(overlay._trie, own);
    own.clear();
    overlay.parent = makeFrozenOverlay(overlay._trie, overlay._readLog);
  }
  return overlay._mutable
    ? (overlay.parent || makeFrozenOverlay(overlay._trie, overlay._readLog))
    : freezeOverlay(overlay);
}

function overlaySet(overlay, key, value) {
  const baseTrie = overlayToTrie(overlay);
  const nextTrie = trieSet(baseTrie, key, value);
  if (overlay && !overlay._mutable &&
      (!overlay.own || overlay.own.size === 0) && nextTrie === baseTrie) {
    return overlay;
  }
  return makeFrozenOverlay(nextTrie, overlay ? overlay._readLog : undefined);
}

function overlayDelete(overlay, key) {
  if (!overlay) return EMPTY_FROZEN_OVERLAY;
  if (overlay._readLog !== undefined) noteFieldWritePoison(overlay, key, null);
  const baseTrie = overlayToTrie(overlay);
  const nextTrie = trieDelete(baseTrie, key);
  if (!overlay._mutable &&
      (!overlay.own || overlay.own.size === 0) && nextTrie === baseTrie) {
    return overlay;
  }
  return makeFrozenOverlay(nextTrie, overlay._readLog);
}

function overlayMergeMap(overlay, map) {
  if (!map || (map instanceof Map && map.size === 0)) return freezeOverlay(overlay);
  const baseTrie = overlayToTrie(overlay);
  const nextTrie = trieSetMany(baseTrie, map);
  if (overlay && !overlay._mutable &&
      (!overlay.own || overlay.own.size === 0) && nextTrie === baseTrie) {
    return overlay;
  }
  return makeFrozenOverlay(nextTrie, overlay ? overlay._readLog : undefined);
}

function overlayFromMap(map) {
  return overlayMergeMap(EMPTY_FROZEN_OVERLAY, map);
}

// Prune an overlay to retain only keys present in `keepSet`.
// Preserves structural HAMT sharing by patching `templateOverlay` (guaranteed
// to hold only keys in `keepSet`) via lockstep diff when supplied, deleting
// individual dead keys in a single transient batch when dead keys are fewer
// than kept keys, or rebuilding directly from `keepSet`. Returns the frozen
// overlay unchanged when no dead keys are present.
function overlayPruneKeys(overlay, keepSet, templateOverlay, keepHashed) {
  if (!overlay || !keepSet) return overlay;
  const t = overlayToTrie(overlay);
  if (!t) return overlay;
  const curSize = trieSize(t);
  if (curSize === 0) return overlay;
  const keepSize = keepHashed ? keepHashed.keys.length : keepSet.size;
  if (keepSize === 0) {
    return overlay._readLog !== undefined
      ? makeFrozenOverlay(null, overlay._readLog)
      : EMPTY_FROZEN_OVERLAY;
  }
  if (templateOverlay && overlayToTrie(templateOverlay) === t && templateOverlay._readLog === overlay._readLog) {
    return templateOverlay;
  }
  const patchFromTemplate = () => {
    const baseT = overlayToTrie(templateOverlay);
    let next = baseT;
    const pair = _pruneDiffPair;
    if (keepHashed) {
      const keys = keepHashed.keys;
      const hashes = keepHashed.hashes;
      for (let i = 0; i < keys.length; i++) {
        const k = keys[i];
        const h = hashes[i];
        if (!trieGetDiffPairHashed(t, baseT, k, h, pair)) continue;
        const v = pair[0];
        next = (v === undefined && !trieHasHashed(t, k, h))
          ? trieDelete(next, k)
          : trieSet(next, k, v);
      }
    } else {
      for (const k of keepSet) {
        const h = hashOverlayKey(k);
        if (!trieGetDiffPairHashed(t, baseT, k, h, pair)) continue;
        const v = pair[0];
        next = (v === undefined && !trieHasHashed(t, k, h))
          ? trieDelete(next, k)
          : trieSet(next, k, v);
      }
    }
    pair[0] = undefined;
    pair[1] = undefined;
    if (next === baseT && templateOverlay._readLog === overlay._readLog) {
      return templateOverlay;
    }
    return makeFrozenOverlay(next, overlay._readLog);
  };
  if (curSize > keepSize * 2) {
    if (templateOverlay) return patchFromTemplate();
    let next = null;
    if (keepHashed) {
      const keys = keepHashed.keys;
      const hashes = keepHashed.hashes;
      for (let i = 0; i < keys.length; i++) {
        const k = keys[i];
        const h = hashes[i];
        const v = trieGetHashed(t, k, h);
        if (v !== undefined) next = trieSet(next, k, v);
      }
    } else {
      for (const k of keepSet) {
        const h = hashOverlayKey(k);
        const v = trieGetHashed(t, k, h);
        if (v !== undefined) next = trieSet(next, k, v);
      }
    }
    if (!next) {
      return overlay._readLog !== undefined
        ? makeFrozenOverlay(null, overlay._readLog)
        : EMPTY_FROZEN_OVERLAY;
    }
    return makeFrozenOverlay(next, overlay._readLog);
  }
  let deadKeys = null;
  trieForEach(t, (_v, k) => {
    if (!keepSet.has(k)) {
      if (!deadKeys) deadKeys = [];
      deadKeys.push(k);
    }
  });
  if (!deadKeys) return freezeOverlay(overlay);
  if (deadKeys.length === curSize) {
    return overlay._readLog !== undefined
      ? makeFrozenOverlay(null, overlay._readLog)
      : EMPTY_FROZEN_OVERLAY;
  }
  const keptCount = curSize - deadKeys.length;
  if (deadKeys.length < keptCount) {
    let next = t;
    for (let i = 0; i < deadKeys.length; i++) next = trieDelete(next, deadKeys[i]);
    return makeFrozenOverlay(next, overlay._readLog);
  }
  if (templateOverlay) return patchFromTemplate();
  let next = null;
  trieForEach(t, (v, k) => {
    if (keepSet.has(k)) next = trieSet(next, k, v);
  });
  return makeFrozenOverlay(next, overlay._readLog);
}

function overlayGetRaw(overlay, key) {
  if (!overlay) return undefined;
  const own = overlay.own;
  if (own !== null && own.size > 0) {
    const v = own.get(key);
    if (v !== undefined || own.has(key)) return v;
  }
  return trieGet(overlay._trie, key);
}

const AUX_META_DOM_SUBTREE = 1;
const AUX_META_HAS_NON_WRITABLE = 2;
const AUX_META_IS_SUMMARY = 4;
const AUX_META_ARRAY_ANY = 8;
const AUX_META_LENGTH_SHRUNK = 16;
const AUX_META_ALL = 31;

function createReadLog() {
  const rl = new Set();
  rl._full = new Set();
  rl._fields = new Map();
  rl._auxMeta = new Map();
  rl._uwQueries = null;
  rl._uwQueryKeys = null;
  rl._uwWrites = null;
  rl._arrPushWrites = null;
  rl._recencyJoinWrites = null;
  rl._freshAllocs = null;
  rl._freshMrabAllocs = null;
  return rl;
}

function noteAuxMetaRead(overlay, key, bits) {
  if (!overlay || overlay._readLog === undefined || !bits) return;
  const rl = overlay._readLog;
  if (!rl._auxMeta) return;
  const prev = rl._auxMeta.get(key) || 0;
  if ((prev | bits) !== prev) rl._auxMeta.set(key, prev | bits);
}

function noteUntrackedWriteQuery(overlay, query) {
  if (!overlay || overlay._readLog === undefined) return;
  const rl = overlay._readLog;
  rl.add('dom:__untracked_writes__');
  if (rl._full && rl._full.has('dom:__untracked_writes__')) return;
  if (!rl._uwQueries) {
    rl._uwQueries = [];
    rl._uwQueryKeys = new Set();
  }
  const dk = query && query.dedupKey;
  if (dk) {
    if (rl._uwQueryKeys.has(dk)) return;
    rl._uwQueryKeys.add(dk);
  }
  rl._uwQueries.push(query);
}

function noteUntrackedWriteDelta(overlay, bucketKey, val, keyMeta, joinFn, typeDB) {
  if (!overlay || overlay._readLog === undefined) return;
  const rl = overlay._readLog;
  if (!rl._uwWrites) rl._uwWrites = new Map();
  const prev = rl._uwWrites.get(bucketKey);
  if (!prev) {
    rl._uwWrites.set(bucketKey, { val, keyMeta });
  } else {
    const nextV = prev.val === val ? prev.val : joinFn(prev.val, val, typeDB);
    const nextK = prev.keyMeta === keyMeta
      ? prev.keyMeta
      : (prev.keyMeta && keyMeta ? joinFn(prev.keyMeta, keyMeta, typeDB) : (prev.keyMeta || keyMeta));
    if (nextV !== prev.val || nextK !== prev.keyMeta) {
      rl._uwWrites.set(bucketKey, { val: nextV, keyMeta: nextK });
    }
  }
}

function noteArrayPushWrite(overlay, objId, oldLo, pushedVal, joinFn, typeDB) {
  if (!overlay || overlay._readLog === undefined || !objId || !pushedVal) return;
  const rl = overlay._readLog;
  if (!rl._arrPushWrites) rl._arrPushWrites = new Map();
  const prev = rl._arrPushWrites.get(objId);
  if (!prev) {
    rl._arrPushWrites.set(objId, { oldLo, pushedVal });
  } else {
    const nextLo = oldLo < prev.oldLo ? oldLo : prev.oldLo;
    const nextV = prev.pushedVal === pushedVal ? prev.pushedVal : joinFn(prev.pushedVal, pushedVal, typeDB);
    if (nextLo !== prev.oldLo || nextV !== prev.pushedVal) {
      rl._arrPushWrites.set(objId, { oldLo: nextLo, pushedVal: nextV });
    }
  }
}

function noteFieldWrite(overlay, objId, fieldKey, val, joinFn, typeDB) {
  if (!overlay || overlay._readLog === undefined || !objId || typeof fieldKey !== 'string' || !val) return;
  const rl = overlay._readLog;
  if (rl._recencyJoinWrites && rl._recencyJoinWrites.has(objId)) {
    rl._recencyJoinWrites.delete(objId);
    rl.add(objId);
    if (rl._full) rl._full.add(objId);
  }
  if (!rl._fieldWrites) rl._fieldWrites = new Map();
  let fm = rl._fieldWrites.get(objId);
  if (!fm) {
    fm = new Map();
    rl._fieldWrites.set(objId, fm);
    fm.set(fieldKey, val);
    return;
  }
  const prev = fm.get(fieldKey);
  if (prev === undefined) {
    fm.set(fieldKey, val);
  } else if (prev !== val) {
    fm.set(fieldKey, joinFn(prev, val, typeDB));
  }
}

function noteFieldWritePoison(overlay, objId, fieldKey, keepRecencyJoin) {
  if (!overlay || overlay._readLog === undefined || !objId) return;
  const rl = overlay._readLog;
  if (!keepRecencyJoin && rl._recencyJoinWrites && rl._recencyJoinWrites.has(objId)) {
    rl._recencyJoinWrites.delete(objId);
    rl.add(objId);
    if (rl._full) rl._full.add(objId);
  }
  if (!rl._fieldWritePoison) rl._fieldWritePoison = new Set();
  rl._fieldWritePoison.add(typeof fieldKey === 'string' ? (objId + '\x00' + fieldKey) : objId);
}

function noteFreshAllocBeforeRead(overlay, key, mrabAllocFnId) {
  if (!overlay || overlay._readLog === undefined || !key) return;
  const rl = overlay._readLog;
  if (rl.has(key)) return;
  if (!rl._freshAllocs) rl._freshAllocs = new Set();
  rl._freshAllocs.add(key);
  if (mrabAllocFnId) {
    if (!rl._freshMrabAllocs) rl._freshMrabAllocs = new Map();
    if (!rl._freshMrabAllocs.has(key)) rl._freshMrabAllocs.set(key, mrabAllocFnId);
  }
}

function overlayMarkFullRead(overlay, key) {
  if (!overlay || overlay._readLog === undefined) return;
  const rl = overlay._readLog;
  rl.add(key);
  if (rl._full) rl._full.add(key);
}

function overlayGetField(overlay, key, propName) {
  if (!overlay) return undefined;
  if (overlay._readLog !== undefined) {
    const rl = overlay._readLog;
    rl.add(key);
    if (rl._full) {
      if (typeof propName !== 'string' || propName.length === 0) {
        rl._full.add(key);
      } else if (!rl._full.has(key)) {
        let fset = rl._fields.get(key);
        if (!fset) {
          fset = new Set();
          rl._fields.set(key, fset);
        }
        fset.add(propName);
      }
    }
  }
  const own = overlay.own;
  if (own !== null && own.size > 0) {
    const v = own.get(key);
    if (v !== undefined || own.has(key)) return v;
  }
  return trieGet(overlay._trie, key);
}

function overlayGetStruct(overlay, key) {
  if (!overlay) return undefined;
  if (overlay._readLog !== undefined) {
    const rl = overlay._readLog;
    rl.add(key);
    if (rl._full && !rl._full.has(key) && !rl._fields.has(key)) {
      rl._fields.set(key, new Set());
    }
  }
  const own = overlay.own;
  if (own !== null && own.size > 0) {
    const v = own.get(key);
    if (v !== undefined || own.has(key)) return v;
  }
  return trieGet(overlay._trie, key);
}

function overlayGet(overlay, key) {
  if (!overlay) return undefined;
  if (overlay._readLog !== undefined) {
    overlay._readLog.add(key);
    if (overlay._readLog._full) overlay._readLog._full.add(key);
  }
  const own = overlay.own;
  if (own !== null && own.size > 0) {
    const v = own.get(key);
    if (v !== undefined || own.has(key)) return v;
  }
  return trieGet(overlay._trie, key);
}

function overlayHas(overlay, key) {
  if (!overlay) return false;
  if (overlay._readLog !== undefined) {
    overlay._readLog.add(key);
    if (overlay._readLog._full) overlay._readLog._full.add(key);
  }
  const own = overlay.own;
  if (own !== null && own.size > 0 && own.has(key)) return true;
  return trieHas(overlay._trie, key);
}

// Iterate every key->value pair in an overlay, yielding the topmost write
// for each key (skipping shadowed entries).
function* overlayEntries(overlay) {
  if (!overlay) return;
  if (overlay._readLog !== undefined) overlay._readLog._fullScan = true;
  const own = overlay.own;
  if (own === null || own.size === 0) {
    yield* trieEntries(overlay._trie);
    return;
  }
  for (const [k, v] of own) {
    yield [k, v];
  }
  for (const entry of trieEntries(overlay._trie)) {
    if (!own.has(entry[0])) yield entry;
  }
}

function overlayKeys(overlay) {
  const out = [];
  overlayForEach(overlay, (_v, k) => out.push(k));
  return out;
}

function overlayForEach(overlay, fn) {
  if (!overlay) return;
  if (overlay._readLog !== undefined) overlay._readLog._fullScan = true;
  const own = overlay.own;
  if (own === null || own.size === 0) {
    trieForEach(overlay._trie, (v, k) => fn(v, k, overlay));
    return;
  }
  for (const [k, v] of own) fn(v, k, overlay);
  trieForEach(overlay._trie, (v, k) => {
    if (!own.has(k)) fn(v, k, overlay);
  });
}

function overlaySome(overlay, pred) {
  if (!overlay) return false;
  if (overlay._readLog !== undefined) overlay._readLog._fullScan = true;
  const own = overlay.own;
  if (own === null || own.size === 0) {
    return trieSome(overlay._trie, pred);
  }
  for (const [k, v] of own) {
    if (pred(k, v)) return true;
  }
  return trieSome(overlay._trie, (k, v) => !own.has(k) && pred(k, v));
}

function overlaySize(overlay) {
  if (!overlay) return 0;
  if (overlay._readLog !== undefined) overlay._readLog._fullScan = true;
  const base = trieSize(overlay._trie);
  const own = overlay.own;
  if (own === null || own.size === 0) return base;
  let added = 0;
  for (const k of own.keys()) {
    if (!trieHas(overlay._trie, k)) added++;
  }
  return base + added;
}

// Collapse an overlay into a single flat Map.
function overlayFlatten(overlay) {
  const out = new Map();
  overlayForEach(overlay, (v, k) => out.set(k, v));
  return out;
}

function overlayEqual(a, b, valEq) {
  if (a === b) return true;
  return trieEqual(overlayToTrie(a), overlayToTrie(b), valEq);
}

// Compute the set of keys that may differ between overlays `a` and `b`.
// Structural sharing in the persistent 32-way HAMT skips every unchanged
// subtree in O(1), so comparing two large states that differ on K keys
// takes O(K * log_32 N) time.
function overlaysDelta(a, b) {
  if (a === b) return { shared: a, keys: EMPTY_KEY_SET };
  const ta = overlayToTrie(a);
  const tb = overlayToTrie(b);
  if (ta === tb) return { shared: a, keys: EMPTY_KEY_SET };
  const keys = new Set();
  trieDeltaKeys(ta, tb, keys);
  return { shared: null, keys };
}

// WeakMap-cached subtree summary: returns true iff at least one leaf in
// immutable HAMT node `root` satisfies `valPredicate(leaf.val)`. Strictly
// iterative with short-circuiting on the first matching child.
function trieNodeHasMatch(root, valPredicate, nodeCache) {
  if (!root) return false;
  const cached = nodeCache.get(root);
  if (cached !== undefined) return cached;
  const stack = [root];
  while (stack.length > 0) {
    const n = stack[stack.length - 1];
    if (nodeCache.has(n)) { stack.pop(); continue; }
    if (n.tag === TAG_LEAF) {
      nodeCache.set(n, !!valPredicate(n.val));
      stack.pop();
    } else if (n.tag === TAG_COLLISION) {
      let found = false;
      const entries = n.entries;
      for (let i = 0; i < entries.length; i++) {
        if (valPredicate(entries[i][1])) { found = true; break; }
      }
      nodeCache.set(n, found);
      stack.pop();
    } else {
      const ch = n.children;
      let found = false;
      let missing = null;
      for (let i = 0; i < ch.length; i++) {
        const c = ch[i];
        const cv = nodeCache.get(c);
        if (cv === true) { found = true; break; }
        if (cv === undefined && !missing) missing = c;
      }
      if (found) {
        nodeCache.set(n, true);
        stack.pop();
      } else if (missing) {
        stack.push(missing);
      } else {
        nodeCache.set(n, false);
        stack.pop();
      }
    }
  }
  return nodeCache.get(root) === true;
}

// Return an array of every key `k` present in `curOverlay` where
// `curOverlay.get(k) !== baseOverlay.get(k)` AND `valPredicate(curOverlay.get(k))`
// is true. Skips both shared subtrees (`a === b`) and immutable subtrees whose
// cached `nodeCache` summary is false in O(1).
function overlayMatchingDiffKeys(baseOverlay, curOverlay, valPredicate, nodeCache) {
  if (baseOverlay === curOverlay) return [];
  const rootA = overlayToTrie(baseOverlay);
  const rootB = overlayToTrie(curOverlay);
  if (rootA === rootB || !rootB) return [];
  if (!trieNodeHasMatch(rootB, valPredicate, nodeCache)) return [];
  const out = [];
  const stack = [rootA, rootB];
  while (stack.length > 0) {
    const b = stack.pop();
    const a = stack.pop();
    if (a === b || !b) continue;
    if (!trieNodeHasMatch(b, valPredicate, nodeCache)) continue;
    if (!a) {
      const sub = [b];
      while (sub.length > 0) {
        const n = sub.pop();
        if (!n || !trieNodeHasMatch(n, valPredicate, nodeCache)) continue;
        if (n.tag === TAG_LEAF) {
          out.push(n.key);
        } else if (n.tag === TAG_COLLISION) {
          const entries = n.entries;
          for (let i = 0; i < entries.length; i++) {
            if (valPredicate(entries[i][1])) out.push(entries[i][0]);
          }
        } else {
          const ch = n.children;
          for (let i = ch.length - 1; i >= 0; i--) sub.push(ch[i]);
        }
      }
      continue;
    }
    if (a.tag === TAG_BRANCH && b.tag === TAG_BRANCH) {
      const bmA = a.bitmap;
      const bmB = b.bitmap;
      const ca = a.children;
      const cb = b.children;
      let mask = bmB;
      let ib = 0;
      while (mask !== 0) {
        const bit = mask & -mask;
        mask ^= bit;
        const childB = cb[ib++];
        const childA = (bmA & bit) !== 0 ? ca[bitIndex(bmA, bit)] : null;
        if (childA !== childB) stack.push(childA, childB);
      }
      continue;
    }
    if (b.tag === TAG_LEAF) {
      if (a.tag === TAG_LEAF) {
        if (a.key !== b.key || a.val !== b.val) out.push(b.key);
      } else {
        const av = trieGet(rootA, b.key);
        if (av !== b.val || (b.val === undefined && !trieHas(rootA, b.key))) {
          out.push(b.key);
        }
      }
      continue;
    }
    const sub = [b];
    while (sub.length > 0) {
      const n = sub.pop();
      if (!n || !trieNodeHasMatch(n, valPredicate, nodeCache)) continue;
      if (n.tag === TAG_LEAF) {
        const av = trieGet(rootA, n.key);
        if (av !== n.val || (n.val === undefined && !trieHas(rootA, n.key))) {
          out.push(n.key);
        }
      } else if (n.tag === TAG_COLLISION) {
        const entries = n.entries;
        for (let i = 0; i < entries.length; i++) {
          const ek = entries[i][0];
          const ev = entries[i][1];
          if (valPredicate(ev)) {
            const av = trieGet(rootA, ek);
            if (av !== ev || (ev === undefined && !trieHas(rootA, ek))) {
              out.push(ek);
            }
          }
        }
      } else {
        const ch = n.children;
        for (let i = ch.length - 1; i >= 0; i--) sub.push(ch[i]);
      }
    }
  }
  return out;
}

module.exports = {
  hashOverlayKey,
  compileKeyList,
  trieGet,
  trieGetHashed,
  trieGetDiffPairHashed,
  trieSize,
  trieForEachDiff,
  trieForEachLeftDiff,
  overlayToTrie,
  overlayTrieOrNull,
  overlayFreeze: freezeOverlay,
  overlayEmpty: createEmptyOverlay,
  overlayChild,
  flushMutableOverlayInPlace,
  createReadLog,
  AUX_META_DOM_SUBTREE,
  AUX_META_HAS_NON_WRITABLE,
  AUX_META_IS_SUMMARY,
  AUX_META_ARRAY_ANY,
  AUX_META_LENGTH_SHRUNK,
  AUX_META_ALL,
  noteAuxMetaRead,
  noteUntrackedWriteQuery,
  noteUntrackedWriteDelta,
  noteArrayPushWrite,
  noteFieldWrite,
  noteFieldWritePoison,
  noteFreshAllocBeforeRead,
  overlayGet,
  overlayGetField,
  overlayGetStruct,
  overlayMarkFullRead,
  overlayGetRaw,
  overlayWithReadLog,
  overlayWithoutReadLog,
  overlayHas,
  overlaySet,
  overlayDelete,
  overlayMergeMap,
  overlayFromMap,
  overlayPruneKeys,
  overlayEntries,
  overlayKeys,
  overlayForEach,
  overlaySome,
  overlaySize,
  overlayFlatten,
  overlayEqual,
  overlaysDelta,
  overlayMatchingDiffKeys,
};
