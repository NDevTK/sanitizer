// domain/dense-rel.js — Intra-procedural relational invariants for dense
// array-like objects (`state.denseRel`):
//
//   1. `prefix`: `{ [objId]: regName | regName + '+1' }`
//      Soundly tracks that every integer index `k` in `[0, val(reg))` (or
//      `[0, val(reg) + 1)` when suffixed with `'+1'`) is a definite own
//      property of `objId`. Used to prove `obj.length = i` preserves
//      `cell.denseUpToLength` after sequential fill loops like
//      `for (i = e.length; r < n; r++) e[i++] = t[r]; e.length = i;`.
//
//   2. `inc`: `{ [baseReg]: incReg }`
//      Tracks single-step numeric increment `incReg === baseReg + 1` within
//      the current function so post-increment loops (`e[i++] = ...`) advance
//      `prefix[objId]` from `i` to `i_next` cleanly across CFG blocks.
//
//   3. `lenReg`: `{ [regName]: { objId, delta } }` (`delta` in `{ 0, -1 }`)
//      Tracks that whenever `typeof reg === 'number' && reg - delta > 0`,
//      `reg === objId.length + delta` and `objId.denseUpToLength === true`
//      with no intervening mutation to `objId.length` or deletion of a
//      numeric property. Used to fold `(t - 1) in e` to `true` when
//      `t === e.length && t > 0` on dense array-like objects and arrays.
//
//   4. `tail`: `{ [tailKey]: { val, watchIds, watchRegs } }`
//      Soundly tracks the last element `arr[arr.length - 1]` of a definite
//      non-empty ordinary Array referenced either by register (`'r:' + reg`)
//      or by a non-partial `dynIdx` key (`'d:' + dynKey`). Invalidated on any
//      mutation to any object/ClosureCell in `watchIds` or any write to any
//      register in `watchRegs`.
//
// Lattice: flat intersection map per key (`null` = Top, no constraints); for
// `tail`, `val` joins/widens in the value lattice and `watchIds`/`watchRegs`
// take set union so invalidation is monotone.
// Strictly iterative, zero catch clauses, strictly acyclic imports.

'use strict';

const { V } = require('./kinds.js');
const { overlayGetRaw } = require('./hamt.js');
const { leq } = require('./value-order.js');

const hasOwn = Object.prototype.hasOwnProperty;
const EMPTY_FROZEN_ARR = Object.freeze([]);

function normSortedStrArr(items) {
  if (!items || items.length === 0) return EMPTY_FROZEN_ARR;
  if (items.length === 1) return Object.freeze([items[0]]);
  const out = [];
  for (let i = 0; i < items.length; i++) {
    const x = items[i];
    if (typeof x === 'string' && out.indexOf(x) === -1) out.push(x);
  }
  if (out.length === 0) return EMPTY_FROZEN_ARR;
  out.sort();
  return Object.freeze(out);
}

function unionSortedStrArr(a, b) {
  if (!a || a.length === 0) return (b && b.length > 0) ? b : EMPTY_FROZEN_ARR;
  if (!b || b.length === 0) return a;
  if (a === b) return a;
  let allInA = true;
  for (let i = 0; i < b.length; i++) {
    if (a.indexOf(b[i]) === -1) { allInA = false; break; }
  }
  if (allInA) return a;
  let allInB = true;
  for (let i = 0; i < a.length; i++) {
    if (b.indexOf(a[i]) === -1) { allInB = false; break; }
  }
  if (allInB) return b;
  const out = a.slice();
  for (let i = 0; i < b.length; i++) {
    if (out.indexOf(b[i]) === -1) out.push(b[i]);
  }
  out.sort();
  return Object.freeze(out);
}

function strArrSubset(sub, sup) {
  if (!sub || sub.length === 0) return true;
  if (!sup || sup.length < sub.length) return false;
  if (sub === sup) return true;
  for (let i = 0; i < sub.length; i++) {
    if (sup.indexOf(sub[i]) === -1) return false;
  }
  return true;
}

function isNonNegativeIntVal(v) {
  if (!v || v.kind === V.BOTTOM || v.kind === V.TOP) return false;
  if (v.kind === V.CONCRETE) {
    return typeof v.value === 'number' && Number.isInteger(v.value) && v.value >= 0 && v.value < 4294967295;
  }
  if (v.kind === V.ONE_OF) {
    if (!Array.isArray(v.values) || v.values.length === 0) return false;
    for (let i = 0; i < v.values.length; i++) {
      const x = v.values[i];
      if (typeof x !== 'number' || !Number.isInteger(x) || x < 0 || x >= 4294967295) return false;
    }
    return true;
  }
  if (v.kind === V.INTERVAL) {
    return v.isInt === true && typeof v.lo === 'number' && v.lo >= 0;
  }
  if (v.kind === V.DISJUNCT && Array.isArray(v.variants) && v.variants.length > 0) {
    for (let i = 0; i < v.variants.length; i++) {
      if (!isNonNegativeIntVal(v.variants[i])) return false;
    }
    return true;
  }
  return false;
}

function isPositiveNumVal(v) {
  if (!v || v.kind === V.BOTTOM || v.kind === V.TOP) return false;
  if (v.kind === V.CONCRETE) {
    return typeof v.value === 'number' && Number.isFinite(v.value) && v.value > 0;
  }
  if (v.kind === V.ONE_OF) {
    if (!Array.isArray(v.values) || v.values.length === 0) return false;
    for (let i = 0; i < v.values.length; i++) {
      const x = v.values[i];
      if (typeof x !== 'number' || !Number.isFinite(x) || x <= 0) return false;
    }
    return true;
  }
  if (v.kind === V.INTERVAL) {
    return typeof v.lo === 'number' && v.lo > 0;
  }
  if (v.kind === V.DISJUNCT && Array.isArray(v.variants) && v.variants.length > 0) {
    for (let i = 0; i < v.variants.length; i++) {
      if (!isPositiveNumVal(v.variants[i])) return false;
    }
    return true;
  }
  return false;
}

function isDefinitelyNumberVal(v) {
  if (!v || v.kind === V.BOTTOM || v.kind === V.TOP) return false;
  if (v.kind === V.CONCRETE) return typeof v.value === 'number';
  if (v.kind === V.INTERVAL) return true;
  if (v.kind === V.ONE_OF) {
    if (!Array.isArray(v.values) || v.values.length === 0) return false;
    for (let i = 0; i < v.values.length; i++) {
      if (typeof v.values[i] !== 'number') return false;
    }
    return true;
  }
  if (v.kind === V.OPAQUE) return v.typeName === 'Number';
  if (v.kind === V.DISJUNCT && Array.isArray(v.variants) && v.variants.length > 0) {
    for (let i = 0; i < v.variants.length; i++) {
      if (!isDefinitelyNumberVal(v.variants[i])) return false;
    }
    return true;
  }
  return false;
}

function cannotBePositiveNumber(v) {
  if (!v || v.kind === V.BOTTOM) return true;
  if (v.kind === V.TOP) return false;
  if (v.kind === V.CONCRETE) {
    return typeof v.value !== 'number' || !(v.value > 0);
  }
  if (v.kind === V.ONE_OF) {
    if (!Array.isArray(v.values)) return false;
    for (let i = 0; i < v.values.length; i++) {
      const x = v.values[i];
      if (typeof x === 'number' && x > 0) return false;
    }
    return true;
  }
  if (v.kind === V.INTERVAL) {
    return typeof v.hi === 'number' && v.hi <= 0;
  }
  if (v.kind === V.STR_PATTERN || v.kind === V.OBJECT || v.kind === V.CLOSURE ||
      v.kind === V.BOUND_METHOD || v.kind === V.KEY_LIST) {
    return true;
  }
  if (v.kind === V.OPAQUE) {
    if (v.typeNames && v.typeNames.size > 0) {
      for (const tn of v.typeNames) {
        if (!tn || tn === 'Number' || tn === 'number') return false;
      }
      return true;
    }
    return !!(v.typeName && v.typeName !== 'Number' && v.typeName !== 'number');
  }
  if (v.kind === V.DISJUNCT && Array.isArray(v.variants)) {
    for (let i = 0; i < v.variants.length; i++) {
      if (!cannotBePositiveNumber(v.variants[i])) return false;
    }
    return true;
  }
  return false;
}

function isConcreteZeroReg(state, reg) {
  if (!state || !state.regs || !reg) return false;
  const v = overlayGetRaw(state.regs, reg);
  return !!(v && v.kind === V.CONCRETE && v.value === 0);
}

function isArrayIndexStr(k) {
  if (typeof k !== 'string' || k.length === 0) return false;
  const c0 = k.charCodeAt(0);
  if (c0 < 48 || c0 > 57) return false;
  const n = Number(k);
  return Number.isInteger(n) && n >= 0 && n < 4294967295 && String(n) === k;
}

function cellLostNumericField(prevC, nextC) {
  if (prevC === nextC) return false;
  if (!nextC) return true;
  if (!prevC) return false;
  if (prevC.kind !== nextC.kind) return true;
  if (nextC.meta && nextC.meta.hasDeletedProp && !(prevC.meta && prevC.meta.hasDeletedProp)) {
    return true;
  }
  if (nextC.fields === prevC.fields && nextC.maybeAbsentFields === prevC.maybeAbsentFields) {
    return false;
  }
  if (prevC.fields) {
    const nf = nextC.fields;
    for (const k in prevC.fields) {
      if (!isArrayIndexStr(k)) continue;
      if (!nf || !hasOwn.call(nf, k)) return true;
      if (nextC.maybeAbsentFields && nextC.maybeAbsentFields.has(k) &&
          !(prevC.maybeAbsentFields && prevC.maybeAbsentFields.has(k))) {
        return true;
      }
    }
  }
  return false;
}

function freezeDenseRel(prefix, inc, lenReg, tail) {
  const hasP = !!(prefix && Object.keys(prefix).length > 0);
  const hasI = !!(inc && Object.keys(inc).length > 0);
  const hasL = !!(lenReg && Object.keys(lenReg).length > 0);
  const hasT = !!(tail && Object.keys(tail).length > 0);
  if (!hasP && !hasI && !hasL && !hasT) return null;
  return Object.freeze({
    prefix: hasP ? Object.freeze(prefix) : null,
    inc: hasI ? Object.freeze(inc) : null,
    lenReg: hasL ? Object.freeze(lenReg) : null,
    tail: hasT ? Object.freeze(tail) : null,
  });
}

function invalidateDenseRelForObj(dr, objId, oldCell, newCell) {
  if (!dr || !objId) return dr || null;
  if (oldCell === newCell) return dr;
  const lostNum = cellLostNumericField(oldCell, newCell);
  const lenChanged = !newCell || !newCell.denseUpToLength || lostNum ||
    (oldCell && oldCell.fields ? oldCell.fields.length : undefined) !==
    (newCell.fields ? newCell.fields.length : undefined) ||
    !!(oldCell && oldCell.maybeAbsentFields && oldCell.maybeAbsentFields.has('length')) !==
    !!(newCell.maybeAbsentFields && newCell.maybeAbsentFields.has('length'));
  let nextP = dr.prefix;
  let changed = false;
  if (lostNum && dr.prefix && hasOwn.call(dr.prefix, objId)) {
    nextP = Object.assign(Object.create(null), dr.prefix);
    delete nextP[objId];
    changed = true;
  }
  let nextL = dr.lenReg;
  if (lenChanged && dr.lenReg) {
    for (const r in dr.lenReg) {
      if (dr.lenReg[r] && dr.lenReg[r].objId === objId) {
        if (nextL === dr.lenReg) nextL = Object.assign(Object.create(null), dr.lenReg);
        delete nextL[r];
        changed = true;
      }
    }
  }
  let nextT = dr.tail;
  if (dr.tail) {
    for (const tk in dr.tail) {
      const te = dr.tail[tk];
      if (te && te.watchIds && te.watchIds.indexOf(objId) !== -1) {
        if (nextT === dr.tail) nextT = Object.assign(Object.create(null), dr.tail);
        delete nextT[tk];
        changed = true;
      }
    }
  }
  if (!changed) return dr;
  return freezeDenseRel(nextP, dr.inc, nextL, nextT);
}

function invalidateDenseRelForHeap(dr, oldHeap, newHeap) {
  if (!dr || oldHeap === newHeap) return dr || null;
  let cur = dr;
  const checked = new Set();
  if (cur.prefix) {
    for (const oid in cur.prefix) {
      checked.add(oid);
      const prevC = oldHeap ? overlayGetRaw(oldHeap, oid) : null;
      const nextC = newHeap ? overlayGetRaw(newHeap, oid) : null;
      if (prevC !== nextC) {
        cur = invalidateDenseRelForObj(cur, oid, prevC, nextC);
        if (!cur) return null;
      }
    }
  }
  if (cur && cur.lenReg) {
    for (const r in cur.lenReg) {
      const e = cur.lenReg[r];
      if (!e || checked.has(e.objId)) continue;
      checked.add(e.objId);
      const prevC = oldHeap ? overlayGetRaw(oldHeap, e.objId) : null;
      const nextC = newHeap ? overlayGetRaw(newHeap, e.objId) : null;
      if (prevC !== nextC) {
        cur = invalidateDenseRelForObj(cur, e.objId, prevC, nextC);
        if (!cur) return null;
      }
    }
  }
  if (cur && cur.tail) {
    const tailIds = [];
    for (const tk in cur.tail) {
      const te = cur.tail[tk];
      if (!te || !te.watchIds) continue;
      for (let i = 0; i < te.watchIds.length; i++) {
        const oid = te.watchIds[i];
        if (!checked.has(oid)) {
          checked.add(oid);
          tailIds.push(oid);
        }
      }
    }
    for (let i = 0; i < tailIds.length; i++) {
      const oid = tailIds[i];
      const prevC = oldHeap ? overlayGetRaw(oldHeap, oid) : null;
      const nextC = newHeap ? overlayGetRaw(newHeap, oid) : null;
      if (prevC !== nextC) {
        cur = invalidateDenseRelForObj(cur, oid, prevC, nextC);
        if (!cur) return null;
      }
    }
  }
  return cur;
}

function invalidateDenseRelForReg(dr, reg) {
  if (!dr || reg == null) return dr || null;
  let nextP = dr.prefix;
  let nextI = dr.inc;
  let nextL = dr.lenReg;
  let nextT = dr.tail;
  let changed = false;
  if (dr.prefix) {
    const plusTok = reg + '+1';
    for (const oid in dr.prefix) {
      const pr = dr.prefix[oid];
      if (pr === reg || pr === plusTok) {
        if (nextP === dr.prefix) nextP = Object.assign(Object.create(null), dr.prefix);
        delete nextP[oid];
        changed = true;
      }
    }
  }
  if (dr.inc) {
    for (const bk in dr.inc) {
      if (bk === reg || dr.inc[bk] === reg) {
        if (nextI === dr.inc) nextI = Object.assign(Object.create(null), dr.inc);
        delete nextI[bk];
        changed = true;
      }
    }
  }
  if (dr.lenReg && hasOwn.call(dr.lenReg, reg)) {
    nextL = Object.assign(Object.create(null), dr.lenReg);
    delete nextL[reg];
    changed = true;
  }
  if (dr.tail) {
    const rKey = 'r:' + reg;
    for (const tk in dr.tail) {
      const te = dr.tail[tk];
      if (tk === rKey || (te && te.watchRegs && te.watchRegs.indexOf(reg) !== -1)) {
        if (nextT === dr.tail) nextT = Object.assign(Object.create(null), dr.tail);
        delete nextT[tk];
        changed = true;
      }
    }
  }
  if (!changed) return dr;
  return freezeDenseRel(nextP, nextI, nextL, nextT);
}

function setDensePrefixInRel(dr, objId, reg) {
  if (!objId || !reg) return dr || null;
  if (dr && dr.prefix && dr.prefix[objId] === reg) return dr;
  const nextP = Object.assign(Object.create(null), dr && dr.prefix ? dr.prefix : null);
  nextP[objId] = reg;
  return freezeDenseRel(nextP, dr ? dr.inc : null, dr ? dr.lenReg : null, dr ? dr.tail : null);
}

function setDenseIncInRel(dr, baseReg, incReg) {
  if (!baseReg || !incReg || baseReg === incReg) return dr || null;
  const nextI = Object.assign(Object.create(null), dr && dr.inc ? dr.inc : null);
  nextI[baseReg] = incReg;
  let nextP = dr ? dr.prefix : null;
  if (dr && dr.prefix) {
    const plusTok = baseReg + '+1';
    for (const oid in dr.prefix) {
      if (dr.prefix[oid] === plusTok) {
        if (nextP === dr.prefix) nextP = Object.assign(Object.create(null), dr.prefix);
        nextP[oid] = incReg;
      }
    }
  }
  return freezeDenseRel(nextP, nextI, dr ? dr.lenReg : null, dr ? dr.tail : null);
}

function setDenseLenRegInRel(dr, reg, objId, delta) {
  if (!reg || !objId) return dr || null;
  const prev = dr && dr.lenReg ? dr.lenReg[reg] : null;
  if (prev && prev.objId === objId && prev.delta === delta) return dr;
  const nextL = Object.assign(Object.create(null), dr && dr.lenReg ? dr.lenReg : null);
  nextL[reg] = Object.freeze({ objId, delta });
  return freezeDenseRel(dr ? dr.prefix : null, dr ? dr.inc : null, nextL, dr ? dr.tail : null);
}

function setDenseTailInRel(dr, tailKey, val, watchIds, watchRegs) {
  if (!tailKey || !val || val.kind === V.BOTTOM) return dr || null;
  const wIds = normSortedStrArr(watchIds);
  const wRegs = normSortedStrArr(watchRegs);
  const prev = dr && dr.tail ? dr.tail[tailKey] : null;
  if (prev && prev.val === val &&
      prev.watchIds.length === wIds.length && strArrSubset(prev.watchIds, wIds) &&
      prev.watchRegs.length === wRegs.length && strArrSubset(prev.watchRegs, wRegs)) {
    return dr;
  }
  const nextT = Object.assign(Object.create(null), dr && dr.tail ? dr.tail : null);
  nextT[tailKey] = Object.freeze({ val, watchIds: wIds, watchRegs: wRegs });
  return freezeDenseRel(dr ? dr.prefix : null, dr ? dr.inc : null, dr ? dr.lenReg : null, nextT);
}

// Transfer `denseRel` entries across an exact register alias (`dstReg === srcReg`),
// such as a single-incoming SSA Phi or numeric identity `UnOp('+', srcReg)`.
function aliasDenseRelRegInRel(dr, srcReg, dstReg, preDr) {
  const ref = preDr || dr;
  if (!ref || !srcReg || !dstReg || srcReg === dstReg) return dr || null;
  let nextP = dr ? dr.prefix : null;
  let nextI = dr ? dr.inc : null;
  let nextL = dr ? dr.lenReg : null;
  let nextT = dr ? dr.tail : null;
  let changed = false;
  if (ref.prefix) {
    const plusTok = srcReg + '+1';
    for (const oid in ref.prefix) {
      const pr = ref.prefix[oid];
      if (pr === srcReg) {
        if (!nextP || nextP === (dr ? dr.prefix : null)) {
          nextP = Object.assign(Object.create(null), nextP || null);
        }
        nextP[oid] = dstReg;
        changed = true;
      } else if (pr === plusTok) {
        if (!nextP || nextP === (dr ? dr.prefix : null)) {
          nextP = Object.assign(Object.create(null), nextP || null);
        }
        nextP[oid] = dstReg + '+1';
        changed = true;
      }
    }
  }
  if (ref.inc) {
    for (const bk in ref.inc) {
      const iv = ref.inc[bk];
      if (bk === srcReg && dstReg !== iv) {
        if (!nextI || nextI === (dr ? dr.inc : null)) {
          nextI = Object.assign(Object.create(null), nextI || null);
        }
        nextI[dstReg] = iv;
        changed = true;
      }
      if (iv === srcReg && bk !== dstReg) {
        if (!nextI || nextI === (dr ? dr.inc : null)) {
          nextI = Object.assign(Object.create(null), nextI || null);
        }
        nextI[bk] = dstReg;
        changed = true;
      }
    }
  }
  if (ref.lenReg && hasOwn.call(ref.lenReg, srcReg)) {
    if (!nextL || nextL === (dr ? dr.lenReg : null)) {
      nextL = Object.assign(Object.create(null), nextL || null);
    }
    nextL[dstReg] = ref.lenReg[srcReg];
    changed = true;
  }
  if (ref.tail && hasOwn.call(ref.tail, 'r:' + srcReg)) {
    const te = ref.tail['r:' + srcReg];
    const mappedRegs = te.watchRegs.map((r) => (r === srcReg ? dstReg : r));
    if (!nextT || nextT === (dr ? dr.tail : null)) {
      nextT = Object.assign(Object.create(null), nextT || null);
    }
    nextT['r:' + dstReg] = Object.freeze({
      val: te.val,
      watchIds: te.watchIds,
      watchRegs: normSortedStrArr(mappedRegs),
    });
    changed = true;
  }
  if (!changed) return dr || null;
  return freezeDenseRel(nextP, nextI, nextL, nextT);
}

// Simultaneous transfer of all single-source Phi aliases in a block (`pairs`: `[srcReg, dstReg][]`).
function aliasDenseRelPhisInRel(curDr, preDr, pairs) {
  if (!preDr || !pairs || pairs.length === 0) return curDr || null;
  const srcToDst = new Map();
  const dstSet = new Set();
  for (let i = 0; i < pairs.length; i++) {
    srcToDst.set(pairs[i][0], pairs[i][1]);
    dstSet.add(pairs[i][1]);
  }
  let nextP = curDr ? curDr.prefix : null;
  let nextI = curDr ? curDr.inc : null;
  let nextL = curDr ? curDr.lenReg : null;
  let nextT = curDr ? curDr.tail : null;
  let changed = false;
  const mapReg = (r) => srcToDst.has(r) ? srcToDst.get(r) : r;
  if (preDr.prefix) {
    for (const oid in preDr.prefix) {
      const pr = preDr.prefix[oid];
      if (srcToDst.has(pr)) {
        if (!nextP || nextP === (curDr ? curDr.prefix : null)) {
          nextP = Object.assign(Object.create(null), nextP || null);
        }
        nextP[oid] = srcToDst.get(pr);
        changed = true;
      } else if (typeof pr === 'string' && pr.endsWith('+1')) {
        const base = pr.slice(0, -2);
        if (srcToDst.has(base)) {
          if (!nextP || nextP === (curDr ? curDr.prefix : null)) {
            nextP = Object.assign(Object.create(null), nextP || null);
          }
          nextP[oid] = srcToDst.get(base) + '+1';
          changed = true;
        }
      }
    }
  }
  if (preDr.inc) {
    for (const bk in preDr.inc) {
      if (dstSet.has(bk) && !srcToDst.has(bk)) continue;
      const iv = preDr.inc[bk];
      if (dstSet.has(iv) && !srcToDst.has(iv)) continue;
      const nb = mapReg(bk);
      const ni = mapReg(iv);
      if (nb === ni) continue;
      if (nb !== bk || ni !== iv) {
        if (!nextI || nextI === (curDr ? curDr.inc : null)) {
          nextI = Object.assign(Object.create(null), nextI || null);
        }
        nextI[nb] = ni;
        changed = true;
      }
    }
  }
  if (preDr.lenReg) {
    for (let i = 0; i < pairs.length; i++) {
      const src = pairs[i][0];
      const dst = pairs[i][1];
      if (hasOwn.call(preDr.lenReg, src)) {
        if (!nextL || nextL === (curDr ? curDr.lenReg : null)) {
          nextL = Object.assign(Object.create(null), nextL || null);
        }
        nextL[dst] = preDr.lenReg[src];
        changed = true;
      }
    }
  }
  if (preDr.tail) {
    for (let i = 0; i < pairs.length; i++) {
      const src = pairs[i][0];
      const dst = pairs[i][1];
      const srcKey = 'r:' + src;
      if (hasOwn.call(preDr.tail, srcKey)) {
        const te = preDr.tail[srcKey];
        const mappedRegs = te.watchRegs.map((r) => (r === src ? dst : r));
        if (!nextT || nextT === (curDr ? curDr.tail : null)) {
          nextT = Object.assign(Object.create(null), nextT || null);
        }
        nextT['r:' + dst] = Object.freeze({
          val: te.val,
          watchIds: te.watchIds,
          watchRegs: normSortedStrArr(mappedRegs),
        });
        changed = true;
      }
    }
  }
  if (!changed) return curDr || null;
  return freezeDenseRel(nextP, nextI, nextL, nextT);
}

function pruneDeadDenseRel(dr, liveRegs) {
  if (!dr || !liveRegs) return dr || null;
  let nextP = dr.prefix;
  let nextI = dr.inc;
  let nextL = dr.lenReg;
  let nextT = dr.tail;
  let changed = false;
  if (dr.prefix) {
    for (const oid in dr.prefix) {
      const pr = dr.prefix[oid];
      const base = (typeof pr === 'string' && pr.endsWith('+1')) ? pr.slice(0, -2) : pr;
      if (!liveRegs.has(base)) {
        if (nextP === dr.prefix) nextP = Object.assign(Object.create(null), dr.prefix);
        delete nextP[oid];
        changed = true;
      }
    }
  }
  if (dr.inc) {
    for (const bk in dr.inc) {
      const iv = dr.inc[bk];
      if (bk === iv || !liveRegs.has(bk) || !liveRegs.has(iv)) {
        if (nextI === dr.inc) nextI = Object.assign(Object.create(null), dr.inc);
        delete nextI[bk];
        changed = true;
      }
    }
  }
  if (dr.lenReg) {
    for (const r in dr.lenReg) {
      if (!liveRegs.has(r)) {
        if (nextL === dr.lenReg) nextL = Object.assign(Object.create(null), dr.lenReg);
        delete nextL[r];
        changed = true;
      }
    }
  }
  if (dr.tail) {
    for (const tk in dr.tail) {
      const te = dr.tail[tk];
      let drop = !te || (tk.startsWith('r:') && !liveRegs.has(tk.slice(2)));
      if (!drop && te.watchRegs && te.watchRegs.length > 0) {
        for (let i = 0; i < te.watchRegs.length; i++) {
          if (!liveRegs.has(te.watchRegs[i])) { drop = true; break; }
        }
      }
      if (drop) {
        if (nextT === dr.tail) nextT = Object.assign(Object.create(null), dr.tail);
        delete nextT[tk];
        changed = true;
      }
    }
  }
  if (!changed) return dr;
  return freezeDenseRel(nextP, nextI, nextL, nextT);
}

function joinDenseRel(a, b, stateA, stateB, combine, db) {
  if (a === b) return a || null;
  if (!a && !b) return null;
  let nextP = null;
  const ap = a && a.prefix;
  const bp = b && b.prefix;
  if (ap || bp) {
    if (ap) {
      for (const oid in ap) {
        const r = ap[oid];
        if ((bp && bp[oid] === r) ||
            (typeof r === 'string' && !r.endsWith('+1') && isConcreteZeroReg(stateB, r))) {
          if (!nextP) nextP = Object.create(null);
          nextP[oid] = r;
        }
      }
    }
    if (bp) {
      for (const oid in bp) {
        if (nextP && hasOwn.call(nextP, oid)) continue;
        const r = bp[oid];
        if (typeof r === 'string' && !r.endsWith('+1') && isConcreteZeroReg(stateA, r)) {
          if (!nextP) nextP = Object.create(null);
          nextP[oid] = r;
        }
      }
    }
  }
  let nextI = null;
  if (a && a.inc && b && b.inc) {
    for (const bk in a.inc) {
      if (b.inc[bk] === a.inc[bk]) {
        if (!nextI) nextI = Object.create(null);
        nextI[bk] = a.inc[bk];
      }
    }
  }
  let nextL = null;
  const al = a && a.lenReg;
  const bl = b && b.lenReg;
  if (al || bl) {
    if (al) {
      for (const r in al) {
        const ea = al[r];
        const eb = bl && bl[r];
        if ((eb && eb.objId === ea.objId && eb.delta === ea.delta) ||
            (ea.delta === 0 && stateB && stateB.regs &&
              cannotBePositiveNumber(overlayGetRaw(stateB.regs, r)))) {
          if (!nextL) nextL = Object.create(null);
          nextL[r] = ea;
        }
      }
    }
    if (bl) {
      for (const r in bl) {
        if (nextL && hasOwn.call(nextL, r)) continue;
        const eb = bl[r];
        if (eb.delta === 0 && stateA && stateA.regs &&
            cannotBePositiveNumber(overlayGetRaw(stateA.regs, r))) {
          if (!nextL) nextL = Object.create(null);
          nextL[r] = eb;
        }
      }
    }
  }
  let nextT = null;
  const at = a && a.tail;
  const bt = b && b.tail;
  if (at && bt) {
    for (const tk in at) {
      if (!hasOwn.call(bt, tk)) continue;
      const ea = at[tk];
      const eb = bt[tk];
      if (!ea || !eb) continue;
      if (ea === eb) {
        if (!nextT) nextT = Object.create(null);
        nextT[tk] = ea;
        continue;
      }
      const wIds = unionSortedStrArr(ea.watchIds, eb.watchIds);
      const wRegs = unionSortedStrArr(ea.watchRegs, eb.watchRegs);
      let jVal;
      if (ea.val === eb.val) {
        jVal = ea.val;
      } else if (typeof combine === 'function') {
        jVal = combine(ea.val, eb.val, db);
      } else {
        continue;
      }
      if (!jVal || jVal.kind === V.BOTTOM) continue;
      if (!nextT) nextT = Object.create(null);
      if (jVal === ea.val && wIds === ea.watchIds && wRegs === ea.watchRegs) {
        nextT[tk] = ea;
      } else if (jVal === eb.val && wIds === eb.watchIds && wRegs === eb.watchRegs) {
        nextT[tk] = eb;
      } else {
        nextT[tk] = Object.freeze({ val: jVal, watchIds: wIds, watchRegs: wRegs });
      }
    }
  }
  return freezeDenseRel(nextP, nextI, nextL, nextT);
}

function denseRelLeq(smaller, bigger, stateSmaller, db) {
  if (!bigger) return true;
  if (smaller === bigger) return true;
  if (bigger.prefix) {
    const sp = smaller && smaller.prefix;
    for (const oid in bigger.prefix) {
      const r = bigger.prefix[oid];
      if (sp && sp[oid] === r) continue;
      if (typeof r === 'string' && !r.endsWith('+1') && isConcreteZeroReg(stateSmaller, r)) continue;
      return false;
    }
  }
  if (bigger.inc) {
    const si = smaller && smaller.inc;
    if (!si) return false;
    for (const bk in bigger.inc) {
      if (si[bk] !== bigger.inc[bk]) return false;
    }
  }
  if (bigger.lenReg) {
    const sl = smaller && smaller.lenReg;
    for (const r in bigger.lenReg) {
      const eb = bigger.lenReg[r];
      const es = sl && sl[r];
      if (es && es.objId === eb.objId && es.delta === eb.delta) continue;
      if (eb.delta === 0 && stateSmaller && stateSmaller.regs &&
          cannotBePositiveNumber(overlayGetRaw(stateSmaller.regs, r))) {
        continue;
      }
      return false;
    }
  }
  if (bigger.tail) {
    const st = smaller && smaller.tail;
    if (!st) return false;
    for (const tk in bigger.tail) {
      if (!hasOwn.call(st, tk)) return false;
      const eb = bigger.tail[tk];
      const es = st[tk];
      if (es === eb) continue;
      if (!es || !eb) return false;
      if (es.val !== eb.val && !leq(es.val, eb.val, db)) return false;
      if (!strArrSubset(es.watchIds, eb.watchIds)) return false;
      if (!strArrSubset(es.watchRegs, eb.watchRegs)) return false;
    }
  }
  return true;
}

function hasSafeArrayTailProtos(heap) {
  if (!heap) return true;
  const protoIds = ['builtin:Array.prototype', 'builtin:Object.prototype'];
  for (let i = 0; i < protoIds.length; i++) {
    const pc = overlayGetRaw(heap, protoIds[i]);
    if (!pc) continue;
    if (pc.frozen || pc.sealed || pc.protoUnknown) return false;
    if (pc.getters && Object.keys(pc.getters).length > 0) return false;
    if (pc.setters && Object.keys(pc.setters).length > 0) return false;
    if (pc.meta && pc.meta.opaqueSource) return false;
    if (pc.nonWritableFields && pc.nonWritableFields.size > 0) {
      for (const k of pc.nonWritableFields) {
        if (isArrayIndexStr(k)) return false;
      }
    }
  }
  return true;
}

function isSafeArrayTailCell(heap, cell, objId) {
  if (!cell || !objId || objId === 'builtin:Array.prototype') return false;
  if (cell.kind !== 'Array') return false;
  if (cell.frozen || cell.sealed || cell.nonExtensible || cell.protoUnknown || cell.nullProto) return false;
  if (cell.proto && cell.proto !== 'builtin:Array.prototype') return false;
  if (cell.protos && cell.protos.length > 0) {
    for (let i = 0; i < cell.protos.length; i++) {
      if (cell.protos[i] !== 'builtin:Array.prototype') return false;
    }
  }
  if (cell.getters && Object.keys(cell.getters).length > 0) return false;
  if (cell.setters && Object.keys(cell.setters).length > 0) return false;
  if (cell.nonWritableFields && cell.nonWritableFields.size > 0) return false;
  if (cell.meta && cell.meta.opaqueSource) return false;
  return hasSafeArrayTailProtos(heap);
}

module.exports = Object.freeze({
  isNonNegativeIntVal,
  isPositiveNumVal,
  isDefinitelyNumberVal,
  cannotBePositiveNumber,
  hasSafeArrayTailProtos,
  isSafeArrayTailCell,
  invalidateDenseRelForObj,
  invalidateDenseRelForHeap,
  invalidateDenseRelForReg,
  setDensePrefixInRel,
  setDenseIncInRel,
  setDenseLenRegInRel,
  setDenseTailInRel,
  aliasDenseRelRegInRel,
  aliasDenseRelPhisInRel,
  pruneDeadDenseRel,
  joinDenseRel,
  denseRelLeq,
});
