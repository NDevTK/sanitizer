// transfer/construct/ctor-canon.js — strictly iterative alpha-canonicalization
// of fresh constructor receiver object IDs (`workObjId` <-> `$CTOR_THIS$`) for
// cross-call-stack and site-free constructor summary caching.
//
// Strictly iterative, zero catch clauses, strictly acyclic dependencies.

'use strict';

const D = require('../../domain.js');
const { valueMentionsObjId, cellMentionsObjId } = require('../primitives.js');

const CTOR_THIS_CANON = '$CTOR_THIS$';
const UNMAPPABLE = Object.freeze({ __unmappable: true });

function setHasId(s, id) {
  return !!(s && typeof s.has === 'function' && s.has(id));
}

function remapIdSet(s, fromId, toId) {
  if (!setHasId(s, fromId)) return s;
  const next = new Set();
  for (const x of s) next.add(x === fromId ? toId : x);
  return D.freezeSet(next);
}

function valHasAnyObjIdRef(root, objId) {
  if (!root || typeof root !== 'object' || root.kind === D.V.BOTTOM) return false;
  if (root.kind === D.V.CONCRETE || root.kind === D.V.ONE_OF ||
      root.kind === D.V.INTERVAL || root.kind === D.V.STR_PATTERN) {
    return setHasId(root.ownKeyOf, objId) || setHasId(root.forInOf, objId) ||
      setHasId(root.inBoundsOf, objId) || setHasId(root.inBoundsNextOf, objId);
  }
  if (root.kind === D.V.OBJECT && !root.refinedProps && !root._promiseBox &&
      !root.resolutionValue && !root.rejectionValue && !root.boundCall &&
      !root.fnCell && !root.domCell && !root.ownKeyOf && !root.forInOf &&
      !root.inBoundsOf && !root.inBoundsNextOf) {
    return root.objId === objId;
  }
  if (root.kind === D.V.KEY_LIST && root.objId === objId) return true;
  if (valueMentionsObjId(root, objId)) return true;
  if (setHasId(root.ownKeyOf, objId) || setHasId(root.forInOf, objId) ||
      setHasId(root.inBoundsOf, objId) || setHasId(root.inBoundsNextOf, objId)) {
    return true;
  }
  if (root.kind === D.V.DISJUNCT && Array.isArray(root.variants)) {
    for (let i = 0; i < root.variants.length; i++) {
      const v = root.variants[i];
      if (!v || typeof v !== 'object') continue;
      if ((v.kind === D.V.KEY_LIST && v.objId === objId) ||
          setHasId(v.ownKeyOf, objId) || setHasId(v.forInOf, objId) ||
          setHasId(v.inBoundsOf, objId) || setHasId(v.inBoundsNextOf, objId)) {
        return true;
      }
    }
  }
  return false;
}

// Strictly iterative DAG remap of `fromId` -> `toId` inside a frozen Value.
// Returns `root` unchanged when `fromId` does not appear, or `UNMAPPABLE` if
// `fromId` appears inside an identity-sensitive side facet (promise box,
// domCell, fnCell, closure envCell, refinedProps).
function remapObjIdInVal(root, fromId, toId) {
  if (!root || typeof root !== 'object' || root.kind === D.V.BOTTOM || fromId === toId) return root;
  if (!valHasAnyObjIdRef(root, fromId)) return root;
  if (root.kind === D.V.OBJECT && !root.refinedProps && !root._promiseBox &&
      !root.resolutionValue && !root.rejectionValue && !root.boundCall &&
      !root.fnCell && !root.domCell && !root.ownKeyOf && !root.forInOf &&
      !root.inBoundsOf && !root.inBoundsNextOf) {
    return root.objId === fromId ? Object.freeze(Object.assign({}, root, { objId: toId })) : root;
  }

  const memo = new Map();
  const stack = [root];
  const expanded = new Set();

  while (stack.length > 0) {
    const v = stack[stack.length - 1];
    if (!v || typeof v !== 'object' || memo.has(v)) {
      stack.pop();
      continue;
    }
    if (!valHasAnyObjIdRef(v, fromId)) {
      memo.set(v, v);
      stack.pop();
      continue;
    }
    // Check identity-sensitive facets we intentionally refuse to alpha-rename.
    if (v.fnCell === fromId || v.domCell === fromId || (v._promiseBox && v._promiseBox.objId === fromId)) {
      return UNMAPPABLE;
    }
    if (v.refinedProps && typeof v.refinedProps === 'object') {
      for (const pk in v.refinedProps) {
        if (pk !== '_epoch' && valHasAnyObjIdRef(v.refinedProps[pk], fromId)) return UNMAPPABLE;
      }
    }
    if (v.kind === D.V.CLOSURE && Array.isArray(v.captures)) {
      for (let ci = 0; ci < v.captures.length; ci++) {
        const cap = v.captures[ci];
        if (!cap) continue;
        if (cap.envCellId === fromId || setHasId(cap.envCellIds, fromId)) return UNMAPPABLE;
      }
    }

    if (!expanded.has(v)) {
      expanded.add(v);
      let pushed = false;
      const pushChild = (c) => {
        if (c && typeof c === 'object' && !memo.has(c)) {
          stack.push(c);
          pushed = true;
        }
      };
      if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
        for (let i = 0; i < v.variants.length; i++) pushChild(v.variants[i]);
      } else if (v.kind === D.V.CLOSURE && Array.isArray(v.captures)) {
        for (let i = 0; i < v.captures.length; i++) {
          if (v.captures[i] && v.captures[i].value) pushChild(v.captures[i].value);
        }
      }
      if (v.resolutionValue) pushChild(v.resolutionValue);
      if (v.rejectionValue) pushChild(v.rejectionValue);
      if (v.boundCall) {
        pushChild(v.boundCall.target);
        pushChild(v.boundCall.thisArg);
        pushChild(v.boundCall.boundThis);
        if (Array.isArray(v.boundCall.args)) {
          for (let i = 0; i < v.boundCall.args.length; i++) pushChild(v.boundCall.args[i]);
        }
        if (Array.isArray(v.boundCall.boundArgs)) {
          for (let i = 0; i < v.boundCall.boundArgs.length; i++) pushChild(v.boundCall.boundArgs[i]);
        }
      }
      if (pushed) continue;
    }

    stack.pop();
    const mappedChild = (c) => (c && typeof c === 'object' ? (memo.has(c) ? memo.get(c) : c) : c);

    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      let changed = false;
      const nextVars = new Array(v.variants.length);
      for (let i = 0; i < v.variants.length; i++) {
        const mv = mappedChild(v.variants[i]);
        if (mv === UNMAPPABLE) return UNMAPPABLE;
        nextVars[i] = mv;
        if (mv !== v.variants[i]) changed = true;
      }
      memo.set(v, changed ? D.disjunct(nextVars, v.provenance) : v);
      continue;
    }

    let copy = null;
    const ensureCopy = () => {
      if (!copy) copy = Object.assign({}, v);
      return copy;
    };
    if ((v.kind === D.V.OBJECT || v.kind === D.V.KEY_LIST) && v.objId === fromId) {
      ensureCopy().objId = toId;
    }
    if (v.kind === D.V.CLOSURE && Array.isArray(v.captures)) {
      let nextCaps = null;
      for (let i = 0; i < v.captures.length; i++) {
        const cap = v.captures[i];
        if (!cap || !cap.value) continue;
        const mv = mappedChild(cap.value);
        if (mv === UNMAPPABLE) return UNMAPPABLE;
        if (mv !== cap.value) {
          if (!nextCaps) nextCaps = v.captures.slice();
          nextCaps[i] = Object.freeze(Object.assign({}, cap, { value: mv }));
        }
      }
      if (nextCaps) ensureCopy().captures = Object.freeze(nextCaps);
    }
    if (v.resolutionValue) {
      const mv = mappedChild(v.resolutionValue);
      if (mv === UNMAPPABLE) return UNMAPPABLE;
      if (mv !== v.resolutionValue) ensureCopy().resolutionValue = mv;
    }
    if (v.rejectionValue) {
      const mv = mappedChild(v.rejectionValue);
      if (mv === UNMAPPABLE) return UNMAPPABLE;
      if (mv !== v.rejectionValue) ensureCopy().rejectionValue = mv;
    }
    if (v.boundCall) {
      const bc = v.boundCall;
      const nt = mappedChild(bc.target);
      const nta = mappedChild(bc.thisArg);
      const nbt = mappedChild(bc.boundThis);
      if (nt === UNMAPPABLE || nta === UNMAPPABLE || nbt === UNMAPPABLE) return UNMAPPABLE;
      let bcChanged = (nt !== bc.target || nta !== bc.thisArg || nbt !== bc.boundThis);
      let nArgs = bc.args;
      if (Array.isArray(bc.args)) {
        let nextA = null;
        for (let i = 0; i < bc.args.length; i++) {
          const mv = mappedChild(bc.args[i]);
          if (mv === UNMAPPABLE) return UNMAPPABLE;
          if (mv !== bc.args[i]) {
            if (!nextA) nextA = bc.args.slice();
            nextA[i] = mv;
          }
        }
        if (nextA) { nArgs = Object.freeze(nextA); bcChanged = true; }
      }
      let nBArgs = bc.boundArgs;
      if (Array.isArray(bc.boundArgs)) {
        let nextBA = null;
        for (let i = 0; i < bc.boundArgs.length; i++) {
          const mv = mappedChild(bc.boundArgs[i]);
          if (mv === UNMAPPABLE) return UNMAPPABLE;
          if (mv !== bc.boundArgs[i]) {
            if (!nextBA) nextBA = bc.boundArgs.slice();
            nextBA[i] = mv;
          }
        }
        if (nextBA) { nBArgs = Object.freeze(nextBA); bcChanged = true; }
      }
      if (bcChanged) {
        ensureCopy().boundCall = Object.freeze(Object.assign({}, bc, {
          target: nt, thisArg: nta, boundThis: nbt, args: nArgs, boundArgs: nBArgs,
        }));
      }
    }
    if (setHasId(v.ownKeyOf, fromId)) ensureCopy().ownKeyOf = remapIdSet(v.ownKeyOf, fromId, toId);
    if (setHasId(v.forInOf, fromId)) ensureCopy().forInOf = remapIdSet(v.forInOf, fromId, toId);
    if (setHasId(v.inBoundsOf, fromId)) ensureCopy().inBoundsOf = remapIdSet(v.inBoundsOf, fromId, toId);
    if (setHasId(v.inBoundsNextOf, fromId)) ensureCopy().inBoundsNextOf = remapIdSet(v.inBoundsNextOf, fromId, toId);

    memo.set(v, copy ? Object.freeze(copy) : v);
  }
  return memo.has(root) ? memo.get(root) : root;
}

function remapObjIdInCell(cell, fromId, toId) {
  if (!cell || typeof cell !== 'object' || fromId === toId) return cell;
  if (cell.copiedFrom && cell.copiedFrom.srcId === fromId) return UNMAPPABLE;
  if (cell.cwCopiedFrom && cell.cwCopiedFrom.srcId === fromId) return UNMAPPABLE;
  if (cell.proxyTarget === fromId || cell.proxyHandler === fromId) return UNMAPPABLE;
  if (Array.isArray(cell.classChain) && cell.classChain.indexOf(fromId) !== -1) return UNMAPPABLE;

  let copy = null;
  const ensureCopy = () => {
    if (!copy) copy = Object.assign({}, cell);
    return copy;
  };
  if (cell.proto === fromId) ensureCopy().proto = toId;
  if (cell.protos) {
    if (typeof cell.protos.has === 'function') {
      if (cell.protos.has(fromId)) ensureCopy().protos = remapIdSet(cell.protos, fromId, toId);
    } else if (Array.isArray(cell.protos) && cell.protos.indexOf(fromId) !== -1) {
      ensureCopy().protos = Object.freeze(cell.protos.map((p) => (p === fromId ? toId : p)));
    }
  }
  const maps = D.CELL_VALUE_MAPS;
  for (let mi = 0; mi < maps.length; mi++) {
    const mName = maps[mi];
    const obj = cell[mName];
    if (!obj) continue;
    let out = null;
    for (const k in obj) {
      if (!Object.prototype.hasOwnProperty.call(obj, k)) continue;
      const v = obj[k];
      const nv = remapObjIdInVal(v, fromId, toId);
      if (nv === UNMAPPABLE) return UNMAPPABLE;
      if (nv !== v) {
        if (!out) out = Object.assign(Object.create(null), obj);
        out[k] = nv;
      }
    }
    if (out) ensureCopy()[mName] = Object.freeze(out);
  }
  return copy ? Object.freeze(copy) : cell;
}

function remapObjIdInFieldDelta(delta, fromId, toId) {
  if (!delta || !Array.isArray(delta.entries) || fromId === toId) return delta;
  let nextEntries = null;
  for (let i = 0; i < delta.entries.length; i++) {
    const e = delta.entries[i];
    if (!e || (!e.hasVal && !e.keyMeta)) continue;
    const nv = e.hasVal ? remapObjIdInVal(e.val, fromId, toId) : e.val;
    if (nv === UNMAPPABLE) return UNMAPPABLE;
    const nk = e.keyMeta ? remapObjIdInVal(e.keyMeta, fromId, toId) : e.keyMeta;
    if (nk === UNMAPPABLE) return UNMAPPABLE;
    if (nv !== e.val || nk !== e.keyMeta) {
      if (!nextEntries) nextEntries = delta.entries.slice();
      nextEntries[i] = Object.freeze(Object.assign({}, e, { val: nv, keyMeta: nk }));
    }
  }
  if (!nextEntries) return delta;
  return Object.freeze(Object.assign({}, delta, { entries: Object.freeze(nextEntries) }));
}

function remapObjIdInPatchMap(patch, fromId, toId) {
  if (!patch || patch.size === 0 || fromId === toId) return patch;
  let changed = false;
  const out = new Map();
  for (const [k, cell] of patch) {
    const nk = k === fromId ? toId : k;
    if (nk !== k) {
      if (patch.has(toId)) return UNMAPPABLE;
      changed = true;
    }
    const nc = remapObjIdInCell(cell, fromId, toId);
    if (nc === UNMAPPABLE) return UNMAPPABLE;
    if (nc !== cell) changed = true;
    out.set(nk, nc);
  }
  return changed ? out : patch;
}

function remapObjIdInFieldPatchMap(fPatch, fromId, toId) {
  if (!fPatch || fPatch.size === 0 || fromId === toId) return fPatch;
  let changed = false;
  const out = new Map();
  for (const [k, delta] of fPatch) {
    const nk = k === fromId ? toId : k;
    if (nk !== k) {
      if (fPatch.has(toId)) return UNMAPPABLE;
      changed = true;
    }
    const nd = remapObjIdInFieldDelta(delta, fromId, toId);
    if (nd === UNMAPPABLE) return UNMAPPABLE;
    if (nd !== delta) changed = true;
    out.set(nk, nd);
  }
  return changed ? out : fPatch;
}

function remapObjIdInKeyList(list, fromId, toId) {
  if (!list || list.length === 0 || fromId === toId) return list;
  let next = null;
  for (let i = 0; i < list.length; i++) {
    if (list[i] === fromId) {
      if (!next) next = list.slice();
      next[i] = toId;
    }
  }
  return next || list;
}

function cellHasAnyObjIdRef(cell, objId) {
  if (!cell || typeof cell !== 'object') return false;
  if (cell.proxyTarget === objId || cell.proxyHandler === objId) return true;
  if (cellMentionsObjId(cell, objId)) return true;
  const maps = D.CELL_VALUE_MAPS;
  for (let mi = 0; mi < maps.length; mi++) {
    const m = cell[maps[mi]];
    if (!m) continue;
    for (const k in m) {
      if (valHasAnyObjIdRef(m[k], objId)) return true;
    }
  }
  return false;
}

module.exports = Object.freeze({
  CTOR_THIS_CANON,
  UNMAPPABLE,
  valHasAnyObjIdRef,
  cellHasAnyObjIdRef,
  remapObjIdInVal,
  remapObjIdInCell,
  remapObjIdInPatchMap,
  remapObjIdInFieldPatchMap,
  remapObjIdInKeyList,
});
