// domain/state-merge.js — Precision-preserving variant state merging,
// dead-register merging, live-state subsumption, and variant similarity scoring.
//
// Pure functions; strictly iterative; zero catch clauses; zero cycles.

'use strict';

const {
  hashOverlayKey,
  trieGet,
  trieGetHashed,
  trieGetDiffPairHashed,
  trieSize,
  trieForEachDiff,
  trieForEachLeftDiff,
  overlayToTrie,
  overlayGetRaw,
  overlayMergeMap,
} = require('./hamt.js');
const {
  V,
  labelsEqual,
  sanitizedForEqual,
  sanitizedForEqualModuloAutoNonSpecial,
  sanitizedForLeq,
  formulaHasSym,
  allTypeNames,
  PLAIN_JS_OPAQUE_TYPES,
  isUntypedOpaque,
} = require('./product.js');
const {
  CELL_VALUE_MAPS,
  cellMeta,
  findFieldMapDiffKeys,
  cellProtos,
  cellProtosEqual,
  isDomCellKey,
  cloneHeapCell,
  joinObject,
  objectCellLeq,
  valueEquivalentForMerge,
  valueMapEquivalentForMerge,
} = require('./heap.js');
const SMT = require('../smt.js');
const { bottom, disjunctVariants, truthiness } = require('./value-core.js');
const { leq } = require('./value-order.js');
const { join } = require('./value.js');
const { joinDynIdx, dynIdxLeq, concreteKeyDynEntrySatisfied, sameDynIdxKeys } = require('./dyn-idx.js');
const { joinDenseRel, denseRelLeq, prevElemSpecialMask } = require('./dense-rel.js');

// DOM element fields whose distinct concrete/optional values must never be
// merged across branches on `cel:` cells (tag/link identity, CSP URLs, style,
// form/DOM-clobbering properties).
const CEL_IDENTITY_OR_URL_FIELDS = new Set([
  'tagName', 'nodeName', 'localName', 'type', 'rel', 'as',
  'href', 'src', 'action', 'formAction', 'srcdoc', 'srcset', 'poster',
  'data', 'integrity', 'nonce', 'crossOrigin', 'sandbox', 'target', 'style',
  'value', 'name', 'id',
]);
const {
  EMPTY_THROWS,
  collectTopConjunctsAst,
  buildAstHashBucket,
  astBucketHas,
  joinEpochs,
  epochLeq,
  epochEquals,
  joinThrows,
  throwsLeq,
} = require('./state.js');

const _throwsSubCacheByDb = new WeakMap();
const _throwsSubCacheNoDb = new WeakMap();

function throwsSubsume(bigger, smaller, db, ignoreAssumptions) {
  const tb = bigger || EMPTY_THROWS;
  const ts = smaller || EMPTY_THROWS;
  if (ts === tb) return true;
  if (!ts.definite && tb.definite) return false;
  const tsMay = !!(ts.may || ts.definite);
  const tbMay = !!(tb.may || tb.definite);
  if (tsMay && !tbMay) return false;
  if (ts.pending && ts.pending.kind !== V.BOTTOM) {
    if (!tb.pending || tb.pending.kind === V.BOTTOM) return false;
    if (ts.pending !== tb.pending) {
      const cacheable = Object.isFrozen(tb.pending) && Object.isFrozen(ts.pending);
      let byS = null;
      let prevMask = 0;
      const knownBit = ignoreAssumptions ? 4 : 1;
      const valBit = ignoreAssumptions ? 8 : 2;
      if (cacheable) {
        let byB = db ? _throwsSubCacheByDb.get(db) : _throwsSubCacheNoDb;
        if (!byB && db) { byB = new WeakMap(); _throwsSubCacheByDb.set(db, byB); }
        byS = byB.get(tb.pending);
        if (byS) {
          prevMask = byS.get(ts.pending) || 0;
          if (prevMask & knownBit) return !!(prevMask & valBit);
        } else {
          byS = new WeakMap();
          byB.set(tb.pending, byS);
        }
      }
      const ok = !!(
        leq(ts.pending, tb.pending, db, null, ignoreAssumptions) &&
        valuePreservesOpaqueTypes(ts.pending, tb.pending) &&
        valuePreservesSymFormula(ts.pending, tb.pending)
      );
      if (cacheable) {
        byS.set(ts.pending, prevMask | knownBit | (ok ? valBit : 0));
      }
      if (!ok) return false;
    }
  }
  return true;
}

const EMPTY_FROZEN_OBJ_MAP = Object.freeze(Object.create(null));

function hasFormulaRec(v) {
  if (!v) return false;
  if (v.kind !== V.DISJUNCT) return formulaHasSym(v.formula);
  if (formulaHasSym(v.formula)) return true;
  const vs = v.variants;
  if (!Array.isArray(vs)) return false;
  let stack = null;
  for (let i = 0; i < vs.length; i++) {
    const cur = vs[i];
    if (!cur) continue;
    if (formulaHasSym(cur.formula)) return true;
    if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
      if (!stack) stack = [];
      for (let j = 0; j < cur.variants.length; j++) stack.push(cur.variants[j]);
    }
  }
  while (stack && stack.length > 0) {
    const cur = stack.pop();
    if (!cur) continue;
    if (formulaHasSym(cur.formula)) return true;
    if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
      for (let i = 0; i < cur.variants.length; i++) stack.push(cur.variants[i]);
    }
  }
  return false;
}

function hasObjectRefRec(v) {
  if (!v) return false;
  if (v.kind === V.OBJECT) return true;
  if (v.kind !== V.DISJUNCT || !Array.isArray(v.variants)) return false;
  const vs = v.variants;
  let stack = null;
  for (let i = 0; i < vs.length; i++) {
    const cur = vs[i];
    if (!cur) continue;
    if (cur.kind === V.OBJECT) return true;
    if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
      if (!stack) stack = [];
      for (let j = 0; j < cur.variants.length; j++) stack.push(cur.variants[j]);
    }
  }
  while (stack && stack.length > 0) {
    const cur = stack.pop();
    if (!cur) continue;
    if (cur.kind === V.OBJECT) return true;
    if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
      for (let i = 0; i < cur.variants.length; i++) stack.push(cur.variants[i]);
    }
  }
  return false;
}

function hasClosureRec(v) {
  if (!v) return false;
  if (v.kind === V.CLOSURE) return true;
  if (v.kind !== V.DISJUNCT || !Array.isArray(v.variants)) return false;
  const vs = v.variants;
  let stack = null;
  for (let i = 0; i < vs.length; i++) {
    const cur = vs[i];
    if (!cur) continue;
    if (cur.kind === V.CLOSURE) return true;
    if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
      if (!stack) stack = [];
      for (let j = 0; j < cur.variants.length; j++) stack.push(cur.variants[j]);
    }
  }
  while (stack && stack.length > 0) {
    const cur = stack.pop();
    if (!cur) continue;
    if (cur.kind === V.CLOSURE) return true;
    if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
      for (let i = 0; i < cur.variants.length; i++) stack.push(cur.variants[i]);
    }
  }
  return false;
}

const _normPathAstMemo = new WeakMap();

function normPathAstForMerge(p) {
  if (!p) return null;
  const hit = _normPathAstMemo.get(p);
  if (hit !== undefined) return hit;
  let ast = SMT.astOf(p);
  if (ast && ast.op === 'or' && Array.isArray(ast.args) && ast.args.length === 2) {
    const a = ast.args[0], b = ast.args[1];
    const eq = SMT.astEquals;
    if (eq && ((a && a.op === 'not' && a.args && a.args.length === 1 && eq(a.args[0], b)) ||
               (b && b.op === 'not' && b.args && b.args.length === 1 && eq(b.args[0], a)))) {
      ast = null;
    }
  }
  if (Object.isFrozen(p)) _normPathAstMemo.set(p, ast);
  return ast;
}

function sameNormPathForMerge(pA, pB) {
  if (pA === pB) return true;
  const astA = normPathAstForMerge(pA);
  const astB = normPathAstForMerge(pB);
  if (astA === astB) return true;
  if (!astA || !astB) return false;
  return SMT.astEquals(astA, astB);
}

function pathsCollapseCleanly(a, b) {
  if (!a || !b || a.incompatible || b.incompatible) return false;
  const astA = SMT.astOf(a);
  const astB = SMT.astOf(b);
  if (!astA || !astB) return false;
  // Fast O(1) direct complement check before splitting conjuncts.
  if ((astA.op === 'not' && astA.args && astA.args.length === 1 && SMT.astEquals(astA.args[0], astB)) ||
      (astB.op === 'not' && astB.args && astB.args.length === 1 && SMT.astEquals(astB.args[0], astA))) {
    return true;
  }
  const ca = collectTopConjunctsAst(astA);
  const cb = collectTopConjunctsAst(astB);
  if (ca.length !== cb.length) return false;
  const cbMap = buildAstHashBucket(cb);
  const seenCommon = new Map();
  let remA = null;
  for (let i = 0; i < ca.length; i++) {
    const ci = ca[i];
    if (astBucketHas(cbMap, ci) && !astBucketHas(seenCommon, ci)) {
      const h = SMT.astHash(ci);
      let bk = seenCommon.get(h);
      if (!bk) { bk = []; seenCommon.set(h, bk); }
      bk.push(ci);
    } else {
      if (remA !== null) return false;
      remA = ci;
    }
  }
  if (remA === null) return false;
  let remB = null;
  for (let i = 0; i < cb.length; i++) {
    const ci = cb[i];
    if (!astBucketHas(seenCommon, ci)) {
      if (remB !== null) return false;
      remB = ci;
    }
  }
  if (remB === null) return false;
  return !!((remA.op === 'not' && remA.args && remA.args.length === 1 && SMT.astEquals(remA.args[0], remB)) ||
    (remB.op === 'not' && remB.args && remB.args.length === 1 && SMT.astEquals(remB.args[0], remA)));
}

// Classify a value as strictly callable ('fn'), strictly non-callable object ('obj'),
// or mixed/primitive/unknown ('') per ECMA-262 §13.5.3 `typeof` and §20.2.3
// (`typeof Function.prototype === 'function'`).
function valueCallabilityTag(v, db) {
  if (!v || v.kind === V.BOTTOM) return '';
  const vs = disjunctVariants(v);
  let tag = null;
  for (let i = 0; i < vs.length; i++) {
    const u = vs[i];
    if (!u || u.kind === V.BOTTOM) continue;
    let ut = null;
    if (u.kind === V.CLOSURE || u.kind === V.BOUND_METHOD || u.boundCall) {
      ut = 'fn';
    } else if (u.kind === V.OBJECT) {
      ut = ((u.typeName && u.typeName.startsWith('class:')) || u.objId === 'builtin:Function.prototype') ? 'fn' : 'obj';
    } else if (u.kind === V.KEY_LIST) {
      ut = 'obj';
    } else if (u.kind === V.OPAQUE) {
      if (u.typeName) {
        const tns = allTypeNames(u);
        for (const tn of tns) {
          let ct = null;
          if (tn === 'Function') ct = 'fn';
          else if (tn === 'String' || tn === 'Number' || tn === 'Boolean' || tn === 'Symbol' || tn === 'BigInt') return '';
          else if (db && db.types && Object.prototype.hasOwnProperty.call(db.types, tn)) {
            const td = db.types[tn];
            ct = (td && (td.call || td.construct)) ? 'fn' : 'obj';
          } else if (tn.startsWith('Global') && tn.endsWith('Ctor')) {
            ct = 'fn';
          } else {
            ct = 'obj';
          }
          if (ut === null) ut = ct;
          else if (ut !== ct) return '';
        }
      } else if (u.objectOrNull) {
        ut = 'obj';
      } else {
        return '';
      }
    } else {
      return '';
    }
    if (!ut) return '';
    if (tag === null) tag = ut;
    else if (tag !== ut) return '';
  }
  return tag || '';
}

function hasCallabilityConflict(va, vb, db) {
  const ca = valueCallabilityTag(va, db);
  if (!ca) return false;
  const cb = valueCallabilityTag(vb, db);
  return !!cb && ca !== cb;
}

function plainDataObjectRefsMergeable(va, vb, heapA, heapB, ctrlProps, typeDB, isPropCtrlForCell) {
  if (!heapA || !heapB) return false;
  let hasNonObj = false;
  const collectIds = (root, out) => {
    const stk = [root];
    while (stk.length > 0) {
      const cur = stk.pop();
      if (!cur || cur.kind === V.BOTTOM) continue;
      if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
        for (let i = 0; i < cur.variants.length; i++) stk.push(cur.variants[i]);
        continue;
      }
      if (cur.kind === V.CONCRETE && cur.value === undefined) continue;
      if (cur.kind === V.OPAQUE || cur.kind === V.TOP) {
        if (cur.domCell || cur.boundCall || cur._promiseBox || valueCallabilityTag(cur, typeDB) === 'fn') return false;
        hasNonObj = true;
        continue;
      }
      if (cur.kind !== V.OBJECT || !cur.objId || typeof cur.objId !== 'string') return false;
      if (cur.typeName && cur.typeName.startsWith('class:')) return false;
      if (cur.objId.startsWith('builtin:') || cur.objId.startsWith('dom:')) return false;
      out.add(cur.objId);
    }
    return out.size > 0;
  };
  const idsA = new Set();
  const idsB = new Set();
  if (!collectIds(va, idsA) || !collectIds(vb, idsB)) return false;
  const allCells = [];
  const allIds = [];
  const checkSet = (ids, heap) => {
    for (const id of ids) {
      const c = overlayGetRaw(heap, id);
      if (!c || (c.kind !== 'Object' && c.kind !== 'object' && c.kind !== 'Array')) return false;
      if (c.getters || c.setters || cellMeta(c, 'hasAccessor')) return false;
      if (c.protoUnknown || cellMeta(c, 'protoOpaque')) return false;
      allCells.push(c);
      allIds.push(id);
    }
    return true;
  };
  if (!checkSet(idsA, heapA) || !checkSet(idsB, heapB)) return false;
  if (ctrlProps && ctrlProps.size > 0 && allCells.length > 0) {
    const propActiveForAny = (cp) => {
      if (!isPropCtrlForCell) return true;
      for (let i = 0; i < allIds.length; i++) {
        if (isPropCtrlForCell(allIds[i], cp)) return true;
      }
      return false;
    };
    if (hasNonObj) {
      for (const cp of ctrlProps) {
        if (!propActiveForAny(cp)) continue;
        for (let i = 0; i < allCells.length; i++) {
          if (allCells[i].fields && Object.prototype.hasOwnProperty.call(allCells[i].fields, cp)) {
            return false;
          }
        }
      }
    } else if (allCells.length > 1) {
      const ref0 = allCells[0];
      for (const cp of ctrlProps) {
        if (!propActiveForAny(cp)) continue;
        const v0 = (ref0.fields && Object.prototype.hasOwnProperty.call(ref0.fields, cp)) ? ref0.fields[cp] : null;
        for (let i = 1; i < allCells.length; i++) {
          const ci = allCells[i];
          const vi = (ci.fields && Object.prototype.hasOwnProperty.call(ci.fields, cp)) ? ci.fields[cp] : null;
          if (v0 === vi) continue;
          if (!v0 || !vi || !valueEquivalentForMerge(v0, vi)) return false;
        }
      }
    }
  }
  return true;
}

function sameObjRefSigSet(va, vb) {
  const extract = (root) => {
    const sigs = new Set();
    const stk = [root];
    while (stk.length > 0) {
      const cur = stk.pop();
      if (!cur || cur.kind === V.BOTTOM) continue;
      if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
        for (let i = 0; i < cur.variants.length; i++) stk.push(cur.variants[i]);
        continue;
      }
      if (cur.kind === V.CLOSURE) return null;
      if (cur.kind === V.OPAQUE && (cur.domCell || cur._promiseBox)) return null;
      if (cur.kind !== V.OBJECT) continue;
      if (!cur.objId || typeof cur.objId !== 'string') return null;
      const lbl = cur.labels && cur.labels.size > 0 ? Array.from(cur.labels).sort().join(',') : '';
      const san = cur.sanitizedFor && cur.sanitizedFor.size > 0 ? Array.from(cur.sanitizedFor).sort().join(',') : '';
      const ipk = cur.implicitProtoKey || '';
      const vid = cur.valId || '';
      sigs.add(cur.objId + '|' + lbl + '|' + san + '|' + ipk + '|' + vid);
    }
    return sigs.size > 0 ? sigs : null;
  };
  const sa = extract(va);
  if (!sa) return false;
  const sb = extract(vb);
  if (!sb || sa.size !== sb.size) return false;
  for (const s of sa) {
    if (!sb.has(s)) return false;
  }
  return true;
}

// Check whether `va` and `vb` carry the exact same set of recency-normalized
// allocation-site object refs (ignoring `#r` summary suffix) AND identical
// non-Object sibling variants, with equal top-level labels/sanitization and
// zero closures/DOM/promise-box opaques. Collapses 2^K loop recency permutations
// like `Disj[A#r, B]` vs `Disj[A, B#r]` on the same path with zero aliasing loss.
function sameRecencyObjSigSet(va, vb) {
  if (!va || !vb) return false;
  if (!labelsEqual(va, vb) || !sanitizedForEqual(va.sanitizedFor, vb.sanitizedFor)) return false;
  const extract = (root) => {
    const objSigs = new Set();
    const nonObjs = [];
    const stk = [root];
    while (stk.length > 0) {
      const cur = stk.pop();
      if (!cur || cur.kind === V.BOTTOM) continue;
      if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
        for (let i = 0; i < cur.variants.length; i++) stk.push(cur.variants[i]);
        continue;
      }
      if (cur.kind === V.CLOSURE) return null;
      if (cur.kind === V.OPAQUE && (cur.domCell || cur.boundCall || cur._promiseBox)) return null;
      if (cur.kind === V.OBJECT) {
        if (!cur.objId || typeof cur.objId !== 'string') return null;
        const baseId = cur.objId.endsWith('#r') ? cur.objId.slice(0, -2) : cur.objId;
        const lbl = cur.labels && cur.labels.size > 0 ? Array.from(cur.labels).sort().join(',') : '';
        const san = cur.sanitizedFor && cur.sanitizedFor.size > 0 ? Array.from(cur.sanitizedFor).sort().join(',') : '';
        const ipk = cur.implicitProtoKey || '';
        const vid = cur.valId || '';
        objSigs.add(baseId + '|' + (cur.typeName || '') + '|' + lbl + '|' + san + '|' + ipk + '|' + vid);
      } else {
        nonObjs.push(cur);
      }
    }
    return objSigs.size > 0 ? { objSigs, nonObjs } : null;
  };
  const ra = extract(va);
  if (!ra) return false;
  const rb = extract(vb);
  if (!rb || ra.objSigs.size !== rb.objSigs.size || ra.nonObjs.length !== rb.nonObjs.length) return false;
  for (const s of ra.objSigs) {
    if (!rb.objSigs.has(s)) return false;
  }
  if (ra.nonObjs.length > 0) {
    const used = new Uint8Array(rb.nonObjs.length);
    for (let i = 0; i < ra.nonObjs.length; i++) {
      let matched = false;
      for (let j = 0; j < rb.nonObjs.length; j++) {
        if (!used[j] && (ra.nonObjs[i] === rb.nonObjs[j] || valueEquivalentForMerge(ra.nonObjs[i], rb.nonObjs[j]))) {
          used[j] = 1;
          matched = true;
          break;
        }
      }
      if (!matched) return false;
    }
  }
  return true;
}

function summarizeMergeVal(v) {
  if (!v) return 'null';
  if (v.kind === V.BOTTOM) return 'bot';
  if (v.kind === V.TOP) return 'top';
  if (v.kind === V.CONCRETE) {
    const flags = (v.labels && v.labels.size > 0 ? ':T' : '') +
      (v.sanitizedFor && v.sanitizedFor.size > 0 ? ':S' : '') +
      (v.formula && formulaHasSym(v.formula) ? ':F' : '');
    if (typeof v.value === 'string') return 'c:' + JSON.stringify(v.value.length > 24 ? v.value.slice(0, 24) + '...' : v.value) + flags;
    if (v.value === undefined) return 'c:undefined' + flags;
    if (v.value === null) return 'c:null' + flags;
    return 'c:' + String(v.value) + flags;
  }
  if (v.kind === V.INTERVAL) return 'Int[' + v.lo + ',' + v.hi + ']';
  if (v.kind === V.STR_PATTERN) {
    const sp = v.pattern || v;
    return 'Pat(' + (sp.prefix || '') + '*' + (sp.suffix || '') + ')';
  }
  if (v.kind === V.ONE_OF) {
    const n = Array.isArray(v.values) ? v.values.length : 0;
    const head = n > 0 ? v.values.slice(0, 4).map(x => typeof x === 'string' ? JSON.stringify(x) : String(x)).join(',') : '';
    return 'OneOf(' + n + ')[' + head + (n > 4 ? ',...' : '') + ']';
  }
  if (v.kind === V.OBJECT) return 'Obj(' + (v.objId || v.typeName || '?') + ')';
  if (v.kind === V.CLOSURE) return 'Clos(' + (v.fnId || '?') + ')';
  if (v.kind === V.BOUND_METHOD) return 'BM(' + (v.ownerType || '?') + '.' + (v.methodName || '?') + ')';
  if (v.kind === V.KEY_LIST) return 'KL(' + (v.objId || '?') + ')';
  if (v.kind === V.OPAQUE) {
    const flags = (v.jsonDecoded ? ':JD' : (v.jsonOrProto ? (v.noStringProto ? ':JPN' : ':JP') : '')) +
      (v.objectOrNull ? ':ON' : '') + (v.notArray ? ':NA' : '') +
      (v.labels && v.labels.size > 0 ? ':T' : '');
    return 'O:' + (v.typeName || '?') + flags;
  }
  if (v.kind === V.DISJUNCT && Array.isArray(v.variants)) {
    const head = v.variants.slice(0, 5).map(summarizeMergeVal).join('|');
    return 'Disj(' + v.variants.length + ')[' + head + (v.variants.length > 5 ? '|...' : '') + ']';
  }
  return String(v.kind || '?');
}

/**
 * Attempt a precision-preserving 0-diff / 1-diff merge of two variant states.
 *
 * @param {object} existing
 * @param {object} incoming
 * @param {object} [opts]
 * @returns {object | null}
 */
const _valDirectRefIdsMemo = new WeakMap();

function getValDirectRefIds(root) {
  const hit = _valDirectRefIdsMemo.get(root);
  if (hit !== undefined) return hit;
  let refs = null;
  let refSet = null;
  const pushRef = (id) => {
    if (typeof id !== 'string') return;
    if (!refs) { refs = [id]; return; }
    if (refs.length === 1) {
      if (refs[0] === id) return;
      refs.push(id);
      return;
    }
    if (!refSet) {
      if (refs.indexOf(id) !== -1) return;
      if (refs.length >= 8) {
        refSet = new Set(refs);
        refSet.add(id);
      }
      refs.push(id);
      return;
    }
    if (!refSet.has(id)) {
      refSet.add(id);
      refs.push(id);
    }
  };
  let allFrozen = Object.isFrozen(root);
  const seen = new Set();
  const stk = [root];
  while (stk.length > 0) {
    const cur = stk.pop();
    if (!cur || cur.kind === V.BOTTOM || seen.has(cur)) continue;
    seen.add(cur);
    if (allFrozen && !Object.isFrozen(cur)) allFrozen = false;
    if (cur.kind === V.OBJECT && cur.objId) pushRef(cur.objId);
    else if (cur._proxyRevokeTarget) pushRef(cur._proxyRevokeTarget);
    else if (cur.kind === V.CLOSURE) {
      if (cur.fnCell) pushRef(cur.fnCell);
      if (Array.isArray(cur.captures)) {
        if (allFrozen && !Object.isFrozen(cur.captures)) allFrozen = false;
        for (let i = 0; i < cur.captures.length; i++) {
          const cap = cur.captures[i];
          if (cap) {
            if (allFrozen && !Object.isFrozen(cap)) allFrozen = false;
            if (cap.envCellId) pushRef(cap.envCellId);
            if (cap.envCellIds) {
              if (allFrozen) allFrozen = false;
              for (const eid of cap.envCellIds) pushRef(eid);
            }
            if (cap.value && !seen.has(cap.value)) stk.push(cap.value);
          }
        }
      }
    } else if (cur.kind === V.OPAQUE && cur.domCell) {
      pushRef(cur.domCell);
      if (cur.domCell.startsWith('celchild:cel:')) pushRef(cur.domCell.slice('celchild:'.length));
    } else if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
      if (allFrozen && !Object.isFrozen(cur.variants)) allFrozen = false;
      for (let i = 0; i < cur.variants.length; i++) {
        const vv = cur.variants[i];
        if (vv && !seen.has(vv)) stk.push(vv);
      }
    }
    if (cur.boundCall) {
      if (allFrozen && !Object.isFrozen(cur.boundCall)) allFrozen = false;
      if (cur.boundCall.target) stk.push(cur.boundCall.target);
      if (cur.boundCall.thisArg) stk.push(cur.boundCall.thisArg);
      const bArgs = cur.boundCall.boundArgs || cur.boundCall.args;
      if (Array.isArray(bArgs)) {
        if (allFrozen && !Object.isFrozen(bArgs)) allFrozen = false;
        for (let i = 0; i < bArgs.length; i++) stk.push(bArgs[i]);
      }
    }
    if (cur.resolutionValue) stk.push(cur.resolutionValue);
    if (cur.rejectionValue) stk.push(cur.rejectionValue);
  }
  const out = refs ? Object.freeze(refs) : null;
  if (allFrozen) _valDirectRefIdsMemo.set(root, out);
  return out;
}

function addReachableVal(root, seenVals, addId) {
  if (!root) return;
  const rk = root.kind;
  if (rk === V.CONCRETE || rk === V.INTERVAL || rk === V.ONE_OF || rk === V.BOTTOM) {
    if (!root.boundCall && !root.resolutionValue && !root.rejectionValue && !root._proxyRevokeTarget) return;
  } else if (rk === V.OBJECT) {
    if (root.objId) addId(root.objId);
    if (!root.boundCall && !root.resolutionValue && !root.rejectionValue) return;
  } else if (rk === V.OPAQUE) {
    if (root._proxyRevokeTarget) addId(root._proxyRevokeTarget);
    else if (root.domCell) {
      addId(root.domCell);
      if (root.domCell.startsWith('celchild:cel:')) addId(root.domCell.slice('celchild:'.length));
    }
    if (!root.boundCall && !root.resolutionValue && !root.rejectionValue) return;
  }
  if (seenVals.has(root)) return;
  seenVals.add(root);
  const refs = getValDirectRefIds(root);
  if (!refs) return;
  for (let i = 0; i < refs.length; i++) addId(refs[i]);
}

const _cellDirectRefIdsMemo = new WeakMap();

function getCellDirectRefIds(c) {
  if (!c) return null;
  const hit = _cellDirectRefIdsMemo.get(c);
  if (hit !== undefined) return hit;
  let refs = null;
  let refSet = null;
  const pushRef = (id) => {
    if (typeof id !== 'string') return;
    if (!refs) { refs = [id]; return; }
    if (refs.length === 1) {
      if (refs[0] === id) return;
      refs.push(id);
      return;
    }
    if (!refSet) {
      if (refs.indexOf(id) !== -1) return;
      if (refs.length >= 8) {
        refSet = new Set(refs);
        refSet.add(id);
      }
      refs.push(id);
      return;
    }
    if (!refSet.has(id)) {
      refSet.add(id);
      refs.push(id);
    }
  };
  const ps = cellProtos(c);
  for (let i = 0; i < ps.length; i++) if (typeof ps[i] === 'string') pushRef(ps[i]);
  let seenVals = null;
  for (let mi = 0; mi < CELL_VALUE_MAPS.length; mi++) {
    const m = c[CELL_VALUE_MAPS[mi]];
    if (!m) continue;
    if (!seenVals) seenVals = new Set();
    for (const fk in m) addReachableVal(m[fk], seenVals, pushRef);
  }
  const out = refs ? Object.freeze(refs) : null;
  if (Object.isFrozen(c)) _cellDirectRefIdsMemo.set(c, out);
  return out;
}

function scanReachableCell(c, addId) {
  const refs = getCellDirectRefIds(c);
  if (!refs) return;
  for (let i = 0; i < refs.length; i++) addId(refs[i]);
}

function reachHas(r, id) {
  return (r.heapReach !== null && r.heapReach.has(id)) || (r.regReach !== null && r.regReach.has(id));
}

function computeHeapRootReach(enTrie, heapTrie, heapReachCache) {
  if (heapTrie === enTrie) return null;
  if (heapReachCache) {
    if (heapReachCache.enTrie !== enTrie) {
      heapReachCache.enTrie = enTrie;
      heapReachCache.map = new WeakMap();
    } else {
      const hit = heapReachCache.map.get(heapTrie);
      if (hit !== undefined) return hit;
    }
  }
  const reach = new Set();
  const queue = [];
  const addId = (id) => {
    if (typeof id === 'string' && !reach.has(id)) { reach.add(id); queue.push(id); }
  };
  trieForEachDiff(enTrie, heapTrie, (hk, enC, stC) => {
    if (stC && typeof hk === 'string' &&
        (enC !== undefined || isDomCellKey(hk) || hk.startsWith('builtin:') || hk.startsWith('env:') || stC.kind === 'ClosureCell')) {
      addId(hk);
    }
    return true;
  });
  for (let qi = 0; qi < queue.length; qi++) {
    const id = queue[qi];
    const enC = trieGet(enTrie, id);
    const stC = trieGet(heapTrie, id);
    if (stC === enC) continue;
    scanReachableCell(stC, addId);
  }
  const res = reach.size > 0 ? reach : null;
  if (heapReachCache) {
    heapReachCache.map.set(heapTrie, res);
  }
  return res;
}

function getOrCreateReachEntry(st, enTrie, liveRegs, reachCache, heapReachCache) {
  const regsTrie = overlayToTrie(st.regs);
  const heapTrie = overlayToTrie(st.heap);
  if (reachCache) {
    const cached = reachCache.get(st);
    if (cached && cached.regsTrie === regsTrie && cached.heapTrie === heapTrie) {
      return cached;
    }
  }
  const entry = {
    regsTrie,
    heapTrie,
    heapReach: computeHeapRootReach(enTrie, heapTrie, heapReachCache),
    regReach: null,
    seenVals: new Set(),
    queue: [],
    qi: 0,
    liveIter: liveRegs ? liveRegs.values() : null,
    extraDone: false,
    done: false,
  };
  if (reachCache) reachCache.set(st, entry);
  return entry;
}

function advanceReachEntry(entry, targetId, st, enTrie, keepDeadRegs) {
  const heapReach = entry.heapReach;
  const addId = (id) => {
    if (typeof id !== 'string' || (heapReach !== null && heapReach.has(id))) return;
    if (!entry.regReach) entry.regReach = new Set();
    if (!entry.regReach.has(id)) {
      entry.regReach.add(id);
      entry.queue.push(id);
    }
  };
  if (entry.liveIter !== null) {
    for (let next = entry.liveIter.next(); !next.done; next = entry.liveIter.next()) {
      addReachableVal(trieGet(entry.regsTrie, next.value), entry.seenVals, addId);
      if (targetId !== null && entry.regReach !== null && entry.regReach.has(targetId)) return true;
    }
    entry.liveIter = null;
  }
  if (!entry.extraDone) {
    entry.extraDone = true;
    if (keepDeadRegs instanceof Set) {
      for (const r of keepDeadRegs) addReachableVal(trieGet(entry.regsTrie, r), entry.seenVals, addId);
    }
    const stThrows = st.throws || EMPTY_THROWS;
    if (stThrows.pending) addReachableVal(stThrows.pending, entry.seenVals, addId);
    const dm = st.dynIdx;
    if (dm) {
      for (const dk in dm) {
        const de = dm[dk];
        if (de) {
          addReachableVal(de.val, entry.seenVals, addId);
          addReachableVal(de.obj, entry.seenVals, addId);
          addReachableVal(de.key, entry.seenVals, addId);
        }
      }
    }
    if (targetId !== null && entry.regReach !== null && entry.regReach.has(targetId)) return true;
  }
  while (entry.qi < entry.queue.length) {
    const id = entry.queue[entry.qi++];
    const enC = trieGet(enTrie, id);
    const stC = trieGet(entry.heapTrie, id);
    if (stC === enC) continue;
    scanReachableCell(stC, addId);
    if (targetId !== null && entry.regReach !== null && entry.regReach.has(targetId)) return true;
  }
  entry.done = true;
  entry.seenVals = null;
  entry.queue = null;
  return false;
}

function isCellReachableInState(st, targetId, enTrie, liveRegs, keepDeadRegs, reachCache, heapReachCache) {
  const entry = getOrCreateReachEntry(st, enTrie, liveRegs, reachCache, heapReachCache);
  if ((entry.heapReach !== null && entry.heapReach.has(targetId)) ||
      (entry.regReach !== null && entry.regReach.has(targetId))) {
    return true;
  }
  if (entry.done) return false;
  return advanceReachEntry(entry, targetId, st, enTrie, keepDeadRegs);
}

function computeSingleStateReachable(st, enTrie, liveRegs, keepDeadRegs, reachCache, heapReachCache) {
  const entry = getOrCreateReachEntry(st, enTrie, liveRegs, reachCache, heapReachCache);
  if (!entry.done) {
    advanceReachEntry(entry, null, st, enTrie, keepDeadRegs);
  }
  return entry;
}

// --- Hoisted pure merge predicates (module scope to avoid per-call closures) ---

function specialKeyBits(v) {
  if (!v || v.kind === V.BOTTOM) return 0;
  if (v.kind === V.CONCRETE) {
    if (typeof v.value !== 'string') return 0;
    if (v.value === '__proto__') return 1;
    if (v.value === 'constructor') return 2;
    if (v.value === 'prototype') return 4;
    return 0;
  }
  let bits = 0;
  const stk = [v];
  while (stk.length > 0) {
    const cur = stk.pop();
    if (!cur || cur.kind === V.BOTTOM) continue;
    if (cur.kind === V.CONCRETE && typeof cur.value === 'string') {
      if (cur.value === '__proto__') bits |= 1;
      else if (cur.value === 'constructor') bits |= 2;
      else if (cur.value === 'prototype') bits |= 4;
    } else if (cur.kind === V.ONE_OF && Array.isArray(cur.values)) {
      for (let i = 0; i < cur.values.length; i++) {
        const x = cur.values[i];
        if (x === '__proto__') bits |= 1;
        else if (x === 'constructor') bits |= 2;
        else if (x === 'prototype') bits |= 4;
      }
    } else if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
      for (let i = 0; i < cur.variants.length; i++) stk.push(cur.variants[i]);
    }
  }
  return bits;
}

function hasSpecialProtoKeyConflict(va, vb) {
  const ba = specialKeyBits(va);
  const bb = specialKeyBits(vb);
  return (ba !== 0 || bb !== 0) && ba !== bb;
}

function hasPathConstrainedFormula(v, pa, pb) {
  if (!v) return false;
  const sa = pa && pa.sorts ? pa.sorts : null;
  const sb = pb && pb.sorts ? pb.sorts : null;
  if (!sa && !sb) return false;
  if (v.kind !== V.DISJUNCT) {
    const s = v.formula && v.formula.sorts;
    if (!s) return false;
    for (const sn in s) {
      if ((sa && Object.prototype.hasOwnProperty.call(sa, sn)) ||
          (sb && Object.prototype.hasOwnProperty.call(sb, sn))) {
        return true;
      }
    }
    return false;
  }
  const stack = [v];
  while (stack.length > 0) {
    const cur = stack.pop();
    if (!cur) continue;
    if (cur.formula && cur.formula.sorts) {
      for (const sn in cur.formula.sorts) {
        if ((sa && Object.prototype.hasOwnProperty.call(sa, sn)) ||
            (sb && Object.prototype.hasOwnProperty.call(sb, sn))) {
          return true;
        }
      }
    }
    if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
      for (let i = 0; i < cur.variants.length; i++) stack.push(cur.variants[i]);
    }
  }
  return false;
}

// ECMA-262 §6.1.2: pure Opaque('Boolean') is the canonical finite 2-element
// Boolean domain {false, true} (former OneOf([false, true])), so control-flow
// and merge guards must treat it as a finite primitive set, NOT as an
// unbounded non-discriminating opaque value.
function isFiniteBoolTop(v) {
  return !!(v && v.kind === V.OPAQUE && v.typeName === 'Boolean' && !(v.typeNames && v.typeNames.size > 1));
}

function hasConcretePrimVal(v, ignoreUndef) {
  if (!v || v.kind === V.BOTTOM) return false;
  if (v.kind === V.CONCRETE) return !(ignoreUndef && v.value === undefined);
  if (v.kind === V.ONE_OF) {
    if (!ignoreUndef) return true;
    return Array.isArray(v.values) && v.values.some(x => x !== undefined);
  }
  if (isFiniteBoolTop(v)) return true;
  if (v.kind === V.DISJUNCT && Array.isArray(v.variants)) {
    for (let i = 0; i < v.variants.length; i++) {
      if (hasConcretePrimVal(v.variants[i], ignoreUndef)) return true;
    }
  }
  return false;
}

function sameTopFormula(a, b) {
  if (!a || !b || !a.formula || !b.formula) return false;
  if (!!a.formula.witnessOnly !== !!b.formula.witnessOnly) return false;
  if (a.formula === b.formula) return true;
  const astA = SMT.astOf(a.formula);
  const astB = SMT.astOf(b.formula);
  if (astA && astB) return SMT.astEquals(astA, astB);
  return a.formula.expr === b.formula.expr;
}

function isFalsyPrimOneOf(v) {
  return !!(
    v && v.kind === V.ONE_OF && Array.isArray(v.values) && v.values.length > 0 &&
    truthiness(v) === false &&
    (!v.sanitizedFor || v.sanitizedFor.size === 0) &&
    !hasFormulaRec(v)
  );
}

function sameExactFormula(va, vb) {
  let refAst = null;
  const checkAll = (root) => {
    let count = 0;
    const stack = [root];
    while (stack.length > 0) {
      const cur = stack.pop();
      if (!cur || cur.kind === V.BOTTOM) continue;
      if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
        for (let i = 0; i < cur.variants.length; i++) stack.push(cur.variants[i]);
        continue;
      }
      count++;
      if (!cur.formula) return false;
      const ast = SMT.astOf(cur.formula);
      if (!ast) return false;
      if (refAst === null) refAst = ast;
      else if (!SMT.astEquals(refAst, ast)) return false;
    }
    return count > 0;
  };
  return checkAll(va) && checkAll(vb);
}

function cellKindsMatch(ka, kb) {
  if (ka === kb) return true;
  return (ka === 'Object' || ka === 'object') && (kb === 'Object' || kb === 'object');
}

function isMergeableMetaKey(mk, isArr, isSummaryAcc) {
  return (
    mk === 'computedWrite' || mk === 'computedWriteKey' || mk === 'cwMaybeAbsent' ||
    mk === 'cwSpecialTracked' || mk === 'cwProto' || mk === 'cwCtor' || mk === 'cwPrototype' ||
    mk === 'cwCallableTracked' || mk === 'cwCallableKey' ||
    mk === 'any' || mk === 'widened' || mk === 'hasDeletedProp' ||
    mk === 'lengthShrunk' || mk === 'hasHoles' ||
    mk === 'domSubtreeHtml' || mk === 'domParentCell' ||
    mk === 'domChildCleared' || mk === 'domSubtreeChildren' ||
    mk === 'domExactChildren' || mk === 'domExactTag' ||
    (isArr && mk === 'writer') ||
    (isSummaryAcc && (mk.startsWith('key:') || mk === 'namedKey'))
  );
}

function hasConcretePrimDiff(v) {
  if (!v || v.kind === V.BOTTOM) return false;
  if (v.kind === V.CONCRETE || v.kind === V.ONE_OF || isFiniteBoolTop(v)) return true;
  if (v.kind === V.DISJUNCT && Array.isArray(v.variants)) {
    for (let i = 0; i < v.variants.length; i++) {
      if (hasConcretePrimDiff(v.variants[i])) return true;
    }
  }
  return false;
}

function setsEq(sa, sb) {
  if (sa === sb) return true;
  if (!sa || !sb || sa.size !== sb.size) return false;
  for (const x of sa) if (!sb.has(x)) return false;
  return true;
}

function cellLabelSig(c) {
  let ls = null;
  const addV = (v) => {
    if (v && v.labels && v.labels.size > 0) {
      if (!ls) ls = new Set();
      for (const l of v.labels) ls.add(l);
    }
  };
  if (c.fields) {
    for (const k in c.fields) addV(c.fields[k]);
  }
  if (c.meta) {
    addV(c.meta.any);
    addV(c.meta.computedWrite);
    addV(c.meta.opaqueSource);
  }
  return (!ls || ls.size === 0) ? '' : Array.from(ls).sort().join(',');
}

function cellsHaveDiffObjRefForWitness(ca, cb) {
  const fa = ca && ca.fields;
  const fb = cb && cb.fields;
  if (fa !== fb) {
    if (fa) {
      for (const f in fa) {
        const va = fa[f];
        const vb = fb ? fb[f] : undefined;
        if (va !== vb && hasObjectRefRec(va) && hasObjectRefRec(vb)) return true;
      }
    }
    if (fb) {
      for (const f in fb) {
        if (fa && Object.prototype.hasOwnProperty.call(fa, f)) continue;
        if (hasObjectRefRec(fb[f])) return true;
      }
    }
  }
  const ma = ca && ca.meta;
  const mb = cb && cb.meta;
  if (ma !== mb) {
    if (ma) {
      for (const m in ma) {
        const va = ma[m];
        const vb = mb ? mb[m] : undefined;
        if (va !== vb && hasObjectRefRec(va) && hasObjectRefRec(vb)) return true;
      }
    }
    if (mb) {
      for (const m in mb) {
        if (ma && Object.prototype.hasOwnProperty.call(ma, m)) continue;
        if (hasObjectRefRec(mb[m])) return true;
      }
    }
  }
  return false;
}

const _mergeDiffPair = [undefined, undefined];

function tryMergeVariantStates(existing, incoming, opts) {
  const {
    liveRegs = null,
    liveRegsHashed = null,
    keepDeadRegs = null,
    deadOnlyKeepHashed = null,
    noMergeRegs = null,
    ctrlRegs = null,
    ctrlProps = null,
    singleUseReadRegs = null,
    branchOnlyRegs = null,
    entryHeap = null,
    ctrlLengthRegs = null,
    ctrlPropScope = null,
    diagOut = null,
    typeDB = null,
    inLoopBlock = false,
    reachCache = null,
    heapReachCache = null,
    mergeWitness = null,
  } = opts || {};
  const reject = (reason, key, va, vb) => {
    if (diagOut) {
      diagOut.reason = reason;
      diagOut.key = key || null;
      diagOut.samplePair = (va !== undefined || vb !== undefined)
        ? [summarizeMergeVal(va), summarizeMergeVal(vb)]
        : null;
    }
    return null;
  };
  const rejectBool = (reason, key, va, vb) => {
    if (diagOut) {
      diagOut.reason = reason;
      diagOut.key = key || null;
      diagOut.samplePair = (va !== undefined || vb !== undefined)
        ? [summarizeMergeVal(va), summarizeMergeVal(vb)]
        : null;
    }
    return false;
  };
  let diffReg = null;
  let diffField = null;
  let extraDiffRegs = null;
  let extraDiffFields = null;
  let totalDiffs = 0;
  let freshIncomingHeapKeys = null;
  let deadHeapMerges = null;
  let diffPending = false;
  let diffMetaScalar = false;
  let diffThrowsMay = false;
  const isDynEntryDead = (dk, entry) => {
    if (!liveRegs || keepDeadRegs) return false;
    const nul = dk.indexOf('\0');
    if (nul < 0) return false;
    const p1 = dk.slice(0, nul);
    const p2 = dk.slice(nul + 1);
    const dead1 = p1.startsWith('r:') && !liveRegs.has(p1.slice(2));
    const dead2 = p2.startsWith('r:') && !liveRegs.has(p2.slice(2));
    if (!dead1 && !dead2) return false;
    if (entry) {
      if (entry.aliasReg && liveRegs.has(entry.aliasReg)) return false;
      if (entry.sameValRegs) {
        for (let i = 0; i < entry.sameValRegs.length; i++) {
          if (liveRegs.has(entry.sameValRegs[i])) return false;
        }
      }
    }
    return true;
  };
  const extraDynKeySatisfied = (srcDyn, dstDyn, dstState) => {
    if (!srcDyn) return true;
    for (const k in srcDyn) {
      if (!dstDyn || !Object.prototype.hasOwnProperty.call(dstDyn, k)) {
        if (isDynEntryDead(k, srcDyn[k])) continue;
        if (!concreteKeyDynEntrySatisfied(k, srcDyn[k], dstState, typeDB, false)) return false;
      }
    }
    return true;
  };
  if (existing.dynIdx !== incoming.dynIdx && !sameDynIdxKeys(existing.dynIdx, incoming.dynIdx) &&
      !(extraDynKeySatisfied(existing.dynIdx, incoming.dynIdx, incoming) &&
        extraDynKeySatisfied(incoming.dynIdx, existing.dynIdx, existing))) {
    return reject('dynIdxKeys', null);
  }
  if (existing.denseRel !== incoming.denseRel &&
      prevElemSpecialMask(existing.denseRel) !== prevElemSpecialMask(incoming.denseRel)) {
    return reject('prevElemSpecial', null);
  }
  const samePath = sameNormPathForMerge(existing.path, incoming.path);
  const exThrows = existing.throws || EMPTY_THROWS;
  const inThrows = incoming.throws || EMPTY_THROWS;
  if (exThrows !== inThrows && exThrows.definite !== inThrows.definite && !samePath) {
    return reject('throwsDefinitePath', null);
  }
  let _compChecked = false;
  let _compResult = false;
  const isCompPaths = () => {
    if (samePath) return false;
    if (!_compChecked) {
      _compChecked = true;
      _compResult = !!(ctrlRegs && pathsCollapseCleanly(existing.path, incoming.path));
    }
    return _compResult;
  };
  if (!epochEquals(existing.mutationEpoch, incoming.mutationEpoch) && !samePath && !isCompPaths()) {
    return reject('mutationEpoch', null);
  }
  const canMultiMerge = () => !!(ctrlRegs && (samePath || isCompPaths()));
  const canJoinNonRelational = (va, vb) =>
    !hasFormulaRec(va) && !hasFormulaRec(vb) &&
    !(hasObjectRefRec(va) && hasObjectRefRec(vb)) &&
    !(hasClosureRec(va) && hasClosureRec(vb)) &&
    !hasCallabilityConflict(va, vb, typeDB) &&
    !hasSpecialProtoKeyConflict(va, vb) &&
    labelsEqual(va, vb) &&
    sanitizedForEqual(va && va.sanitizedFor, vb && vb.sanitizedFor);
  const canJoinFieldNonRelational = (va, vb, isPlainObj) => {
    if (canJoinNonRelational(va, vb)) return true;
    if (!samePath || !isPlainObj) return false;
    if (hasObjectRefRec(va) && hasObjectRefRec(vb) &&
        !(inLoopBlock && !hasCallabilityConflict(va, vb, typeDB) && sameRecencyObjSigSet(va, vb))) return false;
    if (hasClosureRec(va) && hasClosureRec(vb)) return false;
    if (hasCallabilityConflict(va, vb, typeDB)) return false;
    if (!labelsEqual(va, vb) || !sanitizedForEqual(va && va.sanitizedFor, vb && vb.sanitizedFor)) return false;
    return !hasPathConstrainedFormula(va, existing.path, incoming.path) &&
      !hasPathConstrainedFormula(vb, existing.path, incoming.path);
  };
  const homogeneousPlainObjMergeable = (regKey, va, vb, allowCtrlReg) => {
    if (!samePath) return false;
    if (!labelsEqual(va, vb) || !sanitizedForEqual(va && va.sanitizedFor, vb && vb.sanitizedFor)) return false;
    // Fast exact case: if `va` and `vb` carry the exact same set of OBJECT
    // refs (same objId, labels, sanitizedFor, implicitProtoKey) and only differ
    // in non-closure/non-DOM/non-callable opaque or undefined siblings, joining
    // them introduces zero new heap aliasing.
    const extractObjSigSet = (root) => {
      const sigs = new Set();
      const stk = [root];
      while (stk.length > 0) {
        const cur = stk.pop();
        if (!cur || cur.kind === V.BOTTOM) continue;
        if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
          for (let i = 0; i < cur.variants.length; i++) stk.push(cur.variants[i]);
          continue;
        }
        if (cur.kind === V.CONCRETE && cur.value === undefined) continue;
        if (cur.kind === V.OPAQUE) {
          if (isFiniteBoolTop(cur) || cur.domCell || cur.boundCall || cur._promiseBox || valueCallabilityTag(cur, typeDB) === 'fn') return null;
          continue;
        }
        if (cur.kind !== V.OBJECT || !cur.objId || typeof cur.objId !== 'string') return null;
        const lbl = cur.labels && cur.labels.size > 0 ? Array.from(cur.labels).sort().join(',') : '';
        const san = cur.sanitizedFor && cur.sanitizedFor.size > 0 ? Array.from(cur.sanitizedFor).sort().join(',') : '';
        const ipk = cur.implicitProtoKey || '';
        const vid = cur.valId || '';
        sigs.add(cur.objId + '|' + lbl + '|' + san + '|' + ipk + '|' + vid);
      }
      return sigs.size > 0 ? sigs : null;
    };
    if (allowCtrlReg || !(ctrlRegs && ctrlRegs.has(regKey))) {
      const sigA = extractObjSigSet(va);
      const sigB = sigA ? extractObjSigSet(vb) : null;
      if (sigA && sigB && sigA.size === sigB.size) {
        let sameSigs = true;
        for (const s of sigA) {
          if (!sigB.has(s)) { sameSigs = false; break; }
        }
        if (sameSigs) return true;
      }
    }
    const isCtrlReg = !!(ctrlRegs && ctrlRegs.has(regKey));
    if (isCtrlReg && !allowCtrlReg) return false;
    const collect = (root, heap, outCells) => {
      const stk = [root];
      let sawObj = false;
      while (stk.length > 0) {
        const cur = stk.pop();
        if (!cur || cur.kind === V.BOTTOM) continue;
        if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
          for (let i = 0; i < cur.variants.length; i++) stk.push(cur.variants[i]);
          continue;
        }
        if (cur.kind === V.CONCRETE && cur.value === undefined) continue;
        if (cur.kind === V.OPAQUE) {
          if (isFiniteBoolTop(cur) || cur.domCell || cur.boundCall || cur._promiseBox || valueCallabilityTag(cur, typeDB) === 'fn') return false;
          continue;
        }
        if (cur.kind !== V.OBJECT || !cur.objId || typeof cur.objId !== 'string') return false;
        if (cur.typeName && cur.typeName.startsWith('class:')) return false;
        // Standard Object/Array prototypes are non-callable ordinary objects;
        // Function.prototype is a built-in function object (ECMA-262 §20.2.3)
        // with `typeof === 'function'` and `.constructor === Function`.
        const isStdProto = cur.objId === 'builtin:Object.prototype' ||
          cur.objId === 'builtin:Array.prototype';
        if (!isStdProto && (cur.objId.startsWith('builtin:') || cur.objId.startsWith('dom:') || cur.objId.startsWith('env:'))) {
          return false;
        }
        let c = overlayGetRaw(heap, cur.objId);
        if (!c) {
          if (!isStdProto) return false;
          c = { kind: 'Object', fields: null, meta: null, _isStdProto: true };
        } else {
          if (c.kind !== 'Object' && c.kind !== 'object' && c.kind !== 'Array' && c.kind !== 'RegExp') return false;
          if (c.getters || c.setters || cellMeta(c, 'hasAccessor') || c.protoUnknown || cellMeta(c, 'protoOpaque')) return false;
          const ps = cellProtos(c);
          if (c.kind === 'RegExp') {
            for (let pi = 0; pi < ps.length; pi++) {
              if (ps[pi] !== null && ps[pi] !== 'builtin:RegExp.prototype') return false;
            }
            const li = c.fields && c.fields.lastIndex;
            if (li && !(li.kind === V.CONCRETE && li.value === 0)) return false;
          } else {
            if (isCtrlReg) return false;
            for (let pi = 0; pi < ps.length; pi++) {
              if (ps[pi] !== null && ps[pi] !== 'builtin:Object.prototype' &&
                  ps[pi] !== 'builtin:Array.prototype') {
                return false;
              }
            }
          }
          if (isStdProto) c = Object.assign({ _isStdProto: true }, c);
        }
        outCells.push(c);
        sawObj = true;
      }
      return sawObj;
    };
    const cellsA = [];
    const cellsB = [];
    if (!collect(va, existing.heap, cellsA) || !collect(vb, incoming.heap, cellsB)) return false;
    const allCells = cellsA.concat(cellsB);
    let hasRegExp = false;
    let hasNonRegExp = false;
    for (let i = 0; i < allCells.length; i++) {
      if (allCells[i].kind === 'RegExp') hasRegExp = true;
      else hasNonRegExp = true;
    }
    if (hasRegExp && hasNonRegExp) return false;
    // Require identical joined taint-label sets across user cells (never merge a
    // clean user object/array with a tainted one, nor cells with differing non-empty
    // computedWrite/any taint). Standard Object/Array prototypes are inherited by
    // every plain object/array so their labels already reach every sibling cell.
    let refLblSig = null;
    for (let i = 0; i < allCells.length; i++) {
      if (allCells[i]._isStdProto) continue;
      const sig = cellLabelSig(allCells[i]);
      if (refLblSig === null) refLblSig = sig;
      else if (sig !== refLblSig) return false;
    }
    const allWidenedArrays = allCells.length > 0 &&
      allCells.every(c => c.kind === 'Array') &&
      allCells.some(c => cellMeta(c, 'widened') || cellMeta(c, 'any'));
    // Reject if any pair of cells has disagreeing concrete primitive fields
    // (e.g. `{ safe: true }` vs `{ safe: false }`) or differing ctrlProps.
    const fieldVals = Object.create(null);
    for (let i = 0; i < allCells.length; i++) {
      const f = allCells[i].fields;
      if (!f) continue;
      const isArr = allCells[i].kind === 'Array';
      for (const k in f) {
        if (isArr && k === 'length') continue;
        const fv = f[k];
        if (!fv || fv.kind === V.BOTTOM) continue;
        const isArrIdx = isArr && /^\d+$/.test(k);
        if (allWidenedArrays && isArrIdx && !(ctrlProps && ctrlProps.has(k))) continue;
        if (hasConcretePrimVal(fv, isArrIdx) || (ctrlProps && ctrlProps.has(k))) {
          if (Object.prototype.hasOwnProperty.call(fieldVals, k)) {
            if (!valueEquivalentForMerge(fieldVals[k], fv)) return false;
          } else {
            fieldVals[k] = fv;
          }
        }
      }
    }
    // Also require any field recorded in fieldVals to exist consistently across
    // all cells (so `{ safe: true }` doesn't merge with `{}`).
    for (const k in fieldVals) {
      for (let i = 0; i < allCells.length; i++) {
        const f = allCells[i].fields;
        if (!f || !Object.prototype.hasOwnProperty.call(f, k) ||
            !valueEquivalentForMerge(fieldVals[k], f[k])) {
          return false;
        }
      }
    }
    return true;
  };
  const isUnconstrainedUntypedOpaque = (v) => !!(
    v && v.kind === V.OPAQUE && !v.typeName && !(v.typeNames && v.typeNames.size > 0) &&
    !v.objectOrNull && !v.jsonDecoded && !v.jsonOrProto &&
    !v.domCell && !v.boundCall && !v._promiseBox && !v.strPattern &&
    (!v.sanitizedFor || v.sanitizedFor.size === 0) &&
    truthiness(v) === null &&
    !hasPathConstrainedFormula(v, existing.path, incoming.path)
  );
  const isUntypedOpaqueAndFalsyOneOfPair = (a, b) => !!(
    ((isUnconstrainedUntypedOpaque(a) && isFalsyPrimOneOf(b) &&
      (labelsEqual(a, b) || (!b.labels || b.labels.size === 0))) ||
     (isUnconstrainedUntypedOpaque(b) && isFalsyPrimOneOf(a) &&
      (labelsEqual(a, b) || (!a.labels || a.labels.size === 0))))
  );
  const isNonDiscriminatingCtrlPair = (va, vb) => {
    if (!samePath) return false;
    if (hasCallabilityConflict(va, vb, typeDB)) return false;
    if (hasSpecialProtoKeyConflict(va, vb)) return false;
    if (hasPathConstrainedFormula(va, existing.path, incoming.path) ||
        hasPathConstrainedFormula(vb, existing.path, incoming.path)) {
      if (!sameTopFormula(va, vb)) return false;
      const joinedF = join(va, vb);
      if (!valuePreservesSymFormula(va, joinedF) || !valuePreservesSymFormula(vb, joinedF)) return false;
    }
    if (isUntypedOpaqueAndFalsyOneOfPair(va, vb)) {
      return true;
    }
    if (!labelsEqual(va, vb) || !sanitizedForEqualModuloAutoNonSpecial(va && va.sanitizedFor, vb && vb.sanitizedFor)) return false;
    if (va && vb && va.kind === V.OPAQUE && vb.kind === V.OPAQUE &&
        !isFiniteBoolTop(va) && !isFiniteBoolTop(vb) &&
        !va.domCell && !vb.domCell && !va.boundCall && !vb.boundCall &&
        !va._promiseBox && !vb._promiseBox && !va.strPattern && !vb.strPattern &&
        !!va.jsonDecoded === !!vb.jsonDecoded && !!va.jsonOrProto === !!vb.jsonOrProto &&
        truthiness(va) === null && truthiness(vb) === null) {
      return true;
    }
    const isPlainOpaqueAtom = (v) => !!(
      v && v.kind === V.OPAQUE && !isFiniteBoolTop(v) &&
      !v.domCell && !v.boundCall && !v._promiseBox &&
      !v.strPattern && !v.jsonDecoded && !v.jsonOrProto &&
      truthiness(v) === null
    );
    const isNonDiscriminatingOpaqueDisjunct = (v) => {
      if (!v || v.kind !== V.DISJUNCT || !Array.isArray(v.variants) || v.variants.length === 0) return false;
      let hasOpaque = false;
      for (let i = 0; i < v.variants.length; i++) {
        const u = v.variants[i];
        if (!u) return false;
        if (isPlainOpaqueAtom(u)) { hasOpaque = true; continue; }
        if (u.kind === V.CONCRETE && u.value === undefined) continue;
        if (u.kind === V.BOUND_METHOD) continue;
        return false;
      }
      return hasOpaque;
    };
    if (va && vb) {
      const aLeB = leq(va, vb);
      if (aLeB || leq(vb, va)) {
        const big = aLeB ? vb : va;
        if (isPlainOpaqueAtom(big) ||
            (isNonDiscriminatingOpaqueDisjunct(big) &&
             truthiness(va) === null && truthiness(vb) === null) ||
            (big.kind === V.INTERVAL && (!Number.isFinite(big.lo) || !Number.isFinite(big.hi)) &&
            (truthiness(va) === truthiness(vb) ||
             (va.kind === V.INTERVAL && vb.kind === V.INTERVAL &&
              (!Number.isFinite(va.lo) || !Number.isFinite(va.hi)) &&
              (!Number.isFinite(vb.lo) || !Number.isFinite(vb.hi)))))) {
          return true;
        }
      }
    }
    return false;
  };
  const canJoinRegInMultiMerge = (regKey, va, vb) => {
    if (ctrlRegs && ctrlRegs.has(regKey)) {
      return isNonDiscriminatingCtrlPair(va, vb);
    }
    if (canJoinNonRelational(va, vb)) return true;
    if (!samePath && !isCompPaths()) return false;
    if (hasClosureRec(va) && hasClosureRec(vb)) return false;
    if (hasCallabilityConflict(va, vb, typeDB)) return false;
    if (hasSpecialProtoKeyConflict(va, vb)) return false;
    if (isUntypedOpaqueAndFalsyOneOfPair(va, vb)) {
      return samePath;
    }
    if (!labelsEqual(va, vb) || !sanitizedForEqualModuloAutoNonSpecial(va && va.sanitizedFor, vb && vb.sanitizedFor)) return false;
    if (hasFormulaRec(va) || hasFormulaRec(vb)) {
      const unconstrained = (samePath || isCompPaths()) &&
        !hasPathConstrainedFormula(va, existing.path, incoming.path) &&
        !hasPathConstrainedFormula(vb, existing.path, incoming.path);
      const isStrAccPair = () => {
        if (!unconstrained) return false;
        if (!sanitizedForEqual(va && va.sanitizedFor, vb && vb.sanitizedFor)) return false;
        const extractPrefix = (root) => {
          let pfx = null;
          const stk = [root];
          while (stk.length > 0) {
            const u = stk.pop();
            if (!u || u.kind === V.BOTTOM) continue;
            if (u.kind === V.DISJUNCT && Array.isArray(u.variants)) {
              for (let vi = 0; vi < u.variants.length; vi++) stk.push(u.variants[vi]);
              continue;
            }
            let curPfx = null;
            if (u.kind === V.CONCRETE && typeof u.value === 'string') {
              curPfx = u.value;
            } else if (u.kind === V.ONE_OF && Array.isArray(u.values) && u.values.length > 0) {
              for (let oi = 0; oi < u.values.length; oi++) {
                if (typeof u.values[oi] !== 'string') return '';
                const s = u.values[oi];
                if (curPfx === null) curPfx = s;
                else {
                  let k = 0;
                  const m = Math.min(curPfx.length, s.length);
                  while (k < m && curPfx.charCodeAt(k) === s.charCodeAt(k)) k++;
                  curPfx = curPfx.slice(0, k);
                }
              }
            } else if (u.kind === V.STR_PATTERN && u.pattern && typeof u.pattern.prefix === 'string') {
              curPfx = u.pattern.prefix;
            } else if (u.kind === V.OPAQUE && u.typeName === 'String' &&
                !(u.typeNames && u.typeNames.size > 1) &&
                !u.domCell && !u.boundCall && !u._promiseBox &&
                u.strPattern && typeof u.strPattern.prefix === 'string') {
              curPfx = u.strPattern.prefix;
            } else {
              return '';
            }
            if (!curPfx) return '';
            if (pfx === null) pfx = curPfx;
            else {
              let k = 0;
              const m = Math.min(pfx.length, curPfx.length);
              while (k < m && pfx.charCodeAt(k) === curPfx.charCodeAt(k)) k++;
              pfx = pfx.slice(0, k);
              if (!pfx) return '';
            }
          }
          return pfx || '';
        };
        const pa = extractPrefix(va);
        if (!pa) return false;
        const pb = extractPrefix(vb);
        if (!pb) return false;
        return pa === pb || pa.startsWith(pb) || pb.startsWith(pa);
      };
      if (!isStrAccPair()) {
        if (va.kind === V.CONCRETE || vb.kind === V.CONCRETE ||
            va.kind === V.ONE_OF || vb.kind === V.ONE_OF ||
            isFiniteBoolTop(va) || isFiniteBoolTop(vb)) return false;
        if (!(samePath && unconstrained)) {
          if (!sameTopFormula(va, vb)) return false;
          const joinedF = join(va, vb);
          if (!valuePreservesSymFormula(va, joinedF) || !valuePreservesSymFormula(vb, joinedF)) return false;
        }
      }
    }
    if (hasObjectRefRec(va) && hasObjectRefRec(vb)) {
      if (samePath && (leq(va, vb) || leq(vb, va))) return true;
      if (samePath && inLoopBlock && sameRecencyObjSigSet(va, vb)) return true;
      return homogeneousPlainObjMergeable(regKey, va, vb);
    }
    return true;
  };

  const regBlocksMerge = (k, va, vb) => {
    if (!noMergeRegs || !noMergeRegs.has(k)) return false;
    if (va && vb && va.kind === V.CONCRETE && vb.kind === V.CONCRETE) return true;
    if ((va && va.kind === V.KEY_LIST) || (vb && vb.kind === V.KEY_LIST)) return true;
    return false;
  };

  let _heapReachEx = undefined;
  let _heapReachIn = undefined;
  let _reachEx = undefined;
  let _reachIn = undefined;
  let _crossReach = undefined;
  const isDeadLocalHeapCell = (k, ca, cb) => {
    if (!entryHeap || keepDeadRegs === true) return false;
    if (isDomCellKey(k) || k.startsWith('builtin:') || k.startsWith('env:')) return false;
    if ((ca && ca.kind === 'ClosureCell') || (cb && cb.kind === 'ClosureCell')) return false;
    if (overlayGetRaw(entryHeap, k)) return false;
    const enTrie = overlayToTrie(entryHeap);
    // O(1) fast path: check walk-memoized heap-root reachability before scanning
    // per-block registers or computing cross-reachability.
    if (_heapReachEx === undefined) {
      _heapReachEx = computeHeapRootReach(enTrie, overlayToTrie(existing.heap), heapReachCache);
    }
    if (_heapReachEx !== null && _heapReachEx.has(k)) return false;
    if (_heapReachIn === undefined) {
      _heapReachIn = computeHeapRootReach(enTrie, overlayToTrie(incoming.heap), heapReachCache);
    }
    if (_heapReachIn !== null && _heapReachIn.has(k)) return false;
    if (_reachEx === undefined) {
      if (isCellReachableInState(existing, k, enTrie, liveRegs, keepDeadRegs, reachCache, heapReachCache)) return false;
    } else if (reachHas(_reachEx, k)) {
      return false;
    }
    if (_reachIn === undefined) {
      if (isCellReachableInState(incoming, k, enTrie, liveRegs, keepDeadRegs, reachCache, heapReachCache)) return false;
    } else if (reachHas(_reachIn, k)) {
      return false;
    }
    if (_reachEx === undefined) {
      _reachEx = computeSingleStateReachable(existing, enTrie, liveRegs, keepDeadRegs, reachCache, heapReachCache);
    }
    if (_reachIn === undefined) {
      _reachIn = computeSingleStateReachable(incoming, enTrie, liveRegs, keepDeadRegs, reachCache, heapReachCache);
    }
    if (_crossReach === undefined) {
      const exTrie = overlayToTrie(existing.heap);
      const inTrie = overlayToTrie(incoming.heap);
      if (exTrie === inTrie) {
        _crossReach = null;
      } else {
        const cross = new Set();
        const crossQ = [];
        const addCrossId = (id) => {
          if (typeof id === 'string' && !reachHas(_reachEx, id) && !reachHas(_reachIn, id) && !cross.has(id)) {
            cross.add(id);
            crossQ.push(id);
          }
        };
        trieForEachDiff(exTrie, inTrie, (id, exC, inC) => {
          const inEx = reachHas(_reachEx, id);
          const inIn = reachHas(_reachIn, id);
          if (inEx && !inIn) {
            if (inC && inC !== trieGet(enTrie, id)) scanReachableCell(inC, addCrossId);
          } else if (inIn && !inEx) {
            if (exC && exC !== trieGet(enTrie, id)) scanReachableCell(exC, addCrossId);
          }
          return true;
        });
        for (let qi = 0; qi < crossQ.length; qi++) {
          const id = crossQ[qi];
          const enC = trieGet(enTrie, id);
          const exC = trieGet(exTrie, id);
          const inC = trieGet(inTrie, id);
          if (exC === enC && inC === enC) continue;
          if (exC !== enC) scanReachableCell(exC, addCrossId);
          if (inC !== enC && inC !== exC) scanReachableCell(inC, addCrossId);
        }
        _crossReach = cross.size > 0 ? cross : null;
      }
    }
    return !(_crossReach && _crossReach.has(k));
  };

  if (mergeWitness && mergeWitness.cell && mergeWitness.unmergeable && existing.heap !== incoming.heap) {
    const wc = mergeWitness.cell;
    const haW = overlayToTrie(existing.heap);
    const hbW = overlayToTrie(incoming.heap);
    if (haW !== hbW) {
      const caW = trieGetHashed(haW, wc, mergeWitness.cellH !== undefined ? mergeWitness.cellH : hashOverlayKey(wc));
      const cbW = trieGetHashed(hbW, wc, mergeWitness.cellH !== undefined ? mergeWitness.cellH : hashOverlayKey(wc));
      if (caW && cbW && caW !== cbW) {
        const byB = mergeWitness.unmergeable.get(caW);
        if (byB && byB.get(cbW) === true && !isDeadLocalHeapCell(wc, caW, cbW)) {
          return reject('heapCell', wc);
        }
      }
    }
  }

  if (existing.regs !== incoming.regs && liveRegs && liveRegs.size > 0) {
    const ta = overlayToTrie(existing.regs);
    const tb = overlayToTrie(incoming.regs);
    if (ta !== tb) {
      const pair = _mergeDiffPair;
      // Fast O(1) rejection: any differing concrete exact-loop register in
      // `noMergeRegs` (such as `idx = 0..N` or `KEY_LIST`) forbids merging
      // immediately. Once either side widens to an Interval, merging is allowed.
      if (noMergeRegs && noMergeRegs.size > 0) {
        for (const k of noMergeRegs) {
          if (!liveRegs.has(k)) continue;
          if (!trieGetDiffPairHashed(ta, tb, k, hashOverlayKey(k), pair)) continue;
          const va = pair[0] || bottom();
          const vb = pair[1] || bottom();
          if (va !== vb && !valueEquivalentForMerge(va, vb) && regBlocksMerge(k, va, vb)) {
            pair[0] = undefined;
            pair[1] = undefined;
            return reject('noMergeReg', k, va, vb);
          }
        }
      }
      const isNonCorrelatingPureDataRegDiff = (k, va, vb) => {
        if (!samePath || !ctrlRegs || ctrlRegs.has(k)) return false;
        if (!va || !vb || va.kind !== V.OPAQUE || vb.kind !== V.OPAQUE) return false;
        if (isFiniteBoolTop(va) || isFiniteBoolTop(vb)) return false;
        if (va.domCell || vb.domCell || va.boundCall || vb.boundCall ||
            va._promiseBox || vb._promiseBox) return false;
        if (va.typeName !== vb.typeName || !setsEq(va.typeNames, vb.typeNames)) return false;
        if (!!va.jsonDecoded !== !!vb.jsonDecoded || !!va.jsonOrProto !== !!vb.jsonOrProto) return false;
        if (truthiness(va) !== null || truthiness(vb) !== null) return false;
        if (hasFormulaRec(va) || hasFormulaRec(vb)) return false;
        if (hasCallabilityConflict(va, vb, typeDB) || hasSpecialProtoKeyConflict(va, vb)) return false;
        if (!labelsEqual(va, vb) || !sanitizedForEqual(va.sanitizedFor, vb.sanitizedFor)) return false;
        if (va.strPattern !== vb.strPattern) return false;
        return true;
      };
      const noteRegWitness = (k1, k2) => {
        if (!mergeWitness) return;
        if (k1 && mergeWitness.reg1 !== k1) {
          mergeWitness.reg1 = k1;
          mergeWitness.reg1H = hashOverlayKey(k1);
        }
        if (k2 && k2 !== k1 && mergeWitness.reg2 !== k2) {
          mergeWitness.reg2 = k2;
          mergeWitness.reg2H = hashOverlayKey(k2);
        }
      };
      const checkLiveRegDiff = (k, va, vb) => {
        if (va === vb) return true;
        if (!valueEquivalentForMerge(va, vb)) {
          // A register whose only downstream uses are truthiness-based (`OP.BRANCH`,
          // `OP.PHI`, `OP.COPY`, `OP.UN_OP('!')`) cannot observe taint/formula/sanitizer
          // metadata when both sides hold the exact same concrete value (e.g. `c:true`
          // vs `c:true:T` from `!entry || typeof entry.path !== 'string'`).
          if (branchOnlyRegs && branchOnlyRegs.has(k) &&
              va && vb && va.kind === V.CONCRETE && vb.kind === V.CONCRETE &&
              Object.is(va.value, vb.value)) {
            if (!extraDiffRegs) extraDiffRegs = [];
            extraDiffRegs.push({ key: k, va, vb });
            return true;
          }
          if (regBlocksMerge(k, va, vb)) {
            noteRegWitness(k, null);
            return rejectBool('noMergeReg', k, va, vb);
          }
          // Unconditionally fatal register conflicts (rejected for both 1-diff and multi-diff).
          if (!samePath && (!ctrlRegs || ctrlRegs.has(k))) {
            noteRegWitness(k, null);
            return rejectBool('regPathMismatch', k, va, vb);
          }
          if (hasClosureRec(va) && hasClosureRec(vb)) {
            noteRegWitness(k, null);
            return rejectBool('regClosure', k, va, vb);
          }
          if (hasSpecialProtoKeyConflict(va, vb)) {
            noteRegWitness(k, null);
            return rejectBool('regSpecialProtoKey', k, va, vb);
          }
          if (!(samePath && singleUseReadRegs && singleUseReadRegs.has(k)) && hasCallabilityConflict(va, vb, typeDB)) {
            noteRegWitness(k, null);
            return rejectBool('regCallability', k, va, vb);
          }
          if (isNonCorrelatingPureDataRegDiff(k, va, vb)) {
            if (!extraDiffRegs) extraDiffRegs = [];
            extraDiffRegs.push({ key: k, va, vb });
            return true;
          }
          totalDiffs++;
          if (totalDiffs === 1) {
            diffReg = { key: k, va, vb };
          } else {
            if (totalDiffs === 2 && diffReg) {
              if (regBlocksMerge(diffReg.key, diffReg.va, diffReg.vb) ||
                  !ctrlRegs ||
                  !canJoinRegInMultiMerge(diffReg.key, diffReg.va, diffReg.vb)) {
                noteRegWitness(diffReg.key, k);
                return rejectBool('multiRegDiff', diffReg.key + ',' + k, diffReg.va, diffReg.vb);
              }
            }
            if (!ctrlRegs || !canJoinRegInMultiMerge(k, va, vb)) {
              noteRegWitness(diffReg ? diffReg.key : k, k);
              return rejectBool('multiRegDiff', k, va, vb);
            }
            if (!canMultiMerge()) {
              noteRegWitness(diffReg ? diffReg.key : k, k);
              return rejectBool('multiRegPath', k, va, vb);
            }
            if (!extraDiffRegs) extraDiffRegs = [];
            extraDiffRegs.push({ key: k, va, vb });
          }
        }
        return true;
      };
      // Probe witness registers first in O(1) so repeated rejections across
      // multiple variants short-circuit before scanning all live registers.
      let wReg1 = null;
      let wReg2 = null;
      if (mergeWitness) {
        if (mergeWitness.reg1 && liveRegs.has(mergeWitness.reg1)) {
          wReg1 = mergeWitness.reg1;
          if (trieGetDiffPairHashed(ta, tb, wReg1, mergeWitness.reg1H, pair)) {
            const ok1 = checkLiveRegDiff(wReg1, pair[0] || bottom(), pair[1] || bottom());
            if (!ok1) { pair[0] = undefined; pair[1] = undefined; return null; }
          }
        }
        if (mergeWitness.reg2 && mergeWitness.reg2 !== wReg1 && liveRegs.has(mergeWitness.reg2)) {
          wReg2 = mergeWitness.reg2;
          if (trieGetDiffPairHashed(ta, tb, wReg2, mergeWitness.reg2H, pair)) {
            const ok2 = checkLiveRegDiff(wReg2, pair[0] || bottom(), pair[1] || bottom());
            if (!ok2) { pair[0] = undefined; pair[1] = undefined; return null; }
          }
        }
      }
      if (liveRegs.size > 12 && liveRegs.size * 2 > Math.max(trieSize(ta), trieSize(tb))) {
        const okRegs = trieForEachDiff(ta, tb, (k, rawA, rawB) => {
          if (k === wReg1 || k === wReg2 || !liveRegs.has(k)) return true;
          return checkLiveRegDiff(k, rawA || bottom(), rawB || bottom());
        });
        pair[0] = undefined;
        pair[1] = undefined;
        if (!okRegs) return null;
      } else if (liveRegsHashed) {
        const keys = liveRegsHashed.keys;
        const hashes = liveRegsHashed.hashes;
        for (let i = 0; i < keys.length; i++) {
          const k = keys[i];
          if (k === wReg1 || k === wReg2) continue;
          if (!trieGetDiffPairHashed(ta, tb, k, hashes[i], pair)) continue;
          if (!checkLiveRegDiff(k, pair[0] || bottom(), pair[1] || bottom())) {
            pair[0] = undefined;
            pair[1] = undefined;
            return null;
          }
        }
        pair[0] = undefined;
        pair[1] = undefined;
      } else {
        for (const k of liveRegs) {
          if (k === wReg1 || k === wReg2) continue;
          if (!trieGetDiffPairHashed(ta, tb, k, hashOverlayKey(k), pair)) continue;
          if (!checkLiveRegDiff(k, pair[0] || bottom(), pair[1] || bottom())) {
            pair[0] = undefined;
            pair[1] = undefined;
            return null;
          }
        }
        pair[0] = undefined;
        pair[1] = undefined;
      }
    }
  }

  // Account for differences in first-class `throws` and `mutationEpoch` fields
  // under the exact same relational-diff guard as live registers.
  const canJoinPendingThrows = (va, vb) => {
    if (canJoinNonRelational(va, vb)) return true;
    return !!(samePath &&
      !hasFormulaRec(va) && !hasFormulaRec(vb) &&
      !(hasClosureRec(va) && hasClosureRec(vb)) &&
      labelsEqual(va, vb) &&
      sanitizedForEqual(va && va.sanitizedFor, vb && vb.sanitizedFor) &&
      (leq(va, vb) || leq(vb, va)));
  };
  const recordMetaDiff = (isPending, va, vb) => {
    totalDiffs++;
    if (totalDiffs === 1) {
      if (!samePath && !isCompPaths()) return false;
      if (isPending) {
        if (hasFormulaRec(va) || hasFormulaRec(vb)) return false;
        if (hasClosureRec(va) && hasClosureRec(vb)) return false;
        if (!samePath && !canJoinNonRelational(va, vb)) return false;
        diffPending = true;
      } else {
        diffMetaScalar = true;
      }
      return true;
    }
    if (totalDiffs === 2 && diffReg) {
      if (regBlocksMerge(diffReg.key, diffReg.va, diffReg.vb) ||
          !ctrlRegs ||
          !canJoinRegInMultiMerge(diffReg.key, diffReg.va, diffReg.vb)) {
        return false;
      }
    }
    if (isPending) {
      if (!canJoinPendingThrows(va, vb)) return false;
      if (!canMultiMerge()) return false;
      diffPending = true;
    } else {
      if (!canMultiMerge()) return false;
      diffMetaScalar = true;
    }
    return true;
  };
  const isBuiltinErrTypeName = (tn) =>
    tn === 'TypeError' || tn === 'RangeError' || tn === 'ReferenceError' ||
    tn === 'SyntaxError' || tn === 'URIError' || tn === 'Error';
  const isUntaintedPendingBuiltinErrOrBot = (v, heap) => {
    if (!v || v.kind === V.BOTTOM) return true;
    const vs = v.kind === V.DISJUNCT && Array.isArray(v.variants) ? v.variants : [v];
    for (let i = 0; i < vs.length; i++) {
      const u = vs[i];
      if (!u || u.kind === V.BOTTOM) continue;
      if (u.formula || u.domCell || u.entityId || u.globalName || u.boundCall) return false;
      if (u.labels && u.labels.size > 0) return false;
      if (u.sanitizedFor && u.sanitizedFor.size > 0) return false;
      if (u.kind === V.OPAQUE) {
        if (u.typeName) {
          if (!isBuiltinErrTypeName(u.typeName)) return false;
        } else if (u.typeNames && u.typeNames.size > 0) {
          for (const tn of u.typeNames) {
            if (!isBuiltinErrTypeName(tn)) return false;
          }
        } else {
          return false;
        }
        continue;
      }
      if (u.kind === V.OBJECT && u.objId && heap) {
        const c = overlayGetRaw(heap, u.objId);
        if (!c || c.kind !== 'Error' || c.isDomCell ||
            (c.getters && Object.keys(c.getters).length > 0) ||
            (c.setters && Object.keys(c.setters).length > 0) ||
            cellMeta(c, 'opaqueSource') || cellMeta(c, 'any') || cellMeta(c, 'computedWrite')) {
          return false;
        }
        if (c.fields) {
          for (const fk in c.fields) {
            const fv = c.fields[fk];
            if (fv && ((fv.labels && fv.labels.size > 0) || fv.formula || fv.kind === V.OBJECT || fv.kind === V.CLOSURE)) {
              return false;
            }
          }
        }
        continue;
      }
      return false;
    }
    return true;
  };
  if (exThrows !== inThrows) {
    const pa = exThrows.pending || bottom();
    const pb = inThrows.pending || bottom();
    if (pa !== pb && !valueEquivalentForMerge(pa, pb)) {
      if (!exThrows.definite && !inThrows.definite &&
          isUntaintedPendingBuiltinErrOrBot(pa, existing.heap) &&
          isUntaintedPendingBuiltinErrOrBot(pb, incoming.heap)) {
        diffPending = true;
      } else if (!recordMetaDiff(true, pa, pb)) {
        return reject('throwsPending', diffReg ? diffReg.key : null, pa, pb);
      }
    }
    if (exThrows.definite !== inThrows.definite) {
      if (!samePath) return reject('throwsDefinitePath', null);
      if (!recordMetaDiff(false, null, null)) return reject('throwsDefinite', diffReg ? diffReg.key : null);
    }
    if (exThrows.may !== inThrows.may) {
      diffThrowsMay = true;
    }
  }

  if (totalDiffs === 1 && diffReg) {
    if (regBlocksMerge(diffReg.key, diffReg.va, diffReg.vb)) return reject('noMergeReg', diffReg.key, diffReg.va, diffReg.vb);
    if (!samePath) {
      if (!ctrlRegs || ctrlRegs.has(diffReg.key) || !canJoinNonRelational(diffReg.va, diffReg.vb) || !isCompPaths()) {
        return reject('regPathMismatch', diffReg.key, diffReg.va, diffReg.vb);
      }
    }
    if (hasFormulaRec(diffReg.va) || hasFormulaRec(diffReg.vb)) {
      const regUnconstrained = !!(samePath &&
        labelsEqual(diffReg.va, diffReg.vb) &&
        sanitizedForEqual(diffReg.va && diffReg.va.sanitizedFor, diffReg.vb && diffReg.vb.sanitizedFor) &&
        diffReg.va.kind !== V.CONCRETE && diffReg.vb.kind !== V.CONCRETE &&
        diffReg.va.kind !== V.ONE_OF && diffReg.vb.kind !== V.ONE_OF &&
        !isFiniteBoolTop(diffReg.va) && !isFiniteBoolTop(diffReg.vb) &&
        !hasPathConstrainedFormula(diffReg.va, existing.path, incoming.path) &&
        !hasPathConstrainedFormula(diffReg.vb, existing.path, incoming.path));
      if (!regUnconstrained) {
        const joinedF = join(diffReg.va, diffReg.vb);
        const preservesExactAtom = (src) => {
          if (!src) return true;
          if (src.kind === V.CONCRETE || src.kind === V.ONE_OF) {
            return !!(joinedF && joinedF.kind === V.DISJUNCT && Array.isArray(joinedF.variants) &&
              joinedF.variants.some(w => w === src || valueEquivalentForMerge(w, src)));
          }
          if (src.kind === V.DISJUNCT && Array.isArray(src.variants)) {
            if (!joinedF || joinedF.kind !== V.DISJUNCT || !Array.isArray(joinedF.variants)) return false;
            for (let vi = 0; vi < src.variants.length; vi++) {
              const sv = src.variants[vi];
              if ((sv.kind === V.CONCRETE || sv.kind === V.ONE_OF) &&
                  !joinedF.variants.some(w => w === sv || valueEquivalentForMerge(w, sv))) {
                return false;
              }
            }
          }
          return true;
        };
        const losslessDisj = !!(samePath &&
          joinedF && joinedF.kind === V.DISJUNCT &&
          valuePreservesSymFormula(diffReg.va, joinedF) &&
          valuePreservesSymFormula(diffReg.vb, joinedF) &&
          preservesExactAtom(diffReg.va) &&
          preservesExactAtom(diffReg.vb));
        if (!losslessDisj) {
          if (!sameExactFormula(diffReg.va, diffReg.vb)) return reject('regFormula', diffReg.key, diffReg.va, diffReg.vb);
          if (!valuePreservesSymFormula(diffReg.va, joinedF) || !valuePreservesSymFormula(diffReg.vb, joinedF)) {
            return reject('regFormula', diffReg.key, diffReg.va, diffReg.vb);
          }
        }
      }
    }
    const allowSingleReadObj = !!(samePath && singleUseReadRegs && singleUseReadRegs.has(diffReg.key));
    const allowSamePathSubObj = !!(samePath &&
      labelsEqual(diffReg.va, diffReg.vb) &&
      sanitizedForEqual(diffReg.va && diffReg.va.sanitizedFor, diffReg.vb && diffReg.vb.sanitizedFor) &&
      (leq(diffReg.va, diffReg.vb) || leq(diffReg.vb, diffReg.va)));
    const allowSameRecencyBase = !!(samePath && inLoopBlock &&
      !hasCallabilityConflict(diffReg.va, diffReg.vb, typeDB) &&
      sameRecencyObjSigSet(diffReg.va, diffReg.vb));
    if (!allowSingleReadObj && !allowSamePathSubObj && !allowSameRecencyBase &&
        hasObjectRefRec(diffReg.va) && hasObjectRefRec(diffReg.vb) &&
        !homogeneousPlainObjMergeable(diffReg.key, diffReg.va, diffReg.vb, true)) {
      return reject('regObjectRef', diffReg.key, diffReg.va, diffReg.vb);
    }
    if (!allowSingleReadObj && hasCallabilityConflict(diffReg.va, diffReg.vb, typeDB)) {
      return reject('regCallability', diffReg.key, diffReg.va, diffReg.vb);
    }
    if (hasSpecialProtoKeyConflict(diffReg.va, diffReg.vb)) {
      return reject('regSpecialProtoKey', diffReg.key, diffReg.va, diffReg.vb);
    }
    if (hasClosureRec(diffReg.va) && hasClosureRec(diffReg.vb)) return reject('regClosure', diffReg.key, diffReg.va, diffReg.vb);
  }

  let _propCtrlCache = null;
  let _escapedLocalIds = undefined;
  let _dynReadIds = undefined;
  const isPropCtrlForCell = (k, f) => {
    if (!ctrlProps || !ctrlProps.has(f)) return false;
    if (!ctrlPropScope || !entryHeap || typeof k !== 'string') return true;
    if (isDomCellKey(k) || k.startsWith('builtin:') || k.startsWith('env:')) return true;
    if (overlayGetRaw(entryHeap, k)) return true;
    const collectFromRegs = (regSet, walkHeap, out) => {
      if (!regSet || regSet.size === 0) return;
      const ta = overlayToTrie(existing.regs);
      const tb = overlayToTrie(incoming.regs);
      const q = [];
      const addId = (id) => {
        if (typeof id !== 'string') return;
        if (!out.has(id)) {
          out.add(id);
          if (walkHeap) q.push(id);
        }
        const mate = id.endsWith('#r') ? id.slice(0, -2) : (id + '#r');
        if (!out.has(mate)) {
          out.add(mate);
          if (walkHeap) q.push(mate);
        }
      };
      const addVal = (root, h) => {
        if (!root) return;
        const stk = [root];
        while (stk.length > 0) {
          const cur = stk.pop();
          if (!cur || cur.kind === V.BOTTOM) continue;
          if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
            for (let i = 0; i < cur.variants.length; i++) stk.push(cur.variants[i]);
            continue;
          }
          if (cur.kind === V.OBJECT && cur.objId) {
            const wasSeen = out.has(cur.objId);
            addId(cur.objId);
            if (!wasSeen) {
              const cc = h && overlayGetRaw(h, cur.objId);
              if (cc && cc.kind === 'ClosureCell' && cc.fields && cc.fields.v) stk.push(cc.fields.v);
            }
          }
        }
      };
      for (const r of regSet) {
        addVal(trieGet(ta, r), existing.heap);
        addVal(trieGet(tb, r), incoming.heap);
      }
      if (walkHeap) {
        for (let qi = 0; qi < q.length; qi++) {
          const id = q[qi];
          if (overlayGetRaw(entryHeap, id) || id.startsWith('builtin:') || id.startsWith('dom:') || id.startsWith('env:')) continue;
          const caH = overlayGetRaw(existing.heap, id);
          if (caH) scanReachableCell(caH, addId);
          const cbH = overlayGetRaw(incoming.heap, id);
          if (cbH && cbH !== caH) scanReachableCell(cbH, addId);
        }
      }
    };
    const checkEscaped = () => {
      if (_heapReachEx === undefined) {
        _heapReachEx = computeHeapRootReach(overlayToTrie(entryHeap), overlayToTrie(existing.heap), heapReachCache);
      }
      if (_heapReachEx !== null && _heapReachEx.has(k)) return true;
      if (_heapReachIn === undefined) {
        _heapReachIn = computeHeapRootReach(overlayToTrie(entryHeap), overlayToTrie(incoming.heap), heapReachCache);
      }
      if (_heapReachIn !== null && _heapReachIn.has(k)) return true;
      if (_escapedLocalIds === undefined) {
        const ids = new Set();
        collectFromRegs(ctrlPropScope.escapedRegs, true, ids);
        if (ctrlPropScope.pushStoredRegs && ctrlPropScope.pushStoredRegs.size > 0) {
          const apA = overlayGetRaw(existing.heap, 'builtin:Array.prototype');
          const apB = overlayGetRaw(incoming.heap, 'builtin:Array.prototype');
          const pushTampered = !!(
            (apA && apA.fields && (apA.fields.push || apA.fields.unshift)) ||
            (apB && apB.fields && (apB.fields.push || apB.fields.unshift))
          );
          if (pushTampered) collectFromRegs(ctrlPropScope.pushStoredRegs, true, ids);
        }
        _escapedLocalIds = ids;
      }
      return _escapedLocalIds.has(k);
    };
    if (_dynReadIds === undefined) {
      const dIds = new Set();
      collectFromRegs(ctrlPropScope.dynReadRegs, false, dIds);
      collectFromRegs(ctrlPropScope.dynReadContainers, true, dIds);
      _dynReadIds = dIds;
    }
    if (_dynReadIds.has(k)) return true;
    if (ctrlPropScope.dynReadExternal && checkEscaped()) return true;
    if (!_propCtrlCache) _propCtrlCache = new Map();
    let pIds = _propCtrlCache.get(f);
    if (pIds === undefined) {
      pIds = new Set();
      collectFromRegs(ctrlPropScope.byProp.get(f), false, pIds);
      collectFromRegs(ctrlPropScope.containersByProp.get(f), true, pIds);
      _propCtrlCache.set(f, pIds);
    }
    if (pIds.has(k)) return true;
    if (ctrlPropScope.externalProps.has(f) && checkEscaped()) return true;
    return false;
  };

  const recordFieldDiff = (entry) => {
    totalDiffs++;
    if (totalDiffs === 1) {
      diffField = entry;
      return true;
    }
    if (totalDiffs === 2) {
      if (diffReg) {
        if (regBlocksMerge(diffReg.key, diffReg.va, diffReg.vb) ||
            !ctrlRegs ||
            !canJoinRegInMultiMerge(diffReg.key, diffReg.va, diffReg.vb)) {
          return false;
        }
      } else if (diffPending) {
        const pa = exThrows.pending || bottom();
        const pb = inThrows.pending || bottom();
        if (!canJoinPendingThrows(pa, pb)) return false;
      } else if (diffField && diffField.isWholeCell) {
        const pairAnyPath = !!(diffField.allowAnyPath && entry.isWholeCell && entry.allowAnyPath && !diffReg && !diffPending && !diffMetaScalar);
        if (!diffField.labelsOk || !diffField.noCtrlDiff ||
            (!samePath && !pairAnyPath && !(diffField.allowCompPath && isCompPaths()))) {
          return false;
        }
      } else if (diffField) {
        if ((!samePath && !(diffField.isPlainDataObj && isCompPaths())) ||
            isPropCtrlForCell(diffField.cellKey, diffField.field) ||
            !canJoinFieldNonRelational(diffField.va, diffField.vb, diffField.isPlainDataObj)) {
          return false;
        }
      }
    }
    const allAnyPathWholeCells = !!(entry.isWholeCell && entry.allowAnyPath &&
      !diffReg && !diffPending && !diffMetaScalar &&
      (!diffField || (diffField.isWholeCell && diffField.allowAnyPath)) &&
      (!extraDiffFields || extraDiffFields.every(ef => ef.isWholeCell && ef.allowAnyPath)));
    if (entry.isWholeCell) {
      if (!entry.labelsOk || !entry.noCtrlDiff ||
          (!samePath && !allAnyPathWholeCells && !(entry.allowCompPath && isCompPaths()))) {
        return false;
      }
    } else {
      if ((!samePath && !(entry.isPlainDataObj && isCompPaths())) ||
          isPropCtrlForCell(entry.cellKey, entry.field) ||
          !canJoinFieldNonRelational(entry.va, entry.vb, entry.isPlainDataObj)) {
        return false;
      }
    }
    if (!allAnyPathWholeCells && !canMultiMerge()) return false;
    if (!extraDiffFields) extraDiffFields = [];
    extraDiffFields.push(entry);
    return true;
  };

  let _ctrlLengthObjIds = undefined;
  const isLengthCtrlArray = (k) => {
    if (!ctrlProps || !ctrlProps.has('length')) return false;
    if (!ctrlLengthRegs) return true;
    if (entryHeap && overlayGetRaw(entryHeap, k)) return true;
    if (_ctrlLengthObjIds === undefined) {
      const ids = new Set();
      const seenLenVals = new Set();
      const collectIds = (root, h) => {
        if (!root || seenLenVals.has(root)) return;
        const stk = [root];
        while (stk.length > 0) {
          const cur = stk.pop();
          if (!cur || cur.kind === V.BOTTOM || seenLenVals.has(cur)) continue;
          seenLenVals.add(cur);
          if (cur.kind === V.OBJECT && cur.objId) {
            if (!ids.has(cur.objId)) {
              ids.add(cur.objId);
              const cc = h && overlayGetRaw(h, cur.objId);
              if (cc && cc.kind === 'ClosureCell' && cc.fields && cc.fields.v) stk.push(cc.fields.v);
            }
          } else if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
            for (let i = 0; i < cur.variants.length; i++) stk.push(cur.variants[i]);
          }
        }
      };
      const ta = overlayToTrie(existing.regs);
      const tb = overlayToTrie(incoming.regs);
      for (const r of ctrlLengthRegs) {
        collectIds(trieGet(ta, r), existing.heap);
        collectIds(trieGet(tb, r), incoming.heap);
      }
      _ctrlLengthObjIds = ids;
    }
    return _ctrlLengthObjIds.has(k);
  };

  // Inspect differing HeapCell.meta entries for Array or plain data Object cells.
  // Returns null if any structural/must meta entry or relational formula blocks
  // merging; otherwise returns `{ anyDiff, labelsOk, noConcreteDiff }`.
  const inspectMergeableMeta = (ma, mb, isArr, isBuiltinMeta, isSummaryAcc) => {
    if (ma === mb) return { anyDiff: false, labelsOk: true, noConcreteDiff: true };
    const a = ma || EMPTY_FROZEN_OBJ_MAP;
    const b = mb || EMPTY_FROZEN_OBJ_MAP;
    let anyDiff = false;
    let labelsOk = true;
    let noConcreteDiff = true;
    const checkKey = (mk, hasA, hasB) => {
      const va = hasA ? (a[mk] || bottom()) : bottom();
      const vb = hasB ? (b[mk] || bottom()) : bottom();
      if (hasA && hasB && va === vb) return true;
      if (!isMergeableMetaKey(mk, isArr, isSummaryAcc)) {
        if (hasA !== hasB) return false;
        return valueEquivalentForMerge(va, vb);
      }
      if ((mk === 'cwSpecialTracked' || mk === 'cwCallableTracked') && hasA !== hasB) {
        const missingSideHasUnboundedCw = (hasA && Object.prototype.hasOwnProperty.call(b, 'computedWrite')) ||
          (hasB && Object.prototype.hasOwnProperty.call(a, 'computedWrite'));
        if (missingSideHasUnboundedCw) return false;
      }
      if (valueEquivalentForMerge(va, vb)) return true;
      const isKeyMeta = mk === 'computedWriteKey' || mk === 'cwCallableKey' || (isSummaryAcc && mk.startsWith('key:'));
      if (hasFormulaRec(va) || hasFormulaRec(vb)) {
        // `computedWriteKey` (and `dom:__untracked_writes__` `key:*`) records
        // a sound over-approximation of written keys for key-exclusion /
        // pattern matching. When one side is absent (`hasA !== hasB`),
        // `join(v, bottom) === v` is lossless; on builtin/global/summary meta
        // cells its formula is never used for value-sink correlation.
        const skipKeyFormulaReject = (isKeyMeta && (hasA !== hasB || isBuiltinMeta || isSummaryAcc)) ||
          (samePath && sameTopFormula(va, vb));
        if (!skipKeyFormulaReject) {
          if (!samePath || hasPathConstrainedFormula(va, existing.path, incoming.path) ||
              hasPathConstrainedFormula(vb, existing.path, incoming.path)) {
            return false;
          }
          noConcreteDiff = false;
        }
      }
      if (hasClosureRec(va) && hasClosureRec(vb)) return false;
      if (hasCallabilityConflict(va, vb, typeDB)) return false;
      if (hasObjectRefRec(va) && hasObjectRefRec(vb)) {
        if (!(samePath && (leq(va, vb) || leq(vb, va) ||
              (!hasCallabilityConflict(va, vb, typeDB) && sameObjRefSigSet(va, vb)))) &&
            !plainDataObjectRefsMergeable(va, vb, existing.heap, incoming.heap, ctrlProps)) {
          return false;
        }
      }
      if (isKeyMeta) {
        const spA = va && va.strPattern;
        const spB = vb && vb.strPattern;
        if (hasA && hasB && (spA || spB) && !valueEquivalentForMerge(va, vb)) {
          labelsOk = false;
        }
      } else if (!labelsEqual(va, vb) || !sanitizedForEqual(va && va.sanitizedFor, vb && vb.sanitizedFor)) {
        labelsOk = false;
      }
      if (mk !== 'widened' && mk !== 'hasDeletedProp' && mk !== 'lengthShrunk' &&
          mk !== 'hasHoles' && mk !== 'writer' && mk !== 'cwSpecialTracked' && mk !== 'cwCallableTracked' &&
          mk !== 'domSubtreeHtml' && mk !== 'domParentCell' &&
          mk !== 'domChildCleared' && mk !== 'domSubtreeChildren' &&
          mk !== 'domExactChildren' && mk !== 'domExactTag' && !isKeyMeta &&
          (hasConcretePrimDiff(va) || hasConcretePrimDiff(vb))) {
        noConcreteDiff = false;
      }
      anyDiff = true;
      return true;
    };
    for (const mk in a) {
      if (!checkKey(mk, true, Object.prototype.hasOwnProperty.call(b, mk))) return null;
    }
    for (const mk in b) {
      if (Object.prototype.hasOwnProperty.call(a, mk)) continue;
      if (!checkKey(mk, false, true)) return null;
    }
    return { anyDiff, labelsOk, noConcreteDiff };
  };

  let diffsBeforeCell = 0;
  const failOrDeadCell = (k, ca, cb) => {
    if (isDeadLocalHeapCell(k, ca, cb)) {
      if (!deadHeapMerges) deadHeapMerges = [];
      deadHeapMerges.push({ cellKey: k, ca, cb });
      return true;
    }
    if (mergeWitness && samePath && diffsBeforeCell === 0 && ca && cb && ca !== cb &&
        ca.kind !== 'Array' && cb.kind !== 'Array' &&
        Object.isFrozen(ca) && Object.isFrozen(cb) &&
        typeof k === 'string' && !isDomCellKey(k) &&
        !k.startsWith('builtin:') && !k.startsWith('dom:') && !k.startsWith('env:') &&
        !cellHasFormulaRec(ca) && !cellHasFormulaRec(cb) &&
        !cellsHaveDiffObjRefForWitness(ca, cb)) {
      mergeWitness.cell = k;
      mergeWitness.cellH = hashOverlayKey(k);
      if (!mergeWitness.unmergeable) mergeWitness.unmergeable = new WeakMap();
      let ma = mergeWitness.unmergeable.get(ca);
      if (!ma) { ma = new WeakMap(); mergeWitness.unmergeable.set(ca, ma); }
      ma.set(cb, true);
      let mb = mergeWitness.unmergeable.get(cb);
      if (!mb) { mb = new WeakMap(); mergeWitness.unmergeable.set(cb, mb); }
      mb.set(ca, true);
    }
    return rejectBool('heapCell', k);
  };

  if (existing.heap !== incoming.heap) {
    const ha = overlayToTrie(existing.heap);
    const hb = overlayToTrie(incoming.heap);
    if (ha !== hb) {
      const ok = trieForEachDiff(ha, hb, (k, ca, cb) => {
        if (ca === cb) return true;
        diffsBeforeCell = totalDiffs;
        const isDom = isDomCellKey(k);
        const isSummaryAccumulator = (k === 'dom:__untracked_writes__' || k === 'dom:__attrsDirty');
        const isTrackedCelCell = typeof k === 'string' && k.startsWith('cel:');
        const isTrackedDomElCell = !isTrackedCelCell && isDom && !isSummaryAccumulator &&
          !k.startsWith('dom:global:') && !k.startsWith('dom:bound:') &&
          !k.endsWith('.style') && !k.endsWith('.dataset') && !k.endsWith('.attributes') &&
          (k.startsWith('dom:getElementById(') || k.startsWith('dom:querySelector(') ||
           k.startsWith('dom:Document.') || k.startsWith('dom:script('));
        const isBuiltinOrGlobalMetaCell = !isSummaryAccumulator && (
          k.startsWith('builtin:') || k.startsWith('dom:global:') || k.startsWith('dom:bound:')
        );
        if (!isDom && !isBuiltinOrGlobalMetaCell && (!ca || !cb)) {
          if (!ca && cb) {
            if (!freshIncomingHeapKeys) freshIncomingHeapKeys = [];
            freshIncomingHeapKeys.push(k);
          }
          return true;
        }
        if ((isBuiltinOrGlobalMetaCell || isSummaryAccumulator) && (!ca || !cb)) {
          const present = ca || cb;
          const emptyCell = Object.freeze({
            kind: present.kind,
            typeName: present.typeName,
            proto: present.proto,
            protos: present.protos,
            nullProto: present.nullProto,
            protoUnknown: false,
            fields: EMPTY_FROZEN_OBJ_MAP,
            meta: EMPTY_FROZEN_OBJ_MAP,
          });
          if (!ca) ca = emptyCell;
          if (!cb) cb = emptyCell;
        }
        if ((isDom && !isSummaryAccumulator && !isBuiltinOrGlobalMetaCell && !isTrackedCelCell && !isTrackedDomElCell) || !ca || !cb || !cellKindsMatch(ca.kind, cb.kind) || ca.typeName !== cb.typeName || !cellProtosEqual(ca, cb)) {
          return failOrDeadCell(k, ca, cb);
        }
        if (!setsEq(ca.maybeAbsentEntries, cb.maybeAbsentEntries)) {
          return failOrDeadCell(k, ca, cb);
        }
        // Check all non-fields, non-meta compartments strictly (`mi >= 2`).
        for (let mi = 2; mi < CELL_VALUE_MAPS.length; mi++) {
          const mName = CELL_VALUE_MAPS[mi];
          if (!valueMapEquivalentForMerge(ca[mName], cb[mName])) return failOrDeadCell(k, ca, cb);
        }
        const isPlainDataObj = !isDom && !k.startsWith('builtin:') && !k.startsWith('env:') &&
          (ca.kind === 'Object' || ca.kind === 'object' || ca.kind === 'ClosureCell') &&
          !ca.getters && !ca.setters && !cb.getters && !cb.setters;
        const metaEquiv = valueMapEquivalentForMerge(ca.meta, cb.meta);
        const maybeAbsentDiff = !setsEq(ca.maybeAbsentFields, cb.maybeAbsentFields);
        const fa = ca.fields || EMPTY_FROZEN_OBJ_MAP;
        const fb = cb.fields || EMPTY_FROZEN_OBJ_MAP;
        const fieldDiffKeys = (fa !== fb) ? findFieldMapDiffKeys(fa, fb) : null;
        if (isTrackedCelCell || isTrackedDomElCell) {
          let labelsOk = true;
          let noConcreteDiff = true;
          let anyDiff = maybeAbsentDiff;
          if (!metaEquiv) {
            const miRes = inspectMergeableMeta(ca.meta, cb.meta, false, false, false);
            if (!miRes) return failOrDeadCell(k, ca, cb);
            if (miRes.anyDiff) anyDiff = true;
            if (!miRes.labelsOk) labelsOk = false;
            if (!miRes.noConcreteDiff) noConcreteDiff = false;
          }
          if (fa !== fb) {
            const checkCelField = (f, hasA, hasB) => {
              // On `dom:*` cells (`isDomCell: true`), `maybeAbsentFields` is not
              // tracked; merging a field present on only one side would falsely
              // claim it was overwritten on both branches. Require both sides to
              // hold the field on `isTrackedDomElCell`.
              if (isTrackedDomElCell && (!hasA || !hasB)) return false;
              const va = hasA ? (fa[f] || bottom()) : bottom();
              const vb = hasB ? (fb[f] || bottom()) : bottom();
              if (hasA && hasB && va === vb) return true;
              if (hasA && hasB && valueEquivalentForMerge(va, vb)) return true;
              if (CEL_IDENTITY_OR_URL_FIELDS.has(f)) return false;
              if (ctrlProps && ctrlProps.has(f)) return false;
              if (hasFormulaRec(va) || hasFormulaRec(vb)) return false;
              if (hasClosureRec(va) || hasClosureRec(vb)) return false;
              if ((va && va.strPattern) || (vb && vb.strPattern)) return false;
              if ((f === 'textContent' || f === 'innerText' || f === 'innerHTML' || f === 'outerHTML') &&
                  ((va && va.labels && va.labels.size > 0) || (vb && vb.labels && vb.labels.size > 0))) {
                return false;
              }
              if (hasObjectRefRec(va) && hasObjectRefRec(vb) &&
                  !(samePath && (leq(va, vb) || leq(vb, va))) &&
                  !plainDataObjectRefsMergeable(va, vb, existing.heap, incoming.heap, ctrlProps, typeDB)) {
                return false;
              }
              if (!labelsEqual(va, vb) || !sanitizedForEqual(va && va.sanitizedFor, vb && vb.sanitizedFor)) {
                labelsOk = false;
              }
              if (hasConcretePrimDiff(va) || hasConcretePrimDiff(vb)) noConcreteDiff = false;
              anyDiff = true;
              return true;
            };
            if (fieldDiffKeys !== null) {
              for (let di = 0; di < fieldDiffKeys.length; di++) {
                const f = fieldDiffKeys[di];
                const hasA = Object.prototype.hasOwnProperty.call(fa, f);
                const hasB = Object.prototype.hasOwnProperty.call(fb, f);
                if (!hasA && !hasB) continue;
                if (!checkCelField(f, hasA, hasB)) return failOrDeadCell(k, ca, cb);
              }
            } else {
              for (const f in fa) {
                if (!checkCelField(f, true, Object.prototype.hasOwnProperty.call(fb, f))) return failOrDeadCell(k, ca, cb);
              }
              for (const f in fb) {
                if (Object.prototype.hasOwnProperty.call(fa, f)) continue;
                if (!checkCelField(f, false, true)) return failOrDeadCell(k, ca, cb);
              }
            }
          }
          if (anyDiff) {
            if ((totalDiffs >= 1 || !samePath) && !labelsOk) return failOrDeadCell(k, ca, cb);
            const allowAnyPath = !!(labelsOk && noConcreteDiff);
            if (!recordFieldDiff({ cellKey: k, isWholeCell: true, ca, cb, labelsOk, noCtrlDiff: true, allowCompPath: labelsOk, allowAnyPath })) return failOrDeadCell(k, ca, cb);
          }
          return true;
        }
        if (isSummaryAccumulator || isBuiltinOrGlobalMetaCell) {
          let labelsOk = true;
          let noConcreteDiff = true;
          let anyDiff = maybeAbsentDiff;
          if (!metaEquiv) {
            const miRes = inspectMergeableMeta(ca.meta, cb.meta, false, isBuiltinOrGlobalMetaCell, isSummaryAccumulator);
            if (!miRes) return failOrDeadCell(k, ca, cb);
            if (miRes.anyDiff) anyDiff = true;
            if (!miRes.labelsOk) labelsOk = false;
            if (!miRes.noConcreteDiff) noConcreteDiff = false;
          }
          if (fa !== fb) {
            const checkAccA = (f) => {
              const va = fa[f] || bottom();
              const vb = fb[f] || bottom();
              if (va === vb) return true;
              if (!valueEquivalentForMerge(va, vb)) {
                if (hasFormulaRec(va) || hasFormulaRec(vb)) return false;
                if (hasClosureRec(va) && hasClosureRec(vb)) return false;
                if (hasCallabilityConflict(va, vb, typeDB)) return false;
                if (hasObjectRefRec(va) && hasObjectRefRec(vb) &&
                    !(samePath && (leq(va, vb) || leq(vb, va))) &&
                    !plainDataObjectRefsMergeable(va, vb, existing.heap, incoming.heap, ctrlProps)) {
                  return false;
                }
                if (!labelsEqual(va, vb) || !sanitizedForEqual(va && va.sanitizedFor, vb && vb.sanitizedFor)) labelsOk = false;
                if (hasConcretePrimDiff(va) || hasConcretePrimDiff(vb)) noConcreteDiff = false;
                anyDiff = true;
              }
              return true;
            };
            const checkAccBOnly = (f) => {
              const vb = fb[f] || bottom();
              if (!valueEquivalentForMerge(bottom(), vb)) {
                if (hasFormulaRec(vb)) return false;
                if (!labelsEqual(bottom(), vb)) labelsOk = false;
                if (hasConcretePrimDiff(vb)) noConcreteDiff = false;
                anyDiff = true;
              }
              return true;
            };
            if (fieldDiffKeys !== null) {
              for (let di = 0; di < fieldDiffKeys.length; di++) {
                const f = fieldDiffKeys[di];
                if (Object.prototype.hasOwnProperty.call(fa, f)) {
                  if (!checkAccA(f)) return failOrDeadCell(k, ca, cb);
                } else if (Object.prototype.hasOwnProperty.call(fb, f)) {
                  if (!checkAccBOnly(f)) return failOrDeadCell(k, ca, cb);
                }
              }
            } else {
              for (const f in fa) {
                if (!checkAccA(f)) return failOrDeadCell(k, ca, cb);
              }
              for (const f in fb) {
                if (Object.prototype.hasOwnProperty.call(fa, f)) continue;
                if (!checkAccBOnly(f)) return failOrDeadCell(k, ca, cb);
              }
            }
          }
          if (anyDiff) {
            if ((totalDiffs >= 1 || !samePath) && !labelsOk) return failOrDeadCell(k, ca, cb);
            const allowAnyPath = !!(labelsOk && noConcreteDiff);
            if (!recordFieldDiff({ cellKey: k, isWholeCell: true, ca, cb, labelsOk, noCtrlDiff: true, allowCompPath: labelsOk, allowAnyPath })) return failOrDeadCell(k, ca, cb);
          }
          return true;
        }
        if (!metaEquiv && ca.kind !== 'Array' && !isPlainDataObj) {
          return failOrDeadCell(k, ca, cb);
        }
        if (maybeAbsentDiff && ca.kind !== 'Array' && !isPlainDataObj) {
          return failOrDeadCell(k, ca, cb);
        }
        if (ca.kind === 'RegExp' && samePath && metaEquiv && !maybeAbsentDiff &&
            !ca.getters && !ca.setters && !cb.getters && !cb.setters && fa !== fb) {
          let reOk = true;
          let reSourceDiff = false;
          const checkReField = (f) => {
            const va = fa[f] || bottom();
            const vb = fb[f] || bottom();
            if (va === vb || valueEquivalentForMerge(va, vb)) return true;
            if (f !== 'source' || (ctrlProps && ctrlProps.has('source')) ||
                hasConcretePrimDiff(va) || hasConcretePrimDiff(vb) ||
                hasClosureRec(va) || hasClosureRec(vb) ||
                hasObjectRefRec(va) || hasObjectRefRec(vb) ||
                !labelsEqual(va, vb) ||
                !sanitizedForEqual(va && va.sanitizedFor, vb && vb.sanitizedFor) ||
                hasPathConstrainedFormula(va, existing.path, incoming.path) ||
                hasPathConstrainedFormula(vb, existing.path, incoming.path)) {
              return false;
            }
            reSourceDiff = true;
            return true;
          };
          if (fieldDiffKeys !== null) {
            for (let di = 0; di < fieldDiffKeys.length; di++) {
              const f = fieldDiffKeys[di];
              const hasA = Object.prototype.hasOwnProperty.call(fa, f);
              const hasB = Object.prototype.hasOwnProperty.call(fb, f);
              if (!hasA && !hasB) continue;
              if (hasA !== hasB || !checkReField(f)) { reOk = false; break; }
            }
          } else {
            for (const f in fa) {
              if (!Object.prototype.hasOwnProperty.call(fb, f) || !checkReField(f)) { reOk = false; break; }
            }
            if (reOk) {
              for (const f in fb) {
                if (!Object.prototype.hasOwnProperty.call(fa, f)) { reOk = false; break; }
              }
            }
          }
          if (reOk && reSourceDiff) {
            if (!recordFieldDiff({ cellKey: k, isWholeCell: true, ca, cb, labelsOk: true, noCtrlDiff: true, allowCompPath: false, allowAnyPath: false })) {
              return failOrDeadCell(k, ca, cb);
            }
            return true;
          }
        }
        if (ca.kind === 'Array') {
          let anyDiff = maybeAbsentDiff;
          let labelsOk = true;
          let noConcreteDiff = true;
          if (!metaEquiv) {
            const miRes = inspectMergeableMeta(ca.meta, cb.meta, true);
            if (!miRes) return failOrDeadCell(k, ca, cb);
            if (miRes.anyDiff) anyDiff = true;
            if (!miRes.labelsOk) labelsOk = false;
            if (!miRes.noConcreteDiff) noConcreteDiff = false;
          }
          if (fa !== fb) {
            // Preserve empty-vs-nonempty Array length discrimination whenever
            // `.length` of this array (or a caller-owned array) feeds control flow.
            // On the same path, if one side's length already subsumes the other
            // (e.g. `0 ⊑ [0, Infinity]`), joining yields the existing length
            // without introducing new empty/nonempty ambiguity.
            if (isLengthCtrlArray(k)) {
              const la = fa.length || bottom();
              const lb = fb.length || bottom();
              const trA = truthiness(la);
              const trB = truthiness(lb);
              if (trA !== trB && !(samePath && (leq(la, lb) || leq(lb, la)))) {
                return failOrDeadCell(k, ca, cb);
              }
            }
            const checkArrA = (f) => {
              const va = fa[f] || bottom();
              const vb = fb[f] || bottom();
              if (va === vb) return true;
              if (!valueEquivalentForMerge(va, vb)) {
                if (hasFormulaRec(va) || hasFormulaRec(vb)) {
                  if (!samePath || f === 'length' ||
                      (!sameTopFormula(va, vb) &&
                        (hasPathConstrainedFormula(va, existing.path, incoming.path) ||
                         hasPathConstrainedFormula(vb, existing.path, incoming.path)))) {
                    return false;
                  }
                  if (!sameTopFormula(va, vb)) noConcreteDiff = false;
                }
                if (hasClosureRec(va) && hasClosureRec(vb)) return false;
                if (hasCallabilityConflict(va, vb, typeDB)) return false;
                if (hasObjectRefRec(va) && hasObjectRefRec(vb)) {
                  if (!(samePath && (leq(va, vb) || leq(vb, va))) &&
                      !(samePath && inLoopBlock && !hasCallabilityConflict(va, vb, typeDB) && sameRecencyObjSigSet(va, vb)) &&
                      !plainDataObjectRefsMergeable(va, vb, existing.heap, incoming.heap, ctrlProps, typeDB, isPropCtrlForCell)) {
                    return false;
                  }
                }
                if (!labelsEqual(va, vb) || !sanitizedForEqual(va && va.sanitizedFor, vb && vb.sanitizedFor)) {
                  labelsOk = false;
                }
                if (f !== 'length' && (hasConcretePrimDiff(va) || hasConcretePrimDiff(vb))) {
                  noConcreteDiff = false;
                }
                anyDiff = true;
              }
              return true;
            };
            const checkArrBOnly = (f) => {
              const vb = fb[f] || bottom();
              if (!valueEquivalentForMerge(bottom(), vb)) {
                if (hasFormulaRec(vb)) {
                  if (!samePath || f === 'length' ||
                      hasPathConstrainedFormula(vb, existing.path, incoming.path)) {
                    return false;
                  }
                  noConcreteDiff = false;
                }
                if (!labelsEqual(bottom(), vb)) labelsOk = false;
                if (f !== 'length' && hasConcretePrimDiff(vb)) noConcreteDiff = false;
                anyDiff = true;
              }
              return true;
            };
            if (fieldDiffKeys !== null) {
              for (let di = 0; di < fieldDiffKeys.length; di++) {
                const f = fieldDiffKeys[di];
                if (Object.prototype.hasOwnProperty.call(fa, f)) {
                  if (!checkArrA(f)) return failOrDeadCell(k, ca, cb);
                } else if (Object.prototype.hasOwnProperty.call(fb, f)) {
                  if (!checkArrBOnly(f)) return failOrDeadCell(k, ca, cb);
                }
              }
            } else {
              for (const f in fa) {
                if (!checkArrA(f)) return failOrDeadCell(k, ca, cb);
              }
              for (const f in fb) {
                if (Object.prototype.hasOwnProperty.call(fa, f)) continue;
                if (!checkArrBOnly(f)) return failOrDeadCell(k, ca, cb);
              }
            }
          }
          if (anyDiff) {
            if ((totalDiffs >= 1 || !samePath) && !labelsOk) return failOrDeadCell(k, ca, cb);
            const allowAnyPath = !!(labelsOk && noConcreteDiff);
            if (!recordFieldDiff({ cellKey: k, isWholeCell: true, ca, cb, labelsOk, noCtrlDiff: true, allowCompPath: labelsOk, allowAnyPath })) return failOrDeadCell(k, ca, cb);
            return true;
          }
          return true;
        }
        if (isPlainDataObj && (!metaEquiv || maybeAbsentDiff)) {
          let anyDiff = maybeAbsentDiff;
          let labelsOk = true;
          let noCtrlDiff = true;
          let noConcreteDiff = true;
          let diffFieldCount = 0;
          if (!metaEquiv) {
            const miRes = inspectMergeableMeta(ca.meta, cb.meta, false);
            if (!miRes) return failOrDeadCell(k, ca, cb);
            if (miRes.anyDiff) anyDiff = true;
            if (!miRes.labelsOk) labelsOk = false;
            if (!miRes.noConcreteDiff) noConcreteDiff = false;
          }
          if (fa !== fb) {
            const checkPlainMetaA = (f, hasB) => {
              const va = fa[f] || bottom();
              const vb = hasB ? (fb[f] || bottom()) : bottom();
              if (hasB && va === vb) return true;
              if (!hasB || !valueEquivalentForMerge(va, vb)) {
                diffFieldCount++;
                if (isPropCtrlForCell(k, f)) {
                  if (!samePath || totalDiffs >= 1 || diffFieldCount > 1 || !metaEquiv) return false;
                  noCtrlDiff = false;
                } else if (!noCtrlDiff) {
                  return false;
                }
                if (hasFormulaRec(va) || hasFormulaRec(vb)) {
                  if (!samePath ||
                      (!sameTopFormula(va, vb) &&
                        (hasPathConstrainedFormula(va, existing.path, incoming.path) ||
                         hasPathConstrainedFormula(vb, existing.path, incoming.path)))) {
                    return false;
                  }
                  if (!sameTopFormula(va, vb)) noConcreteDiff = false;
                }
                if (hasClosureRec(va) && hasClosureRec(vb)) return false;
                if (hasCallabilityConflict(va, vb, typeDB)) return false;
                if (hasObjectRefRec(va) && hasObjectRefRec(vb)) {
                  if (!(samePath && (leq(va, vb) || leq(vb, va))) &&
                      !(samePath && inLoopBlock && !hasCallabilityConflict(va, vb, typeDB) && sameRecencyObjSigSet(va, vb)) &&
                      !plainDataObjectRefsMergeable(va, vb, existing.heap, incoming.heap, ctrlProps, typeDB, isPropCtrlForCell)) {
                    return false;
                  }
                }
                if (!labelsEqual(va, vb) || !sanitizedForEqual(va && va.sanitizedFor, vb && vb.sanitizedFor)) {
                  labelsOk = false;
                }
                if (hasConcretePrimDiff(va) || hasConcretePrimDiff(vb)) noConcreteDiff = false;
                anyDiff = true;
              }
              return true;
            };
            const checkPlainMetaBOnly = (f) => {
              const vb = fb[f] || bottom();
              if (!valueEquivalentForMerge(bottom(), vb)) {
                diffFieldCount++;
                if (isPropCtrlForCell(k, f)) {
                  if (!samePath || totalDiffs >= 1 || diffFieldCount > 1 || !metaEquiv) return false;
                  noCtrlDiff = false;
                } else if (!noCtrlDiff) {
                  return false;
                }
                if (hasFormulaRec(vb)) {
                  if (!samePath || hasPathConstrainedFormula(vb, existing.path, incoming.path)) {
                    return false;
                  }
                  noConcreteDiff = false;
                }
                if (!labelsEqual(bottom(), vb)) labelsOk = false;
                if (hasConcretePrimDiff(vb)) noConcreteDiff = false;
                anyDiff = true;
              }
              return true;
            };
            if (fieldDiffKeys !== null) {
              for (let di = 0; di < fieldDiffKeys.length; di++) {
                const f = fieldDiffKeys[di];
                const hasA = Object.prototype.hasOwnProperty.call(fa, f);
                const hasB = Object.prototype.hasOwnProperty.call(fb, f);
                if (hasA) {
                  if (!checkPlainMetaA(f, hasB)) return failOrDeadCell(k, ca, cb);
                } else if (hasB) {
                  if (!checkPlainMetaBOnly(f)) return failOrDeadCell(k, ca, cb);
                }
              }
            } else {
              for (const f in fa) {
                if (!checkPlainMetaA(f, Object.prototype.hasOwnProperty.call(fb, f))) return failOrDeadCell(k, ca, cb);
              }
              for (const f in fb) {
                if (Object.prototype.hasOwnProperty.call(fa, f)) continue;
                if (!checkPlainMetaBOnly(f)) return failOrDeadCell(k, ca, cb);
              }
            }
          }
          if (!noCtrlDiff && (!labelsOk || diffFieldCount > 1)) return failOrDeadCell(k, ca, cb);
          if (anyDiff) {
            const allowCompPath = labelsOk && noCtrlDiff;
            const allowAnyPath = !!(allowCompPath && noConcreteDiff);
            if ((totalDiffs >= 1 || !samePath) && !labelsOk) return failOrDeadCell(k, ca, cb);
            if (!samePath && !allowCompPath) return failOrDeadCell(k, ca, cb);
            if (!recordFieldDiff({ cellKey: k, isWholeCell: true, ca, cb, labelsOk, noCtrlDiff, allowCompPath, allowAnyPath })) return failOrDeadCell(k, ca, cb);
            return true;
          }
          return true;
        }
        if (fa === fb) return true;
        let plainMissingKey = false;
        let plainAllNonCtrl = isPlainDataObj;
        let plainNoConcreteDiff = true;
        let plainAnyDiff = false;
        let plainLabelsOk = true;
        let plainNoUnsanTaintDiff = true;
        let plainHasUnconstrainedFormula = false;
        const isInertOrUntainted = (v) => {
          if (!v || !v.labels || v.labels.size === 0) return true;
          if (v.kind === V.INTERVAL) return true;
          if (v.kind === V.CONCRETE) {
            const tv = typeof v.value;
            return tv === 'number' || tv === 'boolean' || tv === 'bigint';
          }
          if (v.kind === V.OPAQUE) {
            return v.typeName === 'Number' || v.typeName === 'Boolean' || v.typeName === 'BigInt';
          }
          return false;
        };
        const inspectPlainBoth = (f) => {
          const va = fa[f] || bottom();
          const vb = fb[f] || bottom();
          if (va !== vb && !valueEquivalentForMerge(va, vb)) {
            plainAnyDiff = true;
            const formulaBad = (hasFormulaRec(va) || hasFormulaRec(vb)) && (
              !samePath ||
              (!sameTopFormula(va, vb) &&
                (hasPathConstrainedFormula(va, existing.path, incoming.path) ||
                 hasPathConstrainedFormula(vb, existing.path, incoming.path)))
            );
            if (!formulaBad && (hasFormulaRec(va) || hasFormulaRec(vb)) && !sameTopFormula(va, vb)) {
              plainHasUnconstrainedFormula = true;
            }
            const isRecencySame = !!(samePath && inLoopBlock &&
              !hasCallabilityConflict(va, vb, typeDB) && sameRecencyObjSigSet(va, vb));
            if (isPropCtrlForCell(k, f) || formulaBad ||
                (hasClosureRec(va) && hasClosureRec(vb)) ||
                hasCallabilityConflict(va, vb, typeDB) ||
                (hasObjectRefRec(va) && hasObjectRefRec(vb) &&
                  !(samePath && (leq(va, vb) || leq(vb, va))) &&
                  !isRecencySame &&
                  !plainDataObjectRefsMergeable(va, vb, existing.heap, incoming.heap, ctrlProps, typeDB, isPropCtrlForCell))) {
              plainAllNonCtrl = false;
            } else {
              if (!isRecencySame && (hasConcretePrimDiff(va) || hasConcretePrimDiff(vb))) {
                plainNoConcreteDiff = false;
              }
              if (!labelsEqual(va, vb) || !sanitizedForEqual(va && va.sanitizedFor, vb && vb.sanitizedFor)) {
                plainLabelsOk = false;
                if (!(isInertOrUntainted(va) && isInertOrUntainted(vb))) {
                  plainNoUnsanTaintDiff = false;
                }
              }
            }
          }
        };
        if (fieldDiffKeys !== null) {
          for (let di = 0; di < fieldDiffKeys.length; di++) {
            const f = fieldDiffKeys[di];
            const hasA = Object.prototype.hasOwnProperty.call(fa, f);
            const hasB = Object.prototype.hasOwnProperty.call(fb, f);
            if (!hasA && !hasB) continue;
            if (hasA !== hasB) {
              if (!isPlainDataObj) return failOrDeadCell(k, ca, cb);
              plainMissingKey = true;
              break;
            }
            if (plainAllNonCtrl) inspectPlainBoth(f);
          }
        } else {
          for (const f in fa) {
            if (!Object.prototype.hasOwnProperty.call(fb, f)) {
              if (!isPlainDataObj) return failOrDeadCell(k, ca, cb);
              plainMissingKey = true;
              break;
            }
            if (plainAllNonCtrl) inspectPlainBoth(f);
          }
          if (!plainMissingKey && isPlainDataObj) {
            for (const f in fb) {
              if (!Object.prototype.hasOwnProperty.call(fa, f)) { plainMissingKey = true; break; }
            }
          }
        }
        const loopIdenticalContextOk = !!(
          inLoopBlock && samePath && !diffReg && !diffPending && !diffMetaScalar && plainNoUnsanTaintDiff
        );
        if (!plainMissingKey && plainAnyDiff && plainAllNonCtrl &&
            ((plainNoConcreteDiff && plainLabelsOk) || loopIdenticalContextOk)) {
          const allowAny = !!(plainNoConcreteDiff && plainLabelsOk && !plainHasUnconstrainedFormula);
          if (!recordFieldDiff({ cellKey: k, isWholeCell: true, ca, cb, labelsOk: plainLabelsOk || loopIdenticalContextOk, noCtrlDiff: true, allowCompPath: allowAny, allowAnyPath: allowAny })) {
            return failOrDeadCell(k, ca, cb);
          }
          return true;
        }
        if (plainMissingKey) {
          let labelsOk = true;
          let anyDiff = false;
          let noCtrlDiff = true;
          let noConcreteDiff = true;
          let diffFieldCount = 0;
          const checkMissA = (f, hasB) => {
            const va = fa[f] || bottom();
            const vb = hasB ? (fb[f] || bottom()) : bottom();
            if (hasB && va === vb) return true;
            if (!hasB || !valueEquivalentForMerge(va, vb)) {
              diffFieldCount++;
              if (isPropCtrlForCell(k, f)) {
                if (!samePath || totalDiffs >= 1 || diffFieldCount > 1) return false;
                noCtrlDiff = false;
              } else if (!noCtrlDiff) {
                return false;
              }
              if (hasFormulaRec(va) || hasFormulaRec(vb)) {
                if (!samePath ||
                    (!sameTopFormula(va, vb) &&
                      (hasPathConstrainedFormula(va, existing.path, incoming.path) ||
                       hasPathConstrainedFormula(vb, existing.path, incoming.path)))) {
                  return false;
                }
                if (!sameTopFormula(va, vb)) noConcreteDiff = false;
              }
              if (hasClosureRec(va) && hasClosureRec(vb)) return false;
              if (hasCallabilityConflict(va, vb, typeDB)) return false;
              if (hasObjectRefRec(va) && hasObjectRefRec(vb)) {
                if (!(samePath && (leq(va, vb) || leq(vb, va))) &&
                    !(samePath && inLoopBlock && !hasCallabilityConflict(va, vb, typeDB) && sameRecencyObjSigSet(va, vb)) &&
                    !plainDataObjectRefsMergeable(va, vb, existing.heap, incoming.heap, ctrlProps, typeDB, isPropCtrlForCell)) {
                  return false;
                }
              }
              if (!labelsEqual(va, vb) || !sanitizedForEqual(va && va.sanitizedFor, vb && vb.sanitizedFor)) {
                labelsOk = false;
              }
              if (hasConcretePrimDiff(va) || hasConcretePrimDiff(vb)) noConcreteDiff = false;
              anyDiff = true;
            }
            return true;
          };
          const checkMissBOnly = (f) => {
            const vb = fb[f] || bottom();
            if (!valueEquivalentForMerge(bottom(), vb)) {
              diffFieldCount++;
              if (isPropCtrlForCell(k, f)) {
                if (!samePath || totalDiffs >= 1 || diffFieldCount > 1) return false;
                noCtrlDiff = false;
              } else if (!noCtrlDiff) {
                return false;
              }
              if (hasFormulaRec(vb)) {
                if (!samePath || hasPathConstrainedFormula(vb, existing.path, incoming.path)) {
                  return false;
                }
                noConcreteDiff = false;
              }
              if (!labelsEqual(bottom(), vb)) labelsOk = false;
              if (hasConcretePrimDiff(vb)) noConcreteDiff = false;
              anyDiff = true;
            }
            return true;
          };
          if (fieldDiffKeys !== null) {
            for (let di = 0; di < fieldDiffKeys.length; di++) {
              const f = fieldDiffKeys[di];
              const hasA = Object.prototype.hasOwnProperty.call(fa, f);
              const hasB = Object.prototype.hasOwnProperty.call(fb, f);
              if (hasA) {
                if (!checkMissA(f, hasB)) return failOrDeadCell(k, ca, cb);
              } else if (hasB) {
                if (!checkMissBOnly(f)) return failOrDeadCell(k, ca, cb);
              }
            }
          } else {
            for (const f in fa) {
              if (!checkMissA(f, Object.prototype.hasOwnProperty.call(fb, f))) return failOrDeadCell(k, ca, cb);
            }
            for (const f in fb) {
              if (Object.prototype.hasOwnProperty.call(fa, f)) continue;
              if (!checkMissBOnly(f)) return failOrDeadCell(k, ca, cb);
            }
          }
          if (!noCtrlDiff && (!labelsOk || diffFieldCount > 1)) return failOrDeadCell(k, ca, cb);
          if (anyDiff) {
            if ((totalDiffs >= 1 || !samePath) && !labelsOk) return failOrDeadCell(k, ca, cb);
            const allowCompPath = labelsOk && noCtrlDiff;
            const allowAnyPath = !!(allowCompPath && noConcreteDiff);
            if (!samePath && !allowCompPath) return failOrDeadCell(k, ca, cb);
            if (!recordFieldDiff({ cellKey: k, isWholeCell: true, ca, cb, labelsOk, noCtrlDiff, allowCompPath, allowAnyPath })) return failOrDeadCell(k, ca, cb);
          }
          return true;
        }
        if (fieldDiffKeys !== null) {
          for (let di = 0; di < fieldDiffKeys.length; di++) {
            const f = fieldDiffKeys[di];
            if (!Object.prototype.hasOwnProperty.call(fa, f)) continue;
            const va = fa[f] || bottom();
            const vb = fb[f] || bottom();
            if (va === vb) continue;
            if (!valueEquivalentForMerge(va, vb)) {
              if (!recordFieldDiff({ cellKey: k, field: f, va, vb, ca, isPlainDataObj })) return failOrDeadCell(k, ca, cb);
            }
          }
          return true;
        }
        for (const f in fa) {
          const va = fa[f] || bottom();
          const vb = fb[f] || bottom();
          if (va === vb) continue;
          if (!valueEquivalentForMerge(va, vb)) {
            if (!recordFieldDiff({ cellKey: k, field: f, va, vb, ca, isPlainDataObj })) return failOrDeadCell(k, ca, cb);
          }
        }
        for (const f in fb) {
          if (Object.prototype.hasOwnProperty.call(fa, f)) continue;
          return failOrDeadCell(k, ca, cb);
        }
        return true;
      });
      if (!ok) return null;
    }
  }

  if (diffThrowsMay && totalDiffs === 0 && !samePath && !isCompPaths()) {
    return reject('throwsMayPath', null);
  }
  if (totalDiffs === 1 && diffField) {
    const fKey = diffField.cellKey + (diffField.field ? '.' + diffField.field : '');
    const sharedEntryConcrete = !!(diffField.isPlainDataObj && entryHeap &&
      overlayGetRaw(entryHeap, diffField.cellKey) &&
      (hasConcretePrimDiff(diffField.va) || hasConcretePrimDiff(diffField.vb)));
    if (!samePath && !(diffField.isWholeCell && diffField.allowAnyPath) &&
        !(((diffField.isWholeCell && diffField.allowCompPath) ||
           (diffField.isPlainDataObj && !sharedEntryConcrete &&
            !isPropCtrlForCell(diffField.cellKey, diffField.field) &&
            canJoinNonRelational(diffField.va, diffField.vb))) && isCompPaths())) {
      return reject('fieldPathMismatch', fKey);
    }
    if (!diffField.isWholeCell) {
      if (hasFormulaRec(diffField.va) || hasFormulaRec(diffField.vb)) {
        const plainUnconstrained = !!(samePath && diffField.isPlainDataObj &&
          !isPropCtrlForCell(diffField.cellKey, diffField.field) &&
          labelsEqual(diffField.va, diffField.vb) &&
          sanitizedForEqual(diffField.va && diffField.va.sanitizedFor, diffField.vb && diffField.vb.sanitizedFor) &&
          !hasPathConstrainedFormula(diffField.va, existing.path, incoming.path) &&
          !hasPathConstrainedFormula(diffField.vb, existing.path, incoming.path));
        if (!plainUnconstrained) {
          if (!sameExactFormula(diffField.va, diffField.vb)) return reject('fieldFormula', fKey);
          const joinedF = join(diffField.va, diffField.vb);
          if (!valuePreservesSymFormula(diffField.va, joinedF) || !valuePreservesSymFormula(diffField.vb, joinedF)) {
            return reject('fieldFormula', fKey);
          }
        }
      }
      if (hasObjectRefRec(diffField.va) && hasObjectRefRec(diffField.vb) &&
          !(samePath && (leq(diffField.va, diffField.vb) || leq(diffField.vb, diffField.va))) &&
          !(samePath && inLoopBlock && !hasCallabilityConflict(diffField.va, diffField.vb, typeDB) &&
            sameRecencyObjSigSet(diffField.va, diffField.vb)) &&
          !(diffField.isPlainDataObj && !isPropCtrlForCell(diffField.cellKey, diffField.field) &&
            plainDataObjectRefsMergeable(diffField.va, diffField.vb, existing.heap, incoming.heap, ctrlProps, typeDB, isPropCtrlForCell))) {
        return reject('fieldObjectRef', fKey);
      }
      if (hasClosureRec(diffField.va) && hasClosureRec(diffField.vb)) return reject('fieldClosure', fKey);
      if (hasCallabilityConflict(diffField.va, diffField.vb, typeDB)) return reject('fieldCallability', fKey);
    }
  }

  let mergedDynIdx = existing.dynIdx || null;
  let dynChanged = false;
  if (existing.dynIdx !== incoming.dynIdx) {
    const joinedD = joinDynIdx(existing.dynIdx, incoming.dynIdx, join, null);
    let liveDynDiffers = false;
    const exD = existing.dynIdx;
    const inD = incoming.dynIdx;
    if (exD) {
      for (const dk in exD) {
        const ea = exD[dk];
        const eb = inD && Object.prototype.hasOwnProperty.call(inD, dk) ? inD[dk] : null;
        if (ea === eb) continue;
        if (isDynEntryDead(dk, ea) && (!eb || isDynEntryDead(dk, eb))) continue;
        if (!eb) { liveDynDiffers = true; break; }
        const ej = joinedD && Object.prototype.hasOwnProperty.call(joinedD, dk) ? joinedD[dk] : null;
        if (!ej || ej !== ea || ej !== eb) { liveDynDiffers = true; break; }
      }
    }
    if (!liveDynDiffers && inD) {
      for (const dk in inD) {
        if (exD && Object.prototype.hasOwnProperty.call(exD, dk)) continue;
        if (isDynEntryDead(dk, inD[dk])) continue;
        liveDynDiffers = true;
        break;
      }
    }
    if (!liveDynDiffers) {
      mergedDynIdx = joinedD;
    } else {
      const dynDiffers = !dynIdxLeq(joinedD, existing.dynIdx, null) ||
        !dynIdxLeq(existing.dynIdx, incoming.dynIdx, null);
      if (dynDiffers) {
        let allowMultiDyn = false;
        if (totalDiffs >= 1 && samePath && canMultiMerge() &&
            (sameDynIdxKeys(joinedD, existing.dynIdx) ||
              extraDynKeySatisfied(existing.dynIdx, joinedD, incoming))) {
          allowMultiDyn = true;
          for (const dk in existing.dynIdx) {
            const ea = existing.dynIdx[dk];
            const eb = incoming.dynIdx && Object.prototype.hasOwnProperty.call(incoming.dynIdx, dk)
              ? incoming.dynIdx[dk]
              : null;
            if (!eb) continue;
            if (ea === eb) continue;
            if (isDynEntryDead(dk, ea) && isDynEntryDead(dk, eb)) continue;
            const ej = joinedD && Object.prototype.hasOwnProperty.call(joinedD, dk) ? joinedD[dk] : null;
            if (!ej) { allowMultiDyn = false; break; }
            if (ej.specialOnly) continue;
            if (!ea.val || !eb.val) { allowMultiDyn = false; break; }
            if (hasCallabilityConflict(ea.val, eb.val, typeDB) ||
                hasSpecialProtoKeyConflict(ea.val, eb.val) ||
                !labelsEqual(ea.val, eb.val) ||
                !sanitizedForEqual(ea.val.sanitizedFor, eb.val.sanitizedFor) ||
                (hasClosureRec(ea.val) && hasClosureRec(eb.val)) ||
                hasPathConstrainedFormula(ea.val, existing.path, incoming.path) ||
                hasPathConstrainedFormula(eb.val, existing.path, incoming.path) ||
                (hasObjectRefRec(ea.val) && hasObjectRefRec(eb.val) &&
                  !(leq(ea.val, eb.val) || leq(eb.val, ea.val)) &&
                  !sameObjRefSigSet(ea.val, eb.val) &&
                  !plainDataObjectRefsMergeable(ea.val, eb.val, existing.heap, incoming.heap, ctrlProps, typeDB))) {
              allowMultiDyn = false;
              break;
            }
          }
        }
        if ((totalDiffs >= 1 && !allowMultiDyn) || !samePath) return reject('dynIdxDiff', null);
        mergedDynIdx = joinedD;
        dynChanged = true;
      }
    }
  }

  let regsOwn = null;
  let liveChanged = dynChanged;
  const applyRegMerge = (entry) => {
    if (leq(entry.vb, entry.va)) return;
    const joined = join(entry.va, entry.vb);
    if (!leq(joined, entry.va)) {
      if (!regsOwn) regsOwn = new Map();
      regsOwn.set(entry.key, joined);
      liveChanged = true;
    }
  };
  if (diffReg) applyRegMerge(diffReg);
  if (extraDiffRegs) {
    for (let i = 0; i < extraDiffRegs.length; i++) applyRegMerge(extraDiffRegs[i]);
  }
  let deadChanged = false;
  if (keepDeadRegs) {
    const dm = collectDeadRegMerges(existing.regs, incoming.regs, liveRegs, keepDeadRegs, deadOnlyKeepHashed, regsOwn);
    regsOwn = dm.own;
    deadChanged = dm.changed;
  }
  const mergedRegs = regsOwn ? overlayMergeMap(existing.regs, regsOwn) : existing.regs;

  let heapOwn = null;
  const applyFieldMerge = (entry) => {
    if (entry.isWholeCell) {
      const nextCell = joinObject(entry.ca, entry.cb, existing.path, incoming.path, null, join);
      if (!objectCellLeq(nextCell, entry.ca)) {
        if (!heapOwn) heapOwn = new Map();
        heapOwn.set(entry.cellKey, nextCell);
        liveChanged = true;
      }
      return;
    }
    if (leq(entry.vb, entry.va)) return;
    const joined = join(entry.va, entry.vb);
    if (!leq(joined, entry.va)) {
      if (!heapOwn) heapOwn = new Map();
      const baseCell = heapOwn.get(entry.cellKey) || entry.ca;
      const update = Object.create(null);
      update[entry.field] = joined;
      heapOwn.set(entry.cellKey, cloneHeapCell(baseCell, update));
      liveChanged = true;
    }
  };
  if (diffField) applyFieldMerge(diffField);
  if (extraDiffFields) {
    for (let i = 0; i < extraDiffFields.length; i++) applyFieldMerge(extraDiffFields[i]);
  }
  if (deadHeapMerges) {
    for (let i = 0; i < deadHeapMerges.length; i++) {
      const dm = deadHeapMerges[i];
      const nextCell = joinObject(dm.ca, dm.cb, existing.path, incoming.path, null, join);
      if (!objectCellLeq(nextCell, dm.ca)) {
        if (!heapOwn) heapOwn = new Map();
        heapOwn.set(dm.cellKey, nextCell);
      }
    }
  }
  if (freshIncomingHeapKeys) {
    if (!heapOwn) heapOwn = new Map();
    for (let i = 0; i < freshIncomingHeapKeys.length; i++) {
      const fk = freshIncomingHeapKeys[i];
      heapOwn.set(fk, overlayGetRaw(incoming.heap, fk));
    }
    if (totalDiffs >= 1) liveChanged = true;
  }
  const mergedHeap = heapOwn ? overlayMergeMap(existing.heap, heapOwn) : existing.heap;

  let mergedThrows = exThrows;
  if (exThrows !== inThrows && (diffPending || diffMetaScalar || diffThrowsMay)) {
    const joinedT = joinThrows(exThrows, inThrows, join, null);
    if (!throwsLeq(joinedT, exThrows, null)) {
      mergedThrows = joinedT;
      liveChanged = true;
    }
  }
  let mergedEpoch = existing.mutationEpoch || null;
  if (!epochLeq(incoming.mutationEpoch, mergedEpoch)) {
    mergedEpoch = joinEpochs(mergedEpoch, incoming.mutationEpoch);
    liveChanged = true;
  }

  const mergedDenseRel = joinDenseRel(existing.denseRel, incoming.denseRel, existing, incoming, join, null);
  if (mergedDenseRel !== (existing.denseRel || null) &&
      !denseRelLeq(mergedDenseRel, existing.denseRel || null, existing, null)) {
    liveChanged = true;
  }

  return {
    regs: mergedRegs,
    heap: mergedHeap,
    throws: mergedThrows,
    mutationEpoch: mergedEpoch,
    dynIdx: mergedDynIdx,
    denseRel: mergedDenseRel,
    changed: liveChanged,
    deadChanged,
  };
}

const _deadDiffPair = [undefined, undefined];

function collectDeadRegMerges(existingRegs, incomingRegs, liveRegs, deadFilter, deadOnlyKeepHashed, targetOwn) {
  let own = targetOwn || null;
  if (existingRegs === incomingRegs) return { own, changed: false };
  if (deadOnlyKeepHashed && deadOnlyKeepHashed.keys.length === 0) return { own, changed: false };
  const ta = overlayToTrie(existingRegs);
  const tb = overlayToTrie(incomingRegs);
  if (ta === tb) return { own, changed: false };
  let changed = false;
  const mergeKey = (k, va, vb) => {
    if (va === vb || !vb || vb.kind === V.BOTTOM) return;
    if (!va || va.kind === V.BOTTOM) {
      if (!own) own = new Map();
      own.set(k, vb);
      changed = true;
    } else {
      if (leq(vb, va)) return;
      const joined = join(va, vb);
      if (!leq(joined, va)) {
        if (!own) own = new Map();
        own.set(k, joined);
        changed = true;
      }
    }
  };
  if (deadOnlyKeepHashed) {
    const keys = deadOnlyKeepHashed.keys;
    const hashes = deadOnlyKeepHashed.hashes;
    const pair = _deadDiffPair;
    if (keys.length > 12 && keys.length * 2 > Math.max(trieSize(ta), trieSize(tb))) {
      const deadSet = deadOnlyKeepHashed.set;
      trieForEachLeftDiff(tb, ta, (k, rawB, rawA) => {
        if (!deadSet.has(k)) return true;
        mergeKey(k, rawA, rawB);
        return true;
      });
    } else {
      for (let i = 0; i < keys.length; i++) {
        const k = keys[i];
        if (!trieGetDiffPairHashed(ta, tb, k, hashes[i], pair)) continue;
        mergeKey(k, pair[0], pair[1]);
      }
      pair[0] = undefined;
      pair[1] = undefined;
    }
    return { own, changed };
  }
  if (deadFilter instanceof Set) {
    if (deadFilter.size > 12 && deadFilter.size * 2 > Math.max(trieSize(ta), trieSize(tb))) {
      trieForEachLeftDiff(tb, ta, (k, rawB, rawA) => {
        if (!deadFilter.has(k) || (liveRegs && liveRegs.has(k))) return true;
        mergeKey(k, rawA, rawB);
        return true;
      });
    } else {
      const pair = _deadDiffPair;
      for (const k of deadFilter) {
        if (liveRegs && liveRegs.has(k)) continue;
        if (!trieGetDiffPairHashed(ta, tb, k, hashOverlayKey(k), pair)) continue;
        mergeKey(k, pair[0], pair[1]);
      }
      pair[0] = undefined;
      pair[1] = undefined;
    }
    return { own, changed };
  }
  trieForEachLeftDiff(tb, ta, (k, rawB, rawA) => {
    if (liveRegs && liveRegs.has(k)) return true;
    mergeKey(k, rawA, rawB);
    return true;
  });
  return { own, changed };
}

function mergeDeadRegs(existing, incoming, liveRegs, deadFilter, deadOnlyKeepHashed) {
  if (existing.regs === incoming.regs) {
    return { regs: existing.regs, changed: false };
  }
  const res = collectDeadRegMerges(existing.regs, incoming.regs, liveRegs, deadFilter, deadOnlyKeepHashed, null);
  if (!res.own) return { regs: existing.regs, changed: false };
  return { regs: overlayMergeMap(existing.regs, res.own), changed: res.changed };
}

// Strictly iterative check: true iff every symbolic formula carried by `a`
// is preserved in `b`. When `alphaCtx` is supplied (from `liveStateSubsumes`),
// bare atomic symbols not constrained by `path` or compound formulas may be
// matched bijectively (`aSym <-> bSym`) across registers and heap cells with
// matching sort, witnessOnly flag, and taint labels.
function valuePreservesSymFormula(a, b, alphaCtx) {
  if (!hasFormulaRec(a)) return true;
  if (!b) return false;
  const bAsts = new Map();
  let bBareSyms = null;
  const bStack = [b];
  while (bStack.length > 0) {
    const cur = bStack.pop();
    if (!cur) continue;
    if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
      for (let i = 0; i < cur.variants.length; i++) bStack.push(cur.variants[i]);
    } else if (cur.formula) {
      const ast = SMT.astOf(cur.formula);
      if (ast) {
        const h = SMT.astHash(ast);
        let bk = bAsts.get(h);
        if (!bk) { bk = []; bAsts.set(h, bk); }
        bk.push(ast);
        if (alphaCtx && ast.sym !== undefined && cur.formula.symName) {
          if (!bBareSyms) bBareSyms = [];
          bBareSyms.push(cur);
        }
      }
    }
  }
  const aStack = [a];
  while (aStack.length > 0) {
    const cur = aStack.pop();
    if (!cur) continue;
    if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
      for (let i = 0; i < cur.variants.length; i++) aStack.push(cur.variants[i]);
    } else if (formulaHasSym(cur.formula)) {
      const ast = SMT.astOf(cur.formula);
      if (!ast) return false;
      const bk = bAsts.get(SMT.astHash(ast));
      let hit = false;
      if (bk) {
        for (let i = 0; i < bk.length; i++) {
          if (SMT.astEquals(bk[i], ast)) { hit = true; break; }
        }
      }
      if (hit) {
        if (alphaCtx) {
          if (ast.sym !== undefined && cur.formula.symName) {
            const sn = cur.formula.symName;
            const mapped = alphaCtx.fwd.get(sn);
            if (mapped !== undefined && mapped !== sn) return false;
            const rev = alphaCtx.rev.get(sn);
            if (rev !== undefined && rev !== sn) return false;
            alphaCtx.fwd.set(sn, sn);
            alphaCtx.rev.set(sn, sn);
          } else if (cur.formula.sorts) {
            for (const sn in cur.formula.sorts) {
              const mapped = alphaCtx.fwd.get(sn);
              if (mapped !== undefined && mapped !== sn) return false;
              const rev = alphaCtx.rev.get(sn);
              if (rev !== undefined && rev !== sn) return false;
              alphaCtx.fwd.set(sn, sn);
              alphaCtx.rev.set(sn, sn);
            }
          }
        }
        continue;
      }
      if (!alphaCtx || ast.sym === undefined || !cur.formula.symName) {
        return false;
      }
      const snA = cur.formula.symName;
      if (alphaCtx.pathSyms && alphaCtx.pathSyms.has(snA)) return false;
      if (bBareSyms) {
        const existingTarget = alphaCtx.fwd.get(snA);
        let matchedTarget = null;
        for (let bi = 0; bi < bBareSyms.length; bi++) {
          const bv = bBareSyms[bi];
          const snB = bv.formula.symName;
          if (alphaCtx.pathSyms && alphaCtx.pathSyms.has(snB)) continue;
          if (existingTarget !== undefined && snB !== existingTarget) continue;
          if (existingTarget === undefined) {
            const revOwner = alphaCtx.rev.get(snB);
            if (revOwner !== undefined && revOwner !== snA) continue;
          }
          if (!!cur.formula.witnessOnly !== !!bv.formula.witnessOnly) continue;
          if (!!cur.formula.isBool !== !!bv.formula.isBool) continue;
          if (!!cur.formula.stringResult !== !!bv.formula.stringResult) continue;
          if (!labelsEqual(cur, bv)) continue;
          matchedTarget = snB;
          break;
        }
        if (matchedTarget !== null) {
          alphaCtx.fwd.set(snA, matchedTarget);
          alphaCtx.rev.set(matchedTarget, snA);
          continue;
        }
      }
      // Widened `bigger` state may have dropped an unconstrained bare symbol
      // (joining two distinct iteration symbols `_4` and `_6` into an opaque
      // without formula). If `snA` is not constrained by `smaller.path` or
      // pinned to a compound formula, and `b` carries a subsuming `OPAQUE`/`TOP`
      // variant with matching taint labels, `b` soundly over-approximates `a`.
      if (alphaCtx.fwd.get(snA) === undefined) {
        const bVars = b.kind === V.DISJUNCT ? b.variants : [b];
        let matchedWidened = false;
        for (let bi = 0; bi < bVars.length; bi++) {
          const bv = bVars[bi];
          if (!bv || (bv.kind !== V.OPAQUE && bv.kind !== V.TOP)) continue;
          if (bv.formula) continue;
          if (labelsEqual(cur, bv) && sanitizedForLeq(cur, bv, null)) {
            matchedWidened = true;
            break;
          }
        }
        if (matchedWidened) continue;
      }
      return false;
    }
  }
  return true;
}

// True iff every nominal type carried by a typed V.OPAQUE variant in `a`
// is present in `allTypeNames(vb)` for some V.OPAQUE variant in `b` (or
// `b.kind === V.TOP`). Uses covariant `allTypeNames` so widened opaques that
// preserve subtype sets cleanly subsume pre-widening subtype variants while
// never discarding sink-bearing subtypes.
function valuePreservesOpaqueTypes(a, b) {
  if (!a || a.kind === V.BOTTOM) return true;
  if (!b) return false;
  if (a === b || b.kind === V.TOP) return true;
  if (a.kind !== V.OPAQUE && a.kind !== V.DISJUNCT) return true;
  const aVars = a.kind === V.DISJUNCT ? a.variants : [a];
  const bVars = b.kind === V.DISJUNCT ? b.variants : [b];
  let bOpaqueTypes = null;
  let bHasPlainUntyped = false;
  for (let j = 0; j < bVars.length; j++) {
    const vb = bVars[j];
    if (!vb || vb.kind !== V.OPAQUE) continue;
    if (isUntypedOpaque(vb) && !vb.domCell && !vb.globalName && !vb.entityId && !vb.boundCall && !vb.innerType) {
      bHasPlainUntyped = true;
    }
    const tns = allTypeNames(vb);
    if (tns.size > 0) {
      if (!bOpaqueTypes) bOpaqueTypes = new Set(tns);
      else for (const t of tns) bOpaqueTypes.add(t);
    }
  }
  for (let i = 0; i < aVars.length; i++) {
    const va = aVars[i];
    if (!va || va.kind !== V.OPAQUE) continue;
    const aTypes = allTypeNames(va);
    if (aTypes.size === 0) continue;
    const vaPlainAbsorbable = !!(bHasPlainUntyped &&
      !va.symbolName && !va.domCell && !va.globalName && !va.entityId && !va.boundCall && !va.innerType);
    for (const t of aTypes) {
      if (bOpaqueTypes && bOpaqueTypes.has(t)) continue;
      if (vaPlainAbsorbable && PLAIN_JS_OPAQUE_TYPES.has(t)) continue;
      return false;
    }
  }
  return true;
}

const _cellHasFormulaMemo = new WeakMap();
const _cellOpaqueSubMemo = new WeakMap();

function cellHasFormulaRec(c) {
  if (!c) return false;
  const hit = _cellHasFormulaMemo.get(c);
  if (hit !== undefined) return hit;
  let found = false;
  for (let mi = 0; mi < CELL_VALUE_MAPS.length && !found; mi++) {
    const m = c[CELL_VALUE_MAPS[mi]];
    if (!m) continue;
    for (const f in m) {
      if (hasFormulaRec(m[f])) { found = true; break; }
    }
  }
  if (Object.isFrozen(c)) _cellHasFormulaMemo.set(c, found);
  return found;
}

function cellPreservesOpaqueTypes(ca, cb) {
  if (ca === cb) return true;
  let inner = _cellOpaqueSubMemo.get(ca);
  if (inner) {
    const hit = inner.get(cb);
    if (hit !== undefined) return hit;
  }
  let ok = true;
  for (let mi = 0; mi < CELL_VALUE_MAPS.length && ok; mi++) {
    const mName = CELL_VALUE_MAPS[mi];
    const ma = ca[mName];
    const mb = cb[mName];
    if (!ma || ma === mb) continue;
    let lastA = null;
    let lastB = null;
    for (const f in ma) {
      const va = ma[f] || bottom();
      const vb = (mb && mb[f]) || bottom();
      if (va === vb || (va === lastA && vb === lastB)) continue;
      if (!valuePreservesOpaqueTypes(va, vb)) { ok = false; break; }
      lastA = va;
      lastB = vb;
    }
  }
  if (Object.isFrozen(ca) && Object.isFrozen(cb)) {
    if (!inner) {
      inner = new WeakMap();
      _cellOpaqueSubMemo.set(ca, inner);
    }
    inner.set(cb, ok);
  }
  return ok;
}

const _subDiffPair = [undefined, undefined];

function liveStateSubsumes(bigger, smaller, liveRegs, db, ignoreAssumptions, pathKnownEqual, allowFormulaDrop, deadCtx) {
  const subWitness = (deadCtx && deadCtx.subWitness) || null;
  if (subWitness) subWitness.disjoint = false;
  if (bigger === smaller) return true;
  if (!pathKnownEqual && smaller.path !== bigger.path) {
    if (!smaller.path || !bigger.path) return false;
    const astA = SMT.astOf(smaller.path);
    const astB = SMT.astOf(bigger.path);
    if (!astA || !astB || !SMT.astEquals(astA, astB)) return false;
  }
  const noteRegFail = (k, va, vb) => {
    if (!subWitness) return false;
    if (subWitness.reg !== k) {
      subWitness.reg2 = subWitness.reg || null;
      subWitness.reg2H = subWitness.regH || 0;
      subWitness.reg = k;
      subWitness.regH = hashOverlayKey(k);
    }
    if (va && vb && (
        (va.kind === V.CONCRETE && vb.kind === V.CONCRETE && !Object.is(va.value, vb.value)) ||
        (va.kind === V.OBJECT && vb.kind === V.OBJECT && va.objId !== vb.objId) ||
        !leq(vb, va, db, null, ignoreAssumptions))) {
      subWitness.disjoint = true;
    }
    return false;
  };
  const hasRegDiff = smaller.regs !== bigger.regs && liveRegs && liveRegs.size > 0;
  const ta = hasRegDiff ? overlayToTrie(smaller.regs) : null;
  const tb = hasRegDiff ? overlayToTrie(bigger.regs) : null;
  const pair = _subDiffPair;
  if (subWitness && ta !== tb) {
    if (subWitness.reg && liveRegs.has(subWitness.reg)) {
      const wk = subWitness.reg;
      const wh = subWitness.regH !== undefined ? subWitness.regH : hashOverlayKey(wk);
      if (trieGetDiffPairHashed(ta, tb, wk, wh, pair)) {
        const va = pair[0] || bottom();
        const vb = pair[1] || bottom();
        if (va !== vb && (!leq(va, vb, db, null, ignoreAssumptions) || !valuePreservesOpaqueTypes(va, vb))) {
          pair[0] = undefined;
          pair[1] = undefined;
          return noteRegFail(wk, va, vb);
        }
      }
    }
    if (subWitness.reg2 && subWitness.reg2 !== subWitness.reg && liveRegs.has(subWitness.reg2)) {
      const wk2 = subWitness.reg2;
      if (trieGetDiffPairHashed(ta, tb, wk2, subWitness.reg2H, pair)) {
        const va = pair[0] || bottom();
        const vb = pair[1] || bottom();
        if (va !== vb && (!leq(va, vb, db, null, ignoreAssumptions) || !valuePreservesOpaqueTypes(va, vb))) {
          pair[0] = undefined;
          pair[1] = undefined;
          return noteRegFail(wk2, va, vb);
        }
      }
    }
  }
  if (!throwsSubsume(bigger.throws, smaller.throws, db, ignoreAssumptions)) return false;
  if (!epochLeq(smaller.mutationEpoch, bigger.mutationEpoch)) return false;
  if (!dynIdxLeq(smaller.dynIdx, bigger.dynIdx, db, ignoreAssumptions, smaller)) return false;
  if (!denseRelLeq(smaller.denseRel, bigger.denseRel, smaller, db)) return false;
  let alphaCtx = null;
  const getAlphaCtx = () => {
    if (!alphaCtx) {
      let pathSyms = null;
      if (smaller.path && smaller.path.sorts) {
        pathSyms = new Set(Object.keys(smaller.path.sorts));
      }
      alphaCtx = { fwd: new Map(), rev: new Map(), pathSyms };
    }
    return alphaCtx;
  };
  const formulaOkForSub = (va, vb) => {
    if (!hasFormulaRec(va)) return true;
    if (valuePreservesSymFormula(va, vb, getAlphaCtx())) return true;
    if (!allowFormulaDrop || hasFormulaRec(vb)) return false;
    return !hasPathConstrainedFormula(va, bigger.path, null);
  };
  const hasHeapDiff = smaller.heap !== bigger.heap;
  const ha = hasHeapDiff ? overlayToTrie(smaller.heap) : null;
  const hb = hasHeapDiff ? overlayToTrie(bigger.heap) : null;
  let _subHeapReachSm = undefined;
  let _subHeapReachBg = undefined;
  const isDeadSubCell = (k, ca, cb) => {
    if (!deadCtx || !deadCtx.entryHeap || deadCtx.keepDeadRegs === true) return false;
    if (isDomCellKey(k) || k.startsWith('builtin:') || k.startsWith('env:')) return false;
    if ((ca && ca.kind === 'ClosureCell') || (cb && cb.kind === 'ClosureCell')) return false;
    if (overlayGetRaw(deadCtx.entryHeap, k)) return false;
    const enTrie = overlayToTrie(deadCtx.entryHeap);
    const hrc = deadCtx.heapReachCache || null;
    if (_subHeapReachSm === undefined) _subHeapReachSm = computeHeapRootReach(enTrie, ha, hrc);
    if (_subHeapReachSm !== null && _subHeapReachSm.has(k)) return false;
    if (_subHeapReachBg === undefined) _subHeapReachBg = computeHeapRootReach(enTrie, hb, hrc);
    if (_subHeapReachBg !== null && _subHeapReachBg.has(k)) return false;
    const rc = deadCtx.reachCache || null;
    if (isCellReachableInState(smaller, k, enTrie, liveRegs, deadCtx.keepDeadRegs, rc, hrc)) return false;
    if (isCellReachableInState(bigger, k, enTrie, liveRegs, deadCtx.keepDeadRegs, rc, hrc)) return false;
    return true;
  };
  const noteCellFail = (k, ca, cb) => {
    if (subWitness) {
      if (subWitness.cell !== k) {
        subWitness.cell2 = subWitness.cell || null;
        subWitness.cell2H = subWitness.cellH || 0;
        subWitness.cell = k;
        subWitness.cellH = hashOverlayKey(k);
      }
      if (ca && cb && (
          (ca.kind && cb.kind && !cellKindsMatch(ca.kind, cb.kind)) ||
          (ca.typeName && cb.typeName !== ca.typeName) ||
          !objectCellLeq(cb, ca, db, ignoreAssumptions))) {
        subWitness.disjoint = true;
      }
    }
    return false;
  };
  if (subWitness && ha !== hb) {
    const checkWitnessCell = (wc, wh) => {
      if (!trieGetDiffPairHashed(ha, hb, wc, wh, pair)) return true;
      const ca = pair[0];
      const cb = pair[1];
      pair[0] = undefined;
      pair[1] = undefined;
      if (ca && ca !== cb) {
        const cellBad = !cb ||
          (ca.kind && cb.kind && !cellKindsMatch(ca.kind, cb.kind)) ||
          (cb.typeName && ca.typeName !== cb.typeName) ||
          !objectCellLeq(ca, cb, db, ignoreAssumptions) ||
          !cellPreservesOpaqueTypes(ca, cb);
        if (cellBad && !isDeadSubCell(wc, ca, cb)) {
          return noteCellFail(wc, ca, cb);
        }
      }
      return true;
    };
    if (subWitness.cell) {
      const wh1 = subWitness.cellH !== undefined ? subWitness.cellH : hashOverlayKey(subWitness.cell);
      if (!checkWitnessCell(subWitness.cell, wh1)) return false;
    }
    if (subWitness.cell2 && subWitness.cell2 !== subWitness.cell) {
      if (!checkWitnessCell(subWitness.cell2, subWitness.cell2H)) return false;
    }
  }
  if (ta !== tb) {
    const liveRegsHashed = (deadCtx && deadCtx.liveRegsHashed) || null;
    if (liveRegs.size > 12 && liveRegs.size * 2 > Math.max(trieSize(ta), trieSize(tb))) {
      const okRegs = trieForEachLeftDiff(ta, tb, (k, rawA, rawB) => {
        if (!liveRegs.has(k)) return true;
        const va = rawA || bottom();
        const vb = rawB || bottom();
        if (va === vb) return true;
        if (!leq(va, vb, db, null, ignoreAssumptions)) return noteRegFail(k, va, vb);
        if (!valuePreservesOpaqueTypes(va, vb)) return noteRegFail(k, va, vb);
        if (!formulaOkForSub(va, vb)) return noteRegFail(k, va, vb);
        return true;
      });
      if (!okRegs) return false;
    } else if (liveRegsHashed) {
      const keys = liveRegsHashed.keys;
      const hashes = liveRegsHashed.hashes;
      for (let i = 0; i < keys.length; i++) {
        const k = keys[i];
        if (!trieGetDiffPairHashed(ta, tb, k, hashes[i], pair)) continue;
        const va = pair[0] || bottom();
        const vb = pair[1] || bottom();
        if (va === vb) continue;
        if (!leq(va, vb, db, null, ignoreAssumptions) ||
            !valuePreservesOpaqueTypes(va, vb) ||
            !formulaOkForSub(va, vb)) {
          pair[0] = undefined;
          pair[1] = undefined;
          return noteRegFail(k, va, vb);
        }
      }
      pair[0] = undefined;
      pair[1] = undefined;
    } else {
      for (const k of liveRegs) {
        if (!trieGetDiffPairHashed(ta, tb, k, hashOverlayKey(k), pair)) continue;
        const va = pair[0] || bottom();
        const vb = pair[1] || bottom();
        if (va === vb) continue;
        if (!leq(va, vb, db, null, ignoreAssumptions) ||
            !valuePreservesOpaqueTypes(va, vb) ||
            !formulaOkForSub(va, vb)) {
          pair[0] = undefined;
          pair[1] = undefined;
          return noteRegFail(k, va, vb);
        }
      }
      pair[0] = undefined;
      pair[1] = undefined;
    }
  }
  if (ha !== hb) {
    const okHeap = trieForEachLeftDiff(ha, hb, (k, ca, cb) => {
      if (!ca || ca === cb) return true;
      if (!cb) return isDeadSubCell(k, ca, cb) || noteCellFail(k, ca, cb);
      if (ca.kind && cb.kind && !cellKindsMatch(ca.kind, cb.kind)) return isDeadSubCell(k, ca, cb) || noteCellFail(k, ca, cb);
      if (cb.typeName && ca.typeName !== cb.typeName) return isDeadSubCell(k, ca, cb) || noteCellFail(k, ca, cb);
      if (!objectCellLeq(ca, cb, db, ignoreAssumptions)) return isDeadSubCell(k, ca, cb) || noteCellFail(k, ca, cb);
      if (!cellPreservesOpaqueTypes(ca, cb)) return isDeadSubCell(k, ca, cb) || noteCellFail(k, ca, cb);
      if (cellHasFormulaRec(ca)) {
        for (let mi = 0; mi < CELL_VALUE_MAPS.length; mi++) {
          const mName = CELL_VALUE_MAPS[mi];
          const ma = ca[mName];
          const mb = cb[mName];
          if (!ma || ma === mb) continue;
          let lastA = null;
          let lastB = null;
          for (const f in ma) {
            const va = ma[f] || bottom();
            const vb = (mb && mb[f]) || bottom();
            if (va === vb || (va === lastA && vb === lastB)) continue;
            if (!formulaOkForSub(va, vb)) return isDeadSubCell(k, ca, cb) || noteCellFail(k, ca, cb);
            lastA = va;
            lastB = vb;
          }
        }
      }
      return true;
    });
    if (!okHeap) return false;
  }
  if (alphaCtx && alphaCtx.fwd.size > 0 && liveRegs && liveRegs.size > 0) {
    let renamedSyms = null;
    for (const [snA, snB] of alphaCtx.fwd) {
      if (snA !== snB) {
        if (!renamedSyms) renamedSyms = new Set();
        renamedSyms.add(snA);
        renamedSyms.add(snB);
      }
    }
    if (renamedSyms) {
      const ta2 = overlayToTrie(smaller.regs);
      const tb2 = overlayToTrie(bigger.regs);
      for (const k of liveRegs) {
        const va = trieGet(ta2, k);
        if (!va || va !== trieGet(tb2, k)) continue;
        const stk = [va];
        while (stk.length > 0) {
          const cur = stk.pop();
          if (!cur) continue;
          if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
            for (let i = 0; i < cur.variants.length; i++) stk.push(cur.variants[i]);
          } else if (cur.formula && cur.formula.sorts) {
            for (const sn in cur.formula.sorts) {
              if (renamedSyms.has(sn)) return false;
            }
          }
        }
      }
    }
  }
  return true;
}

const _simDiffPair = [undefined, undefined];

function scoreVariantSimilarity(a, b, liveRegs, liveRegsHashed) {
  if (!liveRegs || liveRegs.size === 0) return 0;
  if (a.regs === b.regs) return liveRegs.size * 4;
  const ta = overlayToTrie(a.regs);
  const tb = overlayToTrie(b.regs);
  if (ta === tb) return liveRegs.size * 4;
  const scoreDiffPair = (va, vb) => {
    if (hasSpecialProtoKeyConflict(va, vb)) return -200;
    let delta = 0;
    if (!labelsEqual(va, vb)) delta -= 16;
    if (va && vb && va.kind === vb.kind) {
      delta += (va.kind === V.CONCRETE && typeof va.value === typeof vb.value) ? 2 : 1;
    }
    return delta;
  };
  if (liveRegs.size > 12 && liveRegs.size * 2 > Math.max(trieSize(ta), trieSize(tb))) {
    let score = liveRegs.size * 4;
    trieForEachDiff(ta, tb, (rName, rawA, rawB) => {
      if (!liveRegs.has(rName)) return true;
      const va = rawA || bottom();
      const vb = rawB || bottom();
      if (va === vb) return true;
      score += scoreDiffPair(va, vb) - 4;
      return true;
    });
    return score;
  }
  const pair = _simDiffPair;
  let score = liveRegs.size * 4;
  if (liveRegsHashed) {
    const keys = liveRegsHashed.keys;
    const hashes = liveRegsHashed.hashes;
    for (let i = 0; i < keys.length; i++) {
      if (!trieGetDiffPairHashed(ta, tb, keys[i], hashes[i], pair)) continue;
      const va = pair[0] || bottom();
      const vb = pair[1] || bottom();
      if (va !== vb) score += scoreDiffPair(va, vb) - 4;
    }
  } else {
    for (const rName of liveRegs) {
      if (!trieGetDiffPairHashed(ta, tb, rName, hashOverlayKey(rName), pair)) continue;
      const va = pair[0] || bottom();
      const vb = pair[1] || bottom();
      if (va !== vb) score += scoreDiffPair(va, vb) - 4;
    }
  }
  pair[0] = undefined;
  pair[1] = undefined;
  return score;
}

module.exports = {
  tryMergeVariantStates,
  valueCallabilityTag,
  mergeDeadRegs,
  liveStateSubsumes,
  scoreVariantSimilarity,
};
