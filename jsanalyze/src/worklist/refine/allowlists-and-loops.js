// worklist/refine/allowlists-and-loops.js — concrete allowlists, URL/regex
// guards, disjunct property narrowing, and numeric loop-counter propagation.
//
// Layer 2 (depends only on Layers 0-1). Strictly iterative; zero catch clauses.

"use strict";

const { OP } = require("../../ir.js");
const D = require("../../domain.js");
const TDB = require("../../typedb.js");
const SMT = require("../../smt.js");
const RX = require("../../regex.js");
const TF = require("../../taint-facts.js");
const { OBJECT_PROTO_KEYS } = require("./core-helpers.js");
const {
  ARRAY_PROTO_KEY_SET,
  OBJECT_PROTO_KEY_SET,
  addGuardFacts,
  refineClosureCellIfRead,
} = require("./closure-and-guards.js");

function resolvePropReadDef(state, defs, blocks, reg) {
  let cur = reg;
  const seen = new Set();
  while (cur != null && !seen.has(cur)) {
    seen.add(cur);
    const d = defs.get(cur);
    if (!d) return null;
    if (d.op === OP.GET_PROP && typeof d.propName === 'string') return d;
    if (d.op === OP.PHI && Array.isArray(d.incoming)) {
      // Unwrap loop-invariant PHIs (`[entry: reg, back: cur]`).
      let nonSelf = null;
      let multiNonSelf = false;
      for (let i = 0; i < d.incoming.length; i++) {
        const v = d.incoming[i].value;
        if (v === cur) continue;
        if (nonSelf === null) nonSelf = v;
        else if (nonSelf !== v) { multiNonSelf = true; break; }
      }
      if (nonSelf !== null && !multiNonSelf) {
        cur = nonSelf;
        continue;
      }
      // Unwrap short-circuit `lhs && obj.prop` PHIs (e.g. `var t = !!e && e.length`)
      // when `lhs` is provably truthy in `state`, so the false short-circuit edge
      // cannot have produced `cur`.
      if (blocks && d.incoming.length === 2) {
        let matchedRhs = null;
        for (let idx = 0; idx < 2; idx++) {
          const shortInc = d.incoming[idx];
          const rhsInc = d.incoming[1 - idx];
          const predBlock = blocks.get(shortInc.pred);
          if (!predBlock || !predBlock.terminator || predBlock.terminator.op !== OP.BRANCH) continue;
          if (predBlock.terminator.cond !== shortInc.value) continue;
          if (predBlock.terminator.trueTarget !== rhsInc.pred) continue;
          const rhsBlock = blocks.get(rhsInc.pred);
          if (!rhsBlock || !rhsBlock.terminator || rhsBlock.terminator.op !== OP.JUMP) continue;
          if (rhsBlock.terminator.target !== predBlock.terminator.falseTarget) continue;
          let lhsTruthy = D.truthiness(D.getReg(state, shortInc.value)) === true;
          if (!lhsTruthy) {
            const ld1 = defs.get(shortInc.value);
            const ld2 = (ld1 && ld1.op === OP.UN_OP && ld1.operator === '!') ? defs.get(ld1.operand) : null;
            if (ld2 && ld2.op === OP.UN_OP && ld2.operator === '!') {
              lhsTruthy = D.truthiness(D.getReg(state, ld2.operand)) === true;
            }
          }
          if (lhsTruthy) {
            matchedRhs = rhsInc.value;
            break;
          }
        }
        if (matchedRhs != null) {
          cur = matchedRhs;
          continue;
        }
      }
    }
    return null;
  }
  return null;
}

function cellComputedWriteCouldMatch(cell, propName) {
  if (!D.cellMeta(cell, 'computedWrite')) return false;
  const cwKey = D.cellMeta(cell, 'computedWriteKey');
  return !(cwKey && D.keyValueExcludesProp(cwKey, propName));
}

function readExactVariantProp(state, cell, propName) {
  const isNumericProp = /^\d+$/.test(propName);
  const checkStdProtoClean = (protoId) => {
    const pc = D.overlayGetField(state.heap, protoId, propName);
    if (!pc) return true;
    return !((pc.fields && Object.prototype.hasOwnProperty.call(pc.fields, propName)) ||
      (pc.getters && Object.prototype.hasOwnProperty.call(pc.getters, propName)) ||
      D.cellMeta(pc, 'any') || cellComputedWriteCouldMatch(pc, propName) ||
      D.cellMeta(pc, 'widened') || D.cellMeta(pc, 'opaqueSource'));
  };
  let c = cell;
  const seen = new Set();
  let acc = null;
  while (c) {
    if (seen.has(c)) return null;
    seen.add(c);
    if (!c.fields || c.kind === 'Proxy') return null;
    if (c.getters && Object.prototype.hasOwnProperty.call(c.getters, propName)) return null;
    if (D.cellMeta(c, 'opaqueSource') || cellComputedWriteCouldMatch(c, propName) || D.cellMeta(c, 'widened')) {
      return null;
    }
    const isIndexContainer = c.kind === 'Array' || c.kind === 'TypedArray';
    // ECMA-262 §10.4.2 / §10.4.5: `meta.any` on an Array or TypedArray summarizes
    // integer-indexed elements only, never non-numeric string properties.
    if (D.cellMeta(c, 'any') && (!isIndexContainer || isNumericProp || propName === 'length')) {
      return null;
    }
    // ECMA-262 §10.1.8.1: a definite own data property shadows [[Prototype]],
    // regardless of `protoUnknown` / `protos` / `builtinBase`.
    if (Object.prototype.hasOwnProperty.call(c.fields, propName)) {
      const fv = c.fields[propName];
      const isMaybeAbsent = !!(c.maybeAbsentFields && c.maybeAbsentFields.has(propName));
      acc = acc ? D.join(acc, fv) : fv;
      if (!isMaybeAbsent) return acc;
    }
    if (c.protoUnknown || c.protos || c.builtinBase) return null;
    if (isIndexContainer && (isNumericProp || propName === 'length')) return null;
    if (c.kind === 'TypedArray' && (propName === 'byteLength' || propName === 'byteOffset' ||
        propName === 'buffer' || propName === 'BYTES_PER_ELEMENT')) {
      return null;
    }
    if (!c.proto || c.proto === 'builtin:Object.prototype' || c.proto === 'builtin:Array.prototype') {
      if (!c.proto && c.nullProto) {
        const undef = D.concrete(undefined, undefined, null);
        return acc ? D.join(acc, undef) : undef;
      }
      const walksArrayProto = c.proto === 'builtin:Array.prototype' || (!c.proto && c.kind === 'Array');
      if (!c.proto && c.kind !== 'Object' && c.kind !== 'object' && c.kind !== 'Array') return null;
      if (walksArrayProto) {
        if (ARRAY_PROTO_KEY_SET.has(propName)) return null;
        if (!checkStdProtoClean('builtin:Array.prototype')) return null;
      }
      if (OBJECT_PROTO_KEY_SET.has(propName)) return null;
      if (!checkStdProtoClean('builtin:Object.prototype')) return null;
      const undef = D.concrete(undefined, undefined, null);
      return acc ? D.join(acc, undef) : undef;
    }
    c = D.overlayGetField(state.heap, c.proto, propName);
    if (!c) return null;
  }
  return null;
}

function readExactOpaqueDomProp(state, db, vv, propName, ctx) {
  if (!db || !vv || vv.kind !== D.V.OPAQUE || !vv.typeName) return null;
  if (propName !== 'nodeType' && propName !== 'window' && propName !== 'document') return null;
  const protoClean = (protoId) => {
    const pc = D.overlayGetField(state.heap, protoId, propName);
    if (!pc) return true;
    return !((pc.fields && Object.prototype.hasOwnProperty.call(pc.fields, propName)) ||
      (pc.getters && Object.prototype.hasOwnProperty.call(pc.getters, propName)) ||
      D.cellMeta(pc, 'any') || cellComputedWriteCouldMatch(pc, propName) ||
      D.cellMeta(pc, 'widened') || D.cellMeta(pc, 'opaqueSource') ||
      pc.protoUnknown || pc.protos);
  };
  if (!protoClean('builtin:Object.prototype') || !protoClean('builtin:' + vv.typeName + '.prototype')) {
    return null;
  }
  const ownCellClean = (cellId) => {
    const dc = D.overlayGetField(state.heap, cellId, propName);
    return !(dc && ((dc.fields && Object.prototype.hasOwnProperty.call(dc.fields, propName)) ||
        (dc.getters && Object.prototype.hasOwnProperty.call(dc.getters, propName)) ||
        D.cellMeta(dc, 'any') || cellComputedWriteCouldMatch(dc, propName) ||
        D.cellMeta(dc, 'widened') || D.cellMeta(dc, 'opaqueSource')));
  };
  if (vv.domCell && !ownCellClean(vv.domCell)) {
    return null;
  }
  const hasUntrackedDomWrite = () => {
    if (state.heap && state.heap._readLog !== undefined) {
      D.noteUntrackedWriteQuery(state.heap, {
        kind: 'prop',
        objTypeName: vv.typeName || null,
        propName,
        dedupKey: 'p:' + (vv.typeName || '') + '\x02' + propName,
      });
    }
    const scell = D.overlayGetRaw(state.heap, 'dom:__untracked_writes__');
    if (!scell || !scell.fields) return false;
    for (const bk in scell.fields) {
      const sep = bk.indexOf('\0');
      const ut = sep >= 0 ? bk.slice(0, sep) : bk;
      if (ut === '*' || ut === vv.typeName ||
          D.typeChainIncludes(db, vv.typeName, ut) ||
          D.typeChainIncludes(db, ut, vv.typeName)) {
        const cwKey = D.cellMeta(scell, 'key:' + bk);
        if (cwKey && D.keyValueExcludesProp(cwKey, propName)) continue;
        const uv = scell.fields[bk];
        if (uv && uv.kind !== D.V.BOTTOM) return true;
      }
    }
    return false;
  };
  const isDomCollection = vv.typeName === 'NodeList' || vv.typeName === 'HTMLCollection' ||
    vv.typeName === 'FileList' || vv.typeName === 'StyleSheetList' ||
    vv.typeName === 'DOMTokenList' || vv.typeName === 'NamedNodeMap';
  if (propName === 'nodeType') {
    if (vv.typeName === 'Document' || D.typeChainIncludes(db, vv.typeName, 'Document')) {
      return D.concrete(9, 'number', null);
    }
    if (vv.typeName === 'Element' || D.typeChainIncludes(db, vv.typeName, 'Element')) {
      return D.concrete(1, 'number', null);
    }
    if (vv.typeName === 'DocumentFragment' || D.typeChainIncludes(db, vv.typeName, 'DocumentFragment')) {
      return D.concrete(11, 'number', null);
    }
    if (vv.typeName === 'Attr') return D.concrete(2, 'number', null);
    if (vv.domSelfTag === '#text') return D.concrete(3, 'number', null);
    if (vv.domSelfTag === '#comment') return D.concrete(8, 'number', null);
    if (isDomCollection && !hasUntrackedDomWrite()) {
      return D.concrete(undefined, undefined, null);
    }
    // WHATWG DOM §2.2: `Event` subtypes do not inherit from `Node`.
    if ((vv.typeName === 'Event' || D.typeChainIncludes(db, vv.typeName, 'Event')) &&
        !(ctx && ctx.tamper && ctx.tamper.builtinProtoTouched) &&
        protoClean('builtin:Event.prototype') && !hasUntrackedDomWrite()) {
      return D.concrete(undefined, undefined, null);
    }
    // HTML Living Standard §7.2.2: `Window` does not have a `nodeType` IDL
    // member; in closed-world HTML without global `nodeType`, own writes, or
    // named DOM `id`/`name="nodeType"`, `window.nodeType === undefined`.
    if (vv.typeName === 'Window' && !(vv.labels && vv.labels.size > 0) &&
        ctx && ctx.closedWorld !== false &&
        (vv.domCell === 'dom:global:window' || ownCellClean('dom:global:window'))) {
      const domIdxW = ctx.htmlDomIndex;
      const hasUnloadedExtW = !!(ctx.externalScripts &&
        ctx.externalScripts.some(es => es && es.status && es.status !== 'fetched'));
      const winGlobalsW = ctx.module ? ctx.module._globalVarNames : null;
      if (domIdxW && domIdxW.isHtmlDocument && !domIdxW.hasUnloadedExternalScripts && !hasUnloadedExtW &&
          !(winGlobalsW && winGlobalsW.has('nodeType')) && !hasUntrackedDomWrite()) {
        const dirtyStarW = D.overlayGetField(state.heap, 'dom:__attrsDirty', '*');
        let winClobbered = !!(dirtyStarW && dirtyStarW.fields && dirtyStarW.fields['*']);
        if (!winClobbered) {
          const dirtyNamedW = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'named:*');
          if (dirtyNamedW && dirtyNamedW.fields && dirtyNamedW.fields['named:*']) winClobbered = true;
        }
        if (!winClobbered) {
          const dirtyStructW = D.overlayGetStruct(state.heap, 'dom:__attrsDirty');
          const namedKeyW = dirtyStructW ? D.cellMeta(dirtyStructW, 'namedKey') : null;
          if (namedKeyW && !D.keyValueExcludesProp(namedKeyW, 'nodeType')) winClobbered = true;
        }
        if (!winClobbered && domIdxW.byId && domIdxW.byId.has('nodeType')) winClobbered = true;
        if (!winClobbered && domIdxW.byName && domIdxW.byName.has('nodeType')) winClobbered = true;
        if (!winClobbered) {
          return D.concrete(undefined, undefined, null);
        }
      }
    }
    return null;
  }
  if ((propName === 'window' || propName === 'document') &&
      (isDomCollection || vv.typeName === 'Document' ||
       D.typeChainIncludes(db, vv.typeName, 'Document') ||
       D.typeChainIncludes(db, vv.typeName, 'Node')) &&
      !hasUntrackedDomWrite()) {
    return D.concrete(undefined, undefined, null);
  }
  return null;
}

const FN_PROTO_KEY_SET = D.freezeSet(D.FN_PROTO_KEYS);
const PRIM_TYPE_NAMES = Object.freeze(['String', 'Number', 'Boolean', 'BigInt', 'Symbol']);

function primTypeNameOfJsVal(val) {
  const t = typeof val;
  if (t === 'string') return 'String';
  if (t === 'number') return 'Number';
  if (t === 'boolean') return 'Boolean';
  if (t === 'bigint') return 'BigInt';
  if (t === 'symbol') return 'Symbol';
  return null;
}

function narrowDisjunctByProp(state, defs, blocks, varReg, keepFieldFn) {
  if (!state.heap) return state;
  const propDef = resolvePropReadDef(state, defs, blocks, varReg);
  if (!propDef || propDef.superProp || propDef.propKind === 'symbol') return state;
  const objDef = defs.get(propDef.object);
  const isGetThisObj = !!(objDef && objDef.op === OP.GET_THIS && !objDef.isNewTarget);
  const recvVal = (isGetThisObj && D.getReg(state, '__this__')) || D.getReg(state, propDef.object);
  if (!recvVal || recvVal.kind === D.V.BOTTOM) return state;
  const propName = propDef.propName;
  const db = defs && defs._ctx ? defs._ctx.typeDB : null;
  const UNDEF_VAL = D.concrete(undefined, undefined, null);
  let undefKeepsCache = null;
  const undefFails = () => {
    if (undefKeepsCache === null) undefKeepsCache = !!keepFieldFn(UNDEF_VAL);
    return !undefKeepsCache;
  };
  const isCanonicalIdx = /^(?:0|[1-9]\d*)$/.test(propName) && Number(propName) < 4294967295;
  const protoCleanCache = Object.create(null);
  const protoClean = (protoId) => {
    if (Object.prototype.hasOwnProperty.call(protoCleanCache, protoId)) return protoCleanCache[protoId];
    const pc = D.overlayGetField(state.heap, protoId, propName);
    const clean = !pc || !((pc.fields && Object.prototype.hasOwnProperty.call(pc.fields, propName)) ||
      (pc.getters && Object.prototype.hasOwnProperty.call(pc.getters, propName)) ||
      D.cellMeta(pc, 'any') || cellComputedWriteCouldMatch(pc, propName) ||
      D.cellMeta(pc, 'widened') || D.cellMeta(pc, 'opaqueSource') ||
      pc.protoUnknown || pc.protos);
    protoCleanCache[protoId] = clean;
    return clean;
  };
  const primPropIsUndef = (primType) => {
    const known = D.KNOWN_PRIM_PROTO_PROPS[primType];
    if (!known || known.has(propName)) return false;
    if (primType === 'String' && isCanonicalIdx) return false;
    return protoClean('builtin:Object.prototype') && protoClean('builtin:' + primType + '.prototype');
  };
  let allPrimsUndefCache = null;
  const allPrimsPropIsUndef = () => {
    if (allPrimsUndefCache !== null) return allPrimsUndefCache;
    let ok = true;
    for (let pi = 0; pi < PRIM_TYPE_NAMES.length; pi++) {
      if (!primPropIsUndef(PRIM_TYPE_NAMES[pi])) { ok = false; break; }
    }
    allPrimsUndefCache = ok;
    return ok;
  };
  const readExactFnCellProp = (cellId) => {
    if (FN_PROTO_KEY_SET.has(propName)) return null;
    if (!protoClean('builtin:Object.prototype') || !protoClean('builtin:Function.prototype')) return null;
    if (!cellId) return UNDEF_VAL;
    const cell = D.overlayGetField(state.heap, cellId, propName);
    if (!cell) return UNDEF_VAL;
    if (cell.kind === 'Proxy') return null;
    if (cell.getters && Object.prototype.hasOwnProperty.call(cell.getters, propName)) return null;
    if (D.cellMeta(cell, 'any') || cellComputedWriteCouldMatch(cell, propName) ||
        D.cellMeta(cell, 'widened') || D.cellMeta(cell, 'opaqueSource')) {
      return null;
    }
    if (cell.fields && Object.prototype.hasOwnProperty.call(cell.fields, propName)) {
      const fv = cell.fields[propName];
      const isMa = !!(cell.maybeAbsentFields && cell.maybeAbsentFields.has(propName));
      if (!isMa) return fv;
      if (cell.protoUnknown || cell.protos || cell.builtinBase ||
          (cell.proto && cell.proto !== 'builtin:Function.prototype' && cell.proto !== 'builtin:Object.prototype')) {
        return null;
      }
      return D.join(fv, UNDEF_VAL);
    }
    if (cell.protoUnknown || cell.protos || cell.builtinBase ||
        (cell.proto && cell.proto !== 'builtin:Function.prototype' && cell.proto !== 'builtin:Object.prototype')) {
      return null;
    }
    return UNDEF_VAL;
  };

  const variants = recvVal.kind === D.V.DISJUNCT && Array.isArray(recvVal.variants)
    ? recvVal.variants
    : [recvVal];
  const kept = [];
  let changed = false;
  for (let vi = 0; vi < variants.length; vi++) {
    const vv = variants[vi];
    if (!vv || vv.kind === D.V.BOTTOM) { changed = true; continue; }
    if (vv.kind === D.V.OBJECT && vv.objId) {
      const cell = D.overlayGetField(state.heap, vv.objId, propName);
      const fv = cell ? readExactVariantProp(state, cell, propName) : null;
      if (fv && !keepFieldFn(fv)) { changed = true; continue; }
    } else if (vv.kind === D.V.CONCRETE) {
      if (vv.value === null || vv.value === undefined) {
        if (undefFails()) { changed = true; continue; }
      } else {
        const pt = primTypeNameOfJsVal(vv.value);
        if (pt && primPropIsUndef(pt) && undefFails()) { changed = true; continue; }
      }
    } else if (vv.kind === D.V.INTERVAL) {
      if (primPropIsUndef('Number') && undefFails()) { changed = true; continue; }
    } else if (vv.kind === D.V.STR_PATTERN) {
      if (primPropIsUndef('String') && undefFails()) { changed = true; continue; }
    } else if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.length > 0) {
      if (undefFails()) {
        const keptVals = [];
        for (let oi = 0; oi < vv.values.length; oi++) {
          const x = vv.values[oi];
          if (x === null || x === undefined) continue;
          const pt = primTypeNameOfJsVal(x);
          if (pt && primPropIsUndef(pt)) continue;
          keptVals.push(x);
        }
        if (keptVals.length === 0) { changed = true; continue; }
        if (keptVals.length < vv.values.length) {
          changed = true;
          const nv = keptVals.length === 1
            ? D.preserveValueMeta(vv, D.concrete(keptVals[0], vv.typeName, vv.provenance, vv.labels))
            : D.preserveValueMeta(vv, D.oneOf(keptVals, vv.typeName, vv.provenance, vv.labels));
          kept.push(nv);
          continue;
        }
      }
    } else if (vv.kind === D.V.CLOSURE) {
      const fv = readExactFnCellProp(vv.fnCell);
      if (fv && !keepFieldFn(fv)) { changed = true; continue; }
    } else if (vv.kind === D.V.BOUND_METHOD) {
      const bKey = 'dom:bound:' + (vv.ownerType || '') + ':' + (vv.namespaceName || '') + ':' + (vv.methodName || '');
      const fv = readExactFnCellProp(bKey);
      if (fv && !keepFieldFn(fv)) { changed = true; continue; }
    } else if (vv.kind === D.V.OPAQUE) {
      if (vv.typeNames && vv.typeNames.size > 0) {
        if (undefFails()) {
          const keptTns = [];
          for (const tn of vv.typeNames) {
            if (PRIM_TYPE_NAMES.indexOf(tn) !== -1 && primPropIsUndef(tn)) continue;
            keptTns.push(tn);
          }
          if (keptTns.length === 0) { changed = true; continue; }
          if (keptTns.length < vv.typeNames.size) {
            changed = true;
            const copy = Object.assign({}, vv, { typeName: keptTns[0] });
            if (keptTns.length === 1) {
              delete copy.typeNames;
              kept.push(Object.freeze(copy));
            } else {
              kept.push(D.withTypeNames(Object.freeze(copy), keptTns));
            }
            continue;
          }
        }
      } else if (vv.typeName && PRIM_TYPE_NAMES.indexOf(vv.typeName) !== -1) {
        if (primPropIsUndef(vv.typeName) && undefFails()) { changed = true; continue; }
      } else if (!vv.typeName) {
        // ECMA-262 §13.3.2 / §10.1.8: when `undefined` fails the predicate and
        // every primitive wrapper prototype (+ Object.prototype) lacks `propName`,
        // no primitive (including null/undefined) can satisfy `obj[propName] OP lit`.
        if (undefFails() && allPrimsPropIsUndef()) {
          const copy = Object.assign({}, vv, { typeName: 'Object' });
          if (Object.prototype.hasOwnProperty.call(copy, 'notNull')) delete copy.notNull;
          if (Object.prototype.hasOwnProperty.call(copy, 'objectOrNull')) delete copy.objectOrNull;
          kept.push(D.withTypeNames(Object.freeze(copy), ['Object', 'Function']));
          changed = true;
          continue;
        }
      } else if (db) {
        const fv = readExactOpaqueDomProp(state, db, vv, propName, defs ? defs._ctx : null);
        if (fv && !keepFieldFn(fv)) { changed = true; continue; }
        if (!fv && propName === 'nodeType' && vv.typeName === 'Node' &&
            !(vv.typeNames && vv.typeNames.size > 1) &&
            undefFails() && protoClean('builtin:Object.prototype') && protoClean('builtin:Node.prototype')) {
          let ownNtBad = false;
          if (vv.domCell) {
            const dc = D.overlayGetField(state.heap, vv.domCell, 'nodeType');
            if (dc && ((dc.fields && Object.prototype.hasOwnProperty.call(dc.fields, 'nodeType')) ||
                (dc.getters && Object.prototype.hasOwnProperty.call(dc.getters, 'nodeType')) ||
                D.cellMeta(dc, 'any') || cellComputedWriteCouldMatch(dc, 'nodeType') ||
                D.cellMeta(dc, 'widened') || D.cellMeta(dc, 'opaqueSource'))) {
              ownNtBad = true;
            }
          }
          if (!ownNtBad) {
            const k1 = !!keepFieldFn(D.concrete(1, 'number', null));
            const k2 = !!keepFieldFn(D.concrete(2, 'number', null));
            const k3 = !!keepFieldFn(D.concrete(3, 'number', null));
            const k4 = !!keepFieldFn(D.concrete(4, 'number', null));
            const k7 = !!keepFieldFn(D.concrete(7, 'number', null));
            const k8 = !!keepFieldFn(D.concrete(8, 'number', null));
            const k9 = !!keepFieldFn(D.concrete(9, 'number', null));
            const k10 = !!keepFieldFn(D.concrete(10, 'number', null));
            const k11 = !!keepFieldFn(D.concrete(11, 'number', null));
            const matchCount = (k1 ? 1 : 0) + (k2 ? 1 : 0) + (k3 ? 1 : 0) + (k4 ? 1 : 0) +
              (k7 ? 1 : 0) + (k8 ? 1 : 0) + (k9 ? 1 : 0) + (k10 ? 1 : 0) + (k11 ? 1 : 0);
            if (matchCount === 1) {
              if (k9) {
                const extCell = state.heap ? D.overlayGetField(state.heap, 'dom:__attrsDirty', 'extDocAdopted') : null;
                const extAdopted = !!(extCell && extCell.fields && extCell.fields.extDocAdopted);
                const docCopy = Object.assign({}, vv, { typeName: 'Document' });
                if (vv.domMainDoc === true && !extAdopted && !vv.domCell) {
                  docCopy.domCell = 'dom:global:document';
                }
                kept.push(Object.freeze(docCopy));
                changed = true;
                continue;
              }
              if (k1) {
                kept.push(Object.freeze(Object.assign({}, vv, { typeName: 'Element' })));
                changed = true;
                continue;
              }
              if (k3) {
                kept.push(Object.freeze(Object.assign({}, vv, { typeName: 'Text', domSelfTag: '#text' })));
                changed = true;
                continue;
              }
              if (k8) {
                kept.push(Object.freeze(Object.assign({}, vv, { typeName: 'Comment', domSelfTag: '#comment' })));
                changed = true;
                continue;
              }
              if (k11) {
                kept.push(Object.freeze(Object.assign({}, vv, { typeName: 'DocumentFragment' })));
                changed = true;
                continue;
              }
            }
          }
        }
      }
    }
    kept.push(vv);
  }
  if (changed) {
    const narrowedRecv = kept.length === 0
      ? D.bottom()
      : (kept.length === 1 ? kept[0] : D.disjunct(kept, recvVal.provenance));
    state = D.refineReg(state, propDef.object, narrowedRecv);
    state = refineClosureCellIfRead(state, defs, propDef.object, narrowedRecv);
  }
  return state;
}

const READONLY_ARR_USE_CACHE = new WeakMap();

function instrMentionsReg(ins, reg) {
  if (!ins) return false;
  if (ins.object === reg || ins.callee === reg || ins.thisArg === reg ||
      ins.key === reg || ins.value === reg || ins.src === reg ||
      ins.left === reg || ins.right === reg || ins.operand === reg ||
      ins.cond === reg || ins.target === reg || ins.proto === reg ||
      ins.discriminant === reg || ins.iterable === reg || ins.iter === reg ||
      ins.awaitArg === reg || ins.arg === reg) {
    return true;
  }
  if (Array.isArray(ins.args) && ins.args.indexOf(reg) !== -1) return true;
  if (Array.isArray(ins.elements) && ins.elements.indexOf(reg) !== -1) return true;
  if (Array.isArray(ins.captures)) {
    for (let i = 0; i < ins.captures.length; i++) {
      const c = ins.captures[i];
      if (c === reg || (c && (c.reg === reg || c.value === reg))) return true;
    }
  }
  if (Array.isArray(ins.incoming)) {
    for (let i = 0; i < ins.incoming.length; i++) {
      const inc = ins.incoming[i];
      if (inc && inc.value === reg) return true;
    }
  }
  if (Array.isArray(ins.props)) {
    for (let i = 0; i < ins.props.length; i++) {
      const p = ins.props[i];
      if (p && (p.value === reg || p.keyReg === reg || p.key === reg)) return true;
    }
  }
  return false;
}

function isRegReadOnlyArrayUse(blocks, arrReg) {
  if (!(blocks instanceof Map) || arrReg == null) return false;
  let cache = READONLY_ARR_USE_CACHE.get(blocks);
  if (!cache) {
    cache = new Map();
    READONLY_ARR_USE_CACHE.set(blocks, cache);
  }
  const hit = cache.get(arrReg);
  if (hit !== undefined) return hit;
  let ok = true;
  const seen = new Set([arrReg]);
  const work = [arrReg];
  while (work.length > 0 && ok) {
    const cur = work.pop();
    for (const blk of blocks.values()) {
      if (!blk) continue;
      if (Array.isArray(blk.instructions)) {
        for (let i = 0; i < blk.instructions.length; i++) {
          const ins = blk.instructions[i];
          if (!ins || ins.dest === cur) continue;
          if (ins.op === OP.GET_PROP && ins.object === cur && ins.propName === 'length') continue;
          if (ins.op === OP.GET_INDEX && ins.object === cur && ins.key !== cur) continue;
          if (ins.op === OP.UN_OP && (ins.operator === '!' || ins.operator === 'typeof') && ins.operand === cur) continue;
          if (ins.op === OP.COPY && ins.src === cur && ins.dest != null) {
            if (!seen.has(ins.dest)) { seen.add(ins.dest); work.push(ins.dest); }
            continue;
          }
          if (ins.op === OP.PHI && Array.isArray(ins.incoming) && ins.dest != null) {
            let inPhi = false;
            for (let pi = 0; pi < ins.incoming.length; pi++) {
              if (ins.incoming[pi] && ins.incoming[pi].value === cur) { inPhi = true; break; }
            }
            if (inPhi) {
              if (!seen.has(ins.dest)) { seen.add(ins.dest); work.push(ins.dest); }
              continue;
            }
          }
          if (instrMentionsReg(ins, cur)) { ok = false; break; }
        }
      }
      if (!ok) break;
      const term = blk.terminator;
      if (term) {
        if (!(term.op === OP.BRANCH && term.cond === cur) && instrMentionsReg(term, cur)) {
          ok = false;
          break;
        }
      }
    }
  }
  cache.set(arrReg, ok);
  return ok;
}

// ECMA-262 §20.1.2.17 / §20.1.2.22 / §20.1.2.5 (`Object.keys/values/entries`):
// when an unmutated result array `l = Object.keys(x)` is proven non-empty
// (`d < l.length` with `d >= 0`, `l.length > 0`, `if (l.length)`), `x` cannot
// be any value whose `Object.keys(v)` is provably `[]` (null/undefined,
// numbers/booleans/symbols/BigInts, `""`, or unmaterialized standard built-in
// constructors/prototypes/bound methods with zero own enumerable properties).
function refineObjectKeysArgNonEmpty(st, defs, arrReg, blocks, db, ctx) {
  if (!st || !defs || arrReg == null || !(blocks instanceof Map)) return st;
  let curArrReg = arrReg;
  const seenArr = new Set();
  while (curArrReg != null && !seenArr.has(curArrReg)) {
    seenArr.add(curArrReg);
    const ad = defs.get(curArrReg);
    if (ad && ad.op === OP.COPY && ad.src != null) { curArrReg = ad.src; continue; }
    break;
  }
  const arrDef = defs.get(curArrReg);
  if (!arrDef || arrDef.op !== OP.CALL || !Array.isArray(arrDef.args) || arrDef.args.length < 1 ||
      (arrDef.spreadIndices && arrDef.spreadIndices.length > 0)) {
    return st;
  }
  const calleeV = D.getReg(st, arrDef.callee);
  if (!calleeV || calleeV.kind !== D.V.BOUND_METHOD || calleeV.ownerType !== 'GlobalObjectCtor' ||
      (calleeV.methodName !== 'keys' && calleeV.methodName !== 'values' && calleeV.methodName !== 'entries')) {
    return st;
  }
  if (!isRegReadOnlyArrayUse(blocks, curArrReg)) return st;
  const srcReg = arrDef.args[0];
  if (srcReg == null) return st;
  const srcVal = D.getReg(st, srcReg);
  if (!srcVal || srcVal.kind === D.V.BOTTOM) return st;
  const noOpaqueMut = !(ctx && ctx.opaque.metaMutated);
  const isZeroEnumPrim = (x) =>
    x === null || x === undefined || typeof x === 'number' || typeof x === 'boolean' ||
    typeof x === 'symbol' || typeof x === 'bigint' || x === '';
  const isZeroEnumVariant = (v) => {
    if (!v || v.kind === D.V.BOTTOM) return true;
    if (v.kind === D.V.CONCRETE) return isZeroEnumPrim(v.value);
    if (v.kind === D.V.INTERVAL) return true;
    if (v.kind === D.V.OPAQUE) {
      if (v.typeName === 'Number' || v.typeName === 'Boolean' ||
          v.typeName === 'Symbol' || v.typeName === 'BigInt') {
        return true;
      }
      if (noOpaqueMut && v.typeName && v.typeName.startsWith('Global') && !v.domCell) {
        const bn = db ? TDB.builtinNameOf(db, v) : null;
        if (typeof bn === 'string' && (!st.heap || !D.overlayGet(st.heap, 'dom:global:' + bn))) {
          return true;
        }
      }
      return false;
    }
    if (v.kind === D.V.BOUND_METHOD) {
      if (!noOpaqueMut) return false;
      const bKey = 'dom:bound:' + (v.ownerType || '') + ':' + (v.namespaceName || '') + ':' + (v.methodName || '');
      return !st.heap || !D.overlayGet(st.heap, bKey);
    }
    if (v.kind === D.V.OBJECT && typeof v.objId === 'string' &&
        v.objId.startsWith('builtin:') && v.objId.endsWith('.prototype')) {
      return noOpaqueMut && (!st.heap || !D.overlayGet(st.heap, v.objId));
    }
    return false;
  };
  let narrowed = srcVal;
  if (srcVal.kind === D.V.DISJUNCT && Array.isArray(srcVal.variants)) {
    const kept = [];
    let changed = false;
    for (let vi = 0; vi < srcVal.variants.length; vi++) {
      const vv = srcVal.variants[vi];
      if (vv && vv.kind === D.V.ONE_OF && Array.isArray(vv.values)) {
        const kv = vv.values.filter((x) => !isZeroEnumPrim(x));
        if (kv.length === 0) { changed = true; continue; }
        if (kv.length < vv.values.length) {
          changed = true;
          kept.push(kv.length === 1 ? D.concrete(kv[0], typeof kv[0], vv.provenance, vv.labels) : D.oneOf(kv, vv.provenance, vv.labels));
          continue;
        }
      } else if (isZeroEnumVariant(vv)) {
        changed = true;
        continue;
      }
      kept.push(vv);
    }
    if (changed) {
      narrowed = kept.length === 0 ? D.bottom() : D.disjunct(kept, srcVal.provenance);
    }
  } else if (srcVal.kind === D.V.ONE_OF && Array.isArray(srcVal.values)) {
    const kv = srcVal.values.filter((x) => !isZeroEnumPrim(x));
    if (kv.length < srcVal.values.length) {
      narrowed = kv.length === 0
        ? D.bottom()
        : (kv.length === 1 ? D.concrete(kv[0], typeof kv[0], srcVal.provenance, srcVal.labels) : D.oneOf(kv, srcVal.provenance, srcVal.labels));
    }
  } else if (isZeroEnumVariant(srcVal)) {
    narrowed = D.bottom();
  }
  if (narrowed !== srcVal) {
    st = D.refineReg(st, srcReg, narrowed);
    st = refineClosureCellIfRead(st, defs, srcReg, narrowed);
  }
  return st;
}

function extractStrictNumRange(v) {
  if (!v || v.kind === D.V.BOTTOM) return null;
  if (v.kind === D.V.CONCRETE) {
    if (typeof v.value !== 'number' || Number.isNaN(v.value)) return null;
    return { lo: v.value, hi: v.value, isInt: Number.isInteger(v.value) };
  }
  if (v.kind === D.V.INTERVAL) {
    if (typeof v.lo !== 'number' || typeof v.hi !== 'number') return null;
    return { lo: v.lo, hi: v.hi, isInt: v.isInt !== false };
  }
  if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
    let lo = Infinity;
    let hi = -Infinity;
    let allInt = true;
    for (let i = 0; i < v.values.length; i++) {
      const x = v.values[i];
      if (typeof x !== 'number' || Number.isNaN(x)) return null;
      if (!Number.isInteger(x)) allInt = false;
      if (x < lo) lo = x;
      if (x > hi) hi = x;
    }
    return lo <= hi ? { lo, hi, isInt: allInt } : null;
  }
  if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants) && v.variants.length > 0) {
    let lo = Infinity;
    let hi = -Infinity;
    let allInt = true;
    let count = 0;
    for (let i = 0; i < v.variants.length; i++) {
      const sub = v.variants[i];
      if (!sub || sub.kind === D.V.BOTTOM) continue;
      const r = extractStrictNumRange(sub);
      if (!r) return null;
      if (!r.isInt) allInt = false;
      if (r.lo < lo) lo = r.lo;
      if (r.hi > hi) hi = r.hi;
      count++;
    }
    return (count > 0 && lo <= hi) ? { lo, hi, isInt: allInt } : null;
  }
  return null;
}

function isArrayRegReadOnlyInBlocks(blocks, arrReg) {
  if (!blocks || arrReg == null) return false;
  for (const [, blk] of blocks) {
    if (!blk) continue;
    const insList = blk.instructions;
    if (insList) {
      for (let i = 0; i < insList.length; i++) {
        const ins = insList[i];
        if (!ins) continue;
        if (ins.op === OP.GET_PROP && ins.object === arrReg && ins.propName === 'length') continue;
        if (ins.op === OP.GET_INDEX && ins.object === arrReg && ins.key !== arrReg) continue;
        if (ins.object === arrReg || ins.callee === arrReg || ins.thisArg === arrReg ||
            ins.src === arrReg || ins.operand === arrReg || ins.left === arrReg ||
            ins.right === arrReg || ins.value === arrReg || ins.key === arrReg) {
          return false;
        }
        if (Array.isArray(ins.args) && ins.args.indexOf(arrReg) !== -1) return false;
        if (Array.isArray(ins.elements) && ins.elements.indexOf(arrReg) !== -1) return false;
        if (Array.isArray(ins.incoming)) {
          for (let j = 0; j < ins.incoming.length; j++) {
            if (ins.incoming[j] && ins.incoming[j].value === arrReg) return false;
          }
        }
        if (Array.isArray(ins.properties)) {
          for (let j = 0; j < ins.properties.length; j++) {
            const p = ins.properties[j];
            if (p && (p.value === arrReg || p.key === arrReg)) return false;
          }
        }
      }
    }
    const term = blk.terminator;
    if (term && (term.value === arrReg || term.arg === arrReg)) return false;
  }
  return true;
}

function isStrictDecrementOfPhi(state, defs, reg, phiDest) {
  const work = [reg];
  const seen = new Set();
  let sawDec = false;
  while (work.length > 0) {
    const cur = work.pop();
    if (cur == null || seen.has(cur)) continue;
    seen.add(cur);
    const d = defs.get(cur);
    if (!d) return false;
    if (d.op === OP.COPY) { work.push(d.src); continue; }
    if (d.op === OP.UN_OP && d.operator === '+') {
      const ov = D.getReg(state, d.operand);
      if (!extractStrictNumRange(ov)) return false;
      work.push(d.operand);
      continue;
    }
    if (d.op === OP.PHI && Array.isArray(d.incoming) && d.incoming.length > 0) {
      let pushedAny = false;
      for (let i = 0; i < d.incoming.length; i++) {
        const iv = d.incoming[i].value;
        if (iv === cur) continue;
        const val = D.getReg(state, iv);
        // Skip provably dead or BigInt sibling branches when the loop counter is Number.
        if (!val || val.kind === D.V.BOTTOM) continue;
        if ((val.kind === D.V.CONCRETE && typeof val.value === 'bigint') ||
            (val.kind === D.V.OPAQUE && val.typeName === 'BigInt')) {
          continue;
        }
        work.push(iv);
        pushedAny = true;
      }
      if (!pushedAny) return false;
      continue;
    }
    if (d.op === OP.BIN_OP && d.operator === '-') {
      const rv = D.getReg(state, d.right);
      if (!rv || rv.kind !== D.V.CONCRETE || typeof rv.value !== 'number' ||
          !Number.isFinite(rv.value) || rv.value <= 0) {
        return false;
      }
      let lhs = d.left;
      const seenL = new Set();
      while (lhs != null && lhs !== phiDest && !seenL.has(lhs)) {
        seenL.add(lhs);
        const ld = defs.get(lhs);
        if (!ld) break;
        if (ld.op === OP.COPY) { lhs = ld.src; continue; }
        if (ld.op === OP.UN_OP && ld.operator === '+' && extractStrictNumRange(D.getReg(state, ld.operand))) {
          lhs = ld.operand;
          continue;
        }
        break;
      }
      if (lhs !== phiDest) return false;
      sawDec = true;
      continue;
    }
    return false;
  }
  return sawDec;
}

function valMentionsObjId(root, objId, sharedSeen) {
  if (!root || typeof root !== 'object') return false;
  const rk = root.kind;
  if (rk === D.V.OBJECT) return root.objId === objId;
  if (rk === D.V.CONCRETE || rk === D.V.INTERVAL || rk === D.V.STR_PATTERN ||
      rk === D.V.ONE_OF || rk === D.V.BOUND_METHOD || rk === D.V.KEY_LIST ||
      rk === D.V.BOTTOM || rk === D.V.TOP) {
    return false;
  }
  if (rk === D.V.OPAQUE && !root.boundCall && !root.resolutionValue && !root.rejectionValue) {
    return false;
  }
  if (sharedSeen && sharedSeen.has(root)) return false;
  const stk = [root];
  const seen = sharedSeen || new Set();
  while (stk.length > 0) {
    const cur = stk.pop();
    if (!cur || typeof cur !== 'object') continue;
    const ck = cur.kind;
    if (ck === D.V.OBJECT) {
      if (cur.objId === objId) return true;
      continue;
    }
    if (ck === D.V.CONCRETE || ck === D.V.INTERVAL || ck === D.V.STR_PATTERN ||
        ck === D.V.ONE_OF || ck === D.V.BOUND_METHOD || ck === D.V.KEY_LIST ||
        ck === D.V.BOTTOM || ck === D.V.TOP) {
      continue;
    }
    if (seen.has(cur)) continue;
    seen.add(cur);
    if (ck === D.V.DISJUNCT && Array.isArray(cur.variants)) {
      for (let i = 0; i < cur.variants.length; i++) stk.push(cur.variants[i]);
    } else if (ck === D.V.CLOSURE && Array.isArray(cur.captures)) {
      for (let i = 0; i < cur.captures.length; i++) {
        if (cur.captures[i] && cur.captures[i].value) stk.push(cur.captures[i].value);
      }
    }
    if (cur.boundCall) {
      if (cur.boundCall.target) stk.push(cur.boundCall.target);
      if (cur.boundCall.thisArg) stk.push(cur.boundCall.thisArg);
      if (Array.isArray(cur.boundCall.args)) {
        for (let i = 0; i < cur.boundCall.args.length; i++) stk.push(cur.boundCall.args[i]);
      }
    }
    if (cur.resolutionValue) stk.push(cur.resolutionValue);
    if (cur.rejectionValue) stk.push(cur.rejectionValue);
  }
  return false;
}

function isObjIdAliasedInState(state, objId, excludeReg, ctx) {
  if (!state || !objId) return true;
  const seen = new Set();
  if (state.regs) {
    for (const [rk, rv] of D.overlayEntries(state.regs)) {
      if (rk === excludeReg) continue;
      if (valMentionsObjId(rv, objId, seen)) return true;
    }
  }
  if (state.heap) {
    const rawHeap = D.overlayWithoutReadLog(state.heap);
    const cellMentions = (hc) => {
      if (!hc) return false;
      if (hc.proto === objId) return true;
      if (hc.copiedFrom && hc.copiedFrom.srcId === objId) return true;
      if (hc.cwCopiedFrom && hc.cwCopiedFrom.srcId === objId) return true;
      if (hc.fields) {
        for (const fk in hc.fields) {
          if (valMentionsObjId(hc.fields[fk], objId, seen)) return true;
        }
      }
      if (hc.meta) {
        for (const mk in hc.meta) {
          if (valMentionsObjId(hc.meta[mk], objId, seen)) return true;
        }
      }
      if (hc.entries) {
        for (const ek in hc.entries) {
          if (valMentionsObjId(hc.entries[ek], objId, seen)) return true;
        }
      }
      if (hc.getters) {
        for (const gk in hc.getters) {
          if (valMentionsObjId(hc.getters[gk], objId, seen)) return true;
        }
      }
      if (hc.setters) {
        for (const sk in hc.setters) {
          if (valMentionsObjId(hc.setters[sk], objId, seen)) return true;
        }
      }
      if (hc.symbols) {
        for (const sy in hc.symbols) {
          if (valMentionsObjId(hc.symbols[sy], objId, seen)) return true;
        }
      }
      return false;
    };
    const hint = ctx && ctx.alloc && ctx.alloc.lastLiveHolder ? ctx.alloc.lastLiveHolder.get(objId) : null;
    if (hint && hint !== objId) {
      const hc = D.overlayGetRaw(rawHeap, hint);
      if (cellMentions(hc)) {
        D.overlayGet(state.heap, hint);
        return true;
      }
    }
    const birth = ctx && ctx.alloc && ctx.alloc.birthHeap ? ctx.alloc.birthHeap.get(objId) : null;
    const recPre = ctx && ctx.frame ? ctx.frame.recencyPreHeap : null;
    const deltaBase = birth || ((recPre && D.overlayGetRaw(recPre, objId) === undefined) ? recPre : null);
    if (deltaBase) {
      const delta = D.overlaysDelta(deltaBase, rawHeap);
      for (const hk of delta.keys) {
        if (hk === objId) continue;
        const hc = D.overlayGetRaw(rawHeap, hk);
        if (cellMentions(hc)) {
          if (ctx && ctx.alloc && ctx.alloc.lastLiveHolder) ctx.alloc.lastLiveHolder.set(objId, hk);
          // Sound witness: logging only `hk` guarantees any summary cache hit
          // still observes this exact aliasing cell without poisoning `_fullScan`.
          D.overlayGet(state.heap, hk);
          return true;
        }
      }
    } else {
      for (const [hk, hc] of D.overlayEntries(rawHeap)) {
        if (!hc || hk === objId) continue;
        if (cellMentions(hc)) {
          if (ctx && ctx.alloc && ctx.alloc.lastLiveHolder) ctx.alloc.lastLiveHolder.set(objId, hk);
          // Sound witness: logging only `hk` guarantees any summary cache hit
          // still observes this exact aliasing cell without poisoning `_fullScan`.
          D.overlayGet(state.heap, hk);
          return true;
        }
      }
    }
    // Proving absence of aliases across the heap is tracked explicitly via
    // `ctx.frame.unaliasedObjIds` on call summaries and re-checked on replay
    // (like `deadGcObjIds`), avoiding `_readLog._fullScan` poisoning.
    if (state.heap._readLog !== undefined) {
      if (ctx && ctx.frame) {
        if (!ctx.frame.unaliasedObjIds) ctx.frame.unaliasedObjIds = new Set();
        ctx.frame.unaliasedObjIds.add(objId);
      } else {
        state.heap._readLog._fullScan = true;
      }
    }
  }
  return false;
}

function isUnitOrZeroIncrementOfPhi(state, defs, reg, phiDest) {
  const work = [reg];
  const seen = new Set();
  let sawAny = false;
  while (work.length > 0) {
    const cur = work.pop();
    if (cur == null || seen.has(cur)) continue;
    seen.add(cur);
    if (cur === phiDest) { sawAny = true; continue; }
    const d = defs.get(cur);
    if (!d) return false;
    if (d.op === OP.COPY) { work.push(d.src); continue; }
    if (d.op === OP.UN_OP && d.operator === '+') {
      if (!extractStrictNumRange(D.getReg(state, d.operand))) return false;
      work.push(d.operand);
      continue;
    }
    if (d.op === OP.PHI && Array.isArray(d.incoming) && d.incoming.length > 0) {
      let pushed = false;
      for (let i = 0; i < d.incoming.length; i++) {
        const iv = d.incoming[i].value;
        if (iv === cur) continue;
        const val = D.getReg(state, iv);
        if (!val || val.kind === D.V.BOTTOM) continue;
        if ((val.kind === D.V.CONCRETE && typeof val.value === 'bigint') ||
            (val.kind === D.V.OPAQUE && val.typeName === 'BigInt')) {
          continue;
        }
        work.push(iv);
        pushed = true;
      }
      if (!pushed) return false;
      continue;
    }
    if (d.op === OP.BIN_OP && d.operator === '+') {
      const rv = D.getReg(state, d.right);
      if (!rv || rv.kind !== D.V.CONCRETE || rv.value !== 1) return false;
      let lhs = d.left;
      const seenL = new Set();
      while (lhs != null && lhs !== phiDest && !seenL.has(lhs)) {
        seenL.add(lhs);
        const ld = defs.get(lhs);
        if (!ld) break;
        if (ld.op === OP.COPY) { lhs = ld.src; continue; }
        if (ld.op === OP.UN_OP && ld.operator === '+' && extractStrictNumRange(D.getReg(state, ld.operand))) {
          lhs = ld.operand;
          continue;
        }
        break;
      }
      if (lhs !== phiDest) return false;
      sawAny = true;
      continue;
    }
    return false;
  }
  return sawAny;
}

function withNumericBoundsFacet(val, facetName, objId) {
  if (!val || !objId) return val;
  if (val.kind !== D.V.CONCRETE && val.kind !== D.V.ONE_OF && val.kind !== D.V.INTERVAL) return val;
  const prev = val[facetName];
  if (prev && prev.has(objId)) return val;
  const nextSet = prev && prev.size > 0 ? D.freezeSet([...prev, objId]) : D.freezeSet([objId]);
  return Object.freeze(Object.assign({}, val, { [facetName]: nextSet }));
}

function analyzePairedUpCounters(state, defs, blocks, decPhi, initPred, backPred) {
  const empty = { boost: 0, counters: [] };
  if (!blocks || !decPhi) return empty;
  let hdrBlk = null;
  for (const [, blk] of blocks) {
    if (!blk || !blk.instructions) continue;
    for (let i = 0; i < blk.instructions.length; i++) {
      const ins = blk.instructions[i];
      if (ins.op !== OP.PHI) break;
      if (ins === decPhi) { hdrBlk = blk; break; }
    }
    if (hdrBlk) break;
  }
  if (!hdrBlk) return empty;
  let boost = 0;
  const counters = [];
  for (let i = 0; i < hdrBlk.instructions.length; i++) {
    const ins = hdrBlk.instructions[i];
    if (ins.op !== OP.PHI) break;
    if (ins === decPhi || !Array.isArray(ins.incoming) || ins.incoming.length !== 2) continue;
    let initReg = null;
    let backReg = null;
    for (let j = 0; j < 2; j++) {
      if (ins.incoming[j].pred === initPred) initReg = ins.incoming[j].value;
      else if (ins.incoming[j].pred === backPred) backReg = ins.incoming[j].value;
    }
    if (initReg == null || backReg == null) continue;
    const initVal = D.getReg(state, initReg);
    if (!initVal || initVal.kind !== D.V.CONCRETE || typeof initVal.value !== 'number' ||
        !Number.isInteger(initVal.value)) {
      continue;
    }
    if (!isUnitOrZeroIncrementOfPhi(state, defs, backReg, ins.dest)) continue;
    counters.push({ dest: ins.dest, initVal: initVal.value });
    const curRange = extractStrictNumRange(D.getReg(state, ins.dest));
    if (curRange && Number.isInteger(curRange.lo) && curRange.lo > initVal.value) {
      const b = curRange.lo - initVal.value;
      if (b > boost) boost = b;
    }
  }
  return { boost, counters };
}

function applyDenseArrayLenLowerBound(state, arrV, ac, effLo, nextLen) {
  const nf = Object.assign(Object.create(null), ac.fields);
  nf.length = nextLen;
  const nextCellObj = Object.assign({}, ac, { fields: Object.freeze(nf) });
  if (ac.maybeAbsentFields && ac.maybeAbsentFields.size > 0) {
    let removedAny = false;
    const keptMa = new Set();
    for (const mk of ac.maybeAbsentFields) {
      const ni = Number(mk);
      if (Number.isInteger(ni) && ni >= 0 && ni < effLo && String(ni) === mk) {
        removedAny = true;
      } else {
        keptMa.add(mk);
      }
    }
    if (removedAny) {
      if (keptMa.size > 0) nextCellObj.maybeAbsentFields = D.freezeSet(keptMa);
      else delete nextCellObj.maybeAbsentFields;
    }
  }
  const nextHeap = D.overlaySet(state.heap, arrV.objId, Object.freeze(nextCellObj));
  return D.deriveState(state, { heap: nextHeap, denseRel: state.denseRel });
}

function propagateNarrowedNumericTruthiness(state, defs, blocks, curBlockId, ctx, db, curReg, origVal, narrowedVal) {
  const origRange = extractStrictNumRange(origVal);
  const newRange = extractStrictNumRange(narrowedVal);
  if (!origRange || !newRange) return state;

  // 1. Propagate tighter numeric interval onto pre-branch `curReg ± k` siblings
  //    in `curBlockId` (e.g. `while (i--)` where `new_i = old_i - 1` was
  //    computed right before branching on `old_i`), and in a 0-predecessor
  //    function entry block when `curReg` itself is defined there before the
  //    sibling (e.g. `var f = n.length, p = f - 1; ...; if (f) ...`).
  const decUnitSiblings = [];
  const propagateBlockSiblings = (blk, startIdx, recordDecUnit) => {
    if (!blk || !blk.instructions) return;
    for (let i = startIdx; i < blk.instructions.length; i++) {
      const ins = blk.instructions[i];
      if (!ins || ins.op !== OP.BIN_OP || (ins.operator !== '-' && ins.operator !== '+')) continue;
      if (ins.left !== curReg || ins.dest == null) continue;
      const rv = D.getReg(state, ins.right);
      if (!rv || rv.kind !== D.V.CONCRETE || typeof rv.value !== 'number' || !Number.isFinite(rv.value)) continue;
      const curDestVal = D.getReg(state, ins.dest);
      if (!curDestVal || curDestVal.kind === D.V.BOTTOM) continue;
      const k = rv.value;
      if (recordDecUnit && ins.operator === '-' && k === 1) decUnitSiblings.push(ins.dest);
      const nLo = ins.operator === '-' ? (newRange.lo - k) : (newRange.lo + k);
      const nHi = ins.operator === '-' ? (newRange.hi - k) : (newRange.hi + k);
      if (Number.isNaN(nLo) || Number.isNaN(nHi) || nLo > nHi) continue;
      const nInt = newRange.isInt && Number.isInteger(k);
      let cand = (nLo === nHi && Number.isFinite(nLo))
        ? D.concrete(nLo, 'number', curDestVal.provenance, curDestVal.labels)
        : D.interval(nLo, nHi, curDestVal.provenance, curDestVal.labels, nInt);
      if (curDestVal.assumptionIds && curDestVal.assumptionIds.length > 0) {
        cand = D.withAssumptionIds(cand, curDestVal.assumptionIds);
      }
      if (curDestVal.sanitizedFor && curDestVal.sanitizedFor.size > 0 && cand.labels && cand.labels.size > 0) {
        cand = D.withSanitizedFor(cand, curDestVal.sanitizedFor);
      }
      if (D.leq(cand, curDestVal, db) && !D.leq(curDestVal, cand, db)) {
        state = D.refineReg(state, ins.dest, cand);
        state = refineClosureCellIfRead(state, defs, ins.dest, cand);
      }
    }
  };
  if (blocks && curBlockId != null) {
    const blk = blocks.get(curBlockId);
    propagateBlockSiblings(blk, 0, true);
    const entryBlk = blocks instanceof Map && blocks.size > 0 ? blocks.values().next().value : null;
    if (entryBlk && entryBlk !== blk && !(Array.isArray(entryBlk.preds) && entryBlk.preds.length > 0) &&
        Array.isArray(entryBlk.instructions)) {
      let defIdx = -1;
      for (let ii = 0; ii < entryBlk.instructions.length; ii++) {
        if (entryBlk.instructions[ii] && entryBlk.instructions[ii].dest === curReg) {
          defIdx = ii;
          break;
        }
      }
      if (defIdx >= 0) propagateBlockSiblings(entryBlk, defIdx + 1, false);
    }
  }

  // 2. Propagate relational bounds (`inBoundsOf` / `inBoundsNextOf`) and
  //    positive lower bound (`>= effLo`) onto a dense non-shrunk Array's
  //    `.length` (handles `if (arr.length)` and `while (i--)` loops initialized
  //    from `i = arr.length`, including paired up-counters
  //    `for (a = -1, i = arr.length; i--; ) arr[++a]` where `i + (a - a0) <= arr.length`).
  if (!Number.isInteger(newRange.lo) || newRange.lo <= 0 || !state.heap) return state;
  const resolveEntryInvariantArrToken = (arrReg) => {
    if (arrReg == null || !ctx || !ctx.walk.fnStack || !ctx.walk.fnActStack ||
        ctx.walk.fnStack.length === 0 || ctx.walk.fnStack.length !== ctx.walk.fnActStack.length) {
      return null;
    }
    let cur = arrReg;
    const seenC = new Set();
    while (cur != null && !seenC.has(cur)) {
      seenC.add(cur);
      const cd = defs.get(cur);
      if (cd && cd.op === OP.COPY && cd.src != null) { cur = cd.src; continue; }
      break;
    }
    const rootDef = defs.get(cur);
    let invariant = !rootDef || rootDef.op === OP.PARAM;
    if (!invariant && rootDef && rootDef.op !== OP.PHI && blocks instanceof Map && blocks.size > 0) {
      const entryBlk = blocks.values().next().value;
      const entryHasPred = !!(entryBlk && Array.isArray(entryBlk.preds) && entryBlk.preds.length > 0);
      if (entryBlk && !entryHasPred && Array.isArray(entryBlk.instructions)) {
        for (let ii = 0; ii < entryBlk.instructions.length; ii++) {
          if (entryBlk.instructions[ii] && entryBlk.instructions[ii].dest === cur) {
            invariant = true;
            break;
          }
        }
      }
    }
    if (!invariant) return null;
    const curFn = ctx.walk.fnStack[ctx.walk.fnStack.length - 1];
    const actId = ctx.walk.fnActStack[ctx.walk.fnActStack.length - 1];
    if (!curFn || actId == null) return null;
    if (ctx.epochs) ctx.epochs.actKeyOwnerMint = (ctx.epochs.actKeyOwnerMint || 0) + 1;
    return 'sreg:' + curFn.id + '#' + actId + ':' + cur;
  };
  let r = curReg;
  let decPhi = null;
  let decInitPred = null;
  let decBackPred = null;
  const seen = new Set();
  while (r != null && !seen.has(r)) {
    seen.add(r);
    const d = defs.get(r);
    if (!d) return state;
    if (d.op === OP.COPY) { r = d.src; continue; }
    if (d.op === OP.UN_OP && d.operator === '+') {
      const ov = D.getReg(state, d.operand);
      if (!extractStrictNumRange(ov)) return state;
      if (D.leq(narrowedVal, ov, db) && !D.leq(ov, narrowedVal, db)) {
        state = D.refineReg(state, d.operand, narrowedVal);
      }
      r = d.operand;
      continue;
    }
    if (d.op === OP.PHI && !decPhi && Array.isArray(d.incoming) && d.incoming.length === 2) {
      const v0 = d.incoming[0].value;
      const v1 = d.incoming[1].value;
      if (isStrictDecrementOfPhi(state, defs, v1, d.dest)) {
        decPhi = d;
        decInitPred = d.incoming[0].pred;
        decBackPred = d.incoming[1].pred;
        r = v0;
        continue;
      }
      if (isStrictDecrementOfPhi(state, defs, v0, d.dest)) {
        decPhi = d;
        decInitPred = d.incoming[1].pred;
        decBackPred = d.incoming[0].pred;
        r = v1;
        continue;
      }
      // Ternary `e = t ? t.length : 0` / `t == null ? 0 : t.length`:
      // since `newRange.lo >= 1`, any incoming constant `<= 0` is infeasible.
      const isNonPos = (regX) => {
        const vx = D.getReg(state, regX);
        const rx = extractStrictNumRange(vx);
        return !!(rx && Number.isFinite(rx.hi) && rx.hi <= 0);
      };
      if (isNonPos(v0)) { r = v1; continue; }
      if (isNonPos(v1)) { r = v0; continue; }
      return state;
    }
    if (d.op === OP.GET_PROP && d.propName === 'length' && d.object != null) {
      const arrReg = d.object;
      state = refineObjectKeysArgNonEmpty(state, defs, arrReg, blocks, db, ctx);
      const arrV = D.getReg(state, arrReg);
      if (!arrV || arrV.kind === D.V.BOTTOM) return state;
      const singleObj = arrV.kind === D.V.OBJECT && arrV.objId ? arrV : null;
      const singleCell = singleObj ? D.overlayGet(state.heap, singleObj.objId) : null;
      const curShrinkEp = (ctx && ctx.epochs.arrShrink) || 0;
      const lenReadEp = (ctx && ctx.frame && ctx.frame.lenReadShrinkEpoch && d.dest != null) ? ctx.frame.lenReadShrinkEpoch.get(d.dest) : undefined;
      const lenEpFresh = (typeof lenReadEp === 'number' && lenReadEp === curShrinkEp);
      if (singleCell && singleCell.kind === 'Array') {
        D.noteAuxMetaRead(state.heap, singleObj.objId, D.AUX_META_IS_SUMMARY | D.AUX_META_LENGTH_SHRUNK);
      }
      const singleDenseNoHoles = !!(singleCell && singleCell.kind === 'Array' && !singleCell.isSummary &&
        singleCell.fields && singleCell.fields.length &&
        !D.cellMeta(singleCell, 'hasDeletedProp') && !D.cellMeta(singleCell, 'hasHoles'));
      const singleShrunk = !!(singleDenseNoHoles && D.cellMeta(singleCell, 'lengthShrunk'));
      const singleDenseNonSummary = singleDenseNoHoles && !singleShrunk;
      const singleDenseForBounds = singleDenseNonSummary || (singleDenseNoHoles && lenEpFresh);
      const summaryTok = !singleDenseForBounds ? resolveEntryInvariantArrToken(arrReg) : null;
      let summaryNeedsShrinkEpoch = false;
      const hasDenseArrayVar = singleDenseForBounds || (!!summaryTok && D.disjunctVariants(arrV).some((av) => {
        if (!av) return false;
        if (av.kind === D.V.OPAQUE && av.typeName === 'Array' && av.jsonDecoded && !av.domCell &&
            !(ctx && (ctx.opaque.metaMutated || ctx.opaque.arraySparseMutated))) {
          return true;
        }
        if (av.kind !== D.V.OBJECT || !av.objId) return false;
        const acv = D.overlayGet(state.heap, av.objId);
        if (!(acv && acv.kind === 'Array' && acv.fields && acv.fields.length &&
            !D.cellMeta(acv, 'hasDeletedProp') && !D.cellMeta(acv, 'hasHoles'))) return false;
        D.noteAuxMetaRead(state.heap, av.objId, D.AUX_META_LENGTH_SHRUNK);
        if (D.cellMeta(acv, 'lengthShrunk')) {
          if (!lenEpFresh) return false;
          summaryNeedsShrinkEpoch = true;
        }
        return true;
      }));
      if (!hasDenseArrayVar) return state;
      const rawBoundsTok = singleDenseForBounds ? singleObj.objId : summaryTok;
      let boundsTok = rawBoundsTok;
      if (rawBoundsTok && (singleShrunk || summaryNeedsShrinkEpoch)) {
        boundsTok = rawBoundsTok + '@se:' + curShrinkEp;
        if (ctx && ctx.epochs) ctx.epochs.seTokMint = (ctx.epochs.seTokMint || 0) + 1;
      }
      const ac = singleDenseNonSummary ? singleCell : null;
      const escaped = !!(ac && ctx && ctx.alloc && ctx.alloc.escapedObjIds.has(singleObj.objId));
      if (!decPhi && ac) {
        if (!D.leq(origVal, ac.fields.length, db) || !D.leq(ac.fields.length, origVal, db)) return state;
      }
      const paired = decPhi
        ? analyzePairedUpCounters(state, defs, blocks, decPhi, decInitPred, decBackPred)
        : { boost: 0, counters: [] };
      if (decPhi && newRange.isInt && boundsTok) {
        for (let si = 0; si < decUnitSiblings.length; si++) {
          const sReg = decUnitSiblings[si];
          const sVal = D.getReg(state, sReg);
          const sr = extractStrictNumRange(sVal);
          if (sr && sr.isInt && sr.lo >= 0) {
            const stamped = withNumericBoundsFacet(sVal, 'inBoundsOf', boundsTok);
            if (stamped !== sVal) {
              state = D.refineReg(state, sReg, stamped);
              state = refineClosureCellIfRead(state, defs, sReg, stamped);
            }
          }
        }
        for (let ci = 0; ci < paired.counters.length; ci++) {
          const c = paired.counters[ci];
          if (c.initVal !== -1 && c.initVal !== 0) continue;
          const cv = D.getReg(state, c.dest);
          const cr = extractStrictNumRange(cv);
          if (cr && cr.isInt && cr.lo >= c.initVal) {
            const facetName = c.initVal === -1 ? 'inBoundsNextOf' : 'inBoundsOf';
            const stamped = withNumericBoundsFacet(cv, facetName, boundsTok);
            if (stamped !== cv) {
              state = D.refineReg(state, c.dest, stamped);
              state = refineClosureCellIfRead(state, defs, c.dest, stamped);
            }
          }
        }
      }
      if (!ac) return state;
      if (!ac.denseBounded && !D.cellMeta(ac, 'any')) return state;
      const effLo = newRange.lo + paired.boost;
      const curLenRange = extractStrictNumRange(ac.fields.length);
      if (!curLenRange || curLenRange.lo >= effLo || effLo > curLenRange.hi) return state;
      if (decPhi && !isArrayRegReadOnlyInBlocks(blocks, arrReg)) return state;
      if (escaped && isObjIdAliasedInState(state, singleObj.objId, arrReg, ctx)) return state;
      let nextLen = (effLo === curLenRange.hi && Number.isFinite(curLenRange.hi))
        ? D.concrete(effLo, 'number', ac.fields.length.provenance, ac.fields.length.labels)
        : D.interval(effLo, curLenRange.hi, ac.fields.length.provenance, ac.fields.length.labels, curLenRange.isInt);
      if (ac.fields.length.assumptionIds && ac.fields.length.assumptionIds.length > 0) {
        nextLen = D.withAssumptionIds(nextLen, ac.fields.length.assumptionIds);
      }
      return applyDenseArrayLenLowerBound(state, arrV, ac, effLo, nextLen);
    }
    return state;
  }
  return state;
}

// A `URL` object passed a scheme check (`u.protocol === 'https:'`) or an
// origin check (`u.origin === location.origin`, `originProven`).
//
//   * `u.href` is the serialised absolute URL, so it BEGINS with the
//     proven scheme (and origin): a prefix fact that survives appending
//     and is ASCII-decided (`TF.U_ASCII`).
//   * The constructor's raw input (and any `String(...)` wrapper) is only
//     known to RESOLVE to such a URL as a whole — `"x"` resolves to
//     https but `"x" + ":…"` need not — so it gets the whole-value fact
//     (WITHOUT `U_ASCII`, and ONLY when `u` was not mutated after construction).
//
// A scheme check never establishes an origin fact.
function refineUrlObjectSafeProtocol(state, defs, uReg, litProtocol, originProven, litOrigin) {
  const uVal = D.getReg(state, uReg);
  if (!uVal || uVal.typeName !== 'URL') return state;
  const isSameOrigin = !!(originProven && !litOrigin);
  const hrefTokens = [TF.U_PREFIX + (originProven ? 'O' : 'S'), TF.U_ASCII];
  const rawTokens = [TF.U_PREFIX + (originProven ? 'Wo' : 'W')];
  if (isSameOrigin) {
    hrefTokens.push('U:same-origin');
    rawTokens.push('U:same-origin');
  }
  const hrefFacts = TF.closeAtom(hrefTokens);
  const rawFacts = TF.closeAtom(rawTokens);
  const sameOriginOnly = isSameOrigin ? D.freezeSet(['U:same-origin']) : null;
  const addFacts = (val, facts) => {
    if (!val) return val;
    if (val.labels && val.labels.size > 0) {
      return D.withSanitizedFor(val, TF.unionFacts(facts, val.sanitizedFor));
    }
    if (sameOriginOnly && val.kind === D.V.OPAQUE) {
      return D.withSanitizedFor(val, TF.unionFacts(sameOriginOnly, val.sanitizedFor));
    }
    return val;
  };
  let urlMutated = false;
  if (uVal.kind === D.V.OBJECT && uVal.objId && state.heap) {
    const cell = D.overlayGet(state.heap, uVal.objId);
    if (cell && cell.fields) {
      if (D.cellMeta(cell, 'urlMutated')) urlMutated = true;
      const nf = Object.assign(Object.create(null), cell.fields);
      if (nf.href) {
        nf.href = addFacts(nf.href, hrefFacts);
        if (litOrigin && nf.href.kind === D.V.OPAQUE && !(nf.href.strPattern && nf.href.strPattern.prefix)) {
          nf.href = Object.freeze(Object.assign({}, nf.href, {
            strPattern: Object.freeze({ prefix: litOrigin + '/', suffix: '' }),
          }));
        }
      }
      if (litProtocol) nf.protocol = D.concrete(litProtocol, 'string', cell.origin);
      if (litOrigin) nf.origin = D.concrete(litOrigin, 'string', cell.origin);
      const nextCell = Object.freeze(Object.assign({}, cell, { fields: Object.freeze(nf) }));
      state = D.withHeap(state, D.overlaySet(state.heap, uVal.objId, nextCell));
    }
  }
  if (urlMutated) return state;
  const uDef = defs.get(uReg);
  if (uDef && (uDef.op === OP.NEW || uDef.op === OP.CALL) && uDef.args && uDef.args.length >= 1) {
    let curRawReg = uDef.args[0];
    const rawSeen = new Set();
    while (curRawReg != null && !rawSeen.has(curRawReg)) {
      rawSeen.add(curRawReg);
      const rvNow = D.getReg(state, curRawReg);
      const rvSan = addFacts(rvNow, rawFacts);
      if (rvSan !== rvNow) state = D.refineReg(state, curRawReg, rvSan);
      const rDef = defs.get(curRawReg);
      if (rDef && rDef.op === OP.CALL && rDef.calleeName === 'String' &&
          rDef.args && rDef.args.length >= 1) {
        const calleeV = rDef.callee != null ? D.getReg(state, rDef.callee) : null;
        if (!calleeV || calleeV.kind !== D.V.CLOSURE) {
          curRawReg = rDef.args[0];
          continue;
        }
      }
      break;
    }
  }
  return state;
}

// The parsed regex (src/regex.js) denoted by a concrete regex Value, or
// null when the value is not a regex or the pattern is outside what the
// front end understands (then NO fact may be drawn from it).
function parsedRegexOf(reVal, state) {
  let eff = reVal;
  if (eff && eff.kind === D.V.OBJECT && eff.objId && state && state.heap) {
    const cell = D.overlayGet(state.heap, eff.objId);
    if (cell && cell.kind === 'RegExp') {
      eff = D.cellMeta(cell, 'regexVal');
    }
  }
  if (!eff || eff.kind !== D.V.CONCRETE || !eff.value || typeof eff.value !== 'object') return null;
  const parsed = RX.parseValue(eff.value);
  return parsed && parsed.ok ? parsed : null;
}

// True iff a successful match of `reVal` proves the WHOLE subject is
// exactly `http:` or `https:` (any ASCII case).
function isSafeUrlProtocolRegex(reVal, state) {
  const parsed = parsedRegexOf(reVal, state);
  if (!parsed) return false;
  const g = RX.guardSummary(parsed);
  if (!g.wholeString) return false;
  const lang = RX.enumerateLanguage(g.body, RX.REGEX_FINITE_LANGUAGE_LIMIT, parsed.flags);
  if (!lang || lang.length === 0) return false;
  for (let i = 0; i < lang.length; i++) {
    const l = lang[i].toLowerCase();
    if (l !== 'http:' && l !== 'https:') return false;
  }
  return true;
}

// Extract the exact finite list of concrete untainted primitive values from an
// exact Array, Set, or Map (keys) heap cell. Returns null if the collection is
// widened, imprecise, or contains any non-concrete or tainted entry.
//
// `methodName` is the membership method being called: it must be the
// builtin of that collection kind (`includes` / `indexOf` on an Array,
// `has` on a Set or Map) and must not be shadowed by an own property of
// the object (`list.includes = () => true`).
function extractExactConcreteCollectionValues(state, recvVal, methodName, mustContain) {
  if (!recvVal || recvVal.kind !== D.V.OBJECT || !recvVal.objId || !state.heap) return null;
  const cell = D.overlayGet(state.heap, recvVal.objId);
  if (!cell || !cell.fields || cell.kind === 'Proxy') return null;
  if (mustContain) {
    D.noteAuxMetaRead(state.heap, recvVal.objId, D.AUX_META_IS_SUMMARY);
    if (cell.isSummary) return null;
  }
  const fields = cell.fields;
  if (Object.prototype.hasOwnProperty.call(fields, methodName)) return null;
  if (cell.getters && Object.prototype.hasOwnProperty.call(cell.getters, methodName)) return null;
  const isArrayCell = cell.kind === 'Array' || recvVal.typeName === 'Array';
  const isSetCell = !isArrayCell && (cell.kind === 'Set' || recvVal.typeName === 'Set');
  const isMapCell = !isArrayCell && !isSetCell && (cell.kind === 'Map' || recvVal.typeName === 'Map');
  if (methodName === 'has' ? !(isSetCell || isMapCell) : !isArrayCell) return null;
  const isCleanPrim = (v) =>
    v && v.kind === D.V.CONCRETE &&
    (!v.labels || v.labels.size === 0) &&
    (typeof v.value !== 'object' || v.value === null);

  const collectCleanPrims = (v, out) => {
    if (!v || v.kind === D.V.BOTTOM) return false;
    const vs = D.disjunctVariants(v);
    if (vs.length === 0) return false;
    for (let vi = 0; vi < vs.length; vi++) {
      const vv = vs[vi];
      if (!vv || vv.kind === D.V.BOTTOM) continue;
      if (vv.labels && vv.labels.size > 0) return false;
      if (vv.kind === D.V.CONCRETE) {
        if (typeof vv.value === 'object' && vv.value !== null) return false;
        out.push(vv.value);
      } else if (!mustContain && vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.length > 0) {
        for (let oi = 0; oi < vv.values.length; oi++) {
          const x = vv.values[oi];
          if (typeof x === 'object' && x !== null) return false;
          out.push(x);
        }
      } else {
        return false;
      }
    }
    return true;
  };

  if (cell.kind === 'Array' || recvVal.typeName === 'Array') {
    const anyV = D.cellMeta(cell, 'any');
    const isWidened = !!D.cellMeta(cell, 'widened');
    if (D.cellMeta(cell, 'opaqueSource') || D.cellMeta(cell, 'computedWrite')) return null;
    if (cell.proto || cell.protos || cell.protoUnknown) return null;
    const lenV = fields.length;
    if (mustContain) {
      if (anyV || isWidened) return null;
      if (!lenV || lenV.kind !== D.V.CONCRETE || typeof lenV.value !== 'number' ||
          !Number.isInteger(lenV.value) || lenV.value < 0) return null;
      const out = [];
      for (let i = 0; i < lenV.value; i++) {
        const k = String(i);
        if (cell.getters && Object.prototype.hasOwnProperty.call(cell.getters, k)) return null;
        if (!Object.prototype.hasOwnProperty.call(fields, k)) return null;
        if (cell.maybeAbsentFields && cell.maybeAbsentFields.has(k)) return null;
        if (!isCleanPrim(fields[k])) return null;
        out.push(fields[k].value);
      }
      return out;
    }
    if (isWidened && !anyV) return null;
    // Over-approximation for allowlist membership (`arr.indexOf(x) !== -1` /
    // `arr.includes(x)`): when an Array has no opaqueSource/computedWrite and
    // any summary `meta.any` is itself a finite set of clean concrete primitives,
    // its possible elements are bounded by the union of its numeric-index fields
    // and `meta.any` (plus `undefined` on holes for `includes`).
    if (cell.getters) {
      for (const gk in cell.getters) {
        if (/^\d+$/.test(gk)) return null;
      }
    }
    const out = [];
    const seen = new Set();
    const pushUnique = (x) => {
      const tk = (typeof x) + ':' + String(x);
      if (!seen.has(tk)) { seen.add(tk); out.push(x); }
    };
    if (anyV) {
      const anyVals = [];
      if (!collectCleanPrims(anyV, anyVals)) return null;
      for (let vi = 0; vi < anyVals.length; vi++) pushUnique(anyVals[vi]);
    }
    const isExactConcLen = !anyV && !isWidened &&
      !!(lenV && lenV.kind === D.V.CONCRETE && typeof lenV.value === 'number' &&
      Number.isInteger(lenV.value) && lenV.value >= 0);
    let anyHole = !!D.cellMeta(cell, 'hasHoles');
    if (isExactConcLen) {
      for (let i = 0; i < lenV.value; i++) {
        const k = String(i);
        if (!Object.prototype.hasOwnProperty.call(fields, k)) {
          anyHole = true;
          continue;
        }
        if (cell.maybeAbsentFields && cell.maybeAbsentFields.has(k)) anyHole = true;
        const vals = [];
        if (!collectCleanPrims(fields[k], vals)) return null;
        for (let vi = 0; vi < vals.length; vi++) pushUnique(vals[vi]);
      }
    } else {
      for (const k in fields) {
        if (!/^\d+$/.test(k)) continue;
        if (cell.maybeAbsentFields && cell.maybeAbsentFields.has(k)) anyHole = true;
        const vals = [];
        if (!collectCleanPrims(fields[k], vals)) return null;
        for (let vi = 0; vi < vals.length; vi++) pushUnique(vals[vi]);
      }
    }
    if (anyHole && methodName === 'includes') pushUnique(undefined);
    return out;
  }
  if (cell.kind === 'Set' || recvVal.typeName === 'Set') {
    if (D.cellMeta(cell, 'any') || D.cellMeta(cell, 'widened') ||
        D.cellMeta(cell, 'opaqueSource')) return null;
    const szV = fields.size;
    if (!szV || szV.kind !== D.V.CONCRETE || typeof szV.value !== 'number' ||
        !Number.isInteger(szV.value) || szV.value < 0) return null;
    if (mustContain && cell.maybeAbsentEntries && cell.maybeAbsentEntries.size > 0) return null;
    const entries = cell.entries || Object.create(null);
    const numKeys = [];
    for (const k in entries) {
      if (!/^\d+$/.test(k)) return null;
      numKeys.push(Number(k));
    }
    numKeys.sort((a, b) => a - b);
    const out = [];
    for (let i = 0; i < numKeys.length; i++) {
      const v = entries[String(numKeys[i])];
      if (!isCleanPrim(v)) return null;
      out.push(v.value);
    }
    if (mustContain && out.length !== szV.value) return null;
    return out;
  }
  if (cell.kind === 'Map' || recvVal.typeName === 'Map') {
    if (D.cellMeta(cell, 'any') || D.cellMeta(cell, 'widened') ||
        D.cellMeta(cell, 'opaqueSource')) return null;
    if (mustContain) {
      if (cell.maybeAbsentEntries && cell.maybeAbsentEntries.size > 0) return null;
      const szV = fields.size;
      if (!szV || szV.kind !== D.V.CONCRETE || typeof szV.value !== 'number' ||
          !Number.isInteger(szV.value) || szV.value < 0) return null;
    }
    const keysMeta = D.cellMeta(cell, 'keys');
    if (keysMeta) {
      if (keysMeta.labels && keysMeta.labels.size > 0) return null;
      const kvs = D.disjunctVariants(keysMeta);
      for (let i = 0; i < kvs.length; i++) {
        const kv = kvs[i];
        if (!kv) return null;
        if (kv.kind === D.V.CONCRETE) {
          if (typeof kv.value === 'object' && kv.value !== null) return null;
        } else if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values)) {
          if (kv.values.some(x => typeof x === 'object' && x !== null)) return null;
        } else {
          return null;
        }
      }
    }
    const entries = cell.entries || Object.create(null);
    const out = [];
    for (const k in entries) {
      if (k.startsWith('string:')) out.push(k.slice('string:'.length));
      else if (k.startsWith('number:')) out.push(Number(k.slice('number:'.length)));
      else if (k.startsWith('boolean:')) out.push(k.slice('boolean:'.length) === 'true');
      else return null;
    }
    if (mustContain && out.length !== fields.size.value) return null;
    return out;
  }
  return null;
}

// Extract the exact finite list of concrete own (and optionally inherited) keys
// from an exact non-widened plain object heap cell. Supports:
//   - `truthyOnly`: skip keys whose stored value is concrete falsy (`if (OK[k])`)
//   - `equalsLit`:  skip keys whose stored value cannot equal `equalsLit` (`if (OK[k] === true)`)
//   - `includeProto`: walk custom `cell.proto` chain and append standard
//     `Object.prototype` keys unless `cell.nullProto` is true
function extractExactConcreteObjectKeys(state, objVal, opts) {
  if (!objVal || objVal.kind !== D.V.OBJECT || !objVal.objId || !state.heap) return null;
  if (D.disjunctVariants(objVal).length !== 1) return null;
  const cell = D.overlayGet(state.heap, objVal.objId);
  if (!cell || !cell.fields || (cell.kind !== 'object' && cell.kind !== 'Object')) return null;
  if (D.cellMeta(cell, 'any') || D.cellMeta(cell, 'widened') || D.cellMeta(cell, 'urlParamsBacked') ||
      D.cellMeta(cell, 'opaqueSource') || D.cellMeta(cell, 'computedWrite')) return null;
  const keys = [];
  const keySet = new Set();
  const shadowed = new Set();
  const hasEqFilter = opts && Object.prototype.hasOwnProperty.call(opts, 'equalsLit');
  const pushKey = (k) => {
    if (!keySet.has(k)) { keySet.add(k); keys.push(k); }
  };
  const collectCellKeys = (c) => {
    const flds = c.fields;
    const maybeAbs = c.maybeAbsentFields || null;
    for (const k in flds) {
      if (shadowed.has(k)) continue;
      if (!maybeAbs || !maybeAbs.has(k)) shadowed.add(k);
      const v = flds[k];
      if (opts && opts.truthyOnly) {
        if (v && v.kind === D.V.CONCRETE && !v.value) continue;
      }
      if (hasEqFilter) {
        if (v && v.kind === D.V.CONCRETE && v.value !== opts.equalsLit) continue;
      }
      pushKey(k);
    }
    if (c.getters) {
      for (const k in c.getters) {
        if (shadowed.has(k)) continue;
        shadowed.add(k);
        // Getters can return arbitrary values, so never filter them out by truthyOnly/equalsLit.
        pushKey(k);
      }
    }
    if (c.setters && !(opts && opts.truthyOnly) && !hasEqFilter) {
      for (const k in c.setters) {
        if (shadowed.has(k)) continue;
        shadowed.add(k);
        pushKey(k);
      }
    }
  };
  collectCellKeys(cell);
  if (opts && (opts.includeProto || opts.includeCustomProto)) {
    if (cell.protoUnknown || cell.classChain) return null;
    const wantObjectProto = !!opts.includeProto;
    let objectProtoOpen = false;
    const appendObjectProto = () => {
      if (!wantObjectProto) return;
      const opCell = D.overlayGet(state.heap, 'builtin:Object.prototype');
      if (opCell) {
        if (D.cellMeta(opCell, 'any') || D.cellMeta(opCell, 'widened') || D.cellMeta(opCell, 'urlParamsBacked') ||
            D.cellMeta(opCell, 'opaqueSource') || D.cellMeta(opCell, 'computedWrite') ||
            opCell.protoUnknown || opCell.classChain) {
          objectProtoOpen = true;
          return;
        }
        if (opCell.fields || opCell.getters || opCell.setters) {
          collectCellKeys(opCell);
        }
      }
      for (let i = 0; i < OBJECT_PROTO_KEYS.length; i++) {
        const pk = OBJECT_PROTO_KEYS[i];
        if (!shadowed.has(pk)) pushKey(pk);
      }
    };
    const startProtos = D.cellProtos(cell);
    if (startProtos.length === 0) {
      if (!cell.nullProto) {
        appendObjectProto();
        if (objectProtoOpen) return null;
      }
    } else {
      const work = [];
      const visitedProto = new Set([objVal.objId]);
      for (let i = 0; i < startProtos.length; i++) {
        if (typeof startProtos[i] === 'string') work.push(startProtos[i]);
      }
      while (work.length > 0) {
        const protoId = work.pop();
        if (visitedProto.has(protoId)) continue;
        visitedProto.add(protoId);
        if (protoId === 'builtin:Object.prototype') {
          appendObjectProto();
          if (objectProtoOpen) return null;
          continue;
        }
        const pCell = D.overlayGet(state.heap, protoId);
        if (!pCell || !pCell.fields) return null;
        if (D.cellMeta(pCell, 'any') || D.cellMeta(pCell, 'widened') || D.cellMeta(pCell, 'urlParamsBacked') ||
            D.cellMeta(pCell, 'opaqueSource') || D.cellMeta(pCell, 'computedWrite') ||
            pCell.protoUnknown || pCell.classChain) return null;
        collectCellKeys(pCell);
        if (pCell.nullProto) continue;
        const nextProtos = D.cellProtos(pCell);
        if (nextProtos.length === 0) {
          appendObjectProto();
          if (objectProtoOpen) return null;
          continue;
        }
        for (let i = 0; i < nextProtos.length; i++) {
          const np = nextProtos[i];
          if (typeof np === 'string' && !visitedProto.has(np)) work.push(np);
        }
      }
    }
  }
  return keys;
}

function refineByConcreteAllowlist(state, defs, targetReg, allowedVals, opts) {
  if (targetReg == null || !Array.isArray(allowedVals)) return state;
  const targetVal = D.getReg(state, targetReg);
  if (!targetVal) return state;
  if (allowedVals.length === 0) {
    return D.refineReg(state, targetReg, D.bottom());
  }
  const coerceToString = !!(opts && opts.coerceToString);
  const valMatchesAllowed = (val) => allowedVals.some(v =>
    v === val || (Number.isNaN(v) && Number.isNaN(val)) ||
    (coerceToString && typeof v === 'string' && typeof val !== 'symbol' && v === String(val))
  );
  const tDef = defs.get(targetReg);
  if (tDef && tDef.op === OP.GET_PROP && tDef.propName === 'protocol') {
    // WHATWG URL.protocol always ends with ':'; non-colon Object.prototype
    // keys (e.g. 'toString') can never match a URL's protocol.
    const colonVals = allowedVals.filter(v => typeof v === 'string' && v.endsWith(':'));
    const allSafeProto = colonVals.length > 0 && colonVals.every(v => v === 'http:' || v === 'https:');
    if (allSafeProto) {
      state = refineUrlObjectSafeProtocol(
        state, defs, tDef.object, colonVals.length === 1 ? colonVals[0] : null, false
      );
    }
  } else if (tDef && tDef.op === OP.GET_PROP && tDef.propName === 'origin') {
    const origVals = allowedVals.filter(v => typeof v === 'string' && v.indexOf('://') !== -1);
    const allSafeOrigin = origVals.length > 0 && origVals.every(v => /^https?:\/\/[^/?#]+$/i.test(v));
    if (allSafeOrigin) {
      state = refineUrlObjectSafeProtocol(state, defs, tDef.object, null, true);
    }
  }
  if (targetVal.kind === D.V.CONCRETE) {
    return valMatchesAllowed(targetVal.value) ? state : D.refineReg(state, targetReg, D.bottom());
  }
  const allAllowedStrings = allowedVals.every(v => typeof v === 'string');
  const targetIsDefiniteString = (() => {
    const vs = D.disjunctVariants(targetVal);
    if (vs.length === 0) return false;
    for (let i = 0; i < vs.length; i++) {
      const vv = vs[i];
      if (!vv || vv.kind === D.V.BOTTOM) continue;
      if (vv.kind === D.V.CONCRETE && typeof vv.value === 'string') continue;
      if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.every(x => typeof x === 'string')) continue;
      if (vv.kind === D.V.STR_PATTERN) continue;
      if (vv.kind === D.V.OPAQUE && (vv.typeName === 'String' || vv.typeName === 'string')) continue;
      return false;
    }
    return true;
  })();
  const targetIsDefinitePrim = (() => {
    const vs = D.disjunctVariants(targetVal);
    if (vs.length === 0) return false;
    for (let i = 0; i < vs.length; i++) {
      const vv = vs[i];
      if (!vv || vv.kind === D.V.BOTTOM) continue;
      if (vv.kind === D.V.CONCRETE && (vv.value === null || (typeof vv.value !== 'object' && typeof vv.value !== 'function'))) continue;
      if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'))) continue;
      if (vv.kind === D.V.INTERVAL || vv.kind === D.V.STR_PATTERN) continue;
      if (vv.kind === D.V.OPAQUE && (vv.typeName === 'String' || vv.typeName === 'string' ||
          vv.typeName === 'Number' || vv.typeName === 'number' ||
          vv.typeName === 'Boolean' || vv.typeName === 'boolean' ||
          vv.typeName === 'BigInt' || vv.typeName === 'bigint' ||
          vv.typeName === 'Symbol' || vv.typeName === 'symbol')) continue;
      return false;
    }
    return true;
  })();
  if (targetVal.kind === D.V.ONE_OF) {
    const kept = targetVal.values.filter(valMatchesAllowed);
    if (kept.length === 0) return D.refineReg(state, targetReg, D.bottom());
    let narrowed = kept.length === 1
      ? D.concrete(kept[0], targetVal.typeName, targetVal.provenance, targetVal.labels)
      : D.oneOf(kept, targetVal.typeName, targetVal.provenance, targetVal.labels);
    if (targetVal.formula) narrowed = D.withFormula(narrowed, targetVal.formula);
    if (targetVal.assumptionIds && targetVal.assumptionIds.length > 0) {
      narrowed = D.withAssumptionIds(narrowed, targetVal.assumptionIds);
    }
    if (targetVal.sanitizedFor && narrowed.labels && narrowed.labels.size > 0) {
      narrowed = D.withSanitizedFor(narrowed, targetVal.sanitizedFor);
    }
    state = D.refineReg(state, targetReg, narrowed);
    state = refineClosureCellIfRead(state, defs, targetReg, narrowed);
  } else if ((!coerceToString || (allAllowedStrings && targetIsDefiniteString)) && allowedVals.length <= 32) {
    // ECMA-262 §23.1.3.13 / §23.1.3.14 / §24.1.3.7 / §24.2.3.6: exact membership
    // (`===` / `SameValueZero`) in a finite concrete primitive allowlist narrows
    // `targetVal` to the compatible subset of `allowedVals`, preserving taint
    // labels, provenance, formula, and assumption chain.
    const compat = [];
    const seenCompat = new Set();
    const primMatchesTypeName = (tn, litType) => {
      if (tn === 'String' || tn === 'string') return litType === 'string';
      if (tn === 'Number' || tn === 'number') return litType === 'number';
      if (tn === 'Boolean' || tn === 'boolean') return litType === 'boolean';
      if (tn === 'BigInt' || tn === 'bigint') return litType === 'bigint';
      if (tn === 'Symbol' || tn === 'symbol') return litType === 'symbol';
      if (tn === 'undefined') return litType === 'undefined';
      if (tn === 'null') return litType === 'null';
      return false;
    };
    const strictVariantMatchesPrim = (vv, av) => {
      if (!vv || vv.kind === D.V.BOTTOM) return false;
      const eq = D.refineEq(vv, av);
      if (!eq || eq.kind === D.V.BOTTOM) return false;
      const avIsPrim = av === null || (typeof av !== 'object' && typeof av !== 'function');
      if (vv.kind === D.V.OBJECT || vv.kind === D.V.CLOSURE || vv.kind === D.V.BOUND_METHOD || vv.kind === D.V.KEY_LIST) {
        return !avIsPrim;
      }
      const litType = av === null ? 'null' : (av === undefined ? 'undefined' : typeof av);
      if (vv.kind === D.V.INTERVAL) {
        return typeof av === 'number' && !Number.isNaN(av) &&
          av >= vv.lo && av <= vv.hi && (vv.isInt === false || Number.isInteger(av));
      }
      if (vv.kind === D.V.STR_PATTERN) {
        return typeof av === 'string' &&
          (!vv.prefix || av.startsWith(vv.prefix)) &&
          (!vv.suffix || av.endsWith(vv.suffix)) &&
          (!vv.prefix || !vv.suffix || av.length >= vv.prefix.length + vv.suffix.length) &&
          !(vv.sanitizedFor && vv.sanitizedFor.has('!' + av));
      }
      if (vv.kind === D.V.OPAQUE) {
        if (vv.typeName) {
          if (!primMatchesTypeName(vv.typeName, litType)) return false;
        } else if (vv.typeNames && vv.typeNames.size > 0) {
          let anyOk = false;
          for (const tn of vv.typeNames) {
            if (primMatchesTypeName(tn, litType)) { anyOk = true; break; }
          }
          if (!anyOk) return false;
        }
        if (typeof av === 'string') {
          if (vv.sanitizedFor && vv.sanitizedFor.has('!' + av)) return false;
          if (vv.strPattern) {
            const sp = vv.strPattern;
            if (sp.prefix && !av.startsWith(sp.prefix)) return false;
            if (sp.suffix && !av.endsWith(sp.suffix)) return false;
            if (sp.exactLength !== undefined && av.length !== sp.exactLength) return false;
            if (sp.minLength !== undefined && av.length < sp.minLength) return false;
            if (sp.maxLength !== undefined && av.length > sp.maxLength) return false;
          }
        }
      }
      return true;
    };
    const targetVariants = D.disjunctVariants(targetVal);
    const matchedVariants = new Set();
    for (let ai = 0; ai < allowedVals.length; ai++) {
      const av = allowedVals[ai];
      if (typeof av === 'string' && targetVal.sanitizedFor && targetVal.sanitizedFor.has('!' + av)) continue;
      let anyMatch = false;
      for (let vi = 0; vi < targetVariants.length; vi++) {
        if (strictVariantMatchesPrim(targetVariants[vi], av)) {
          anyMatch = true;
          matchedVariants.add(targetVariants[vi]);
        }
      }
      if (anyMatch) {
        const tk = (typeof av) + ':' + String(av);
        if (!seenCompat.has(tk)) { seenCompat.add(tk); compat.push(av); }
      }
    }
    if (compat.length === 0) {
      return D.refineReg(state, targetReg, D.bottom());
    }
    let narrowed = compat.length === 1
      ? D.concrete(compat[0], undefined, targetVal.provenance, targetVal.labels)
      : D.oneOf(compat, undefined, targetVal.provenance, targetVal.labels);
    let effFormula = targetVal.formula || null;
    if (!effFormula && matchedVariants.size > 0) {
      let commonF = undefined;
      for (const mv of matchedVariants) {
        const f = mv && mv.formula;
        if (!f) { commonF = null; break; }
        if (commonF === undefined) commonF = f;
        else if (commonF !== f && commonF.expr !== f.expr) { commonF = null; break; }
      }
      if (commonF) effFormula = commonF;
    }
    if (effFormula) narrowed = D.withFormula(narrowed, effFormula);
    if (targetVal.assumptionIds && targetVal.assumptionIds.length > 0) {
      narrowed = D.withAssumptionIds(narrowed, targetVal.assumptionIds);
    }
    if (targetVal.sanitizedFor && narrowed.labels && narrowed.labels.size > 0) {
      narrowed = D.withSanitizedFor(narrowed, targetVal.sanitizedFor);
    }
    state = D.refineReg(state, targetReg, narrowed);
    state = refineClosureCellIfRead(state, defs, targetReg, narrowed);
  }
  // When membership is exact (or coerced from a primitive) and the allowlist
  // excludes prototype-pollution special keys, attach the corresponding
  // negative key facts even when the allowlist exceeds the OneOf width cap.
  if (!coerceToString || targetIsDefinitePrim) {
    const allowedStrSet = new Set();
    for (let ai = 0; ai < allowedVals.length; ai++) {
      const av = allowedVals[ai];
      if (typeof av === 'string') allowedStrSet.add(av);
      else if (coerceToString && typeof av !== 'symbol') allowedStrSet.add(String(av));
    }
    const specialAbsent = [];
    if (!allowedStrSet.has('__proto__')) specialAbsent.push('!__proto__');
    if (!allowedStrSet.has('constructor')) specialAbsent.push('!constructor');
    if (!allowedStrSet.has('prototype')) specialAbsent.push('!prototype');
    if (specialAbsent.length > 0) {
      state = addGuardFacts(state, defs, targetReg, D.freezeSet(specialAbsent));
    }
  }
  // The value is one of a finite set of developer-written literals: its
  // facts are whatever all of those literals satisfy.
  const literalFacts = TF.factsFromLiterals(allowedVals);
  if (literalFacts) state = addGuardFacts(state, defs, targetReg, literalFacts);
  // Record the membership in the path condition too, so it is visible to
  // the solver and to path-entailment checks (message-origin trust).
  const tv = D.getReg(state, targetReg);
  const tf = tv && tv.formula;
  if (tf && tf.stringResult && !tf.incompatible && allAllowedStrings) {
    const eqs = [];
    let ok = true;
    for (let i = 0; i < allowedVals.length; i++) {
      const eq = SMT.mkCmp('===', tf, SMT.mkConst(allowedVals[i]));
      if (!eq || eq.incompatible) { ok = false; break; }
      eqs.push(eq);
    }
    const member = ok ? SMT.mkOrMany(eqs) : null;
    if (member) state = D.withPath(state, state.path ? SMT.mkAnd(state.path, member) : member);
  }
  return state;
}

// What a successful `re.test(s)` / `re.exec(s)` / `s.match(re)` proves
// about the whole subject string, as fact tokens (src/taint-facts.js).
//
// The regex is parsed by the engine's regex front end and the facts are
// derived from its AST: only when EVERY top-level alternative is anchored
// at both ends (and the regex is not multiline) does a match constrain
// the whole string — `/^a|b$/` is `(^a)|(b$)` and proves nothing. A
// pattern the front end cannot classify yields no fact.
//
// A global / sticky regex resumes at `lastIndex`. Facts are only drawn
// from start-anchored patterns, and `^` (non-multiline) can only match
// at index 0, so a successful match implies the scan covered the whole
// string even when `lastIndex` was not 0.
function sanitizesForAnchoredRegex(reVal, state) {
  const parsed = parsedRegexOf(reVal, state);
  if (!parsed) return null;
  const facts = TF.factsFromRegexGuard(parsed);
  return facts ? Array.from(facts) : null;
}

module.exports = {
  applyDenseArrayLenLowerBound,
  extractExactConcreteCollectionValues,
  extractExactConcreteObjectKeys,
  extractStrictNumRange,
  isObjIdAliasedInState,
  isSafeUrlProtocolRegex,
  narrowDisjunctByProp,
  parsedRegexOf,
  propagateNarrowedNumericTruthiness,
  refineByConcreteAllowlist,
  refineObjectKeysArgNonEmpty,
  refineUrlObjectSafeProtocol,
  sanitizesForAnchoredRegex,
  withNumericBoundsFacet,
};
