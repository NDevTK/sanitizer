// worklist/refine/closure-and-guards.js — closure-cell propagation, guard
// facts, implicit prototype key reads, special-key exclusions, and tamper checks.
//
// Layer 1 (depends only on core-helpers). Strictly iterative; zero catch clauses.

"use strict";

const { OP } = require("../../ir.js");
const D = require("../../domain.js");
const RX = require("../../regex.js");
const TF = require("../../taint-facts.js");
const GEN = require("../../generations.js");
const {
  OBJECT_PROTO_KEYS,
  SPECIAL_KEY_FACT_SETS,
  SPECIAL_KEY_NAMES,
  isGlobalCtorTypeName,
  lookupModuleFn,
} = require("./core-helpers.js");

const OBJECT_PROTO_KEY_SET = new Set(OBJECT_PROTO_KEYS);

const ARRAY_PROTO_KEY_SET = new Set(Object.getOwnPropertyNames(Array.prototype));

const ARRAY_PROTO_TRUTHY_KEYS = new Set(
  Object.getOwnPropertyNames(Array.prototype).filter(
    (k) => k !== 'length' && typeof Array.prototype[k] === 'function'
  )
);

function cellMayHaveGetterForProp(st, rctx, c, prop) {
  const seen = new Set();
  const stk = [c];
  while (stk.length > 0) {
    const cur = stk.pop();
    if (!cur || seen.has(cur)) continue;
    seen.add(cur);
    if (cur.kind === 'Proxy' || D.cellMeta(cur, 'hasAccessor')) return true;
    if (cur.getters && Object.prototype.hasOwnProperty.call(cur.getters, prop)) return true;
    if (cur.protoUnknown) {
      if (prop === '__proto__') return true;
      const po = D.cellMeta(cur, 'protoOpaque');
      if (!po || po.kind === D.V.BOTTOM) return true;
      const metaClean = !(rctx && rctx.opaque && rctx.opaque.metaMutated);
      const jpClean = metaClean && !(rctx && rctx.opaque && rctx.opaque.jsonOrProtoMutated);
      const pvs = D.disjunctVariants(po);
      for (let pi = 0; pi < pvs.length; pi++) {
        const pv = pvs[pi];
        if (!pv || pv.kind === D.V.BOTTOM) continue;
        if (pv.kind === D.V.CONCRETE && pv.value === null) continue;
        if (pv.kind === D.V.OBJECT && pv.objId) {
          if (!st.heap) return true;
          const pc = D.overlayGet(st.heap, pv.objId);
          if (!pc) {
            if (pv.objId.startsWith('builtin:') && prop !== '__proto__') continue;
            return true;
          }
          stk.push(pc);
          continue;
        }
        if (pv.kind === D.V.OPAQUE && !pv.domCell &&
            ((metaClean && pv.jsonDecoded) || (jpClean && pv.jsonOrProto))) {
          if (st.heap) {
            const op = D.overlayGet(st.heap, 'builtin:Object.prototype');
            if (op) stk.push(op);
            if (!pv.notArray) {
              const ap = D.overlayGet(st.heap, 'builtin:Array.prototype');
              if (ap) stk.push(ap);
            }
            if (pv.jsonOrProto) {
              const fp = D.overlayGet(st.heap, 'builtin:Function.prototype');
              if (fp) stk.push(fp);
            }
          }
          continue;
        }
        if (pv.kind === D.V.OPAQUE && !pv.domCell && metaClean &&
            typeof pv.typeName === 'string' && pv.typeName.startsWith('Global') &&
            !(pv.typeNames && pv.typeNames.size > 1)) {
          const gTd = rctx && rctx.typeDB && rctx.typeDB.types && rctx.typeDB.types[pv.typeName];
          const gCellKey = (gTd && typeof gTd.builtinName === 'string') ? ('dom:global:' + gTd.builtinName) : null;
          if (st.heap) {
            const gc = gCellKey ? D.overlayGet(st.heap, gCellKey) : null;
            if (gc) stk.push(gc);
            const fp = D.overlayGet(st.heap, 'builtin:Function.prototype');
            if (fp) stk.push(fp);
            const op = D.overlayGet(st.heap, 'builtin:Object.prototype');
            if (op) stk.push(op);
          }
          continue;
        }
        return true;
      }
    }
    const pIds = D.cellProtoIds(cur);
    if (pIds.length > 0 && st.heap) {
      for (let pi = 0; pi < pIds.length; pi++) {
        const pc = D.overlayGet(st.heap, pIds[pi]);
        if (pc) stk.push(pc);
      }
    } else if (!cur.nullProto && !cur.protoUnknown && st.heap) {
      const op = D.overlayGet(st.heap, 'builtin:Object.prototype');
      if (op) stk.push(op);
    }
  }
  return false;
}

function isRefinedPropRedundant(curVal, newVal, db) {
  if (curVal === newVal) return true;
  if (!curVal || !newVal || curVal.kind === D.V.BOTTOM || newVal.kind === D.V.BOTTOM) return false;
  if (newVal.formula && curVal.formula !== newVal.formula) return false;
  if (newVal.assumptionIds && newVal.assumptionIds.length > 0 && curVal.assumptionIds !== newVal.assumptionIds) return false;
  const cl = curVal.labels;
  const nl = newVal.labels;
  if ((cl ? cl.size : 0) !== (nl ? nl.size : 0)) return false;
  if (cl && nl && cl.size > 0) {
    for (const l of cl) if (!nl.has(l)) return false;
  }
  if (newVal.sanitizedFor && newVal.sanitizedFor.size > 0) {
    if (!curVal.sanitizedFor || curVal.sanitizedFor.size < newVal.sanitizedFor.size) return false;
    for (const s of newVal.sanitizedFor) if (!curVal.sanitizedFor.has(s)) return false;
  }
  return D.leq(curVal, newVal, db);
}

function attachRefinedProp(st, rctx, v, prop, val) {
  if (!v || !rctx) return v;
  if (v.kind === D.V.OPAQUE) {
    const prevMap = GEN.refinementLive(rctx, v.refinedProps) ? v.refinedProps : null;
    if (prevMap && Object.prototype.hasOwnProperty.call(prevMap, prop) &&
        (prevMap[prop] === val || D.equals(prevMap[prop], val))) {
      return v;
    }
    const nextMap = Object.freeze(Object.assign(Object.create(null), prevMap, { [prop]: val }));
    GEN.noteRefinement(rctx, v, nextMap);
    return Object.freeze(Object.assign({}, v, { refinedProps: nextMap }));
  }
  if (v.kind === D.V.OBJECT && v.objId && st.heap) {
    const c = D.overlayGetField(st.heap, v.objId, prop);
    if (!c) {
      if (!(v.objId.startsWith('builtin:') && prop !== '__proto__')) return v;
    } else if (c.kind === 'ClosureCell' || cellMayHaveGetterForProp(st, rctx, c, prop)) {
      return v;
    } else if (c.fields && Object.prototype.hasOwnProperty.call(c.fields, prop) &&
        !(c.maybeAbsentFields && c.maybeAbsentFields.has(prop)) &&
        !D.cellMeta(c, 'widened') && !D.cellMeta(c, 'any') &&
        isRefinedPropRedundant(c.fields[prop], val, rctx.typeDB)) {
      return v;
    }
    const prevMap = GEN.refinementLive(rctx, v.refinedProps) ? v.refinedProps : null;
    if (prevMap && Object.prototype.hasOwnProperty.call(prevMap, prop) &&
        (prevMap[prop] === val || D.equals(prevMap[prop], val))) {
      return v;
    }
    const nextMap = Object.freeze(Object.assign(Object.create(null), prevMap, { [prop]: val }));
    GEN.noteRefinement(rctx, v, nextMap);
    if (rctx.gens) rctx.gens.refinedObj = true;
    return Object.freeze(Object.assign({}, v, { refinedProps: nextMap }));
  }
  return v;
}

function canValBeUndefined(v) {
  if (!v || v.kind === D.V.BOTTOM) return false;
  const isDisj = v.kind === D.V.DISJUNCT && Array.isArray(v.variants);
  const vs = isDisj ? v.variants : null;
  const len = isDisj ? vs.length : 1;
  for (let i = 0; i < len; i++) {
    const vv = isDisj ? vs[i] : v;
    if (!vv || vv.kind === D.V.BOTTOM) continue;
    if (vv.kind === D.V.TOP) return true;
    if (vv.kind === D.V.CONCRETE && vv.value === undefined) return true;
    if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.includes(undefined)) return true;
    if (vv.kind === D.V.OPAQUE && (!vv.typeName || vv.typeName === 'Undefined' || vv.typeName === 'undefined')) return true;
  }
  return false;
}

// ECMA-262 §B.2.2.1 (`Object.prototype.__proto__`) & §20.1.3.1
// (`Object.prototype.constructor`): on any non-Proxy, non-builtin plain
// object/Array inheriting strictly from `Object.prototype` (or `Array.prototype`)
// without own `__proto__`/`constructor` properties and without prototype
// tampering, reading `obj['__proto__']` yields a truthy `[[Prototype]]` Object
// and reading `obj['constructor']` yields truthy `%Object%`/`%Array%`.
// Therefore proving `obj[key]` is falsy (`!obj[key]`), `=== undefined`,
// `== null`, or `typeof obj[key] === 'undefined'` proves primitive `key` is
// `!__proto__` and `!constructor`.
function refineKeyNotInheritedSpecial(state, defs, objReg, keyReg, ctx, strictUndefinedOnly) {
  if (objReg == null || keyReg == null || !state || !state.heap) return state;
  const objVal = D.getReg(state, objReg);
  const keyVal = D.getReg(state, keyReg);
  if (!objVal || objVal.kind === D.V.BOTTOM || !keyVal || keyVal.kind === D.V.BOTTOM) return state;
  const keyVars = D.disjunctVariants(keyVal);
  if (keyVars.length === 0) return state;
  for (let ki = 0; ki < keyVars.length; ki++) {
    const kv = keyVars[ki];
    if (!kv || kv.kind === D.V.BOTTOM) continue;
    if (kv.kind === D.V.CONCRETE) {
      if (kv.value === null || (typeof kv.value !== 'object' && typeof kv.value !== 'function')) continue;
      return state;
    }
    if (kv.kind === D.V.ONE_OF) {
      if (Array.isArray(kv.values) && kv.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'))) continue;
      return state;
    }
    if (kv.kind === D.V.INTERVAL || kv.kind === D.V.STR_PATTERN) continue;
    if (kv.kind === D.V.OPAQUE && (kv.typeName === 'String' || kv.typeName === 'string' ||
        kv.typeName === 'Number' || kv.typeName === 'number' ||
        kv.typeName === 'Boolean' || kv.typeName === 'boolean' ||
        kv.typeName === 'Symbol' || kv.typeName === 'symbol' ||
        kv.typeName === 'BigInt' || kv.typeName === 'bigint')) continue;
    return state;
  }
  const objVars = D.disjunctVariants(objVal);
  if (objVars.length === 0) return state;
  let protoInheritedOk = true;
  let ctorInheritedOk = true;
  if (ctx && ctx.tamper.methodNames) {
    if (ctx.tamper.methodNames.has('__proto__')) protoInheritedOk = false;
    if (ctx.tamper.methodNames.has('constructor')) ctorInheritedOk = false;
  }
  const valueMayBeUndefined = (v) => {
    if (!v || v.kind === D.V.BOTTOM) return false;
    const vs = D.disjunctVariants(v);
    for (let i = 0; i < vs.length; i++) {
      const vv = vs[i];
      if (!vv || vv.kind === D.V.BOTTOM) continue;
      if (vv.kind === D.V.TOP) return true;
      if (vv.kind === D.V.CONCRETE) {
        if (vv.value === undefined) return true;
        continue;
      }
      if (vv.kind === D.V.ONE_OF) {
        if (!Array.isArray(vv.values) || vv.values.some(x => x === undefined)) return true;
        continue;
      }
      if (vv.kind === D.V.INTERVAL || vv.kind === D.V.STR_PATTERN ||
          vv.kind === D.V.OBJECT || vv.kind === D.V.CLOSURE || vv.kind === D.V.BOUND_METHOD) {
        continue;
      }
      if (vv.kind === D.V.OPAQUE) {
        if (vv.objectOrNull) continue;
        const tns = (vv.typeName || (vv.typeNames && vv.typeNames.size > 0)) ? D.allTypeNames(vv) : null;
        if (tns && tns.size > 0) {
          let anyUndef = false;
          for (const tn of tns) {
            if (tn === 'undefined') { anyUndef = true; break; }
          }
          if (!anyUndef) continue;
        }
        return true;
      }
      return true;
    }
    return false;
  };
  const valPassesCheck = (v) => strictUndefinedOnly ? !valueMayBeUndefined(v) : (D.truthiness(v) === true);
  const cwAllowsKey = (c, propName, fact) => {
    const cw = D.cellMeta(c, 'computedWrite');
    if (!cw || cw.kind === D.V.BOTTOM) return true;
    if (valPassesCheck(cw)) return true;
    const cwKey = D.cellMeta(c, 'computedWriteKey');
    return D.keyValueExcludesProp(cwKey, propName, fact);
  };
  const checkProtoCell = (protoId) => {
    const pc = D.overlayGet(state.heap, protoId);
    if (!pc) return;
    if (D.cellMeta(pc, 'any') || D.cellMeta(pc, 'widened') ||
        D.cellMeta(pc, 'opaqueSource') || D.cellMeta(pc, 'hasDeletedProp')) {
      protoInheritedOk = false;
      ctorInheritedOk = false;
      return;
    }
    if (!cwAllowsKey(pc, '__proto__', '!__proto__')) protoInheritedOk = false;
    if (!cwAllowsKey(pc, 'constructor', '!constructor')) ctorInheritedOk = false;
    if ((pc.getters && Object.prototype.hasOwnProperty.call(pc.getters, '__proto__')) ||
        (pc.fields && Object.prototype.hasOwnProperty.call(pc.fields, '__proto__') &&
          !valPassesCheck(pc.fields['__proto__']))) {
      protoInheritedOk = false;
    }
    if ((pc.getters && Object.prototype.hasOwnProperty.call(pc.getters, 'constructor')) ||
        (pc.fields && Object.prototype.hasOwnProperty.call(pc.fields, 'constructor') &&
          !valPassesCheck(pc.fields['constructor']))) {
      ctorInheritedOk = false;
    }
  };
  checkProtoCell('builtin:Object.prototype');
  let excludeProto = true;
  let excludeCtor = true;
  let excludePrototype = true;
  let sawArrayProtoInherited = false;
  let sawArrayCtorInherited = false;
  let sawFnProtoInherited = false;
  let sawFnCtorInherited = false;
  let sawPrimProtoInherited = false;
  let sawPrimCtorInherited = false;
  let hasBuiltinProtoOrCtor = false;
  let allInheritFnProto = true;
  const ownDefPassesCheck = (cell, k, fact) => {
    if (!cell || cell.kind === 'Proxy' || !cell.fields) return false;
    if (D.cellMeta(cell, 'opaqueSource') || D.cellMeta(cell, 'any') ||
        D.cellMeta(cell, 'hasDeletedProp')) return false;
    if (!cwAllowsKey(cell, k, fact)) return false;
    if (!Object.prototype.hasOwnProperty.call(cell.fields, k)) return false;
    if (cell.maybeAbsentFields && cell.maybeAbsentFields.has(k)) return false;
    if (cell.getters && Object.prototype.hasOwnProperty.call(cell.getters, k)) return false;
    return valPassesCheck(cell.fields[k]);
  };
  const untrackedFnOverrides = (k, fact) => {
    if (state.heap && state.heap._readLog !== undefined) {
      D.noteUntrackedWriteQuery(state.heap, {
        kind: 'fn',
        propName: k,
        guardFact: fact || null,
        dedupKey: 'f:' + k + '\x02' + (fact || ''),
      });
    }
    const uc = D.overlayGetRaw(state.heap, 'dom:__untracked_writes__');
    if (!uc || !uc.fields) return false;
    for (const bk in uc.fields) {
      if (!Object.prototype.hasOwnProperty.call(uc.fields, bk)) continue;
      const sep = bk.indexOf('\0');
      const wt = sep >= 0 ? bk.slice(0, sep) : bk;
      if (wt !== 'Function' && wt !== '*') continue;
      if (valPassesCheck(uc.fields[bk])) continue;
      const uKey = D.cellMeta(uc, 'key:' + bk);
      if (!D.keyValueExcludesProp(uKey, k, fact)) return true;
    }
    return false;
  };
  const stdCtorsOverride = (k, fact) => {
    for (const tn in D.DYN_IDX_STD_CTORS) {
      const gc = D.overlayGet(state.heap, 'dom:global:' + D.DYN_IDX_STD_CTORS[tn]);
      if (!gc) continue;
      if (D.cellMeta(gc, 'any') || D.cellMeta(gc, 'widened') ||
          D.cellMeta(gc, 'opaqueSource') || D.cellMeta(gc, 'hasDeletedProp') || gc.protoUnknown ||
          D.cellProtos(gc).length > 0 ||
          (gc.getters && Object.prototype.hasOwnProperty.call(gc.getters, k)) ||
          (gc.fields && Object.prototype.hasOwnProperty.call(gc.fields, k) && !valPassesCheck(gc.fields[k])) ||
          !cwAllowsKey(gc, k, fact)) {
        return true;
      }
    }
    return false;
  };
  const boundMethodCellOverrides = (ov, k, fact) => {
    const bKey = 'dom:bound:' + (ov.ownerType || '') + ':' + (ov.namespaceName || '') + ':' + (ov.methodName || '');
    const bc = D.overlayGet(state.heap, bKey);
    if (bc && (D.cellMeta(bc, 'any') || D.cellMeta(bc, 'widened') ||
        D.cellMeta(bc, 'opaqueSource') || D.cellMeta(bc, 'hasDeletedProp') || bc.protoUnknown ||
        D.cellProtos(bc).length > 0 ||
        (bc.getters && Object.prototype.hasOwnProperty.call(bc.getters, k)) ||
        (bc.fields && Object.prototype.hasOwnProperty.call(bc.fields, k) && !valPassesCheck(bc.fields[k])) ||
        !cwAllowsKey(bc, k, fact))) {
      return true;
    }
    return untrackedFnOverrides(k, fact);
  };
  const isJsonProtoFn = (ov) => !!(ov && ov.kind === D.V.OPAQUE && ov.jsonOrProto &&
    ov.typeName === 'Function' && !ov.domCell && !(ov.typeNames && ov.typeNames.size > 1) &&
    !(ctx && ctx.opaque.metaMutated));
  for (let oi = 0; oi < objVars.length && (excludeProto || excludeCtor || excludePrototype); oi++) {
    const ov = objVars[oi];
    if (!ov || ov.kind === D.V.BOTTOM) continue;
    if (ov.kind === D.V.OPAQUE && ov.typeName && !ov.typeNames &&
        Object.prototype.hasOwnProperty.call(D.DYN_IDX_STD_CTORS, ov.typeName)) {
      hasBuiltinProtoOrCtor = true;
      const gCellId = 'dom:global:' + D.DYN_IDX_STD_CTORS[ov.typeName];
      const gc = D.overlayGet(state.heap, gCellId);
      const gcHasBad = !!(gc && (D.cellMeta(gc, 'any') || D.cellMeta(gc, 'widened') ||
        D.cellMeta(gc, 'opaqueSource') || D.cellMeta(gc, 'hasDeletedProp') || gc.protoUnknown ||
        D.cellProtos(gc).length > 0));
      if (gcHasBad) {
        excludeProto = false; excludeCtor = false; excludePrototype = false; allInheritFnProto = false; break;
      }
      const gcOverrides = (k, fact) => !!(gc && (
        (gc.getters && Object.prototype.hasOwnProperty.call(gc.getters, k)) ||
        (gc.fields && Object.prototype.hasOwnProperty.call(gc.fields, k) && !valPassesCheck(gc.fields[k])) ||
        !cwAllowsKey(gc, k, fact)
      ));
      if (!protoInheritedOk || gcOverrides('__proto__', '!__proto__') || untrackedFnOverrides('__proto__', '!__proto__')) excludeProto = false;
      else sawFnProtoInherited = true;
      if (!ctorInheritedOk || gcOverrides('constructor', '!constructor') || untrackedFnOverrides('constructor', '!constructor')) excludeCtor = false;
      else sawFnCtorInherited = true;
      if ((ctx && ctx.tamper.methodNames && ctx.tamper.methodNames.has('prototype')) ||
          gcOverrides('prototype', '!prototype') || untrackedFnOverrides('prototype', '!prototype')) {
        excludePrototype = false;
      }
      continue;
    }
    if (ov.kind === D.V.BOUND_METHOD) {
      hasBuiltinProtoOrCtor = true;
      excludePrototype = false;
      if (!protoInheritedOk || boundMethodCellOverrides(ov, '__proto__', '!__proto__')) excludeProto = false;
      else sawFnProtoInherited = true;
      if (!ctorInheritedOk || boundMethodCellOverrides(ov, 'constructor', '!constructor')) excludeCtor = false;
      else sawFnCtorInherited = true;
      continue;
    }
    if (isJsonProtoFn(ov)) {
      hasBuiltinProtoOrCtor = true;
      excludePrototype = false;
      if (!protoInheritedOk || untrackedFnOverrides('__proto__', '!__proto__') || stdCtorsOverride('__proto__', '!__proto__')) excludeProto = false;
      else sawFnProtoInherited = true;
      if (!ctorInheritedOk || untrackedFnOverrides('constructor', '!constructor') || stdCtorsOverride('constructor', '!constructor')) excludeCtor = false;
      else sawFnCtorInherited = true;
      continue;
    }
    // ECMA-262 §25.5.1: JSON.parse never creates an own property with value
    // `undefined`, and null/undefined receivers throw TypeError on property
    // access before `=== undefined` is evaluated. Thus on an unmutated JSON
    // value, `ov['__proto__']` and `ov['constructor']` can never be `undefined`
    // while the corresponding built-in prototypes are intact.
    if (strictUndefinedOnly && ov.kind === D.V.OPAQUE && ov.jsonDecoded && !ov.domCell &&
        !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonPropMutated)) &&
        (!ov.typeName || ov.typeName === 'Object' || ov.typeName === 'Array' ||
          ov.typeName === 'String' || ov.typeName === 'Number' || ov.typeName === 'Boolean')) {
      allInheritFnProto = false;
      if (!protoInheritedOk) excludeProto = false;
      if (!ctorInheritedOk) excludeCtor = false;
      excludePrototype = false;
      if (ov.typeName === 'Array' || (!ov.notArray && (!ov.typeName || ov.typeName === 'Object' || ov.objectOrNull))) {
        sawArrayProtoInherited = true;
        sawArrayCtorInherited = true;
      }
      if (!ov.typeName && !ov.objectOrNull) {
        sawPrimProtoInherited = true;
        sawPrimCtorInherited = true;
      } else if (ov.typeName === 'String' || ov.typeName === 'Number' || ov.typeName === 'Boolean') {
        checkProtoCell('builtin:' + ov.typeName + '.prototype');
        if (!protoInheritedOk) excludeProto = false;
        if (!ctorInheritedOk) excludeCtor = false;
      }
      continue;
    }
    if (ov.kind !== D.V.OBJECT || !ov.objId) {
      excludeProto = false; excludeCtor = false; excludePrototype = false; allInheritFnProto = false; break;
    }
    if (ov.objId === 'builtin:Object.prototype') {
      hasBuiltinProtoOrCtor = true;
      allInheritFnProto = false;
      // `Object.prototype.__proto__` is `null` (not `undefined`, but falsy),
      // while `Object.prototype.constructor` is truthy `%Object%`.
      if (!strictUndefinedOnly || !protoInheritedOk) excludeProto = false;
      if (!ctorInheritedOk) excludeCtor = false;
      excludePrototype = false;
      continue;
    }
    if (ov.objId === 'builtin:Array.prototype') {
      hasBuiltinProtoOrCtor = true;
      allInheritFnProto = false;
      if (!protoInheritedOk) excludeProto = false;
      if (!ctorInheritedOk) excludeCtor = false;
      sawArrayProtoInherited = true;
      sawArrayCtorInherited = true;
      excludePrototype = false;
      continue;
    }
    if (ov.objId === 'builtin:Function.prototype') {
      hasBuiltinProtoOrCtor = true;
      if (!protoInheritedOk) excludeProto = false;
      if (!ctorInheritedOk) excludeCtor = false;
      sawFnProtoInherited = true;
      sawFnCtorInherited = true;
      excludePrototype = false;
      continue;
    }
    if (ov.objId.startsWith('builtin:')) {
      excludeProto = false; excludeCtor = false; excludePrototype = false; allInheritFnProto = false; break;
    }
    allInheritFnProto = false;
    const cell = D.overlayGet(state.heap, ov.objId);
    if (!cell || cell.kind === 'Proxy' ||
        (cell.kind !== 'Object' && cell.kind !== 'object' && cell.kind !== 'Array')) {
      excludeProto = false; excludeCtor = false; excludePrototype = false; break;
    }
    if (excludePrototype && !ownDefPassesCheck(cell, 'prototype', '!prototype')) {
      excludePrototype = false;
    }
    const protos = D.cellProtos(cell);
    const isArr = cell.kind === 'Array';
    const inheritsObjProto = !cell.nullProto && !cell.protoUnknown &&
      !protos.some(p => p === null) &&
      (protos.length === 0 ||
        (isArr
          ? protos.every(p => p === 'builtin:Array.prototype' || p === 'builtin:Object.prototype')
          : protos.every(p => p === 'builtin:Object.prototype'))) &&
      !D.cellMeta(cell, 'opaqueSource') && (isArr || !D.cellMeta(cell, 'any'));
    if (excludeProto && !ownDefPassesCheck(cell, '__proto__', '!__proto__')) {
      const shadowed = (cell.getters && Object.prototype.hasOwnProperty.call(cell.getters, '__proto__')) ||
        (cell.fields && Object.prototype.hasOwnProperty.call(cell.fields, '__proto__') &&
          !valPassesCheck(cell.fields['__proto__']));
      if (!protoInheritedOk || !inheritsObjProto || shadowed || !cwAllowsKey(cell, '__proto__', '!__proto__')) {
        excludeProto = false;
      } else if (isArr) {
        sawArrayProtoInherited = true;
      }
    }
    if (excludeCtor && !ownDefPassesCheck(cell, 'constructor', '!constructor')) {
      const shadowed = (cell.getters && Object.prototype.hasOwnProperty.call(cell.getters, 'constructor')) ||
        (cell.fields && Object.prototype.hasOwnProperty.call(cell.fields, 'constructor') &&
          !valPassesCheck(cell.fields['constructor']));
      if (!ctorInheritedOk || !inheritsObjProto || shadowed || !cwAllowsKey(cell, 'constructor', '!constructor')) {
        excludeCtor = false;
      } else if (isArr) {
        sawArrayCtorInherited = true;
      }
    }
  }
  if (sawArrayProtoInherited || sawArrayCtorInherited) {
    checkProtoCell('builtin:Array.prototype');
    if (sawArrayProtoInherited && !protoInheritedOk) excludeProto = false;
    if (sawArrayCtorInherited && !ctorInheritedOk) excludeCtor = false;
  }
  if (sawFnProtoInherited || sawFnCtorInherited) {
    checkProtoCell('builtin:Function.prototype');
    if (sawFnProtoInherited && !protoInheritedOk) excludeProto = false;
    if (sawFnCtorInherited && !ctorInheritedOk) excludeCtor = false;
  }
  if (sawPrimProtoInherited || sawPrimCtorInherited) {
    checkProtoCell('builtin:String.prototype');
    checkProtoCell('builtin:Number.prototype');
    checkProtoCell('builtin:Boolean.prototype');
    if (sawPrimProtoInherited && !protoInheritedOk) excludeProto = false;
    if (sawPrimCtorInherited && !ctorInheritedOk) excludeCtor = false;
  }
  const facts = [];
  if (excludeProto) facts.push('!__proto__');
  if (excludeCtor) facts.push('!constructor');
  if (excludePrototype) facts.push('!prototype');
  // ECMA-262 §20.1.3 / §20.2.3: when `obj[k] === undefined` (or falsy) is
  // evaluated on a value set that includes an intrinsic prototype or global
  // constructor, also exclude intact built-in prototype method names so
  // subsequent `defaults`-style writes (`obj[k] = v`) onto `Object.prototype`
  // or `Function.prototype` do not falsely clobber `toString` / `valueOf` /
  // `hasOwnProperty` / `call` / `apply` / `bind`.
  if (hasBuiltinProtoOrCtor) {
    const protoCellIntactFor = (protoId, m) => {
      const pc = D.overlayGet(state.heap, protoId);
      if (!pc) return true;
      if (D.cellMeta(pc, 'any') || D.cellMeta(pc, 'widened') ||
          D.cellMeta(pc, 'opaqueSource') || D.cellMeta(pc, 'hasDeletedProp')) {
        return false;
      }
      if (!cwAllowsKey(pc, m, '!' + m)) return false;
      if (pc.getters && Object.prototype.hasOwnProperty.call(pc.getters, m)) return false;
      if (pc.fields && Object.prototype.hasOwnProperty.call(pc.fields, m) && !valPassesCheck(pc.fields[m])) return false;
      return true;
    };
    const objVarsAllHaveBuiltinMethod = (m, requireFnProto) => {
      if (ctx && ctx.tamper.methodNames && ctx.tamper.methodNames.has(m)) return false;
      if (!protoCellIntactFor('builtin:Object.prototype', m)) return false;
      if (requireFnProto && !protoCellIntactFor('builtin:Function.prototype', m)) return false;
      for (let oi = 0; oi < objVars.length; oi++) {
        const ov = objVars[oi];
        if (!ov || ov.kind === D.V.BOTTOM) continue;
        if (ov.kind === D.V.OPAQUE && ov.typeName && !ov.typeNames &&
            Object.prototype.hasOwnProperty.call(D.DYN_IDX_STD_CTORS, ov.typeName)) {
          const gCellId = 'dom:global:' + D.DYN_IDX_STD_CTORS[ov.typeName];
          const gc = D.overlayGet(state.heap, gCellId);
          if (gc && (D.cellMeta(gc, 'any') || D.cellMeta(gc, 'widened') ||
              D.cellMeta(gc, 'opaqueSource') || D.cellMeta(gc, 'hasDeletedProp') || gc.protoUnknown ||
              D.cellProtos(gc).length > 0 ||
              (gc.getters && Object.prototype.hasOwnProperty.call(gc.getters, m)) ||
              (gc.fields && Object.prototype.hasOwnProperty.call(gc.fields, m) && !valPassesCheck(gc.fields[m])) ||
              !cwAllowsKey(gc, m, '!' + m))) {
            return false;
          }
          if (untrackedFnOverrides(m, '!' + m)) return false;
          if (!protoCellIntactFor('builtin:Function.prototype', m)) return false;
          continue;
        }
        if (ov.kind === D.V.BOUND_METHOD) {
          if (boundMethodCellOverrides(ov, m, '!' + m)) return false;
          if (!protoCellIntactFor('builtin:Function.prototype', m)) return false;
          continue;
        }
        if (isJsonProtoFn(ov)) {
          if (untrackedFnOverrides(m, '!' + m) || stdCtorsOverride(m, '!' + m)) return false;
          if (!protoCellIntactFor('builtin:Function.prototype', m)) return false;
          continue;
        }
        if (requireFnProto) {
          if (ov.kind === D.V.OBJECT && ov.objId === 'builtin:Function.prototype') continue;
          return false;
        }
        if (strictUndefinedOnly && ov.kind === D.V.OPAQUE && ov.jsonDecoded && !ov.domCell &&
            !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonPropMutated)) &&
            (!ov.typeName || ov.typeName === 'Object' || ov.typeName === 'Array' ||
              ov.typeName === 'String' || ov.typeName === 'Number' || ov.typeName === 'Boolean')) {
          if (ov.typeName === 'Array' || (!ov.notArray && (!ov.typeName || ov.typeName === 'Object' || ov.objectOrNull))) {
            if (!protoCellIntactFor('builtin:Array.prototype', m)) return false;
          }
          if (!ov.typeName && !ov.objectOrNull) {
            if (!protoCellIntactFor('builtin:String.prototype', m) ||
                !protoCellIntactFor('builtin:Number.prototype', m) ||
                !protoCellIntactFor('builtin:Boolean.prototype', m)) return false;
          } else if (ov.typeName === 'String' || ov.typeName === 'Number' || ov.typeName === 'Boolean') {
            if (!protoCellIntactFor('builtin:' + ov.typeName + '.prototype', m)) return false;
          }
          continue;
        }
        if (ov.kind !== D.V.OBJECT || !ov.objId) return false;
        if (ov.objId === 'builtin:Object.prototype') continue;
        if (ov.objId === 'builtin:Array.prototype') {
          if (!protoCellIntactFor('builtin:Array.prototype', m)) return false;
          continue;
        }
        if (ov.objId === 'builtin:Function.prototype') {
          if (!protoCellIntactFor('builtin:Function.prototype', m)) return false;
          continue;
        }
        if (ov.objId.startsWith('builtin:')) return false;
        const cell = D.overlayGet(state.heap, ov.objId);
        if (!cell || cell.kind === 'Proxy' ||
            (cell.kind !== 'Object' && cell.kind !== 'object' && cell.kind !== 'Array')) {
          return false;
        }
        if (ownDefPassesCheck(cell, m, '!' + m)) continue;
        const protos = D.cellProtos(cell);
        const isArr = cell.kind === 'Array';
        const inheritsObjProto = !cell.nullProto && !cell.protoUnknown &&
          !protos.some(p => p === null) &&
          (protos.length === 0 ||
            (isArr
              ? protos.every(p => p === 'builtin:Array.prototype' || p === 'builtin:Object.prototype')
              : protos.every(p => p === 'builtin:Object.prototype'))) &&
          !D.cellMeta(cell, 'opaqueSource') && (isArr || !D.cellMeta(cell, 'any'));
        const shadowed = (cell.getters && Object.prototype.hasOwnProperty.call(cell.getters, m)) ||
          (cell.fields && Object.prototype.hasOwnProperty.call(cell.fields, m) && !valPassesCheck(cell.fields[m]));
        if (!inheritsObjProto || shadowed || !cwAllowsKey(cell, m, '!' + m)) return false;
        if (isArr && !protoCellIntactFor('builtin:Array.prototype', m)) return false;
      }
      return true;
    };
    const objProtoMethods = ['toString', 'valueOf', 'hasOwnProperty', 'isPrototypeOf', 'propertyIsEnumerable', 'toLocaleString'];
    for (let mi = 0; mi < objProtoMethods.length; mi++) {
      const m = objProtoMethods[mi];
      if (objVarsAllHaveBuiltinMethod(m, false)) facts.push('!' + m);
    }
    if (allInheritFnProto) {
      const fnProtoMethods = ['call', 'apply', 'bind'];
      for (let mi = 0; mi < fnProtoMethods.length; mi++) {
        const m = fnProtoMethods[mi];
        if (objVarsAllHaveBuiltinMethod(m, true)) facts.push('!' + m);
      }
    }
  }
  if (facts.length === 0) return state;
  return addGuardFacts(state, defs, keyReg, D.freezeSet(facts));
}

const STRICT_EQ_PRIM_TNS = new Set([
  'String', 'string', 'Number', 'number', 'Boolean', 'boolean',
  'Symbol', 'symbol', 'BigInt', 'bigint', 'undefined', 'null',
]);

const STRICT_EQ_NON_CALLABLE_OBJ_TNS = new Set([
  'Array', 'RegExp', 'Date', 'Map', 'Set', 'WeakMap', 'WeakSet',
  'Error', 'Promise', 'ArrayBuffer', 'DataView',
]);

const STRICT_EQ_DEF_OBJ_TNS = new Set([
  'Object', 'Array', 'Function', 'RegExp', 'Date', 'Map', 'Set',
  'WeakMap', 'WeakSet', 'Error', 'Promise', 'ArrayBuffer', 'DataView',
]);

// ECMA-262 §7.2.15 IsStrictlyEqual: return true ONLY when every concrete pair
// `(x, y)` in `γ(av) × γ(bv)` is provably not strictly equal (`x !== y`).
function strictEqVariantsDisjoint(av, bv, state, ctx) {
  if (!av || av.kind === D.V.BOTTOM || !bv || bv.kind === D.V.BOTTOM) return true;
  if (av.kind === D.V.TOP || bv.kind === D.V.TOP) return false;
  const primTagOf = (v) => {
    if (v.kind === D.V.CONCRETE) {
      if (v.value === null) return 'null';
      return (typeof v.value !== 'object' && typeof v.value !== 'function') ? typeof v.value : null;
    }
    if (v.kind === D.V.INTERVAL) return 'number';
    if (v.kind === D.V.STR_PATTERN) return 'string';
    if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
      const t0 = v.values[0] === null ? 'null' : typeof v.values[0];
      if (t0 === 'object' || t0 === 'function') return null;
      for (let i = 1; i < v.values.length; i++) {
        const ti = v.values[i] === null ? 'null' : typeof v.values[i];
        if (ti !== t0) return null;
      }
      return t0;
    }
    if (v.kind === D.V.OPAQUE && !(v.typeNames && v.typeNames.size > 1) && v.typeName) {
      const tn = v.typeName;
      if (tn === 'String' || tn === 'string') return 'string';
      if (tn === 'Number' || tn === 'number') return 'number';
      if (tn === 'Boolean' || tn === 'boolean') return 'boolean';
      if (tn === 'Symbol' || tn === 'symbol') return 'symbol';
      if (tn === 'BigInt' || tn === 'bigint') return 'bigint';
      if (tn === 'undefined') return 'undefined';
      if (tn === 'null') return 'null';
    }
    return null;
  };
  const isDefPrim = (v) => {
    if (primTagOf(v) !== null) return true;
    if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
      return v.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'));
    }
    if (v.kind === D.V.OPAQUE && v.typeNames && v.typeNames.size > 0) {
      for (const tn of v.typeNames) {
        if (!STRICT_EQ_PRIM_TNS.has(tn)) return false;
      }
      return true;
    }
    return false;
  };
  const isDefObj = (v) => !!(
    v.kind === D.V.OBJECT || v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD || v.kind === D.V.KEY_LIST ||
    (v.kind === D.V.OPAQUE && (
      v.domCell || v.boundCall || v._promiseBox ||
      (!v.typeName && !!(v.objectOrNull && v.notNull)) ||
      (v.typeName && !(v.typeNames && v.typeNames.size > 1) &&
        (STRICT_EQ_DEF_OBJ_TNS.has(v.typeName) || isGlobalCtorTypeName(v.typeName))) ||
      (v.typeNames && v.typeNames.size > 0 &&
        [...v.typeNames].every(tn => STRICT_EQ_DEF_OBJ_TNS.has(tn) || isGlobalCtorTypeName(tn)))
    ))
  );
  if ((isDefPrim(av) && isDefObj(bv)) || (isDefPrim(bv) && isDefObj(av))) return true;
  const pa = primTagOf(av);
  const pb = primTagOf(bv);
  if (pa && pb && pa !== pb) return true;
  if (av.kind === D.V.CONCRETE && bv.kind === D.V.CONCRETE) {
    if (av.value !== bv.value) return true;
  } else if (av.kind === D.V.CONCRETE && bv.kind === D.V.ONE_OF && Array.isArray(bv.values)) {
    if (!bv.values.some(x => av.value === x)) return true;
  } else if (bv.kind === D.V.CONCRETE && av.kind === D.V.ONE_OF && Array.isArray(av.values)) {
    if (!av.values.some(x => bv.value === x)) return true;
  } else if (av.kind === D.V.ONE_OF && bv.kind === D.V.ONE_OF &&
      Array.isArray(av.values) && Array.isArray(bv.values)) {
    let anyEq = false;
    for (let i = 0; i < av.values.length && !anyEq; i++) {
      for (let j = 0; j < bv.values.length; j++) {
        if (av.values[i] === bv.values[j]) { anyEq = true; break; }
      }
    }
    if (!anyEq) return true;
  }
  const cellOf = (v) => (v.kind === D.V.OBJECT && v.objId && state && state.heap)
    ? D.overlayGetStruct(state.heap, v.objId) : null;
  if (av.kind === D.V.OBJECT && bv.kind === D.V.OBJECT && av.objId && bv.objId && av.objId !== bv.objId &&
      !D.isDomCellKey(av.objId) && !D.isDomCellKey(bv.objId)) {
    return true;
  }
  const isDefCallable = (v) => !!(
    v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD ||
    (v.kind === D.V.OPAQUE && !(v.typeNames && v.typeNames.size > 1) &&
      (v.typeName === 'Function' || v.boundCall || isGlobalCtorTypeName(v.typeName)))
  );
  const isDefNonCallableObj = (v, _depth) => {
    if (v.kind === D.V.OBJECT) {
      if (v.objId && v.objId.startsWith('builtin:')) return v.objId !== 'builtin:Function.prototype';
      const c = cellOf(v);
      if (!c) return false;
      if (c.kind === 'Proxy') {
        // ECMA-262 §10.5.14: a Proxy has [[Call]] iff its [[ProxyTarget]] is callable.
        const pt = D.cellMeta(c, 'proxyTarget');
        if ((_depth || 0) >= 4 || !pt) return false;
        const tvs = D.disjunctVariants(pt);
        return tvs.length > 0 && tvs.every(tv => isDefNonCallableObj(tv, (_depth || 0) + 1));
      }
      return !!(c.kind !== 'Function' && !c.callable);
    }
    if (v.kind === D.V.OPAQUE) {
      if (v.jsonDecoded && (v.typeName === 'Object' || v.typeName === 'Array' || (!v.typeName && v.objectOrNull && v.notNull))) {
        return true;
      }
      if (!(v.typeNames && v.typeNames.size > 1) && v.typeName && STRICT_EQ_NON_CALLABLE_OBJ_TNS.has(v.typeName)) {
        return true;
      }
    }
    return false;
  };
  if ((isDefCallable(av) && isDefNonCallableObj(bv)) || (isDefCallable(bv) && isDefNonCallableObj(av))) {
    return true;
  }
  // ECMA-262 §7.2.15: a realm intrinsic BOUND_METHOD or global constructor
  // (`Object`, `Array`, `Function`, etc.) is never strictly equal to any user
  // heap OBJECT (including a callable Proxy) or user CLOSURE; a CLOSURE is
  // never strictly equal to an OBJECT cell other than its own `fnCell`.
  const isNonDomHeapObj = (v) => !!(v.kind === D.V.OBJECT && v.objId && !D.isDomCellKey(v.objId));
  const isIntrinsicGlobalCtor = (v) => !!(v.kind === D.V.OPAQUE && !(v.typeNames && v.typeNames.size > 1) && isGlobalCtorTypeName(v.typeName));
  if ((isNonDomHeapObj(av) && isIntrinsicGlobalCtor(bv)) ||
      (isNonDomHeapObj(bv) && isIntrinsicGlobalCtor(av))) {
    return true;
  }
  if ((av.kind === D.V.OBJECT && bv.kind === D.V.BOUND_METHOD) ||
      (bv.kind === D.V.OBJECT && av.kind === D.V.BOUND_METHOD)) {
    return true;
  }
  if ((av.kind === D.V.OBJECT && bv.kind === D.V.CLOSURE && (!bv.fnCell || av.objId !== bv.fnCell)) ||
      (bv.kind === D.V.OBJECT && av.kind === D.V.CLOSURE && (!av.fnCell || bv.objId !== av.fnCell))) {
    return true;
  }
  if (av.kind === D.V.CLOSURE && bv.kind === D.V.CLOSURE && av.fnCell && bv.fnCell && av.fnCell !== bv.fnCell) {
    return true;
  }
  if ((av.kind === D.V.CLOSURE && bv.kind === D.V.BOUND_METHOD) ||
      (bv.kind === D.V.CLOSURE && av.kind === D.V.BOUND_METHOD)) {
    return true;
  }
  if (av.kind === D.V.OPAQUE && !(av.typeNames && av.typeNames.size > 1) && isGlobalCtorTypeName(av.typeName) &&
      bv.kind === D.V.OPAQUE && !(bv.typeNames && bv.typeNames.size > 1) && isGlobalCtorTypeName(bv.typeName) &&
      av.typeName !== bv.typeName) {
    return true;
  }
  const isEscapedIntoJson = (oid) => !!(oid && ctx &&
    ctx.opaque.jsonEscapedObjIds && ctx.opaque.jsonEscapedObjIds.has(oid));
  const jsonClosureClean = !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonPropMutated));
  if (jsonClosureClean) {
    const isJsonDisjFromNonJsonObj = (v) => !!(
      (v.kind === D.V.OBJECT && !isEscapedIntoJson(v.objId)) ||
      v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD ||
      (v.kind === D.V.OPAQUE && (
        v.domCell || v.boundCall || v._promiseBox ||
        (!(v.typeNames && v.typeNames.size > 1) && v.typeName && (
          v.typeName === 'Function' || v.typeName === 'Symbol' || v.typeName === 'BigInt' ||
          STRICT_EQ_NON_CALLABLE_OBJ_TNS.has(v.typeName) && v.typeName !== 'Array' ||
          isGlobalCtorTypeName(v.typeName)
        ))
      ))
    );
    if ((av.kind === D.V.OPAQUE && av.jsonDecoded && isJsonDisjFromNonJsonObj(bv)) ||
        (bv.kind === D.V.OPAQUE && bv.jsonDecoded && isJsonDisjFromNonJsonObj(av))) {
      return true;
    }
    const jsonTreeClean = !(ctx && ctx.opaque.jsonTreeMutated);
    if (jsonTreeClean &&
        av.kind === D.V.OPAQUE && av.jsonDecoded && av.jsonDepth &&
        bv.kind === D.V.OPAQUE && bv.jsonDecoded && bv.jsonDepth &&
        (av.jsonDepth.hi < bv.jsonDepth.lo || bv.jsonDepth.hi < av.jsonDepth.lo)) {
      const isDefJsonObj = (v) => !!(
        v.typeName === 'Object' || v.typeName === 'Array' ||
        (!v.typeName && !!(v.objectOrNull && v.notNull))
      );
      if (isDefJsonObj(av) || isDefJsonObj(bv)) return true;
    }
  }
  // ECMA-262 §7.2.15 + §25.5.1: a `jsonOrProto` value comes either from
  // `JSON.parse` or from a property of `Object`/`Array`/`Function`/`String`/
  // `Number`/`Boolean` prototypes or constructors. Moving/splicing JSON values
  // (`jsonTreeMutated`) or deleting properties (`jsonPropMutated`) can never
  // introduce a non-escaped user heap object or Proxy into a `jsonOrProto`
  // value as long as `!metaMutated`, `!jsonOrProtoMutated`, and those built-in
  // prototypes/constructors contain no user-written objects or opaque/dynamic writes.
  const jsonOrProtoClean = !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonOrProtoMutated));
  if (jsonOrProtoClean) {
    const isEscapedIntoJsonOrProto = (oid) => !!(oid && ctx && (
      (ctx.opaque.jsonEscapedObjIds && ctx.opaque.jsonEscapedObjIds.has(oid)) ||
      (ctx.opaque.jsonOrProtoEscapedObjIds && ctx.opaque.jsonOrProtoEscapedObjIds.has(oid))
    ));
    const jsonOrProtoBuiltinsMaySupplyObjId = (targetId) => {
      if (!state || !state.heap || !targetId) return true;
      const builtinIds = [
        'builtin:Object.prototype', 'builtin:Array.prototype', 'builtin:Function.prototype',
        'builtin:String.prototype', 'builtin:Number.prototype', 'builtin:Boolean.prototype',
        'dom:global:Object', 'dom:global:Array', 'dom:global:Function',
        'dom:global:String', 'dom:global:Number', 'dom:global:Boolean',
      ];
      const visited = new Set();
      const queue = [];
      let maySupply = false;
      const checkVal = (val) => {
        if (maySupply || !val || val.kind === D.V.BOTTOM) return;
        const vs = D.disjunctVariants(val);
        for (let vi = 0; vi < vs.length; vi++) {
          const vv = vs[vi];
          if (!vv || vv.kind === D.V.BOTTOM) continue;
          if (vv.kind === D.V.CONCRETE || vv.kind === D.V.ONE_OF ||
              vv.kind === D.V.INTERVAL || vv.kind === D.V.STR_PATTERN ||
              vv.kind === D.V.BOUND_METHOD || vv.kind === D.V.CLOSURE ||
              vv.kind === D.V.KEY_LIST) {
            continue;
          }
          if (vv.kind === D.V.TOP) { maySupply = true; return; }
          if (vv.kind === D.V.OBJECT) {
            if (!vv.objId) { maySupply = true; return; }
            if (vv.objId === targetId) { maySupply = true; return; }
            if (!vv.objId.startsWith('builtin:') && !vv.objId.startsWith('dom:') &&
                !visited.has(vv.objId)) {
              visited.add(vv.objId);
              queue.push(vv.objId);
            }
            continue;
          }
          if (vv.kind === D.V.OPAQUE) {
            if (vv.jsonDecoded && jsonClosureClean && !isEscapedIntoJson(targetId)) continue;
            if (vv.jsonOrProto && !isEscapedIntoJsonOrProto(targetId)) continue;
            if (vv.typeName && !(vv.typeNames && vv.typeNames.size > 1) &&
                (STRICT_EQ_PRIM_TNS.has(vv.typeName) || isGlobalCtorTypeName(vv.typeName))) {
              continue;
            }
            maySupply = true;
            return;
          }
        }
      };
      const inspectCell = (cid, isBuiltinRoot) => {
        const c = D.overlayGet(state.heap, cid);
        if (!c) return;
        if (c.kind === 'Proxy') { maySupply = true; return; }
        if (D.cellMeta(c, 'widened') && c.kind !== 'Array' &&
            !D.cellMeta(c, 'any') && !D.cellMeta(c, 'computedWrite')) {
          maySupply = true;
          return;
        }
        if (c.protoUnknown) {
          const po = D.cellMeta(c, 'protoOpaque');
          if (!po || po.kind === D.V.BOTTOM) { maySupply = true; return; }
          checkVal(po);
          if (maySupply) return;
        }
        if (c.getters) {
          for (const gk in c.getters) {
            if (isBuiltinRoot && gk === '__proto__' && cid === 'builtin:Object.prototype') continue;
            maySupply = true;
            return;
          }
        }
        if (c.symbolGetters && Object.keys(c.symbolGetters).length > 0) {
          maySupply = true;
          return;
        }
        D.forEachCellValue(c, (fv, mName, mk) => {
          if (maySupply) return;
          if (mName === 'fields' || mName === 'symbols') {
            checkVal(fv);
          } else if (mName === 'meta' &&
              (mk === 'computedWrite' || mk === 'any' || mk === 'anySymbol' || mk === 'opaqueSource')) {
            checkVal(fv);
          }
        });
      };
      for (let bi = 0; bi < builtinIds.length; bi++) {
        const bid = builtinIds[bi];
        visited.add(bid);
        inspectCell(bid, true);
        if (maySupply) return true;
      }
      while (queue.length > 0) {
        const nextId = queue.pop();
        inspectCell(nextId, false);
        if (maySupply) return true;
      }
      return false;
    };
    const isFreshUserHeapObj = (v) => !!(
      v && v.kind === D.V.OBJECT && v.objId &&
      !v.objId.startsWith('builtin:') && !v.objId.startsWith('dom:') &&
      !D.isDomCellKey(v.objId) && !isEscapedIntoJsonOrProto(v.objId)
    );
    if (av.kind === D.V.OPAQUE && av.jsonOrProto && isFreshUserHeapObj(bv) &&
        !jsonOrProtoBuiltinsMaySupplyObjId(bv.objId)) {
      return true;
    }
    if (bv.kind === D.V.OPAQUE && bv.jsonOrProto && isFreshUserHeapObj(av) &&
        !jsonOrProtoBuiltinsMaySupplyObjId(av.objId)) {
      return true;
    }
  }
  const isDefArray = (v) => !!(
    (v.kind === D.V.OPAQUE && !(v.typeNames && v.typeNames.size > 1) && v.typeName === 'Array') ||
    (v.kind === D.V.OBJECT && cellOf(v) && cellOf(v).kind === 'Array')
  );
  if ((isDefArray(av) && bv.kind === D.V.OPAQUE && bv.notArray) ||
      (isDefArray(bv) && av.kind === D.V.OPAQUE && av.notArray)) {
    return true;
  }
  // WebIDL §3.7: host objects belong to a single concrete interface inheritance
  // chain, so values in distinct disjoint WebIDL interface families (e.g.
  // `Document` vs `Element` vs `Window` vs `Event` vs `CharacterData`) can
  // never be strictly equal (`===`).
  if (av.kind === D.V.OPAQUE && bv.kind === D.V.OPAQUE &&
      av.typeName && bv.typeName && av.typeName !== bv.typeName &&
      !(av.typeNames && av.typeNames.size > 1) && !(bv.typeNames && bv.typeNames.size > 1) &&
      ctx && ctx.typeDB) {
    const db = ctx.typeDB;
    const webIdlFamily = (tn) => {
      if (tn === 'Document' || tn === 'Element' || tn === 'DocumentFragment' ||
          tn === 'CharacterData' || tn === 'Attr' || tn === 'Window' ||
          tn === 'Event' || tn === 'NodeList' || tn === 'HTMLCollection' ||
          tn === 'NamedNodeMap' || tn === 'DOMTokenList' || tn === 'CSSStyleDeclaration' ||
          tn === 'Range' || tn === 'Location' || tn === 'History' ||
          tn === 'Navigator' || tn === 'Storage') {
        return tn;
      }
      if (D.typeChainIncludes(db, tn, 'Element')) return 'Element';
      if (D.typeChainIncludes(db, tn, 'Document')) return 'Document';
      if (D.typeChainIncludes(db, tn, 'DocumentFragment')) return 'DocumentFragment';
      if (D.typeChainIncludes(db, tn, 'CharacterData')) return 'CharacterData';
      if (D.typeChainIncludes(db, tn, 'Event')) return 'Event';
      return null;
    };
    const fa = webIdlFamily(av.typeName);
    const fb = webIdlFamily(bv.typeName);
    if (fa && fb && fa !== fb) return true;
  }
  return false;
}

// ECMA-262 §10.1.8 / Annex B §B.2.2.1: when `obj[key]` has been narrowed to
// `refinedVal`, exclude `"__proto__"` (resp. `"constructor"`) from `keyReg`
// whenever every possible value of `ov["__proto__"]` (resp. `ov["constructor"]`)
// across every receiver variant `ov` of `obj` is strictly disjoint from every
// variant of `refinedVal`.
function refineKeyByExcludedSpecialRead(state, defs, objReg, keyReg, refinedVal, ctx) {
  if (!state || !state.heap || objReg == null || keyReg == null || !refinedVal || refinedVal.kind === D.V.BOTTOM) {
    return state;
  }
  const keyVal = D.getReg(state, keyReg);
  if (!keyVal || keyVal.kind === D.V.BOTTOM) {
    return state;
  }
  const keyIsConc = keyVal.kind === D.V.CONCRETE;
  const keyIsOneOf = keyVal.kind === D.V.ONE_OF && Array.isArray(keyVal.values);
  const alreadyNoProto = keyIsConc
    ? (typeof keyVal.value === 'symbol' || String(keyVal.value) !== '__proto__')
    : (keyIsOneOf
      ? !keyVal.values.some(x => typeof x !== 'symbol' && String(x) === '__proto__')
      : !!(keyVal.sanitizedFor && keyVal.sanitizedFor.has('!__proto__')));
  const alreadyNoCtor = keyIsConc
    ? (typeof keyVal.value === 'symbol' || String(keyVal.value) !== 'constructor')
    : (keyIsOneOf
      ? !keyVal.values.some(x => typeof x !== 'symbol' && String(x) === 'constructor')
      : !!(keyVal.sanitizedFor && keyVal.sanitizedFor.has('!constructor')));
  if (alreadyNoProto && alreadyNoCtor) return state;
  const objVal = D.getReg(state, objReg);
  if (!objVal || objVal.kind === D.V.BOTTOM) return state;
  const objVars = D.disjunctVariants(objVal);
  const refVars = D.disjunctVariants(refinedVal);
  if (objVars.length === 0 || refVars.length === 0) return state;
  let excludeProto = !alreadyNoProto;
  let excludeCtor = !alreadyNoCtor;
  if (ctx && ctx.tamper.methodNames) {
    if (ctx.tamper.methodNames.has('__proto__')) excludeProto = false;
    if (ctx.tamper.methodNames.has('constructor')) excludeCtor = false;
  }
  if (!excludeProto && !excludeCtor) return state;
  const cwExcludesFact = (c, fact) => {
    const cw = D.cellMeta(c, 'computedWrite');
    if (!cw || cw.kind === D.V.BOTTOM) return true;
    const cwKey = D.cellMeta(c, 'computedWriteKey');
    const cwKeyVars = cwKey ? D.disjunctVariants(cwKey) : [];
    return cwKeyVars.length > 0 &&
      cwKeyVars.every(kv => kv && kv.sanitizedFor && kv.sanitizedFor.has(fact));
  };
  let protoInheritedOk = true;
  let ctorInheritedOk = true;
  const checkedProtos = new Set();
  const checkProtoCell = (protoId) => {
    if (checkedProtos.has(protoId)) return;
    checkedProtos.add(protoId);
    const pc = D.overlayGet(state.heap, protoId);
    if (!pc) return;
    if (D.cellMeta(pc, 'any') || D.cellMeta(pc, 'widened') ||
        D.cellMeta(pc, 'opaqueSource') || D.cellMeta(pc, 'hasDeletedProp')) {
      protoInheritedOk = false;
      ctorInheritedOk = false;
      return;
    }
    if (!cwExcludesFact(pc, '!__proto__')) protoInheritedOk = false;
    if (!cwExcludesFact(pc, '!constructor')) ctorInheritedOk = false;
    if ((pc.fields && Object.prototype.hasOwnProperty.call(pc.fields, '__proto__')) ||
        (pc.getters && Object.prototype.hasOwnProperty.call(pc.getters, '__proto__'))) {
      protoInheritedOk = false;
    }
    if ((pc.fields && Object.prototype.hasOwnProperty.call(pc.fields, 'constructor')) ||
        (pc.getters && Object.prototype.hasOwnProperty.call(pc.getters, 'constructor'))) {
      ctorInheritedOk = false;
    }
  };
  checkProtoCell('builtin:Object.prototype');
  if (!protoInheritedOk) excludeProto = false;
  if (!ctorInheritedOk) excludeCtor = false;
  if (!excludeProto && !excludeCtor) return state;
  const allDisjointFromRef = (cand) => {
    for (let ri = 0; ri < refVars.length; ri++) {
      if (!strictEqVariantsDisjoint(cand, refVars[ri], state, ctx)) return false;
    }
    return true;
  };
  const BUILTIN_OBJ_PROTO = D.objectRef('builtin:Object.prototype', 'Object', null);
  const BUILTIN_ARR_PROTO = D.objectRef('builtin:Array.prototype', 'Array', null);
  const BUILTIN_FN_PROTO = D.objectRef('builtin:Function.prototype', 'Function', null);
  const CTOR_OBJ = D.opaque([], 'GlobalObjectCtor', null);
  const CTOR_ARR = D.opaque([], 'GlobalArrayCtor', null);
  const CTOR_FN = D.opaque([], 'GlobalFunctionCtor', null);
  const JSON_ANY = Object.freeze(Object.assign({}, D.opaque([], null, null), { jsonDecoded: true }));
  const NULL_VAL = D.concrete(null, 'object', null);
  const jsonClean = !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonPropMutated || ctx.opaque.jsonTreeMutated));
  for (let oi = 0; oi < objVars.length && (excludeProto || excludeCtor); oi++) {
    const ov = objVars[oi];
    if (!ov || ov.kind === D.V.BOTTOM) continue;
    if (ov.kind === D.V.CONCRETE && (ov.value === null || ov.value === undefined)) continue;
    if (ov.kind === D.V.OPAQUE && ov.jsonDecoded && !ov.domCell && jsonClean &&
        !(ov.typeNames && ov.typeNames.size > 1) &&
        (ov.typeName === 'Object' || ov.typeName === 'Array' || (!ov.typeName && ov.objectOrNull))) {
      if (excludeProto) {
        if (!allDisjointFromRef(JSON_ANY) || !allDisjointFromRef(BUILTIN_OBJ_PROTO)) {
          excludeProto = false;
        } else if (!ov.notArray) {
          checkProtoCell('builtin:Array.prototype');
          if (!protoInheritedOk || !allDisjointFromRef(BUILTIN_ARR_PROTO)) excludeProto = false;
        }
      }
      if (excludeCtor) {
        if (!allDisjointFromRef(JSON_ANY) || !allDisjointFromRef(CTOR_OBJ)) {
          excludeCtor = false;
        } else if (!ov.notArray) {
          checkProtoCell('builtin:Array.prototype');
          if (!ctorInheritedOk || !allDisjointFromRef(CTOR_ARR)) excludeCtor = false;
        }
      }
      continue;
    }
    if (ov.kind === D.V.OPAQUE && ov.typeName && !ov.typeNames &&
        Object.prototype.hasOwnProperty.call(D.DYN_IDX_STD_CTORS, ov.typeName)) {
      const gc = D.overlayGet(state.heap, 'dom:global:' + D.DYN_IDX_STD_CTORS[ov.typeName]);
      const gcBad = !!(gc && (D.cellMeta(gc, 'any') || D.cellMeta(gc, 'widened') ||
        D.cellMeta(gc, 'opaqueSource') || D.cellMeta(gc, 'hasDeletedProp') || gc.protoUnknown ||
        D.cellProtos(gc).length > 0));
      if (gcBad) { excludeProto = false; excludeCtor = false; break; }
      checkProtoCell('builtin:Function.prototype');
      const gcOv = (k, fact) => !!(gc && (
        (gc.fields && Object.prototype.hasOwnProperty.call(gc.fields, k)) ||
        (gc.getters && Object.prototype.hasOwnProperty.call(gc.getters, k)) ||
        !cwExcludesFact(gc, fact)
      ));
      if (excludeProto && (!protoInheritedOk || gcOv('__proto__', '!__proto__') || !allDisjointFromRef(BUILTIN_FN_PROTO))) {
        excludeProto = false;
      }
      if (excludeCtor && (!ctorInheritedOk || gcOv('constructor', '!constructor') || !allDisjointFromRef(CTOR_FN))) {
        excludeCtor = false;
      }
      continue;
    }
    if (ov.kind !== D.V.OBJECT || !ov.objId) {
      excludeProto = false; excludeCtor = false; break;
    }
    if (ov.objId === 'builtin:Object.prototype') {
      if (excludeProto && !allDisjointFromRef(NULL_VAL)) excludeProto = false;
      if (excludeCtor && !allDisjointFromRef(CTOR_OBJ)) excludeCtor = false;
      continue;
    }
    if (ov.objId === 'builtin:Array.prototype') {
      checkProtoCell('builtin:Array.prototype');
      if (excludeProto && (!protoInheritedOk || !allDisjointFromRef(BUILTIN_OBJ_PROTO))) excludeProto = false;
      if (excludeCtor && (!ctorInheritedOk || !allDisjointFromRef(CTOR_ARR))) excludeCtor = false;
      continue;
    }
    if (ov.objId === 'builtin:Function.prototype') {
      checkProtoCell('builtin:Function.prototype');
      if (excludeProto && (!protoInheritedOk || !allDisjointFromRef(BUILTIN_OBJ_PROTO))) excludeProto = false;
      if (excludeCtor && (!ctorInheritedOk || !allDisjointFromRef(CTOR_FN))) excludeCtor = false;
      continue;
    }
    if (ov.objId.startsWith('builtin:')) {
      excludeProto = false; excludeCtor = false; break;
    }
    const cell = D.overlayGet(state.heap, ov.objId);
    if (!cell || cell.kind === 'Proxy' ||
        (cell.kind !== 'Object' && cell.kind !== 'object' && cell.kind !== 'Array')) {
      excludeProto = false; excludeCtor = false; break;
    }
    const isArr = cell.kind === 'Array';
    const protos = D.cellProtos(cell);
    const stdProtos = !cell.nullProto && !cell.protoUnknown &&
      !protos.some(p => p === null) &&
      (protos.length === 0 ||
        (isArr
          ? protos.every(p => p === 'builtin:Array.prototype' || p === 'builtin:Object.prototype')
          : protos.every(p => p === 'builtin:Object.prototype'))) &&
      !D.cellMeta(cell, 'opaqueSource') && (isArr || !D.cellMeta(cell, 'any'));
    if (!stdProtos) { excludeProto = false; excludeCtor = false; break; }
    if (isArr) checkProtoCell('builtin:Array.prototype');
    if (excludeProto) {
      const sh = (cell.fields && Object.prototype.hasOwnProperty.call(cell.fields, '__proto__')) ||
        (cell.getters && Object.prototype.hasOwnProperty.call(cell.getters, '__proto__'));
      const protoCandOk = isArr
        ? (allDisjointFromRef(BUILTIN_ARR_PROTO) && (protos.indexOf('builtin:Object.prototype') === -1 || allDisjointFromRef(BUILTIN_OBJ_PROTO)))
        : allDisjointFromRef(BUILTIN_OBJ_PROTO);
      if (!protoInheritedOk || sh || !cwExcludesFact(cell, '!__proto__') || !protoCandOk) {
        excludeProto = false;
      }
    }
    if (excludeCtor) {
      const sh = (cell.fields && Object.prototype.hasOwnProperty.call(cell.fields, 'constructor')) ||
        (cell.getters && Object.prototype.hasOwnProperty.call(cell.getters, 'constructor'));
      const ctorCandOk = isArr
        ? (allDisjointFromRef(CTOR_ARR) && (protos.indexOf('builtin:Object.prototype') === -1 || allDisjointFromRef(CTOR_OBJ)))
        : allDisjointFromRef(CTOR_OBJ);
      if (!ctorInheritedOk || sh || !cwExcludesFact(cell, '!constructor') || !ctorCandOk) {
        excludeCtor = false;
      }
    }
  }
  const facts = [];
  if (excludeProto) facts.push('!__proto__');
  if (excludeCtor) facts.push('!constructor');
  if (facts.length === 0) return state;
  if (keyIsConc) {
    const ks = typeof keyVal.value !== 'symbol' ? String(keyVal.value) : null;
    if ((excludeProto && ks === '__proto__') || (excludeCtor && ks === 'constructor')) {
      return D.refineReg(state, keyReg, D.bottom());
    }
    return state;
  }
  if (keyIsOneOf) {
    const kept = keyVal.values.filter(x => {
      if (typeof x === 'symbol') return true;
      const sx = String(x);
      return !(excludeProto && sx === '__proto__') && !(excludeCtor && sx === 'constructor');
    });
    if (kept.length === 0) return D.refineReg(state, keyReg, D.bottom());
    if (kept.length < keyVal.values.length) {
      const nextK = kept.length === 1
        ? D.concrete(kept[0], typeof kept[0], keyVal.provenance, keyVal.labels, keyVal.assumptionIds)
        : D.oneOf(kept, keyVal.typeName, keyVal.provenance, keyVal.labels);
      state = D.refineReg(state, keyReg, nextK);
      state = refineClosureCellIfRead(state, defs, keyReg, nextK);
    }
    return state;
  }
  return addGuardFacts(state, defs, keyReg, D.freezeSet(facts));
}

// ECMA-262 §23.1.3.16 (`Array.prototype.includes`) & §23.1.3.17 (`indexOf` /
// `lastIndexOf` === -1): when an unaliased non-summary Array proves it does not
// contain a special property key literal (`'__proto__'`, `'constructor'`,
// `'prototype'`), attach the corresponding negative key fact onto every stored
// element and element-summary slot of the array cell in `state.heap`.
function refineArrayElementsExclude(state, arrVal, lit) {
  const sf = SPECIAL_KEY_FACT_SETS.get(lit);
  if (!sf || !arrVal || arrVal.kind === D.V.BOTTOM || !state.heap) return state;
  const variants = D.disjunctVariants(arrVal);
  if (variants.length === 0) return state;
  const addElemFact = (v) => {
    if (!v || v.kind === D.V.BOTTOM) return v;
    const neq = D.refineNeq(v, lit);
    if (!neq || neq.kind === D.V.BOTTOM) return neq;
    const addOne = (x) => {
      if (!x || x.kind === D.V.BOTTOM) return x;
      if (x.kind === D.V.OPAQUE && x.strPattern && typeof x.strPattern.exactLength === 'number' &&
          x.strPattern.exactLength === lit.length &&
          ((x.strPattern.prefix || '').length === lit.length ? (x.strPattern.prefix || '') === lit :
           (x.strPattern.suffix || '').length === lit.length && (x.strPattern.suffix || '') === lit)) {
        return D.bottom();
      }
      if (!x.labels || x.labels.size === 0) return x;
      const merged = x.sanitizedFor ? D.freezeSet([...x.sanitizedFor, ...sf]) : sf;
      return D.withSanitizedFor(x, merged);
    };
    if (neq.kind === D.V.DISJUNCT && Array.isArray(neq.variants)) {
      let acc = D.bottom();
      for (let i = 0; i < neq.variants.length; i++) {
        const nx = addOne(neq.variants[i]);
        if (nx && nx.kind !== D.V.BOTTOM) acc = D.join(acc, nx);
      }
      return acc;
    }
    return addOne(neq);
  };
  let curState = state;
  for (let vi = 0; vi < variants.length; vi++) {
    const av = variants[vi];
    if (!av || av.kind !== D.V.OBJECT || !av.objId) continue;
    const cell = D.overlayGet(curState.heap, av.objId);
    if (!cell || cell.kind !== 'Array') continue;
    D.noteAuxMetaRead(curState.heap, av.objId, D.AUX_META_IS_SUMMARY);
    if (cell.isSummary) continue;
    let changedFields = null;
    if (cell.fields) {
      for (const k in cell.fields) {
        if (k === 'length') continue;
        const fv = cell.fields[k];
        const nf = addElemFact(fv);
        if (nf !== fv) {
          if (!changedFields) changedFields = Object.assign(Object.create(null), cell.fields);
          changedFields[k] = nf;
        }
      }
    }
    let changedMeta = null;
    if (cell.meta) {
      for (const mk of ['any', 'computedWrite']) {
        if (cell.meta[mk] !== undefined) {
          const mv = cell.meta[mk];
          const nm = addElemFact(mv);
          if (nm !== mv) {
            if (!changedMeta) changedMeta = Object.assign(Object.create(null), cell.meta);
            changedMeta[mk] = nm;
          }
        }
      }
    }
    if (changedFields || changedMeta) {
      const nextCell = D.cellPatchMaps(cell, {
        fields: changedFields || undefined,
        meta: changedMeta || undefined,
      });
      curState = D.withHeap(curState, D.overlaySet(curState.heap, av.objId, nextCell));
    }
  }
  return curState;
}

function isDefinitelyNumberVal(v) {
  if (!v || v.kind === D.V.BOTTOM) return false;
  const vs = D.disjunctVariants(v);
  if (vs.length === 0) return false;
  for (let i = 0; i < vs.length; i++) {
    const x = vs[i];
    if (!x || x.kind === D.V.BOTTOM) continue;
    if (x.kind === D.V.INTERVAL) continue;
    if (x.kind === D.V.CONCRETE && typeof x.value === 'number') continue;
    if (x.kind === D.V.ONE_OF && Array.isArray(x.values) && x.values.length > 0 &&
        x.values.every(e => typeof e === 'number')) continue;
    if (x.kind === D.V.OPAQUE && x.typeName === 'Number') continue;
    return false;
  }
  return true;
}

function peelSimpleDynRef(state, defs, reg) {
  let cur = reg;
  const seen = new Set();
  while (cur != null && !seen.has(cur)) {
    seen.add(cur);
    const d = defs.get(cur);
    if (!d) break;
    if (d.op === OP.GET_PROP && typeof d.propName === 'string' && !d.superProp && !d.propKind) {
      const cv = D.getReg(state, d.object);
      if (cv && state.heap) {
        if (cv.kind === D.V.OBJECT && cv.objId) {
          const cell = D.overlayGetField(state.heap, cv.objId, d.propName);
          if (cell && cell.kind === 'ClosureCell' && d.propName === 'v') {
            return { key: 'c:' + cv.objId, reg: null, cellId: cv.objId };
          }
          if (cell && (cell.kind === 'Object' || cell.kind === 'object') &&
              cell.fields && Object.prototype.hasOwnProperty.call(cell.fields, d.propName) &&
              !(cell.getters && Object.prototype.hasOwnProperty.call(cell.getters, d.propName))) {
            D.noteAuxMetaRead(state.heap, cv.objId, D.AUX_META_IS_SUMMARY);
            if (!cell.isSummary && !D.cellMeta(cell, 'widened') &&
                !(cell.maybeAbsentFields && cell.maybeAbsentFields.has(d.propName))) {
              return { key: 'p:' + cv.objId + ':' + d.propName, reg: null, cellId: cv.objId };
            }
            const objDef = defs.get(d.object);
            if (objDef && objDef.op === OP.GET_THIS && !objDef.isNewTarget) {
              return { key: 'rp:this:' + d.propName, reg: null, cellId: cv.objId };
            }
            return { key: 'rp:' + d.object + ':' + d.propName, reg: d.object, cellId: cv.objId };
          }
        } else if (cv.kind === D.V.DISJUNCT && Array.isArray(cv.variants) && cv.variants.length > 0) {
          const cids = [];
          let allPlain = true;
          for (let vi = 0; vi < cv.variants.length; vi++) {
            const vv = cv.variants[vi];
            if (!vv || vv.kind === D.V.BOTTOM) continue;
            if (vv.kind !== D.V.OBJECT || !vv.objId) { allPlain = false; break; }
            const c = D.overlayGetField(state.heap, vv.objId, d.propName);
            if (!c || (c.kind !== 'Object' && c.kind !== 'object') ||
                !c.fields || !Object.prototype.hasOwnProperty.call(c.fields, d.propName) ||
                (c.getters && Object.prototype.hasOwnProperty.call(c.getters, d.propName))) {
              allPlain = false;
              break;
            }
            cids.push(vv.objId);
          }
          if (allPlain && cids.length > 0) {
            const objDef = defs.get(d.object);
            if (objDef && objDef.op === OP.GET_THIS && !objDef.isNewTarget) {
              return { key: 'rp:this:' + d.propName, reg: null, cellId: null, cellIds: cids };
            }
            return { key: 'rp:' + d.object + ':' + d.propName, reg: d.object, cellId: null, cellIds: cids };
          }
        }
      }
      break;
    }
    if (d.op === OP.UN_OP && d.operator === '+' && d.operand != null &&
        isDefinitelyNumberVal(D.getReg(state, d.operand))) {
      cur = d.operand;
      continue;
    }
    break;
  }
  return { key: 'r:' + cur, reg: cur, cellId: null };
}

function resolveDynRef(state, defs, reg) {
  if (reg == null) return null;
  if (!defs) return { key: 'r:' + reg, reg, cellId: null };
  const direct = peelSimpleDynRef(state, defs, reg);
  if (direct.cellId != null) return direct;
  const d = defs.get(direct.reg);
  if (d && d.op === OP.PHI && Array.isArray(d.incoming) && d.incoming.length > 0) {
    let common = null;
    let uniform = true;
    for (let i = 0; i < d.incoming.length; i++) {
      const inc = d.incoming[i];
      if (!inc || inc.value == null) { uniform = false; break; }
      const sub = peelSimpleDynRef(state, defs, inc.value);
      if (!common) common = sub;
      else if (common.key !== sub.key) { uniform = false; break; }
    }
    if (uniform && common) return common;
  }
  return direct;
}

// When refining a register produced by `GET_PROP(obj, prop)` (either a boxed
// `ClosureCell.v`, a plain heap `Object` field, or a property on an `Opaque`
// object like `JSON.parse(h).tab` / `ev.data.url`) or `GET_INDEX(obj, key)` on
// an ordinary Object/Array with a primitive key, propagate the refinement onto
// the receiver / `state.dynIdx` so repeated reads inside the guarded branch
// (`if (typeof o[k] === "object") use(o[k])`) see the narrowed value.
// Return parameter index `pi >= 0` iff every `OP.RET` terminator of sync
// non-generator function `fn` returns the unmodified SSA parameter register
// `fn.params[pi]` directly (and `fn` cannot alias parameters via `arguments`
// or direct `eval`), or `-1` otherwise. Cached on `fn._returnsParamIndex`.
function fnReturnsParamIndex(fn) {
  if (!fn || typeof fn !== 'object') return -1;
  if (fn._returnsParamIndex !== undefined) return fn._returnsParamIndex;
  if (fn.isAsync || fn.isGenerator || fn.usesArguments || fn.hasDirectEval ||
      !Array.isArray(fn.params) || fn.params.length === 0 ||
      !fn.cfg || !fn.cfg.blocks) {
    fn._returnsParamIndex = -1;
    return -1;
  }
  const paramIdxByReg = new Map();
  for (let pi = 0; pi < fn.params.length; pi++) {
    if (pi === fn.restParamIndex) continue;
    const pr = fn.params[pi];
    if (pr != null) paramIdxByReg.set(pr, pi);
  }
  let matched = -2;
  const blocks = fn.cfg.blocks;
  const iterBlocks = (blocks instanceof Map) ? blocks.values() : Object.values(blocks);
  for (const blk of iterBlocks) {
    const term = blk && blk.terminator;
    if (!term || term.op !== OP.RETURN) continue;
    const pi = term.value != null ? paramIdxByReg.get(term.value) : undefined;
    if (pi === undefined) {
      fn._returnsParamIndex = -1;
      return -1;
    }
    if (matched === -2) matched = pi;
    else if (matched !== pi) {
      fn._returnsParamIndex = -1;
      return -1;
    }
  }
  fn._returnsParamIndex = matched >= 0 ? matched : -1;
  return fn._returnsParamIndex;
}

// ECMA-262 §7.2.15 / §7.2.11: evaluate a pure 2-parameter CFG on the two
// symbolic test cases `(x, x)` (non-NaN) and `(NaN, NaN)` to determine whether
// `fn(a, b) === false` implies `a !== b` (`'strict'`) or `!SameValueZero(a, b)`
// (`'sameValueZero'`). Strictly iterative; cached on `fn._strictEqKind`.
function fnStrictEqKind(fn) {
  if (!fn || typeof fn !== 'object') return null;
  if (fn._strictEqKind !== undefined) return fn._strictEqKind;
  if (fn.isAsync || fn.isGenerator || fn.usesArguments || fn.hasDirectEval ||
      !Array.isArray(fn.params) || fn.params.length < 2 ||
      fn.restParamIndex === 0 || fn.restParamIndex === 1 ||
      fn.params[0] == null || fn.params[1] == null ||
      !fn.cfg || !fn.cfg.blocks || fn.cfg.entry == null) {
    fn._strictEqKind = null;
    return null;
  }
  const blocks = fn.cfg.blocks;
  const blockCount = (blocks instanceof Map) ? blocks.size : Object.keys(blocks).length;
  if (blockCount === 0 || blockCount > 12) {
    fn._strictEqKind = null;
    return null;
  }
  const getBlk = (id) => (blocks instanceof Map) ? blocks.get(id) : blocks[id];
  const P0 = Symbol('p0');
  const P1 = Symbol('p1');
  const evalMode = (bothNaN) => {
    const env = new Map();
    env.set(fn.params[0], P0);
    env.set(fn.params[1], P1);
    let curBid = fn.cfg.entry;
    let prevBid = null;
    for (let step = 0; step < 16; step++) {
      const blk = getBlk(curBid);
      if (!blk) return false;
      const insList = blk.instructions || [];
      for (let i = 0; i < insList.length; i++) {
        const ins = insList[i];
        if (!ins) continue;
        if (ins.op === OP.CONST) {
          env.set(ins.dest, typeof ins.value === 'boolean' ? ins.value : null);
        } else if (ins.op === OP.PHI) {
          let matchedVal = null;
          if (Array.isArray(ins.incoming) && prevBid != null) {
            for (let j = 0; j < ins.incoming.length; j++) {
              const inc = ins.incoming[j];
              if (inc && inc.pred === prevBid) {
                matchedVal = env.has(inc.value) ? env.get(inc.value) : null;
                break;
              }
            }
          }
          env.set(ins.dest, matchedVal);
        } else if (ins.op === OP.BIN_OP) {
          const lv = env.has(ins.left) ? env.get(ins.left) : null;
          const rv = env.has(ins.right) ? env.get(ins.right) : null;
          const lIsP = lv === P0 || lv === P1;
          const rIsP = rv === P0 || rv === P1;
          let res = null;
          if (lIsP && rIsP) {
            if (ins.operator === '===' || ins.operator === '==') res = !bothNaN;
            else if (ins.operator === '!==' || ins.operator === '!=') res = bothNaN;
          } else if (typeof lv === 'boolean' && typeof rv === 'boolean') {
            if (ins.operator === '===' || ins.operator === '==') res = (lv === rv);
            else if (ins.operator === '!==' || ins.operator === '!=') res = (lv !== rv);
          }
          env.set(ins.dest, res);
        } else if (ins.op === OP.UN_OP) {
          const ov = env.has(ins.operand) ? env.get(ins.operand) : null;
          env.set(ins.dest, (ins.operator === '!' && typeof ov === 'boolean') ? !ov : null);
        } else if (OP.COPY && ins.op === OP.COPY) {
          env.set(ins.dest, env.has(ins.src) ? env.get(ins.src) : null);
        } else {
          return false;
        }
      }
      const term = blk.terminator;
      if (!term) return false;
      if (term.op === OP.RETURN) {
        return term.value != null && env.get(term.value) === true;
      }
      if (term.op === OP.JUMP) {
        prevBid = curBid;
        curBid = term.target;
      } else if (term.op === OP.BRANCH) {
        const cv = env.get(term.cond);
        if (typeof cv !== 'boolean') return false;
        prevBid = curBid;
        curBid = cv ? term.trueTarget : term.falseTarget;
      } else {
        return false;
      }
    }
    return false;
  };
  if (!evalMode(false)) {
    fn._strictEqKind = null;
    return null;
  }
  fn._strictEqKind = evalMode(true) ? 'sameValueZero' : 'strict';
  return fn._strictEqKind;
}

function valueCannotBeNaN(v) {
  if (!v || v.kind === D.V.BOTTOM || v.kind === D.V.TOP) return false;
  const vars = D.disjunctVariants(v);
  if (vars.length === 0) return false;
  for (let i = 0; i < vars.length; i++) {
    const vv = vars[i];
    if (!vv || vv.kind === D.V.BOTTOM) continue;
    if (vv.kind === D.V.TOP) return false;
    if (vv.kind === D.V.CONCRETE) {
      if (typeof vv.value === 'number' && Number.isNaN(vv.value)) return false;
      continue;
    }
    if (vv.kind === D.V.ONE_OF) {
      if (!Array.isArray(vv.values) || vv.values.some(x => typeof x === 'number' && Number.isNaN(x))) return false;
      continue;
    }
    if (vv.kind === D.V.INTERVAL || vv.kind === D.V.STR_PATTERN ||
        vv.kind === D.V.OBJECT || vv.kind === D.V.CLOSURE ||
        vv.kind === D.V.BOUND_METHOD || vv.kind === D.V.KEY_LIST) {
      continue;
    }
    if (vv.kind === D.V.OPAQUE) {
      if (vv.typeNames && vv.typeNames.size > 0) {
        for (const tn of vv.typeNames) {
          if (!tn || tn === 'Number' || tn === 'number') return false;
        }
        continue;
      }
      if (vv.typeName && vv.typeName !== 'Number' && vv.typeName !== 'number') continue;
      if (vv.objectOrNull || vv.boundCall || vv.strPattern) continue;
    }
    return false;
  }
  return true;
}

function applySpecialStableInequality(state, defs, r1, r2, sameValueZero) {
  if (!state || !state.dynIdx || r1 == null || r2 == null) return state;
  const rctx = (defs && defs._ctx) || null;
  const nonNaN = sameValueZero || valueCannotBeNaN(D.getReg(state, r1)) || valueCannotBeNaN(D.getReg(state, r2));
  if (!nonNaN) return state;
  if (D.areSameValueRegs(rctx, state, r1, r2)) {
    return D.refineReg(state, r1, D.bottom());
  }
  const hits = D.findSpecialStableDynKeys(state, r1, r2, rctx);
  if (!hits || hits.length === 0) return state;
  for (let i = 0; i < hits.length; i++) {
    const h = hits[i];
    const exclProps = [];
    const facts = [];
    if (h.protoStable) { exclProps.push('__proto__'); facts.push('!__proto__'); }
    if (h.ctorStable) { exclProps.push('constructor'); facts.push('!constructor'); }
    if (h.stableProps && h.stableProps.length > 0) {
      for (let pi = 0; pi < h.stableProps.length; pi++) {
        exclProps.push(h.stableProps[pi]);
        facts.push('!' + h.stableProps[pi]);
      }
    }
    if (exclProps.length > 0) {
      const exclSet = new Set(exclProps);
      const curKey = D.getReg(state, h.keyReg);
      if (curKey && curKey.kind !== D.V.BOTTOM) {
        const dropExcludedAtom = (kv) => {
          if (!kv || kv.kind === D.V.BOTTOM) return kv;
          if (kv.kind === D.V.CONCRETE) {
            if (typeof kv.value !== 'symbol' &&
                (kv.value === null || (typeof kv.value !== 'object' && typeof kv.value !== 'function')) &&
                exclSet.has(String(kv.value))) {
              return D.bottom();
            }
            return kv;
          }
          if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values) && kv.values.length > 0) {
            const rem = kv.values.filter(x =>
              typeof x === 'symbol' || (x !== null && (typeof x === 'object' || typeof x === 'function')) ||
              !exclSet.has(String(x)));
            if (rem.length === 0) return D.bottom();
            if (rem.length === kv.values.length) return kv;
            const base = rem.length === 1
              ? D.concrete(rem[0], rem[0] === null ? 'null' : typeof rem[0], kv.provenance, kv.labels)
              : D.oneOf(rem, kv.typeName, kv.provenance, kv.labels);
            return D.preserveValueMeta ? D.preserveValueMeta(kv, base) : base;
          }
          return kv;
        };
        const nextKey = curKey.kind === D.V.DISJUNCT
          ? D.disjunctMap(curKey, dropExcludedAtom)
          : dropExcludedAtom(curKey);
        if (nextKey !== curKey) {
          state = D.refineReg(state, h.keyReg, nextKey);
          state = refineClosureCellIfRead(state, defs, h.keyReg, nextKey);
          if (!nextKey || nextKey.kind === D.V.BOTTOM) return state;
        }
      }
      state = addGuardFacts(state, defs, h.keyReg, D.freezeSet(facts));
    }
  }
  return state;
}

function isGetIndexUnmutatedInCurBlock(defs, d) {
  const blks = defs._refineBlocks;
  const bid = defs._refineCurBlockId;
  if (!blks || !bid) return false;
  const blk = blks.get(bid);
  if (!blk || !Array.isArray(blk.instructions)) return false;
  const ins = blk.instructions;
  for (let i = ins.length - 1; i >= 0; i--) {
    const it = ins[i];
    if (it === d) return true;
    if (!it) continue;
    const op = it.op;
    if (op === OP.CONST || op === OP.FUNC || op === OP.PHI ||
        op === OP.GET_THIS || op === OP.GET_ARGS || op === OP.OPAQUE) {
      continue;
    }
    if (op === OP.UN_OP && (it.operator === '!' || it.operator === 'typeof' || it.operator === 'void')) {
      continue;
    }
    if (op === OP.BIN_OP && (it.operator === '===' || it.operator === '!==')) {
      continue;
    }
    return false;
  }
  return false;
}

function refineIndexKeyByCellValues(state, defs, d, objVal, keyVal, refinedVal, rctx) {
  if (!objVal || objVal.kind !== D.V.OBJECT || !objVal.objId || !state.heap) return state;
  if (!keyVal || (keyVal.kind !== D.V.ONE_OF && keyVal.kind !== D.V.DISJUNCT &&
      keyVal.kind !== D.V.OPAQUE && keyVal.kind !== D.V.STR_PATTERN)) {
    return state;
  }
  if (!refinedVal || refinedVal.kind === D.V.BOTTOM) return state;
  const rawCell = D.overlayGetRaw(state.heap, objVal.objId);
  if (!rawCell || rawCell.isDomCell || rawCell.isSummary || rawCell.elemVal ||
      (rawCell.kind !== 'Object' && rawCell.kind !== 'object' && rawCell.kind !== 'Array')) {
    return state;
  }
  if (D.cellMeta(rawCell, 'widened') || D.cellMeta(rawCell, 'summary') ||
      D.cellMeta(rawCell, 'hasAccessor') ||
      D.cellMeta(rawCell, 'any') || D.cellMeta(rawCell, 'opaqueSource')) {
    return state;
  }
  const cw = D.cellMeta(rawCell, 'computedWrite');
  const cwKey = cw ? D.cellMeta(rawCell, 'computedWriteKey') : null;
  if (cw && (!cwKey || cwKey.kind === D.V.BOTTOM)) return state;
  let unmutated = isGetIndexUnmutatedInCurBlock(defs, d);
  if (!unmutated && state.dynIdx) {
    const meta = D.dynIdxKeyAndMeta(
      rctx, state, objVal, keyVal,
      resolveDynRef(state, defs, d.object),
      resolveDynRef(state, defs, d.key),
      false, null
    );
    const prevDyn = meta && Object.prototype.hasOwnProperty.call(state.dynIdx, meta.dynKey)
      ? state.dynIdx[meta.dynKey]
      : null;
    if (prevDyn && !prevDyn.partial && prevDyn.cells && prevDyn.cells[objVal.objId] === rawCell) {
      unmutated = true;
    }
  }
  if (!unmutated) return state;
  const refTruth = D.truthiness(refinedVal);
  const refIsUndef = refinedVal.kind === D.V.CONCRETE && refinedVal.value === undefined;
  const refIsConcrete = refinedVal.kind === D.V.CONCRETE;
  const refCanUndef = canValBeUndefined(refinedVal);
  const refIsNaN = refIsConcrete && typeof refinedVal.value === 'number' && Number.isNaN(refinedVal.value);
  if (refTruth === null && !refIsConcrete && refCanUndef) return state;
  const cell = D.overlayGet(state.heap, objVal.objId);
  if (!cell) return state;
  const fields = cell.fields;
  const maybeAbs = cell.maybeAbsentFields;
  const getters = cell.getters;
  const setters = cell.setters;
  const closedNullProto = !!(cell.nullProto && !cell.protoUnknown);
  const isArrayCell = rawCell.kind === 'Array';
  const cwUntouchedProp = (pk) => !cw || D.keyValueExcludesProp(cwKey, pk);
  const candCompatible = (rawK) => {
    if (typeof rawK !== 'string' && typeof rawK !== 'number') return true;
    const pk = String(rawK);
    if (isArrayCell && pk === 'length') return true;
    if (getters && Object.prototype.hasOwnProperty.call(getters, pk)) return true;
    if (!cwUntouchedProp(pk)) return true;
    if (fields && Object.prototype.hasOwnProperty.call(fields, pk)) {
      if (maybeAbs && maybeAbs.has(pk)) return true;
      const fv = fields[pk];
      if (!fv || fv.kind === D.V.BOTTOM) return true;
      const fTruth = D.truthiness(fv);
      if ((refTruth === true && fTruth === false) || (refTruth === false && fTruth === true)) {
        return false;
      }
      if (refIsUndef && !canValBeUndefined(fv)) return false;
      if (refIsConcrete && fv.kind === D.V.CONCRETE && !refIsNaN &&
          !(typeof fv.value === 'number' && Number.isNaN(fv.value)) &&
          refinedVal.value !== fv.value) {
        return false;
      }
      return true;
    }
    if (closedNullProto && !(setters && Object.prototype.hasOwnProperty.call(setters, pk))) {
      // Absent own key on a closed null-prototype object always evaluates to `undefined`.
      if (refTruth === true || !refCanUndef) return false;
    }
    return true;
  };
  const filterKeyAtom = (kv) => {
    if (!kv || kv.kind === D.V.BOTTOM) return kv;
    if (kv.kind === D.V.CONCRETE) {
      return candCompatible(kv.value) ? kv : D.bottom();
    }
    if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values) && kv.values.length > 0) {
      const rem = [];
      for (let i = 0; i < kv.values.length; i++) {
        if (candCompatible(kv.values[i])) rem.push(kv.values[i]);
      }
      if (rem.length === kv.values.length) return kv;
      if (rem.length === 0) return D.bottom();
      const base = rem.length === 1
        ? D.concrete(rem[0], rem[0] === null ? 'null' : typeof rem[0], kv.provenance, kv.labels)
        : D.oneOf(rem, kv.typeName, kv.provenance, kv.labels);
      return D.preserveValueMeta ? D.preserveValueMeta(kv, base) : base;
    }
    // ECMA-262 §7.1.19: a guaranteed string key has deterministic, side-effect-free
    // ToPropertyKey, so every definitely-present own data property whose value is
    // incompatible with `refinedVal` is provably not equal to `kv` (`!str:<pk>`).
    const isDefStr = kv.kind === D.V.STR_PATTERN ||
      (kv.kind === D.V.OPAQUE &&
        (kv.typeName === 'String' || kv.typeName === 'string') &&
        !(kv.typeNames && kv.typeNames.size > 1));
    if (isDefStr && fields) {
      let excl = null;
      for (const pk in fields) {
        if (isArrayCell && pk === 'length') continue;
        if (maybeAbs && maybeAbs.has(pk)) continue;
        if (getters && Object.prototype.hasOwnProperty.call(getters, pk)) continue;
        if (!cwUntouchedProp(pk)) continue;
        if (D.keyValueExcludesProp(kv, pk)) continue;
        if (!candCompatible(pk)) {
          if (!excl) excl = [];
          excl.push('!str:' + pk);
        }
      }
      if (excl && excl.length > 0) {
        const nextSan = TF.unionFacts(D.freezeSet(excl), kv.sanitizedFor);
        return D.withSanitizedFor(kv, nextSan);
      }
    }
    return kv;
  };
  const nextKey = keyVal.kind === D.V.DISJUNCT
    ? D.disjunctMap(keyVal, filterKeyAtom)
    : filterKeyAtom(keyVal);
  if (nextKey === keyVal) return state;
  state = D.refineReg(state, d.key, nextKey);
  if (nextKey && nextKey.kind !== D.V.BOTTOM && d.key !== d.dest) {
    state = refineClosureCellIfRead(state, defs, d.key, nextKey);
  }
  return state;
}

function heapObjVariantPropStatus(st, v, prop) {
  if (!v || v.kind !== D.V.OBJECT || !v.objId || !st || !st.heap || typeof prop !== 'string') return null;
  const cell = D.overlayGetField(st.heap, v.objId, prop);
  if (cell) D.noteAuxMetaRead(st.heap, v.objId, D.AUX_META_ARRAY_ANY);
  if (!cell || cell.kind === 'Proxy' || cell.kind === 'ClosureCell') return null;
  if (D.cellMeta(cell, 'any') || D.cellMeta(cell, 'widened') ||
      D.cellMeta(cell, 'computedWrite') || D.cellMeta(cell, 'opaqueSource') ||
      D.cellMeta(cell, 'hasAccessor') || D.cellMeta(cell, 'hasDeletedProp') ||
      cell.copiedFrom || cell.cwCopiedFrom ||
      (cell.deleted && cell.deleted.has(prop)) ||
      (cell.getters && Object.keys(cell.getters).length > 0)) {
    return null;
  }
  const isPlainOrArgs = cell.kind === 'Object' || cell.kind === 'object' || cell.kind === 'Arguments';
  const isArr = cell.kind === 'Array';
  if (!isPlainOrArgs && !isArr) return null;
  if (cell.fields && Object.prototype.hasOwnProperty.call(cell.fields, prop)) {
    if (cell.maybeAbsentFields && cell.maybeAbsentFields.has(prop)) return null;
    return { kind: 'exact', value: cell.fields[prop] };
  }
  if (cell.protoUnknown) return null;
  if (cell.kind === 'Arguments' && (prop === 'callee' || prop === 'length' || /^\d+$/.test(prop))) return null;
  if (isArr && (prop === 'length' || /^\d+$/.test(prop))) return null;
  if (isArr && ARRAY_PROTO_TRUTHY_KEYS.has(prop) && !cell.nullProto) {
    const pIds = D.cellProtoIds(cell);
    const usesStdArrProto = pIds.length === 0 || (pIds.length === 1 && pIds[0] === 'builtin:Array.prototype');
    if (usesStdArrProto) {
      const ap = D.overlayGet(st.heap, 'builtin:Array.prototype');
      const apClean = !ap || !(
        D.cellMeta(ap, 'any') || D.cellMeta(ap, 'widened') ||
        D.cellMeta(ap, 'computedWrite') || D.cellMeta(ap, 'opaqueSource') ||
        D.cellMeta(ap, 'hasAccessor') || D.cellMeta(ap, 'hasDeletedProp') ||
        ap.copiedFrom || ap.cwCopiedFrom || (ap.deleted && ap.deleted.has(prop)) ||
        (ap.getters && Object.keys(ap.getters).length > 0) ||
        (ap.fields && Object.prototype.hasOwnProperty.call(ap.fields, prop)) ||
        ap.protoUnknown || ap.protos || ap.proto !== undefined
      );
      if (apClean) return { kind: 'truthy' };
    }
    return null;
  }
  if (isPlainOrArgs) {
    const seen = new Set([v.objId]);
    const queue = D.cellProtoIds(cell).slice();
    if (queue.length === 0 && !cell.nullProto) queue.push('builtin:Object.prototype');
    for (let qi = 0; qi < queue.length; qi++) {
      const pid = queue[qi];
      if (pid === null || seen.has(pid)) continue;
      seen.add(pid);
      if (pid === 'builtin:Object.prototype') {
        if (prop === '__proto__' || OBJECT_PROTO_KEY_SET.has(prop)) return null;
        const op = D.overlayGetField(st.heap, pid, prop);
        if (op) {
          D.noteAuxMetaRead(st.heap, pid, D.AUX_META_ARRAY_ANY);
          if (D.cellMeta(op, 'any') || D.cellMeta(op, 'widened') ||
              D.cellMeta(op, 'computedWrite') || D.cellMeta(op, 'opaqueSource') ||
              D.cellMeta(op, 'hasAccessor') || op.copiedFrom || op.cwCopiedFrom ||
              (op.getters && Object.keys(op.getters).length > 0) ||
              (op.fields && Object.prototype.hasOwnProperty.call(op.fields, prop)) ||
              op.protoUnknown || op.protos || (op.proto !== undefined && op.proto !== null)) {
            return null;
          }
        }
        continue;
      }
      if (typeof pid === 'string' && pid.startsWith('builtin:')) return null;
      const pc = D.overlayGetField(st.heap, pid, prop);
      if (pc) D.noteAuxMetaRead(st.heap, pid, D.AUX_META_ARRAY_ANY);
      if (!pc || pc.kind === 'Proxy' || pc.protoUnknown || pc.copiedFrom || pc.cwCopiedFrom ||
          D.cellMeta(pc, 'any') || D.cellMeta(pc, 'widened') ||
          D.cellMeta(pc, 'computedWrite') || D.cellMeta(pc, 'opaqueSource') ||
          D.cellMeta(pc, 'hasAccessor') || (pc.getters && Object.keys(pc.getters).length > 0) ||
          (pc.fields && Object.prototype.hasOwnProperty.call(pc.fields, prop))) {
        return null;
      }
      const subIds = D.cellProtoIds(pc);
      if (subIds.length > 0) {
        for (let si = 0; si < subIds.length; si++) queue.push(subIds[si]);
      } else if (!pc.nullProto) {
        queue.push('builtin:Object.prototype');
      }
    }
    return { kind: 'absent' };
  }
  return null;
}

function refineReceiverPropFallback(st, rctx, objReg, recvVal, prop, val, opaqueOnly) {
  if (!recvVal || !rctx) return st;
  if (recvVal.kind === D.V.OPAQUE || (!opaqueOnly && recvVal.kind === D.V.OBJECT)) {
    const nextRecv = attachRefinedProp(st, rctx, recvVal, prop, val);
    return nextRecv !== recvVal ? D.refineReg(st, objReg, nextRecv) : st;
  }
  if (recvVal.kind === D.V.DISJUNCT && Array.isArray(recvVal.variants) && recvVal.variants.length > 0) {
    let changed = false;
    const valTruth = D.truthiness(val);
    const valCanUndef = canValBeUndefined(val);
    const nextVars = [];
    for (let vi = 0; vi < recvVal.variants.length; vi++) {
      const vv = recvVal.variants[vi];
      if (!opaqueOnly && vv && vv.kind === D.V.OBJECT) {
        const pStat = heapObjVariantPropStatus(st, vv, prop);
        if (pStat) {
          if (pStat.kind === 'absent' && (valTruth === true || !valCanUndef)) {
            changed = true;
            continue;
          }
          if (pStat.kind === 'truthy' && valTruth === false) {
            changed = true;
            continue;
          }
          if (pStat.kind === 'exact' && pStat.value) {
            const fTruth = D.truthiness(pStat.value);
            if ((valTruth === true && fTruth === false) || (valTruth === false && fTruth === true)) {
              changed = true;
              continue;
            }
            if (val && val.kind === D.V.CONCRETE && pStat.value.kind === D.V.CONCRETE &&
                !(typeof val.value === 'number' && Number.isNaN(val.value)) &&
                !(typeof pStat.value.value === 'number' && Number.isNaN(pStat.value.value)) &&
                val.value !== pStat.value.value) {
              changed = true;
              continue;
            }
            if (isRefinedPropRedundant(pStat.value, val, rctx.typeDB)) {
              nextVars.push(vv);
              continue;
            }
          }
        }
      }
      const nv = (vv && (vv.kind === D.V.OPAQUE || (!opaqueOnly && vv.kind === D.V.OBJECT)))
        ? attachRefinedProp(st, rctx, vv, prop, val)
        : vv;
      if (nv !== vv) changed = true;
      nextVars.push(nv);
    }
    if (changed && nextVars.length > 0) {
      return D.refineReg(st, objReg, D.joinMany(nextVars, rctx.typeDB));
    }
  }
  return st;
}

function getBlockTailCcWriteRegs(defs, blks, bid) {
  let cache = defs._tailCcWriteRegs;
  if (!cache) {
    cache = new Map();
    defs._tailCcWriteRegs = cache;
  }
  const hit = cache.get(bid);
  if (hit !== undefined) return hit;
  const blk = blks.get(bid);
  let regs = null;
  if (blk && Array.isArray(blk.instructions) && blk.instructions.length > 0) {
    const insList = blk.instructions;
    for (let i = insList.length - 1; i >= 0; i--) {
      const ins = insList[i];
      if (!ins) continue;
      if (ins.op === OP.CALL || ins.op === OP.CONSTRUCT || ins.op === OP.AWAIT ||
          ins.op === OP.YIELD || ins.op === OP.EVAL || ins.op === OP.SET_INDEX ||
          ins.op === OP.GET_INDEX || ins.op === OP.DELETE_PROP) {
        break;
      }
      if (ins.op === OP.SET_PROP) {
        if (ins.propName === 'v' && ins.object != null) {
          if (ins.value != null) {
            if (!regs) regs = new Set();
            regs.add(ins.value);
          }
          continue;
        }
        break;
      }
    }
  }
  cache.set(bid, regs);
  return regs;
}

function refineClosureCellWrittenFromReg(defs, st, r, refinedVal) {
  const blks = defs._refineBlocks;
  const bid = defs._refineCurBlockId;
  if (!blks || !bid || !st || !st.heap) return st;
  const tailRegs = getBlockTailCcWriteRegs(defs, blks, bid);
  if (!tailRegs || !tailRegs.has(r)) return st;
  const blk = blks.get(bid);
  if (!blk || !Array.isArray(blk.instructions) || blk.instructions.length === 0) return st;
  const overwrittenCc = new Set();
  let out = st;
  for (let i = blk.instructions.length - 1; i >= 0; i--) {
    const ins = blk.instructions[i];
    if (!ins) continue;
    if (ins.op === OP.CALL || ins.op === OP.CONSTRUCT || ins.op === OP.AWAIT ||
        ins.op === OP.YIELD || ins.op === OP.EVAL || ins.op === OP.SET_INDEX ||
        ins.op === OP.GET_INDEX || ins.op === OP.DELETE_PROP) {
      break;
    }
    if (ins.op === OP.GET_PROP) {
      const gv = ins.object != null ? D.getReg(out, ins.object) : null;
      const gc = (gv && gv.kind === D.V.OBJECT && gv.objId && out.heap)
        ? D.overlayGetStruct(out.heap, gv.objId)
        : null;
      const pureRead = !!(
        (gc && gc.kind === 'ClosureCell' && ins.propName === 'v') ||
        (gc && gc.kind === 'Array' && ins.propName === 'length' && !D.cellMeta(gc, 'hasAccessor')) ||
        (gv && gv.kind === D.V.CONCRETE && typeof gv.value === 'string' && ins.propName === 'length')
      );
      if (!pureRead) break;
      continue;
    }
    if (ins.op === OP.SET_PROP) {
      if (ins.propName === 'v' && ins.object != null) {
        if (ins.value === r && !overwrittenCc.has(ins.object)) {
          const ccVal = D.getReg(out, ins.object);
          if (ccVal && ccVal.kind === D.V.OBJECT && ccVal.objId && out.heap) {
            const cell = D.overlayGetField(out.heap, ccVal.objId, 'v');
            if (cell && cell.kind === 'ClosureCell' && cell.fields) {
              D.noteAuxMetaRead(out.heap, ccVal.objId, D.AUX_META_IS_SUMMARY);
              if (!cell.isSummary) {
                const curV = cell.fields.v;
                if (!curV || !D.leq(curV, refinedVal)) {
                  const nf = Object.assign(Object.create(null), cell.fields);
                  nf.v = refinedVal;
                  const nextCell = Object.freeze(Object.assign({}, cell, { fields: Object.freeze(nf) }));
                  out = D.withHeap(out, D.overlaySet(out.heap, ccVal.objId, nextCell));
                }
              }
            }
          }
        }
        overwrittenCc.add(ins.object);
        continue;
      }
      break;
    }
  }
  return out;
}

function refineClosureCellIfRead(state, defs, reg, refinedVal) {
  if (!state || !defs) return state;
  const d = defs.get(reg);
  if (!d) return state;
  if (refinedVal && refinedVal.kind === D.V.BOTTOM) return state;
  if (d.op === OP.GET_THIS && !d.isNewTarget) {
    // ECMA-262 §13.2.2: `this` is immutable within a function activation, so
    // any branch refinement on a `GetThis` register holds for every later `this`
    // reference on this path.
    const curThis = D.getReg(state, '__this__');
    if (curThis && curThis.kind !== D.V.BOTTOM) {
      const rctx = defs._ctx || null;
      const db = rctx && rctx.typeDB;
      if (refinedVal !== curThis && !D.leq(curThis, refinedVal, db)) {
        let isNarrowing = D.leq(refinedVal, curThis, db);
        if (!isNarrowing) {
          const rVars = D.disjunctVariants(refinedVal);
          isNarrowing = rVars.length > 0 && rVars.every((vv) => {
            if (!vv || vv.kind === D.V.BOTTOM) return true;
            if (D.leq(vv, curThis, db)) return true;
            if (vv.kind === D.V.OPAQUE && !vv.domCell &&
                (vv.typeName === 'Object' || vv.typeName === 'Function') &&
                (!vv.typeNames || [...vv.typeNames].every(tn => tn === 'Object' || tn === 'Function'))) {
              const untyped = Object.assign({}, vv, { typeName: null });
              delete untyped.typeNames;
              return D.leq(untyped, curThis, db);
            }
            return false;
          });
        }
        if (isNarrowing) {
          return D.refineReg(state, '__this__', refinedVal);
        }
      }
    }
    return state;
  }
  if (d.op === OP.PHI && Array.isArray(d.incoming) && d.incoming.length > 0) {
    const rctx = defs._ctx || null;
    let srcReg = null;
    const fb = state._fromBlock || defs._refineFromBlock || null;
    if (fb && fb !== '__backedge__') {
      let inCurBlock = !defs._refineBlocks || defs._refineCurBlockId == null;
      if (!inCurBlock) {
        if (defs._phiBlockByDest) {
          inCurBlock = defs._phiBlockByDest.get(d.dest) === defs._refineCurBlockId;
        } else {
          const cb = defs._refineBlocks.get(defs._refineCurBlockId);
          if (cb && cb.instructions) {
            for (let i = 0; i < cb.instructions.length; i++) {
              const ins = cb.instructions[i];
              if (ins === d) { inCurBlock = true; break; }
              if (ins.op !== OP.PHI) break;
            }
          }
        }
      }
      if (inCurBlock) {
        let matchCount = 0;
        for (let i = 0; i < d.incoming.length; i++) {
          const inc = d.incoming[i];
          if (inc && inc.pred === fb && inc.value != null) {
            srcReg = inc.value;
            matchCount++;
          }
        }
        if (matchCount !== 1) srcReg = null;
      }
    }
    if (srcReg == null) {
      let matchCount = 0;
      for (let i = 0; i < d.incoming.length; i++) {
        const inc = d.incoming[i];
        if (inc && inc.value != null &&
            (D.areSameValueRegs(rctx, state, reg, inc.value) ||
             (state.dynIdx && D.findSpecialStableDynKeys(state, reg, inc.value, rctx)))) {
          srcReg = inc.value;
          matchCount++;
        }
      }
      if (matchCount !== 1) srcReg = null;
    }
    if (srcReg != null && srcReg !== reg) {
      const curSrc = D.getReg(state, srcReg);
      if (curSrc && curSrc.kind !== D.V.BOTTOM) {
        if (refinedVal !== curSrc &&
            D.leq(refinedVal, curSrc, rctx && rctx.typeDB) &&
            !D.leq(curSrc, refinedVal, rctx && rctx.typeDB)) {
          const nextS = D.refineReg(state, srcReg, refinedVal);
          return refineClosureCellIfRead(nextS, defs, srcReg, refinedVal);
        }
        if (refinedVal && refinedVal.kind === D.V.CONCRETE && refinedVal.value === undefined &&
            curSrc.kind === D.V.CONCRETE && curSrc.value === undefined) {
          const srcDef = defs.get(srcReg);
          if (srcDef && (srcDef.op === OP.CALL || srcDef.op === OP.GET_INDEX)) {
            return refineClosureCellIfRead(state, defs, srcReg, refinedVal);
          }
        }
      }
    }
    return state;
  }
  if (d.op === OP.CALL && !(d.spreadIndices && d.spreadIndices.length > 0) &&
      d.callee != null && Array.isArray(d.args) && d.args.length > 0) {
    const rctx = defs._ctx || null;
    const calleeVal = rctx ? D.getReg(state, d.callee) : null;
    if (calleeVal && calleeVal.kind !== D.V.BOTTOM) {
      const cvars = D.disjunctVariants(calleeVal);
      let sharedPi = -2;
      for (let ci = 0; ci < cvars.length; ci++) {
        const cv = cvars[ci];
        if (!cv) { sharedPi = -1; break; }
        if (cv.kind === D.V.OPAQUE && cv.typeName === 'GlobalObjectCtor' &&
            !(cv.typeNames && cv.typeNames.size > 1) && d.args.length >= 1) {
          // ECMA-262 §20.1.1.1: Object(v) returns v unchanged whenever Type(v) is Object.
          const a0 = d.args[0] != null ? D.getReg(state, d.args[0]) : null;
          const allObj = !!(a0 && a0.kind !== D.V.BOTTOM && D.disjunctVariants(a0).every(av =>
            av && (av.kind === D.V.OBJECT || av.kind === D.V.CLOSURE || av.kind === D.V.BOUND_METHOD ||
              (av.kind === D.V.OPAQUE && !av.objectOrNull && (av.typeName === 'Object' || av.typeName === 'Array' ||
                av.typeName === 'Function' || (typeof av.typeName === 'string' && av.typeName.startsWith('Global')))))
          ));
          if (allObj) {
            if (sharedPi === -2) sharedPi = 0;
            else if (sharedPi !== 0) { sharedPi = -1; break; }
            continue;
          }
        }
        if (cv.kind !== D.V.CLOSURE || cv.functionId == null) { sharedPi = -1; break; }
        const cfn = lookupModuleFn(rctx, cv.functionId);
        const pi = fnReturnsParamIndex(cfn);
        if (pi < 0) { sharedPi = -1; break; }
        if (sharedPi === -2) sharedPi = pi;
        else if (sharedPi !== pi) { sharedPi = -1; break; }
      }
      if (sharedPi >= 0 && sharedPi < d.args.length) {
        const argReg = d.args[sharedPi];
        if (argReg != null && argReg !== reg) {
          const curArg = D.getReg(state, argReg);
          if (curArg && curArg.kind !== D.V.BOTTOM) {
            if (refinedVal !== curArg &&
                D.leq(refinedVal, curArg, rctx && rctx.typeDB) &&
                !D.leq(curArg, refinedVal, rctx && rctx.typeDB)) {
              let nextS = D.refineReg(state, argReg, refinedVal);
              return refineClosureCellIfRead(nextS, defs, argReg, refinedVal);
            }
            if (refinedVal && refinedVal.kind === D.V.CONCRETE && refinedVal.value === undefined &&
                curArg.kind === D.V.CONCRETE && curArg.value === undefined) {
              const argDef = defs.get(argReg);
              if (argDef && argDef.op === OP.GET_INDEX) {
                return refineClosureCellIfRead(state, defs, argReg, refinedVal);
              }
            }
          }
        }
      }
    }
    let outState = state;
    if (outState.dynIdx && reg != null) {
      const di = outState.dynIdx;
      const matches = [];
      for (const dk in di) {
        const e = di[dk];
        if (!e || (e.partial && !e.specialOnly)) continue;
        if ((!e.partial && e.aliasReg === reg) || (e.sameValRegs && e.sameValRegs.indexOf(reg) !== -1)) {
          matches.push(dk);
        }
      }
      for (let mi = 0; mi < matches.length; mi++) {
        const dk = matches[mi];
        const curE = outState.dynIdx && outState.dynIdx[dk];
        if (!curE) continue;
        if (rctx && rctx.walk && rctx.walk.entryDynIdxKeys && rctx.walk.entryDynIdxKeys.has(dk)) {
          if (!rctx.walk.entryDynIdxHitKeys) rctx.walk.entryDynIdxHitKeys = new Set();
          rctx.walk.entryDynIdxHitKeys.add(dk);
        }
        const sep = dk.indexOf('\0');
        if (sep !== -1) {
          const objPart = dk.slice(0, sep);
          const keyPart = dk.slice(sep + 1);
          if (objPart.startsWith('r:') && keyPart.startsWith('r:')) {
            const objReg = objPart.slice(2);
            const keyReg = keyPart.slice(2);
            if (refinedVal && refinedVal.kind === D.V.CONCRETE && refinedVal.value === undefined) {
              outState = refineKeyNotInheritedSpecial(outState, defs, objReg, keyReg, rctx, true);
            } else if (D.truthiness(refinedVal) === false) {
              outState = refineKeyNotInheritedSpecial(outState, defs, objReg, keyReg, rctx, false);
            }
            if (refinedVal && refinedVal.kind !== D.V.BOTTOM) {
              outState = refineKeyByExcludedSpecialRead(outState, defs, objReg, keyReg, refinedVal, rctx);
            }
          }
        }
        const postE = outState.dynIdx && outState.dynIdx[dk];
        if (postE && !postE.partial && !postE.specialOnly && refinedVal && refinedVal.kind !== D.V.BOTTOM &&
            postE.val !== refinedVal && D.leq(refinedVal, postE.val, rctx && rctx.typeDB)) {
          outState = D.setDynIdx(outState, dk, Object.assign({}, postE, { val: refinedVal }));
        }
      }
    }
    return outState;
  }
  if (d.op === OP.GET_INDEX && !d.superProp && d.object != null && d.key != null) {
    const rctx = defs._ctx || null;
    const objVal = D.getReg(state, d.object);
    const keyVal = D.getReg(state, d.key);
    let outState = state;
    if (objVal && keyVal && keyVal.kind === D.V.CONCRETE &&
        (typeof keyVal.value === 'string' || typeof keyVal.value === 'number')) {
      const propKey = String(keyVal.value);
      let updatedOwnCell = false;
      if (objVal.kind === D.V.OBJECT && objVal.objId && outState.heap) {
        const cell = D.overlayGetField(outState.heap, objVal.objId, propKey);
        if (cell && cell.fields &&
            (cell.kind === 'Object' || cell.kind === 'object' || cell.kind === 'Array') &&
            Object.prototype.hasOwnProperty.call(cell.fields, propKey) &&
            !(cell.maybeAbsentFields && cell.maybeAbsentFields.has(propKey)) &&
            !(cell.getters && Object.prototype.hasOwnProperty.call(cell.getters, propKey)) &&
            !D.cellMeta(cell, 'widened') && !D.cellMeta(cell, 'summary')) {
          if (!isRefinedPropRedundant(cell.fields[propKey], refinedVal, rctx && rctx.typeDB)) {
            const nf = Object.assign(Object.create(null), cell.fields);
            nf[propKey] = refinedVal;
            const nextCell = Object.freeze(Object.assign({}, cell, { fields: Object.freeze(nf) }));
            outState = D.deriveState(outState, {
              heap: D.overlaySet(outState.heap, objVal.objId, nextCell),
              denseRel: outState.denseRel,
            });
          }
          updatedOwnCell = true;
        }
      }
      if (!updatedOwnCell) {
        outState = refineReceiverPropFallback(outState, rctx, d.object, objVal, propKey, refinedVal, true);
      }
    }
    if (refinedVal && refinedVal.kind === D.V.CONCRETE && refinedVal.value === undefined) {
      outState = refineKeyNotInheritedSpecial(outState, defs, d.object, d.key, rctx, true);
    } else if (D.truthiness(refinedVal) === false) {
      outState = refineKeyNotInheritedSpecial(outState, defs, d.object, d.key, rctx, false);
    }
    if (refinedVal && refinedVal.kind !== D.V.BOTTOM) {
      outState = refineKeyByExcludedSpecialRead(outState, defs, d.object, d.key, refinedVal, rctx);
      outState = refineIndexKeyByCellValues(outState, defs, d, objVal, D.getReg(outState, d.key), refinedVal, rctx);
      const afterKey = D.getReg(outState, d.key);
      if (afterKey && afterKey.kind === D.V.BOTTOM) return outState;
    }
    const meta = D.dynIdxKeyAndMeta(
      rctx, outState, D.getReg(outState, d.object) || objVal, D.getReg(outState, d.key),
      resolveDynRef(outState, defs, d.object),
      resolveDynRef(outState, defs, d.key),
      false, null
    );
    if (meta) {
      const prevDyn = (outState.dynIdx && Object.prototype.hasOwnProperty.call(outState.dynIdx, meta.dynKey))
        ? outState.dynIdx[meta.dynKey]
        : null;
      if (prevDyn && rctx && rctx.walk && rctx.walk.entryDynIdxKeys && rctx.walk.entryDynIdxKeys.has(meta.dynKey)) {
        if (!rctx.walk.entryDynIdxHitKeys) rctx.walk.entryDynIdxHitKeys = new Set();
        rctx.walk.entryDynIdxHitKeys.add(meta.dynKey);
      }
      const aliasReg = (prevDyn && prevDyn.aliasReg && !meta.partial) ? prevDyn.aliasReg : null;
      const prevSame = (!meta.partial && prevDyn && prevDyn.sameValRegs) ? prevDyn.sameValRegs : null;
      const sameValRegs = (!meta.partial && reg != null && reg !== d.object && reg !== d.key)
        ? (prevSame ? (prevSame.indexOf(reg) === -1 ? prevSame.concat([reg]) : prevSame) : [reg])
        : prevSame;
      let nextVal = refinedVal;
      let nextRegs = meta.regs;
      if (aliasReg) {
        const curAliasVal = D.getReg(outState, aliasReg);
        if (curAliasVal && curAliasVal.sanitizedFor && curAliasVal.sanitizedFor.size > 0 &&
            nextVal && nextVal.labels && nextVal.labels.size > 0) {
          const merged = nextVal.sanitizedFor && nextVal.sanitizedFor.size > 0
            ? D.freezeSet([...nextVal.sanitizedFor, ...curAliasVal.sanitizedFor])
            : curAliasVal.sanitizedFor;
          nextVal = D.withSanitizedFor(nextVal, merged);
        }
        outState = D.refineReg(outState, aliasReg, nextVal);
        if (nextRegs.indexOf(aliasReg) === -1) nextRegs = nextRegs.concat([aliasReg]);
      }
      outState = D.setDynIdx(outState, meta.dynKey, {
        val: nextVal,
        objIds: meta.objIds,
        coveredObjIds: meta.coveredObjIds,
        partial: meta.partial,
        regs: nextRegs,
        cells: meta.cells,
        aliasReg,
        sameValRegs,
      });
    }
    return outState;
  }
  if (d.op !== OP.GET_PROP || typeof d.propName !== 'string') {
    return refineClosureCellWrittenFromReg(defs, state, reg, refinedVal);
  }
  const recvVal = D.getReg(state, d.object);
  if (!recvVal) return refineClosureCellWrittenFromReg(defs, state, reg, refinedVal);
  if (recvVal.kind === D.V.OBJECT && recvVal.objId && state.heap) {
    const cell = D.overlayGetField(state.heap, recvVal.objId, d.propName);
    if (!cell || !cell.fields) return state;
    const db = defs._ctx && defs._ctx.typeDB;
    if (cell.kind === 'ClosureCell' && d.propName === 'v') {
      if (isRefinedPropRedundant(cell.fields.v, refinedVal, db)) return state;
      const nf = Object.assign(Object.create(null), cell.fields);
      nf.v = refinedVal;
      const nextCell = Object.freeze(Object.assign({}, cell, { fields: Object.freeze(nf) }));
      return D.withHeap(state, D.overlaySet(state.heap, recvVal.objId, nextCell));
    }
    if ((cell.kind === 'Object' || cell.kind === 'object') &&
        Object.prototype.hasOwnProperty.call(cell.fields, d.propName) &&
        !(cell.maybeAbsentFields && cell.maybeAbsentFields.has(d.propName)) &&
        !(cell.getters && Object.prototype.hasOwnProperty.call(cell.getters, d.propName)) &&
        !D.cellMeta(cell, 'widened')) {
      if (isRefinedPropRedundant(cell.fields[d.propName], refinedVal, db)) return state;
      const nf = Object.assign(Object.create(null), cell.fields);
      nf[d.propName] = refinedVal;
      const nextCell = Object.freeze(Object.assign({}, cell, { fields: Object.freeze(nf) }));
      return D.deriveState(state, {
        heap: D.overlaySet(state.heap, recvVal.objId, nextCell),
        denseRel: state.denseRel,
      });
    }
    return refineReceiverPropFallback(state, defs._ctx || null, d.object, recvVal, d.propName, refinedVal);
  }
  return refineReceiverPropFallback(state, defs._ctx || null, d.object, recvVal, d.propName, refinedVal);
}

// The analysed program replaced a builtin method the guard refinements
// rely on — by assigning to the builtin prototype
// (`RegExp.prototype.test = …`) or to the receiver object itself
// (`re.test = …`). The worklist records such writes (it cannot model
// them); a guard call through a tampered method proves nothing.
function builtinMethodTampered(ctx, state, callDef) {
  if (!ctx || !callDef || typeof callDef.methodName !== 'string') return false;
  if (ctx.tamper.methodNames && ctx.tamper.methodNames.has(callDef.methodName)) return true;
  if (ctx.tamper.receivers) {
    const regs = [callDef.thisArg];
    if (callDef.args && callDef.args.length > 0) regs.push(callDef.args[0]);
    for (let i = 0; i < regs.length; i++) {
      const v = regs[i] != null ? D.getReg(state, regs[i]) : null;
      if (v && v.kind === D.V.CONCRETE && v.value && typeof v.value === 'object' &&
          ctx.tamper.receivers.has(v.value)) {
        return true;
      }
    }
  }
  return false;
}

// Record a property write the engine cannot model that replaces a
// builtin method: on a concrete regex value (excluding ECMA-262 §22.2.6 own
// data property `lastIndex`), on a builtin object/prototype (`builtin:*` or
// `Global*`), or on an unmodeled opaque `.prototype` / `.__proto__`.
// Writes onto fresh user constructor prototypes (`O:fn:...:proto`, `O:cls:...:proto`)
// never mutate builtin prototypes and are resolved via heap prototype lookup.
function noteMethodTamper(ctx, state, defs, instr) {
  if (typeof instr.propName !== 'string') return;
  const recv = D.getReg(state, instr.object);
  if (!recv) return;
  const rDef = defs.get(instr.object);
  const isProtoGet = !!(rDef && rDef.op === OP.GET_PROP &&
    (rDef.propName === 'prototype' || rDef.propName === '__proto__'));
  const variants = D.disjunctVariants(recv);
  for (let vi = 0; vi < variants.length; vi++) {
    const v = variants[vi];
    if (!v || v.kind === D.V.BOTTOM) continue;
    if (v.kind === D.V.CONCRETE && v.value && typeof v.value === 'object') {
      if (instr.propName === 'lastIndex' && RX.regexSourceOf(v.value)) {
        const parsed = RX.parseValue(v.value);
        if (!parsed || !parsed.ok || RX.isStateful(parsed.flags)) {
          if (!ctx.tamper.mutatedLastIndexRegexes) ctx.tamper.mutatedLastIndexRegexes = new Set();
          ctx.tamper.mutatedLastIndexRegexes.add(v.value);
        }
        continue;
      }
      if (!ctx.tamper.receivers) ctx.tamper.receivers = new Set();
      if (!ctx.tamper.receivers.has(v.value)) {
        ctx.tamper.receivers.add(v.value);
        ctx.tamper.epoch = (ctx.tamper.epoch || 0) + 1;
      }
      continue;
    }
    const isBuiltinObj = v.kind === D.V.OBJECT && typeof v.objId === 'string' && v.objId.startsWith('builtin:');
    const isOpaqueBuiltinOrProto =
      (v.kind === D.V.OPAQUE && (isProtoGet || (typeof v.typeName === 'string' && v.typeName.startsWith('Global')))) ||
      (v.kind === D.V.TOP && isProtoGet);
    if (isBuiltinObj || isOpaqueBuiltinOrProto) {
      if (!ctx.tamper.methodNames) ctx.tamper.methodNames = new Set();
      if (!ctx.tamper.methodNames.has(instr.propName)) {
        ctx.tamper.methodNames.add(instr.propName);
        ctx.tamper.epoch = (ctx.tamper.epoch || 0) + 1;
      }
    }
  }
}

// True iff a call instruction's callee value is (or may be) a function
// defined by the analysed program. Guard refinements keyed on a builtin
// method's semantics must not fire for such callees.
function calleeIsUserFunction(state, callDef) {
  if (!callDef || callDef.callee == null) return false;
  const cv = D.getReg(state, callDef.callee);
  if (!cv) return false;
  const variants = D.disjunctVariants(cv);
  for (let i = 0; i < variants.length; i++) {
    if (variants[i] && variants[i].kind === D.V.CLOSURE) return true;
  }
  return false;
}

// True iff `v` is known to be a primitive string (so `v.startsWith` /
// `v.match` are String.prototype methods). Strictly iterative.
function isStringReceiver(root) {
  if (!root) return false;
  const stack = [root];
  let sawStr = false;
  while (stack.length > 0) {
    const v = stack.pop();
    if (!v) return false;
    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      let pushedAny = false;
      for (let i = v.variants.length - 1; i >= 0; i--) {
        const vv = v.variants[i];
        if (vv && vv.kind === D.V.CONCRETE && (vv.value === null || vv.value === undefined)) continue;
        stack.push(vv);
        pushedAny = true;
      }
      if (!pushedAny) return false;
      continue;
    }
    const ok = !!(
      (v.kind === D.V.CONCRETE && typeof v.value === 'string') ||
      (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0 &&
        v.values.every(x => typeof x === 'string')) ||
      v.kind === D.V.STR_PATTERN ||
      (v.kind === D.V.OPAQUE && (v.typeName === 'String' || (v.formula && v.formula.stringResult)))
    );
    if (!ok) return false;
    sawStr = true;
  }
  return sawStr;
}

// ECMA-262 §22.1.3.28 (String.prototype.toString), §22.1.3.34
// (String.prototype.valueOf), and §22.1.1.1 (String(s) on a primitive string):
// on a definitely-primitive-string receiver whose builtin has not been tampered
// with, these calls are the exact identity function (`s.toString() === s`), so
// guard refinements proved on the call result hold identically on the inner
// string register. Objects (which may carry stateful custom `toString`/`valueOf`)
// and untyped `Opaque(null)` values never peel.
function peelStringIdentityReg(state, defs, reg) {
  if (!state || !defs || reg == null) return null;
  const ctx = defs._ctx || null;
  const d = defs.get(reg);
  if (!d || d.op !== OP.CALL) return null;
  if (calleeIsUserFunction(state, d) || builtinMethodTampered(ctx, state, d)) return null;
  let innerReg = null;
  let allowNullishStrip = false;
  if ((d.methodName === 'toString' || d.methodName === 'valueOf') &&
      d.thisArg != null && (!d.args || d.args.length === 0)) {
    innerReg = d.thisArg;
    allowNullishStrip = true;
  } else if (d.calleeName === 'String' && d.thisArg == null &&
             d.args && d.args.length === 1) {
    const cv = d.callee != null ? D.getReg(state, d.callee) : null;
    if (!cv || cv.kind !== D.V.OPAQUE || cv.typeName !== 'GlobalStringCtor') return null;
    innerReg = d.args[0];
    allowNullishStrip = false;
  }
  if (innerReg == null) return null;
  const innerVal = D.getReg(state, innerReg);
  if (!innerVal || innerVal.kind === D.V.BOTTOM) return null;
  if (!isStringReceiver(innerVal)) return null;
  if (!allowNullishStrip) {
    const vars = D.disjunctVariants(innerVal);
    if (vars.length === 0) return null;
    for (let i = 0; i < vars.length; i++) {
      const vv = vars[i];
      if (vv && vv.kind === D.V.CONCRETE && (vv.value === null || vv.value === undefined)) return null;
    }
  }
  return innerReg;
}

function getIndexByKeyMap(defs) {
  if (!defs) return null;
  if (defs._getIndexByKey !== undefined) return defs._getIndexByKey;
  let map = null;
  for (const [dest, d] of defs) {
    if (d && d.op === OP.GET_INDEX && !d.superProp && d.key != null) {
      if (!map) map = new Map();
      let arr = map.get(d.key);
      if (!arr) { arr = []; map.set(d.key, arr); }
      arr.push(dest);
    }
  }
  defs._getIndexByKey = map;
  return map;
}

// Retrospectively narrow live `y = t[k]` results when `k` is subsequently
// proven `!== '__proto__'`, `!== 'constructor'`, or `!== 'prototype'`.
// Sound because `implicitProtoKey` is attached ONLY when `k` is a primitive
// key and no own/prototype field or computed write produced that variant, so
// the variant could have arisen at `GET_INDEX(t, k)` iff `ToPropertyKey(k)`
// equaled that special name (independent of any later mutations to `t`).
function refineImplicitProtoKeyReads(state, defs, keyReg, tokens) {
  if (!state || !defs || keyReg == null || !tokens) return state;
  const exProto = tokens.has('!__proto__');
  const exCtor = tokens.has('!constructor');
  const exPrototype = tokens.has('!prototype');
  if (!exProto && !exCtor && !exPrototype) return state;
  const isExcluded = (v) => !!(v && v.implicitProtoKey && (
    (exProto && v.implicitProtoKey === '__proto__') ||
    (exCtor && v.implicitProtoKey === 'constructor') ||
    (exPrototype && v.implicitProtoKey === 'prototype')
  ));
  const pruneVal = (dv) => {
    if (!dv || dv.kind === D.V.BOTTOM) return dv;
    if (dv.kind === D.V.DISJUNCT && Array.isArray(dv.variants)) {
      let dropped = false;
      const kept = [];
      for (let vi = 0; vi < dv.variants.length; vi++) {
        const vv = dv.variants[vi];
        if (isExcluded(vv)) dropped = true;
        else kept.push(vv);
      }
      if (!dropped) return dv;
      return kept.length === 0 ? D.bottom() : (kept.length === 1 ? kept[0] : D.disjunct(kept, dv.provenance));
    }
    return isExcluded(dv) ? D.bottom() : dv;
  };
  const byKey = getIndexByKeyMap(defs);
  const intrDeps = byKey ? byKey.get(keyReg) : null;
  let deps = intrDeps;
  if (state.dynIdx) {
    const rctx = (defs && defs._ctx) || null;
    const wantSuf = '\0r:' + keyReg;
    let extra = null;
    const dynKeysToPrune = [];
    for (const dk in state.dynIdx) {
      if (!dk.endsWith(wantSuf)) continue;
      const e = state.dynIdx[dk];
      if (!e || (e.partial && !e.specialOnly)) continue;
      if (!e.partial && !e.specialOnly && e.val) dynKeysToPrune.push(dk);
      const pushDep = (r) => {
        if (r == null) return;
        if (intrDeps && intrDeps.indexOf(r) !== -1) return;
        if (!extra) extra = [];
        if (extra.indexOf(r) === -1) extra.push(r);
        if (rctx && rctx.walk && rctx.walk.entryDynIdxKeys && rctx.walk.entryDynIdxKeys.has(dk)) {
          if (!rctx.walk.entryDynIdxHitKeys) rctx.walk.entryDynIdxHitKeys = new Set();
          rctx.walk.entryDynIdxHitKeys.add(dk);
        }
      };
      if (!e.partial && e.aliasReg != null) pushDep(e.aliasReg);
      if (e.sameValRegs) {
        for (let si = 0; si < e.sameValRegs.length; si++) pushDep(e.sameValRegs[si]);
      }
    }
    for (let pi = 0; pi < dynKeysToPrune.length; pi++) {
      const dk = dynKeysToPrune[pi];
      const e = state.dynIdx && state.dynIdx[dk];
      if (!e || !e.val) continue;
      const nextEv = pruneVal(e.val);
      if (nextEv !== e.val) {
        state = D.setDynIdx(state, dk, Object.assign({}, e, { val: nextEv }));
      }
    }
    if (extra) deps = intrDeps ? intrDeps.concat(extra) : extra;
  }
  if (!deps || deps.length === 0) return state;
  for (let i = 0; i < deps.length; i++) {
    const depReg = deps[i];
    const dv = D.getReg(state, depReg);
    if (!dv || dv.kind === D.V.BOTTOM) continue;
    const nextDv = pruneVal(dv);
    if (nextDv !== dv) {
      state = D.refineReg(state, depReg, nextDv);
      state = refineClosureCellIfRead(state, defs, depReg, nextDv);
    }
  }
  return state;
}

// Add guard-established fact tokens to the tainted value in `reg` (and
// to the property it was read from, so re-reads inside the guarded
// branch see them), peeling untampered primitive-string identity calls.
function isDefinitePrimitiveString(val) {
  if (!val || val.kind === D.V.BOTTOM) return false;
  const vs = D.disjunctVariants(val);
  if (vs.length === 0) return false;
  for (let i = 0; i < vs.length; i++) {
    const vv = vs[i];
    if (!vv || vv.kind === D.V.BOTTOM) continue;
    if (vv.kind === D.V.CONCRETE && typeof vv.value === 'string') continue;
    if (vv.kind === D.V.STR_PATTERN) continue;
    if (vv.kind === D.V.OPAQUE && vv.typeName === 'String') continue;
    if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.length > 0 &&
        vv.values.every(x => typeof x === 'string')) continue;
    return false;
  }
  return true;
}

// ECMA-262 §22.1.3.7 / §22.1.3.8 / §22.1.3.9: when a primitive string `s` does
// not contain non-empty concrete substring `needle` (`!s.includes(needle)` or
// `s.indexOf(needle) === -1` / `< 0` with no offset arg), neither `s` nor any
// contiguous substring of `s` (via `split`, `slice`, `substring`, `trim`, ...)
// can contain any special key that has `needle` as a substring.
function refineStringNotContains(state, defs, strReg, needleVal) {
  if (strReg == null || !needleVal || needleVal.kind !== D.V.CONCRETE ||
      typeof needleVal.value !== 'string' || needleVal.value.length === 0) {
    return state;
  }
  const strVal = D.getReg(state, strReg);
  if (!isDefinitePrimitiveString(strVal)) return state;
  const needle = needleVal.value;
  let facts = null;
  for (let i = 0; i < SPECIAL_KEY_NAMES.length; i++) {
    const sk = SPECIAL_KEY_NAMES[i];
    if (sk.indexOf(needle) !== -1) {
      if (!facts) facts = new Set();
      facts.add('!sub:' + sk);
      facts.add('!' + sk);
      facts.add('!str:' + sk);
    }
  }
  if (needle.length === 1 && TF.CHAR_TOKENS.indexOf(needle) !== -1) {
    if (!facts) facts = new Set();
    facts.add(TF.charToken(needle));
    // Only close with `T_ATOM` when no tainted variant is already a composite
    // string carrying non-whole-string content tokens from an inner piece.
    const vs = D.disjunctVariants(strVal);
    let anyCompositeTainted = false;
    for (let i = 0; i < vs.length; i++) {
      const vv = vs[i];
      if (vv && vv.labels && vv.labels.size > 0 && vv.sanitizedFor && !vv.sanitizedFor.has(TF.T_ATOM)) {
        anyCompositeTainted = true;
        break;
      }
    }
    if (!anyCompositeTainted) {
      const closed = TF.closeAtom(facts);
      if (closed) facts = closed;
    } else if (needle === '\\') {
      facts.add(TF.T_JS_BS_EVEN);
    }
  }
  if (!facts) return state;
  return addGuardFacts(state, defs, strReg, facts);
}

// ECMA-262 §22.1.3.7 / §22.1.3.8 / §22.1.3.9: when a definite primitive string
// `s` contains non-empty concrete substring `needle` (`s.includes(needle)` or
// `s.indexOf(needle) !== -1` / `>= 0` / `> -1`), `s` cannot equal any special
// prototype key that does not contain `needle` (e.g. `s.indexOf('~') !== -1`
// proves `s !== '__proto__'`, `s !== 'constructor'`, `s !== 'prototype'`).
function refineStringContains(state, defs, strReg, needleVal) {
  if (strReg == null || !needleVal || needleVal.kind !== D.V.CONCRETE ||
      typeof needleVal.value !== 'string' || needleVal.value.length === 0) {
    return state;
  }
  const strVal = D.getReg(state, strReg);
  if (!isDefinitePrimitiveString(strVal)) return state;
  const needle = needleVal.value;
  let facts = null;
  for (let i = 0; i < SPECIAL_KEY_NAMES.length; i++) {
    const sk = SPECIAL_KEY_NAMES[i];
    if (sk.indexOf(needle) === -1) {
      if (!facts) facts = new Set();
      facts.add('!' + sk);
      facts.add('!str:' + sk);
    }
  }
  if (!facts) return state;
  return addGuardFacts(state, defs, strReg, facts);
}

function peelPureStringCoercionReg(ctx, state, defs, reg) {
  if (!state || !defs || reg == null) return null;
  const isPureStringCall = (d) => {
    if (!d || d.op !== OP.CALL || d.calleeName !== 'String' || d.thisArg != null ||
        !Array.isArray(d.args) || d.args.length !== 1 ||
        (d.spreadIndices && d.spreadIndices.length > 0)) {
      return false;
    }
    if (calleeIsUserFunction(state, d) || builtinMethodTampered(ctx, state, d)) return false;
    const cv = d.callee != null ? D.getReg(state, d.callee) : null;
    if (cv) return !!(cv.kind === D.V.OPAQUE && cv.typeName === 'GlobalStringCtor');
    if (d.callee != null) {
      const cDef = defs.get(d.callee);
      if (cDef && cDef.op === OP.GET_GLOBAL && cDef.name === 'String') {
        const h = state.heap;
        if (h && D.overlayGet(h, 'dom:global:String')) return false;
        const winCell = h && D.overlayGet(h, 'dom:global:window');
        if (winCell && ((winCell.fields && Object.prototype.hasOwnProperty.call(winCell.fields, 'String')) ||
            D.cellMeta(winCell, 'any') || D.cellMeta(winCell, 'computedWrite'))) {
          return false;
        }
        return true;
      }
    }
    return false;
  };
  const unwrapToBase = (startReg) => {
    let r = startReg;
    let coerced = false;
    const seen = new Set();
    while (r != null && !seen.has(r)) {
      seen.add(r);
      const d = defs.get(r);
      if (!d) break;
      if (d.op === OP.COPY && d.src != null) { r = d.src; continue; }
      if (isPureStringCall(d)) { r = d.args[0]; coerced = true; continue; }
      break;
    }
    return { baseReg: r, coerced };
  };
  const d = defs.get(reg);
  if (!d) return null;
  if (isPureStringCall(d)) {
    const argReg = d.args[0];
    if (argReg != null && argReg !== reg && D.isCoercionPureKey(ctx, state, D.getReg(state, argReg))) {
      return argReg;
    }
    return null;
  }
  if (d.op === OP.PHI && Array.isArray(d.incoming) && d.incoming.length > 0) {
    let sharedBase = null;
    let anyCoerced = false;
    for (let i = 0; i < d.incoming.length; i++) {
      const inc = d.incoming[i];
      if (!inc || inc.value == null) return null;
      const u = unwrapToBase(inc.value);
      if (u.baseReg == null) return null;
      if (u.coerced) anyCoerced = true;
      if (sharedBase === null) sharedBase = u.baseReg;
      else if (sharedBase !== u.baseReg) return null;
    }
    if (sharedBase !== null && sharedBase !== reg) {
      if (!anyCoerced || D.isCoercionPureKey(ctx, state, D.getReg(state, sharedBase))) {
        return sharedBase;
      }
    }
  }
  return null;
}

function addGuardFacts(state, defs, reg, tokens) {
  const add = tokens instanceof Set ? tokens : new Set(tokens);
  if (add.size === 0) return state;
  let keyExclOnly = null;
  let keyExclSpecial = null;
  for (const tok of add) {
    if (tok === '!__proto__' || tok === '!constructor' || tok === '!prototype') {
      if (!keyExclOnly) keyExclOnly = new Set();
      if (!keyExclSpecial) keyExclSpecial = new Set();
      keyExclOnly.add(tok);
      keyExclSpecial.add(tok);
    } else if (tok === '!str:__proto__' || tok === '!str:constructor' || tok === '!str:prototype' ||
        tok === '!sub:__proto__' || tok === '!sub:constructor' || tok === '!sub:prototype') {
      if (!keyExclOnly) keyExclOnly = new Set();
      keyExclOnly.add(tok);
    }
  }
  let curReg = reg;
  let activeAdd = add;
  let activeKeyExcl = keyExclOnly;
  const seen = new Set();
  while (curReg != null && !seen.has(curReg)) {
    seen.add(curReg);
    const stepAdd = activeAdd;
    const stepKeyExcl = activeKeyExcl;
    const applyToAtom = (vv) => {
      if (!vv || vv.kind === D.V.BOTTOM) return vv;
      if (vv.labels && vv.labels.size > 0) {
        return D.withSanitizedFor(vv, TF.unionFacts(stepAdd, vv.sanitizedFor));
      }
      if (stepKeyExcl && (vv.kind === D.V.OPAQUE || vv.kind === D.V.TOP || vv.kind === D.V.STR_PATTERN)) {
        return D.withSanitizedFor(vv, TF.unionFacts(stepKeyExcl, vv.sanitizedFor));
      }
      return vv;
    };
    const v = D.getReg(state, curReg);
    const hasTaint = !!(v && v.labels && v.labels.size > 0);
    if (v && (hasTaint || stepKeyExcl)) {
      let next;
      if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
        next = D.disjunctMap(v, applyToAtom);
      } else {
        next = applyToAtom(v);
      }
      if (next !== v) {
        state = D.refineReg(state, curReg, next);
        state = refineClosureCellIfRead(state, defs, curReg, next);
      }
    }
    state = refineImplicitProtoKeyReads(state, defs, curReg, stepAdd);
    // ECMA-262 §22.1.3.23: `String.prototype.slice(p, -q)` on immutable strings
    // is pure and deterministic — if `x.slice(p, -q)` provably excludes special
    // keys `K`, then `x` itself satisfies `sliceExcl(p, q, K)` on this branch.
    const curDef = defs && defs.get(curReg);
    if (curDef && curDef.op === OP.CALL && curDef.methodName === 'slice' &&
        curDef.thisArg != null && Array.isArray(curDef.args) && curDef.args.length >= 2 &&
        !(curDef.spreadIndices && curDef.spreadIndices.length > 0) &&
        !calleeIsUserFunction(state, curDef) &&
        !builtinMethodTampered(defs._ctx || null, state, curDef)) {
      const a0 = D.getReg(state, curDef.args[0]);
      const a1 = D.getReg(state, curDef.args[1]);
      if (a0 && a0.kind === D.V.CONCRETE && typeof a0.value === 'number' && Number.isInteger(a0.value) && a0.value >= 0 &&
          a1 && a1.kind === D.V.CONCRETE && typeof a1.value === 'number' && Number.isInteger(a1.value) && a1.value < 0) {
        const slKeys = [];
        if (stepAdd.has('!__proto__') || stepAdd.has('!str:__proto__')) slKeys.push('__proto__');
        if (stepAdd.has('!constructor') || stepAdd.has('!str:constructor')) slKeys.push('constructor');
        if (stepAdd.has('!prototype') || stepAdd.has('!str:prototype')) slKeys.push('prototype');
        if (slKeys.length > 0) {
          const p = a0.value;
          const q = -a1.value;
          const baseVal = D.getReg(state, curDef.thisArg);
          const applySliceExcl = (bv) => {
            if (!bv || bv.kind !== D.V.OPAQUE || (bv.typeName && bv.typeName !== 'String' && bv.typeName !== 'string')) return bv;
            const prev = bv.sliceExcl;
            let nextKeys;
            if (prev && prev.p === p && prev.q === q && prev.keys) {
              let allPresent = true;
              for (let ki = 0; ki < slKeys.length; ki++) if (!prev.keys.has(slKeys[ki])) { allPresent = false; break; }
              if (allPresent) return bv;
              const u = new Set(prev.keys);
              for (let ki = 0; ki < slKeys.length; ki++) u.add(slKeys[ki]);
              nextKeys = D.freezeSet(Array.from(u).sort());
            } else {
              nextKeys = D.freezeSet(slKeys.slice().sort());
            }
            return Object.freeze(Object.assign({}, bv, {
              sliceExcl: Object.freeze({ p, q, keys: nextKeys }),
            }));
          };
          if (baseVal && baseVal.kind !== D.V.BOTTOM) {
            const nextBase = baseVal.kind === D.V.DISJUNCT
              ? D.disjunctMap(baseVal, applySliceExcl)
              : applySliceExcl(baseVal);
            if (nextBase !== baseVal) {
              state = D.refineReg(state, curDef.thisArg, nextBase);
              state = refineClosureCellIfRead(state, defs, curDef.thisArg, nextBase);
            }
          }
        }
      }
    }
    const nextIdentity = peelStringIdentityReg(state, defs, curReg);
    if (nextIdentity != null) {
      curReg = nextIdentity;
      continue;
    }
    if (keyExclSpecial) {
      const nextCoerced = peelPureStringCoercionReg(defs._ctx || null, state, defs, curReg);
      if (nextCoerced != null) {
        curReg = nextCoerced;
        activeAdd = keyExclSpecial;
        activeKeyExcl = keyExclSpecial;
        continue;
      }
    }
    curReg = null;
  }
  return state;
}

// ECMA-262 §22.2.7.2.1 step 15.a (`RegExpBuiltinExec`): when a stateful
// (`/g` or `/y`) `RegExp.prototype.exec(s)` returns `null` or `.test(s)`
// returns `false`, `re.lastIndex` is unconditionally reset to `+0`. Only
// narrows when the heap cell at `reVal.objId` is the exact unmodified cell
// produced by that untampered `exec`/`test` instruction.
function resetStatefulRegExpLastIndexOnNoMatch(state, ctx, defs, resReg, expectedOp) {
  if (!state || !state.heap || !ctx || !ctx.caches || !ctx.caches.regExpLastIndexCells || !defs || resReg == null) {
    return state;
  }
  let cur = resReg;
  const seen = new Set();
  let callDef = null;
  while (cur != null && !seen.has(cur)) {
    seen.add(cur);
    const d = defs.get(cur);
    if (!d) break;
    if (d.op === OP.COPY && d.src != null) { cur = d.src; continue; }
    if (d.op === OP.CALL) { callDef = d; break; }
    break;
  }
  if (!callDef || callDef.thisArg == null || callDef._id == null) return state;
  const m = callDef.methodName;
  if (m !== 'exec' && m !== 'test') return state;
  if (expectedOp && m !== expectedOp) return state;
  if (calleeIsUserFunction(state, callDef) || builtinMethodTampered(ctx, state, callDef)) return state;
  const reVal = D.getReg(state, callDef.thisArg);
  if (!reVal || reVal.kind !== D.V.OBJECT || !reVal.objId) return state;
  const curCell = D.overlayGetRaw(state.heap, reVal.objId);
  if (!curCell) return state;
  const meta = ctx.caches.regExpLastIndexCells.get(curCell);
  if (!meta || meta.objId !== reVal.objId || meta.instrId !== callDef._id || meta.op !== m) return state;
  D.noteAuxMetaRead(state.heap, reVal.objId, D.AUX_META_IS_SUMMARY);
  if (curCell.isSummary || D.cellMeta(curCell, 'widened') || D.cellMeta(curCell, 'computedWrite') ||
      D.cellMeta(curCell, 'hasAccessor') ||
      (curCell.nonWritable && curCell.nonWritable.has('lastIndex')) ||
      (curCell.setters && Object.prototype.hasOwnProperty.call(curCell.setters, 'lastIndex'))) {
    return state;
  }
  D.overlayGet(state.heap, reVal.objId);
  const zeroVal = D.concrete(0, 'number', null);
  const nextFields = Object.assign(Object.create(null), curCell.fields || null, { lastIndex: zeroVal });
  const nextCell = Object.freeze(Object.assign({}, curCell, { fields: Object.freeze(nextFields) }));
  return D.withHeap(state, D.overlaySet(state.heap, reVal.objId, nextCell));
}

module.exports = {
  ARRAY_PROTO_KEY_SET,
  OBJECT_PROTO_KEY_SET,
  addGuardFacts,
  applySpecialStableInequality,
  builtinMethodTampered,
  calleeIsUserFunction,
  fnReturnsParamIndex,
  fnStrictEqKind,
  isStringReceiver,
  noteMethodTamper,
  peelStringIdentityReg,
  refineArrayElementsExclude,
  refineClosureCellIfRead,
  refineImplicitProtoKeyReads,
  refineKeyNotInheritedSpecial,
  refineStringContains,
  refineStringNotContains,
  resetStatefulRegExpLastIndexOnNoMatch,
  resolveDynRef,
  strictEqVariantsDisjoint,
};
