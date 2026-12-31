// worklist/refine/equality-predicates.js — strict/loose equality and
// inequality branch refinements (`===`, `!==`, `==`, `!=`), including
// typeof narrowing, singleton identity, string-method preimages, and
// discriminated-union / dominating-equality transitivity.
//
// Strictly iterative, zero catch clauses, strictly acyclic dependencies.

'use strict';

const { OP } = require('../../ir.js');
const D = require('../../domain.js');
const SMT = require('../../smt.js');
const TF = require('../../taint-facts.js');
const {
  SPECIAL_KEY_FACT_SETS,
  SPECIAL_KEY_NAMES,
  isGlobalCtorTypeName,
  isPrimitive,
} = require('./core-helpers.js');
const {
  addGuardFacts,
  applySpecialStableInequality,
  builtinMethodTampered,
  calleeIsUserFunction,
  isStringReceiver,
  peelStringIdentityReg,
  refineClosureCellIfRead,
  refineKeyNotInheritedSpecial,
  resetStatefulRegExpLastIndexOnNoMatch,
  strictEqVariantsDisjoint,
} = require('./closure-and-guards.js');
const {
  extractExactConcreteCollectionValues,
  extractExactConcreteObjectKeys,
  narrowDisjunctByProp,
  refineByConcreteAllowlist,
  refineUrlObjectSafeProtocol,
} = require('./allowlists-and-loops.js');
const { refineSpecialAndToStringEq } = require('./tostring-equality.js');
const { refineLooseNullishEq, refineLooseNonNullishEq } = require('./loose-equality.js');

// `typeof x === 'string'` / `typeof x !== 'undefined'` refinement.
// `typeof x` always produces a string, so `==` and `===` against a string
// literal are identical.
function refineTypeofEquality(state, defs, varReg, varValue, varDef, lit, isEq, isNeq, taken, db, ctx) {
  const innerReg = varDef.operand;
  const innerValue = D.getReg(state, innerReg);
  const wantEq = (isEq && taken) || (isNeq && !taken);
  let innerBottom = false;
  if (innerValue) {
    let refined = wantEq
      ? D.refineByType(innerValue, lit, db)
      : D.refineNotByType(innerValue, lit, db);
    if (refined && refined.kind === D.V.BOTTOM) innerBottom = true;
    let promotedFacts = null;
    if (!innerBottom && wantEq &&
        (lit === 'string' || lit === 'number' || lit === 'boolean' ||
         lit === 'bigint' || lit === 'symbol' || lit === 'undefined')) {
      // ECMA-262 §13.5.3 + §7.2.15: once `x` is proven primitive (e.g.
      // `typeof x === 'string'`), a prior strict inequality `x !== K`
      // (`!str:K`) rules out `ToPropertyKey(x) === K` completely (`!K`).
      let anyPromoted = false;
      const promotedVal = D.disjunctMap(refined, (vv) => {
        if (!vv || vv.kind === D.V.BOTTOM || !vv.sanitizedFor || vv.sanitizedFor.size === 0) return vv;
        let extra = null;
        for (let si = 0; si < SPECIAL_KEY_NAMES.length; si++) {
          const kn = SPECIAL_KEY_NAMES[si];
          if (vv.sanitizedFor.has('!str:' + kn) && !vv.sanitizedFor.has('!' + kn)) {
            if (!extra) extra = new Set(vv.sanitizedFor);
            extra.add('!' + kn);
          }
        }
        if (!extra) return vv;
        anyPromoted = true;
        return D.withSanitizedFor(vv, D.freezeSet(extra));
      });
      if (anyPromoted) {
        refined = promotedVal;
        const vs = D.disjunctVariants(refined);
        for (let si = 0; si < SPECIAL_KEY_NAMES.length; si++) {
          const fullTok = '!' + SPECIAL_KEY_NAMES[si];
          if (vs.length > 0 && vs.every(vv => vv && vv.sanitizedFor && vv.sanitizedFor.has(fullTok))) {
            if (!promotedFacts) promotedFacts = new Set();
            promotedFacts.add(fullTok);
          }
        }
      }
    }
    if (refined !== innerValue) {
      state = D.refineReg(state, innerReg, refined);
      state = refineClosureCellIfRead(state, defs, innerReg, refined);
    }
    if (promotedFacts && promotedFacts.size > 0) {
      state = addGuardFacts(state, defs, innerReg, promotedFacts);
    }
  }
  if (varValue) {
    let refinedVar = innerBottom
      ? D.bottom()
      : (wantEq ? D.refineEq(varValue, lit) : D.refineNeq(varValue, lit));
    if (!innerBottom && wantEq && refinedVar &&
        (refinedVar.kind === D.V.OPAQUE || refinedVar.kind === D.V.TOP)) {
      let c = D.concrete(lit, 'string', refinedVar.provenance, refinedVar.labels);
      if (refinedVar.formula) c = D.withFormula(c, refinedVar.formula);
      if (refinedVar.assumptionIds && refinedVar.assumptionIds.length > 0) {
        c = D.withAssumptionIds(c, refinedVar.assumptionIds);
      }
      refinedVar = c;
    }
    if (refinedVar !== varValue) {
      state = D.refineReg(state, varReg, refinedVar);
      state = refineClosureCellIfRead(state, defs, varReg, refinedVar);
    }
  }
  if (wantEq && lit === 'undefined' && !innerBottom) {
    const innerDef = defs.get(innerReg);
    if (innerDef && innerDef.op === OP.GET_INDEX) {
      state = refineKeyNotInheritedSpecial(state, defs, innerDef.object, innerDef.key, ctx, true);
    }
  }
  return state;
}

function uniqueTagForDomType(db, typeName) {
  if (!db || !db.tagMap || !typeName) return null;
  let found = null;
  for (const tag in db.tagMap) {
    if (db.tagMap[tag] === typeName) {
      if (found !== null) return null;
      found = tag;
    }
  }
  return found;
}

function domNodeNameProtoUntampered(state, typeName, propName) {
  if (!state || !state.heap) return true;
  const protos = [
    'builtin:Node.prototype',
    'builtin:Element.prototype',
    'builtin:HTMLElement.prototype',
    'builtin:Object.prototype',
  ];
  if (typeName && typeName !== 'Node' && typeName !== 'Element' && typeName !== 'HTMLElement') {
    protos.push('builtin:' + typeName + '.prototype');
  }
  for (let i = 0; i < protos.length; i++) {
    const pid = protos[i];
    const pc = D.overlayGetStruct(state.heap, pid);
    if (!pc) continue;
    if (D.cellMeta(pc, 'any') || D.cellMeta(pc, 'widened') ||
        D.cellMeta(pc, 'computedWrite') || D.cellMeta(pc, 'opaqueSource') ||
        D.cellMeta(pc, 'hasAccessor') || pc.protoUnknown) {
      return false;
    }
    if (pc.getters && Object.prototype.hasOwnProperty.call(pc.getters, propName)) return false;
    const fc = D.overlayGetField(state.heap, pid, propName);
    if (fc && fc.fields && Object.prototype.hasOwnProperty.call(fc.fields, propName)) return false;
  }
  return true;
}

// WHATWG DOM §4.4 / §4.9: `node.nodeName` / `node.tagName` / `node.localName`
// equality refinement (`node.nodeName.toLowerCase() === 'script'`,
// `node.tagName === 'SCRIPT'`, `node.nodeName === '#document-fragment'`).
// Prunes DOM Node subtypes whose fixed spec name cannot match and narrows
// generic `Node`/`Element`/`HTMLElement` to the matching WebIDL subtype
// (`db.tagMap`) with `domSelfTag`, preserving all labels/cells/facets.
function refineDomNodeNameEquality(state, defs, nodeNameReg, methodName, lit, wantMatch, db) {
  if (typeof lit !== 'string' || !db || !defs) return state;
  const nameDef = defs.get(nodeNameReg);
  if (!nameDef || nameDef.op !== OP.GET_PROP || nameDef.object == null) return state;
  const propName = nameDef.propName;
  if (propName !== 'nodeName' && propName !== 'tagName' && propName !== 'localName') return state;
  const nodeReg = nameDef.object;
  const nodeVal = D.getReg(state, nodeReg);
  if (!nodeVal || nodeVal.kind === D.V.BOTTOM) return state;
  if (methodName === 'toLowerCase' && lit !== lit.toLowerCase()) {
    return wantMatch ? D.refineReg(state, nodeReg, D.bottom()) : state;
  }
  if (methodName === 'toUpperCase' && lit !== lit.toUpperCase()) {
    return wantMatch ? D.refineReg(state, nodeReg, D.bottom()) : state;
  }
  const transformName = (s) => methodName === 'toLowerCase'
    ? s.toLowerCase()
    : (methodName === 'toUpperCase' ? s.toUpperCase() : s);
  const litLower = lit.toLowerCase();
  const pureAsciiCase = !methodName || (
    /^[\x00-\x7f]*$/.test(lit) && (
      methodName === 'toLowerCase'
        ? lit.indexOf('k') === -1
        : (lit.indexOf('I') === -1 && lit.indexOf('S') === -1 &&
           lit.indexOf('FF') === -1 && lit.indexOf('FI') === -1 &&
           lit.indexOf('FL') === -1 && lit.indexOf('ST') === -1)
    )
  );
  const isNodeType = (tn) => !!(tn && (tn === 'Node' || D.typeChainIncludes(db, tn, 'Node')));
  const isElementType = (tn) => !!(tn && (tn === 'Element' || D.typeChainIncludes(db, tn, 'Element')));

  const refineAtom = (v) => {
    if (!v || v.kind !== D.V.OPAQUE || !isNodeType(v.typeName)) return v;
    if (v.typeNames && v.typeNames.size > 1) return v;
    if (!domNodeNameProtoUntampered(state, v.typeName, propName)) return v;
    if (v.domCell && state.heap) {
      const cell = D.overlayGetStruct(state.heap, v.domCell);
      if (cell) {
        if (D.cellMeta(cell, 'any') || D.cellMeta(cell, 'widened') ||
            D.cellMeta(cell, 'computedWrite') || D.cellMeta(cell, 'opaqueSource') ||
            D.cellMeta(cell, 'hasAccessor') ||
            (cell.getters && Object.prototype.hasOwnProperty.call(cell.getters, propName))) {
          return v;
        }
        const fc = D.overlayGetField(state.heap, v.domCell, propName);
        if (fc && fc.fields && Object.prototype.hasOwnProperty.call(fc.fields, propName)) {
          return v;
        }
      }
    }
    const isFrag = v.typeName === 'DocumentFragment' || v.typeName === 'ShadowRoot' ||
      v.domSelfTag === '#document-fragment';
    const isDoc = v.typeName === 'Document' || D.typeChainIncludes(db, v.typeName, 'Document') ||
      v.domSelfTag === '#document';
    const isText = v.typeName === 'Text' || v.domSelfTag === '#text';
    const isComment = v.typeName === 'Comment' || v.domSelfTag === '#comment';
    const isCharData = v.typeName === 'CharacterData';
    const isNonElement = isFrag || isDoc || isText || isComment || isCharData;
    if (propName === 'tagName' || propName === 'localName') {
      if (isNonElement) return wantMatch ? D.bottom() : v;
    }
    const fixedHashName = isFrag ? '#document-fragment'
      : (isDoc ? '#document' : (isText ? '#text' : (isComment ? '#comment' : null)));
    if (fixedHashName) {
      return (transformName(fixedHashName) === lit) === wantMatch ? v : D.bottom();
    }
    if (isCharData) {
      if (wantMatch && !lit.startsWith('#')) return D.bottom();
      return v;
    }
    const elTag = (v.domSelfTag && v.domSelfTag.charCodeAt(0) !== 35)
      ? v.domSelfTag.toLowerCase()
      : uniqueTagForDomType(db, v.typeName);
    if (elTag) {
      if (wantMatch) {
        if (elTag !== litLower) return D.bottom();
        return v;
      }
      if ((methodName === 'toLowerCase' && elTag === lit) ||
          (methodName === 'toUpperCase' && elTag.toUpperCase() === lit)) {
        return D.bottom();
      }
      return v;
    }
    if (!wantMatch) return v;
    if (litLower.startsWith('#')) {
      if (propName !== 'nodeName') return D.bottom();
      if (isElementType(v.typeName)) return D.bottom();
      if (v.typeName === 'Node') {
        const specialType = litLower === '#document-fragment' ? 'DocumentFragment'
          : (litLower === '#text' ? 'Text'
            : (litLower === '#comment' ? 'Comment'
              : (litLower === '#document' ? 'Document' : null)));
        if (specialType && db.types && db.types[specialType]) {
          const nv = Object.assign({}, v, { typeName: specialType, domSelfTag: litLower });
          delete nv.typeNames;
          return Object.freeze(nv);
        }
      }
      return v;
    }
    if (/^[a-z][a-z0-9:-]*$/.test(litLower)) {
      if (v.domHtml && v.domHtml.tags && !v.domHtml.open && !v.domHtml.tags.has(litLower)) {
        return D.bottom();
      }
      if (pureAsciiCase) {
        const mappedType = (db.tagMap && Object.prototype.hasOwnProperty.call(db.tagMap, litLower))
          ? db.tagMap[litLower] : null;
        let nextType = v.typeName;
        if (v.typeName === 'Node' || v.typeName === 'Element' || v.typeName === 'HTMLElement') {
          if (mappedType && db.types && db.types[mappedType]) {
            nextType = mappedType;
          } else if (v.typeName === 'Node') {
            nextType = 'Element';
          }
        }
        if (nextType !== v.typeName || v.domSelfTag !== litLower) {
          const nv = Object.assign({}, v, { typeName: nextType, domSelfTag: litLower });
          delete nv.typeNames;
          return Object.freeze(nv);
        }
      }
    }
    return v;
  };

  let refinedNode = nodeVal;
  if (nodeVal.kind === D.V.OPAQUE) {
    refinedNode = refineAtom(nodeVal);
  } else if (nodeVal.kind === D.V.DISJUNCT) {
    let acc = D.bottom();
    let changed = false;
    for (let vi = 0; vi < nodeVal.variants.length; vi++) {
      const vv = nodeVal.variants[vi];
      const fv = refineAtom(vv);
      if (fv !== vv) changed = true;
      if (fv && fv.kind !== D.V.BOTTOM) acc = D.join(acc, fv, db);
    }
    if (changed) refinedNode = acc;
  }
  if (refinedNode !== nodeVal) {
    state = D.refineReg(state, nodeReg, refinedNode);
    state = refineClosureCellIfRead(state, defs, nodeReg, refinedNode);
  }
  return state;
}

// Case-folding / whitespace-trimming equality refinement on finite string
// sets: `if (k.toLowerCase() === 'x-client') return k;` narrows `k` from
// `OneOf('X-Client', 'common', ...)` to `'X-Client'` on the true branch
// (and excludes `'X-Client'` on the false branch).
function refineStringMethodEquality(state, defs, varDef, lit, isEq, isNeq, taken, db, ctx) {
  if (calleeIsUserFunction(state, varDef) || builtinMethodTampered(ctx, state, varDef)) return state;
  const srcReg = varDef.thisArg;
  const srcVal = D.getReg(state, srcReg);
  if (!srcVal) return state;
  const wantMatch = (isEq && taken) || (isNeq && !taken);
  const transform = (s) => {
    switch (varDef.methodName) {
      case 'toLowerCase': return s.toLowerCase();
      case 'toUpperCase': return s.toUpperCase();
      case 'trim': return s.trim();
      case 'trimStart':
      case 'trimLeft': return s.trimStart();
      case 'trimEnd':
      case 'trimRight': return s.trimEnd();
      default: return s;
    }
  };
  const filterStrVal = (v) => {
    if (!v || v.kind === D.V.BOTTOM) return D.bottom();
    if (v.kind === D.V.CONCRETE) {
      if (v.value === null || v.value === undefined) return D.bottom();
      if (typeof v.value === 'string') {
        return (transform(v.value) === lit) === wantMatch ? v : D.bottom();
      }
    }
    if (v.kind === D.V.ONE_OF && v.typeName === 'string') {
      const kept = v.values.filter(s => typeof s === 'string' && (transform(s) === lit) === wantMatch);
      if (kept.length === 0) return D.bottom();
      if (kept.length === v.values.length) return v;
      let narrowed = kept.length === 1
        ? D.concrete(kept[0], 'string', v.provenance, v.labels)
        : D.oneOf(kept, 'string', v.provenance, v.labels);
      if (v.formula) narrowed = D.withFormula(narrowed, v.formula);
      if (v.assumptionIds && v.assumptionIds.length > 0) narrowed = D.withAssumptionIds(narrowed, v.assumptionIds);
      if (v.sanitizedFor && narrowed.labels && narrowed.labels.size > 0) narrowed = D.withSanitizedFor(narrowed, v.sanitizedFor);
      return narrowed;
    }
    return v;
  };
  let refinedSrc = srcVal;
  if (srcVal.kind === D.V.CONCRETE || srcVal.kind === D.V.ONE_OF) {
    refinedSrc = filterStrVal(srcVal);
  } else if (srcVal.kind === D.V.DISJUNCT) {
    let acc = D.bottom();
    let changed = false;
    for (let vi = 0; vi < srcVal.variants.length; vi++) {
      const vv = srcVal.variants[vi];
      const fv = filterStrVal(vv);
      if (fv !== vv) changed = true;
      if (fv && fv.kind !== D.V.BOTTOM) acc = D.join(acc, fv);
    }
    if (changed) refinedSrc = acc;
  }
  if (refinedSrc !== srcVal) {
    state = D.refineReg(state, srcReg, refinedSrc);
    state = refineClosureCellIfRead(state, defs, srcReg, refinedSrc);
  }
  if (varDef.methodName === 'toLowerCase' || varDef.methodName === 'toUpperCase') {
    state = refineDomNodeNameEquality(state, defs, srcReg, varDef.methodName, lit, wantMatch, db);
  }
  if ((varDef.methodName === 'toLowerCase' || varDef.methodName === 'toUpperCase') &&
      isStringReceiver(refinedSrc)) {
    const isLower = varDef.methodName === 'toLowerCase';
    const canonical = isLower ? lit.toLowerCase() : lit.toUpperCase();
    if (wantMatch) {
      if (canonical !== lit) {
        state = D.refineReg(state, srcReg, D.bottom());
        state = refineClosureCellIfRead(state, defs, srcReg, D.bottom());
      } else if (/^[\x00-\x7f]*$/.test(lit)) {
        // Exact Unicode case-folding preimage check across U+0000..U+10FFFF:
        //   - toLowerCase(): only U+212A (Kelvin sign) maps non-ASCII -> 'k'.
        //   - toUpperCase(): only U+00DF ('SS'), U+0131 ('I'), U+017F ('S'),
        //     and U+FB00..U+FB06 ('FF','FI','FL','FFI','FFL','ST') map non-ASCII -> ASCII.
        // For every other ASCII literal, every ECMAScript string satisfying
        // `s[method]() === lit` is an ASCII case-variant of `lit`, sharing
        // identical CHAR_TOKENS, WS_CHARS, numeric, and case-insensitive URL DFA states.
        const pureAsciiPreimage = isLower
          ? lit.indexOf('k') === -1
          : (lit.indexOf('I') === -1 && lit.indexOf('S') === -1 &&
             lit.indexOf('FF') === -1 && lit.indexOf('FI') === -1 &&
             lit.indexOf('FL') === -1 && lit.indexOf('ST') === -1);
        if (pureAsciiPreimage) {
          const litFacts = TF.factsFromLiterals([lit]);
          if (litFacts) state = addGuardFacts(state, defs, srcReg, litFacts);
        }
      }
    } else if (canonical === lit) {
      const sf = SPECIAL_KEY_FACT_SETS.get(lit.toLowerCase());
      if (sf && lit === lit.toLowerCase() && isLower) {
        state = addGuardFacts(state, defs, srcReg, sf);
      } else if (sf && lit === lit.toUpperCase() && !isLower) {
        state = addGuardFacts(state, defs, srcReg, sf);
      }
    }
  }
  return state;
}

function refineEqualityBinOp(state, def, defs, op, taken, db, blocks, ctx) {
  const isEq  = (op === '===' || op === '==');
  const isNeq = (op === '!==' || op === '!=');
  if (!isEq && !isNeq) return state;

  const lv = D.getReg(state, def.left);
  const rv = D.getReg(state, def.right);
  // Same-origin check on a parsed URL: `u.origin === location.origin` /
  // `window.origin`. (A message event's `ev.origin` needs no refinement
  // here: the comparison's SMT formula lands in the path condition, and
  // the sink asks whether the path ENTAILS a trusted origin — see
  // sinks.isFromTrustedOrigin.)
  if ((isEq && taken) || (isNeq && !taken)) {
    const lDef = defs.get(def.left);
    const rDef = defs.get(def.right);
    const isSelfOriginDef = (sideDef) => {
      if (!sideDef) return false;
      if (sideDef.op === OP.GET_GLOBAL && sideDef.name === 'origin') return true;
      if (sideDef.op === OP.GET_PROP && sideDef.propName === 'origin') {
        const oVal = D.getReg(state, sideDef.object);
        if (oVal && (oVal.typeName === 'Location' || oVal.typeName === 'Window')) return true;
      }
      return false;
    };
    const checkSameOriginPair = (uSideDef, locSideDef) => {
      if (!uSideDef || uSideDef.op !== OP.GET_PROP || uSideDef.propName !== 'origin') return null;
      if (!isSelfOriginDef(locSideDef)) return null;
      const oVal = D.getReg(state, uSideDef.object);
      if (oVal && oVal.typeName === 'URL') {
        return refineUrlObjectSafeProtocol(state, defs, uSideDef.object, null, true);
      }
      return null;
    };
    const so = checkSameOriginPair(lDef, rDef) || checkSameOriginPair(rDef, lDef);
    if (so && so !== state) return so;

    // ECMA-262 §23.1.3.7: `t.filter(pred).length === t.length` (when neither
    // array was mutated after `filter()`) holds iff `t` has no holes and every
    // element of `t` satisfied `pred`. Narrow `t`'s elements to `keptElem`.
    if (ctx && ctx.caches.filterMeta && state.heap &&
        lDef && lDef.op === OP.GET_PROP && lDef.propName === 'length' &&
        rDef && rDef.op === OP.GET_PROP && rDef.propName === 'length') {
      const tryNarrowFilterLen = (filtObjReg, srcObjReg) => {
        const fv = D.getReg(state, filtObjReg);
        const sv = D.getReg(state, srcObjReg);
        if (!fv || fv.kind !== D.V.OBJECT || !fv.objId ||
            !sv || sv.kind !== D.V.OBJECT || !sv.objId) return null;
        const fc = D.overlayGet(state.heap, fv.objId);
        const fm = fc ? ctx.caches.filterMeta.get(fc) : null;
        if (!fm || fm.srcId !== sv.objId) return null;
        const sc = D.overlayGet(state.heap, sv.objId);
        if (!sc || sc !== fm.srcCell || !sc.fields) return null;
        const nextFields = Object.assign(Object.create(null), sc.fields);
        for (const k in nextFields) {
          if (k === 'length') continue;
          const idx = Number(k);
          if (Number.isInteger(idx) && idx >= 0 && String(idx) === k) {
            nextFields[k] = fm.keptElem;
          }
        }
        let nextSc = Object.freeze(Object.assign({}, sc, { fields: Object.freeze(nextFields) }));
        if (D.cellMeta(nextSc, 'any')) {
          nextSc = D.cellWithMeta(nextSc, 'any', fm.keptElem);
        }
        return D.withHeap(state, D.overlaySet(state.heap, sv.objId, nextSc));
      };
      const fnState = tryNarrowFilterLen(lDef.object, rDef.object) ||
        tryNarrowFilterLen(rDef.object, lDef.object);
      if (fnState) return fnState;
    }
  }

  // IEEE-754 self-inequality (`x !== x`, `x != x` for identical registers per
  // ECMA-262 §7.2.14 step 1, or `a !== e.data` where both sides denote the
  // same SMT source symbol): holds if and only if `x` is `NaN`.
  const isStrictSelfNeq = (op === '!==' && taken) || (op === '===' && !taken);
  const isLooseSelfNeq = (op === '!=' && taken) || (op === '==' && !taken);
  if (isStrictSelfNeq || isLooseSelfNeq) {
    const sameReg = def.left === def.right || D.areSameValueRegs(ctx, state, def.left, def.right);
    const sameSym = isStrictSelfNeq && !!(lv && rv && lv.formula && rv.formula &&
      lv.formula.symName && rv.formula.symName &&
      lv.formula.symName === rv.formula.symName &&
      lv.formula.expr === rv.formula.expr);
    if (sameReg || sameSym) {
      const nanVal = D.withSanitizedFor(
        D.concrete(NaN, 'number', (lv && lv.provenance) || null, lv && lv.labels),
        TF.NUM_ATOM
      );
      state = D.refineReg(state, def.left, nanVal);
      state = refineClosureCellIfRead(state, defs, def.left, nanVal);
      if (def.right !== def.left) {
        state = D.refineReg(state, def.right, nanVal);
        state = refineClosureCellIfRead(state, defs, def.right, nanVal);
      }
      return state;
    }
    if (isStrictSelfNeq && state.dynIdx) {
      state = applySpecialStableInequality(state, defs, def.left, def.right, false);
    }
  }

  let varReg = null;
  let lit = undefined;
  if (lv && lv.kind === D.V.CONCRETE && isPrimitive(lv.value)) {
    varReg = def.right;
    lit = lv.value;
  } else if (rv && rv.kind === D.V.CONCRETE && isPrimitive(rv.value)) {
    varReg = def.left;
    lit = rv.value;
  } else {
    // ECMA-262 §7.2.15 / §9.3: Singleton identity narrowing for realm
    // intrinsics (`o === Object.prototype`, `c !== Object`), verified single-
    // allocation objects (`x !== SENTINEL`), and verified single-activation
    // closures (`y === helperFn` / `y !== helperFn`).
    const isVerifiedSingletonObj = (v) => {
      if (!v || v.kind !== D.V.OBJECT || !v.objId) return false;
      if (v.objId.startsWith('builtin:')) return true;
      if (!ctx || !ctx.alloc) return false;
      if (ctx.frame) ctx.frame.observedSingletonId = true;
      return !!(ctx.alloc.singletonObjIds.has(v.objId) &&
        !ctx.alloc.multiAllocObjIds.has(v.objId));
    };
    const isVerifiedSingletonFn = (v) => {
      if (!v || v.kind !== D.V.CLOSURE || !v.fnCell || !ctx || !ctx.alloc) return false;
      if (ctx.frame) ctx.frame.observedSingletonId = true;
      return !!(ctx.alloc.singletonFnCells.has(v.fnCell) &&
        !ctx.alloc.multiAllocFnCells.has(v.fnCell));
    };
    const isDomRealmSingleton = (v) => !!(
      v && v.kind === D.V.OPAQUE && !v.typeNames &&
      (v.domCell === 'dom:global:document' || v.domCell === 'dom:global:window')
    );
    const tryNarrowDomSingleton = (targetReg, targetVal, singVal) => {
      if (!targetVal || targetVal.kind === D.V.BOTTOM) return state;
      const wantEq = isEq ? taken : !taken;
      const strict = (op === '===' || op === '!==');
      const vars = D.disjunctVariants(targetVal);
      if (!wantEq) {
        if (targetVal.kind !== D.V.DISJUNCT) return state;
        const kept = [];
        for (let i = 0; i < vars.length; i++) {
          const vv = vars[i];
          if (!vv || vv.kind === D.V.BOTTOM) continue;
          if (vv.kind === D.V.OPAQUE && vv.domCell === singVal.domCell) continue;
          kept.push(vv);
        }
        if (kept.length === vars.length) return state;
        const narrowed = kept.length === 0 ? D.bottom() : D.disjunct(kept, targetVal.provenance);
        const next = D.refineReg(state, targetReg, narrowed);
        return refineClosureCellIfRead(next, defs, targetReg, narrowed);
      }
      if (!strict) return state;
      // Strict equality against an immutable realm singleton (`x === document`
      // or `x === window`): every surviving variant must be that exact object.
      // Preserve labels and assumptionIds from any matching variants.
      let anyMatch = false;
      let mergedLabels = singVal.labels || D.EMPTY_LABELS;
      let mergedIds = singVal.assumptionIds ? singVal.assumptionIds.slice() : [];
      for (let i = 0; i < vars.length; i++) {
        const vv = vars[i];
        if (!vv || vv.kind === D.V.BOTTOM) continue;
        if (strictEqVariantsDisjoint(vv, singVal, state, ctx)) continue;
        anyMatch = true;
        if (vv.labels && vv.labels.size > 0) {
          mergedLabels = D.unionLabels(mergedLabels, vv.labels);
        }
        if (vv.assumptionIds && vv.assumptionIds.length > 0) {
          for (let ai = 0; ai < vv.assumptionIds.length; ai++) {
            if (!mergedIds.includes(vv.assumptionIds[ai])) mergedIds.push(vv.assumptionIds[ai]);
          }
        }
      }
      let narrowed;
      if (!anyMatch) {
        narrowed = D.bottom();
      } else {
        narrowed = singVal;
        if (mergedLabels !== singVal.labels) narrowed = D.withLabels(narrowed, mergedLabels);
        if (mergedIds.length > (singVal.assumptionIds ? singVal.assumptionIds.length : 0)) {
          narrowed = D.withAssumptionIds(narrowed, mergedIds);
        }
      }
      if (narrowed === targetVal) return state;
      const next = D.refineReg(state, targetReg, narrowed);
      return refineClosureCellIfRead(next, defs, targetReg, narrowed);
    };
    if (lv && isDomRealmSingleton(rv) && !isDomRealmSingleton(lv)) {
      return tryNarrowDomSingleton(def.left, lv, rv);
    }
    if (rv && isDomRealmSingleton(lv) && !isDomRealmSingleton(rv)) {
      return tryNarrowDomSingleton(def.right, rv, lv);
    }
    const isSingletonIdentity = (v) => !!(
      v && (
        isVerifiedSingletonObj(v) ||
        isVerifiedSingletonFn(v) ||
        (v.kind === D.V.OPAQUE && !v.typeNames && isGlobalCtorTypeName(v.typeName))
      )
    );
    const tryNarrowSingleton = (targetReg, targetVal, singVal) => {
      if (!targetVal || targetVal.kind !== D.V.DISJUNCT || !Array.isArray(targetVal.variants)) return state;
      const wantEq = isEq ? taken : !taken;
      const strict = (op === '===' || op === '!==');
      const isObj = singVal.kind === D.V.OBJECT;
      const isFn = singVal.kind === D.V.CLOSURE;
      const kept = [];
      for (let i = 0; i < targetVal.variants.length; i++) {
        const vv = targetVal.variants[i];
        if (!vv || vv.kind === D.V.BOTTOM) continue;
        if (!wantEq) {
          const same = isObj
            ? (vv.kind === D.V.OBJECT && vv.objId === singVal.objId)
            : (isFn
              ? (vv.kind === D.V.CLOSURE && vv.fnCell === singVal.fnCell)
              : (vv.kind === D.V.OPAQUE && !vv.typeNames && vv.typeName === singVal.typeName));
          if (!same) kept.push(vv);
        } else if (strict) {
          if (isObj) {
            const disjoint = vv.kind === D.V.CONCRETE || vv.kind === D.V.ONE_OF ||
              vv.kind === D.V.INTERVAL || vv.kind === D.V.STR_PATTERN ||
              vv.kind === D.V.CLOSURE || vv.kind === D.V.BOUND_METHOD ||
              (vv.kind === D.V.OBJECT && vv.objId && vv.objId !== singVal.objId &&
                !D.isDomCellKey(vv.objId) && !D.isDomCellKey(singVal.objId)) ||
              (vv.kind === D.V.OPAQUE && (vv.jsonDecoded || (vv.typeName && vv.typeName !== 'Object')));
            if (!disjoint) kept.push(vv);
          } else if (isFn) {
            const disjoint = vv.kind === D.V.CONCRETE || vv.kind === D.V.ONE_OF ||
              vv.kind === D.V.INTERVAL || vv.kind === D.V.STR_PATTERN ||
              vv.kind === D.V.BOUND_METHOD ||
              vv.kind === D.V.OBJECT ||
              (vv.kind === D.V.CLOSURE && vv.fnCell && vv.fnCell !== singVal.fnCell) ||
              (vv.kind === D.V.OPAQUE && (vv.jsonDecoded || (vv.typeName && vv.typeName !== 'Function')));
            if (!disjoint) kept.push(vv);
          } else {
            const disjoint = vv.kind === D.V.CONCRETE || vv.kind === D.V.ONE_OF ||
              vv.kind === D.V.INTERVAL || vv.kind === D.V.STR_PATTERN ||
              vv.kind === D.V.CLOSURE || vv.kind === D.V.BOUND_METHOD ||
              vv.kind === D.V.OBJECT ||
              (vv.kind === D.V.OPAQUE && (vv.jsonDecoded || (!vv.typeNames && vv.typeName &&
               vv.typeName !== singVal.typeName && vv.typeName !== 'Function')));
            if (!disjoint) kept.push(vv);
          }
        } else {
          kept.push(vv);
        }
      }
      if (kept.length === targetVal.variants.length) return state;
      const narrowed = kept.length === 0 ? D.bottom() : D.disjunct(kept, targetVal.provenance);
      const next = D.refineReg(state, targetReg, narrowed);
      return refineClosureCellIfRead(next, defs, targetReg, narrowed);
    };
    if (lv && lv.kind === D.V.DISJUNCT && isSingletonIdentity(rv)) {
      return tryNarrowSingleton(def.left, lv, rv);
    }
    if (rv && rv.kind === D.V.DISJUNCT && isSingletonIdentity(lv)) {
      return tryNarrowSingleton(def.right, rv, lv);
    }
    if ((op === '===' && taken) || (op === '!==' && !taken)) {
      const lVars = lv ? D.disjunctVariants(lv) : [];
      const rVars = rv ? D.disjunctVariants(rv) : [];
      if (lVars.length > 0 && rVars.length > 0) {
        const db = ctx ? ctx.typeDB : null;
        const intersectSubtype = (v, matches) => {
          if (!db || !v || v.kind !== D.V.OPAQUE || !v.typeName ||
              (v.typeNames && v.typeNames.size > 1) || matches.length === 0) {
            return v;
          }
          let commonSub = null;
          for (let mi = 0; mi < matches.length; mi++) {
            const mv = matches[mi];
            if (!mv || mv.kind !== D.V.OPAQUE || !mv.typeName ||
                (mv.typeNames && mv.typeNames.size > 1)) {
              return v;
            }
            if (mv.typeName === v.typeName || !D.typeChainIncludes(db, mv.typeName, v.typeName)) {
              return v;
            }
            if (commonSub === null) commonSub = mv.typeName;
            else if (commonSub !== mv.typeName) return v;
          }
          if (!commonSub) return v;
          const narrowed = Object.assign({}, v, { typeName: commonSub });
          if (matches.length === 1 && matches[0].domCell && !v.domCell) {
            narrowed.domCell = matches[0].domCell;
          }
          return Object.freeze(narrowed);
        };
        const keptL = [];
        let changedL = false;
        for (let i = 0; i < lVars.length; i++) {
          const av = lVars[i];
          if (!av || av.kind === D.V.BOTTOM) continue;
          const matches = [];
          for (let j = 0; j < rVars.length; j++) {
            if (!strictEqVariantsDisjoint(av, rVars[j], state, ctx)) matches.push(rVars[j]);
          }
          if (matches.length > 0) {
            const nv = intersectSubtype(av, matches);
            if (nv !== av) changedL = true;
            keptL.push(nv);
          } else {
            changedL = true;
          }
        }
        const keptR = [];
        let changedR = false;
        for (let j = 0; j < rVars.length; j++) {
          const bv = rVars[j];
          if (!bv || bv.kind === D.V.BOTTOM) continue;
          const matches = [];
          for (let i = 0; i < lVars.length; i++) {
            if (!strictEqVariantsDisjoint(lVars[i], bv, state, ctx)) matches.push(lVars[i]);
          }
          if (matches.length > 0) {
            const nv = intersectSubtype(bv, matches);
            if (nv !== bv) changedR = true;
            keptR.push(nv);
          } else {
            changedR = true;
          }
        }
        let nextSt = state;
        if (changedL) {
          const nl = keptL.length === 0 ? D.bottom() : D.disjunct(keptL, lv.provenance);
          nextSt = D.refineReg(nextSt, def.left, nl);
          nextSt = refineClosureCellIfRead(nextSt, defs, def.left, nl);
        }
        if (changedR) {
          const nr = keptR.length === 0 ? D.bottom() : D.disjunct(keptR, rv.provenance);
          nextSt = D.refineReg(nextSt, def.right, nr);
          nextSt = refineClosureCellIfRead(nextSt, defs, def.right, nr);
        }
        return nextSt;
      }
    }
    return state;
  }

  const varValue = D.getReg(state, varReg);
  if (!varValue) return state;

  const varDef = defs.get(varReg);
  // Collection allowlist via `arr.indexOf(x) !== -1` / `arr.lastIndexOf(x) !== -1`.
  if (varDef && varDef.op === OP.CALL &&
      (varDef.methodName === 'indexOf' || varDef.methodName === 'lastIndexOf') &&
      varDef.thisArg != null && varDef.args && varDef.args.length >= 1 &&
      lit === -1 && ((isNeq && taken) || (isEq && !taken))) {
    const allowed = (calleeIsUserFunction(state, varDef) || builtinMethodTampered(ctx, state, varDef))
      ? null
      : extractExactConcreteCollectionValues(state, D.getReg(state, varDef.thisArg), varDef.methodName);
    if (allowed !== null) {
      state = refineByConcreteAllowlist(state, defs, varDef.args[0], allowed);
    }
  }
  // String prefix check via `s.indexOf(prefix) === 0` (and false branch of `!== 0`):
  // equivalent to `s.startsWith(prefix)` when receiver is a string, `String.prototype.indexOf`
  // is untampered, and optional `fromIndex` is 0/undefined.
  if (varDef && varDef.op === OP.CALL && varDef.methodName === 'indexOf' &&
      varDef.thisArg != null && varDef.args && varDef.args.length >= 1 &&
      !(varDef.spreadIndices && varDef.spreadIndices.length > 0) &&
      lit === 0 && ((isEq && taken) || (isNeq && !taken)) &&
      !calleeIsUserFunction(state, varDef) && !builtinMethodTampered(ctx, state, varDef)) {
    const posArg = varDef.args.length >= 2 ? D.getReg(state, varDef.args[1]) : null;
    const posZero = !posArg ||
      (posArg.kind === D.V.CONCRETE && (posArg.value === 0 || posArg.value === undefined));
    if (posZero) {
      const prefVal = D.getReg(state, varDef.args[0]);
      const recvVal = D.getReg(state, varDef.thisArg);
      if (prefVal && prefVal.kind === D.V.CONCRETE && typeof prefVal.value === 'string' &&
          (!prefVal.labels || prefVal.labels.size === 0) &&
          isStringReceiver(recvVal)) {
        const prefixFacts = TF.factsFromUrlPrefixStates(
          new Set([TF.urlRun('0', prefVal.value)]),
          TF.urlPrefixIsAscii(prefVal.value)
        );
        const pathFacts = TF.factsFromPathPrefix(prefVal.value, recvVal);
        const combined = (prefixFacts && pathFacts)
          ? TF.unionFacts(prefixFacts, pathFacts)
          : (prefixFacts || pathFacts);
        if (combined) {
          state = addGuardFacts(state, defs, varDef.thisArg, combined);
        }
      }
    }
  }
  if (varDef && varDef.op === OP.UN_OP && varDef.operator === 'typeof' &&
      typeof lit === 'string') {
    return refineTypeofEquality(state, defs, varReg, varValue, varDef, lit, isEq, isNeq, taken, db, ctx);
  }

  // --- URL.protocol / URL.origin safe-scheme refinement ---
  if (varDef && varDef.op === OP.GET_PROP &&
      typeof lit === 'string' && ((isEq && taken) || (isNeq && !taken))) {
    if (varDef.propName === 'protocol' && (lit === 'https:' || lit === 'http:')) {
      state = refineUrlObjectSafeProtocol(state, defs, varDef.object, lit, false);
    } else if (varDef.propName === 'origin' && /^https?:\/\/[^/?#]+$/i.test(lit)) {
      state = refineUrlObjectSafeProtocol(state, defs, varDef.object, null, true, lit);
    }
  }

  // Dictionary exact-value allowlist: `if (OK[k] === true)` / `if (OK[k] === 1)`
  // (primitive equality excludes Object.prototype function methods).
  if (varDef && varDef.op === OP.GET_INDEX &&
      op === '===' && taken && lit !== undefined) {
    const allowedKeys = extractExactConcreteObjectKeys(
      state, D.getReg(state, varDef.object), { equalsLit: lit, includeProto: false, includeCustomProto: true }
    );
    if (allowedKeys !== null) {
      state = refineByConcreteAllowlist(state, defs, varDef.key, allowedKeys, { coerceToString: true });
    }
  }
  if (varDef && varDef.op === OP.GET_INDEX &&
      ((isEq && taken) || (isNeq && !taken)) &&
      (lit === undefined || lit === null)) {
    const strictUndef = (op === '===' || op === '!==') && lit === undefined;
    state = refineKeyNotInheritedSpecial(state, defs, varDef.object, varDef.key, ctx, strictUndef);
  }

  if ((op === '==' || op === '!=') && (lit === null || lit === undefined)) {
    let nextLoose = refineLooseNullishEq(state, defs, varReg, varValue, op, taken, db);
    const isNullishBranch = (op === '==' && taken) || (op === '!=' && !taken);
    if (isNullishBranch) {
      const rvAfter = D.getReg(nextLoose, varReg);
      if (rvAfter && rvAfter.kind !== D.V.BOTTOM) {
        nextLoose = resetStatefulRegExpLastIndexOnNoMatch(nextLoose, ctx, defs, varReg, 'exec');
      }
    }
    return nextLoose;
  }

  let looseAllSameType = false;
  if (op !== '===' && op !== '!==') {
    const looseRes = refineLooseNonNullishEq(state, defs, varReg, varValue, lit, isEq, taken);
    if (!looseRes.allSameType) return looseRes.state;
    looseAllSameType = true;
  }

  if (typeof lit === 'string' && varDef && varDef.op === OP.CALL &&
      varDef.thisArg != null &&
      (varDef.methodName === 'toLowerCase' || varDef.methodName === 'toUpperCase' ||
       varDef.methodName === 'trim' || varDef.methodName === 'trimStart' ||
       varDef.methodName === 'trimLeft' || varDef.methodName === 'trimEnd' ||
       varDef.methodName === 'trimRight')) {
    state = refineStringMethodEquality(state, defs, varDef, lit, isEq, isNeq, taken, db, ctx);
  } else if (typeof lit === 'string' && varDef && varDef.op === OP.GET_PROP &&
      (varDef.propName === 'nodeName' || varDef.propName === 'tagName' || varDef.propName === 'localName')) {
    state = refineDomNodeNameEquality(state, defs, varReg, null, lit, (isEq && taken) || (isNeq && !taken), db);
  }

  // Discriminated-union narrowing (`if (c.type === "normal")`, `if (ev.kind !== "err")`,
  // `if (0 === t)` where `t = !!e && e.length`): when comparing a property of a Disjunct
  // of heap Objects against a concrete primitive literal with `===` / `!==`, drop any
  // Object variant whose own or inherited field is refuted by the comparison so downstream
  // reads (`c.arg`, `ev.payload`, `0 in e`) see only the matching union member(s).
  {
    const wantEqDisj = (isEq && taken) || (isNeq && !taken);
    state = narrowDisjunctByProp(state, defs, blocks, varReg, (fv) => {
      const r = wantEqDisj ? D.refineEq(fv, lit) : D.refineNeq(fv, lit);
      return !(r && r.kind === D.V.BOTTOM);
    });
  }

  let refined;
  const wantEq = isEq ? taken : !taken;
  let narrowStrictForVal = null;
  if (wantEq) {
    refined = D.refineEq(varValue, lit);
    if ((op === '===' || op === '!==' || looseAllSameType) && refined && refined.kind !== D.V.BOTTOM) {
      if (typeof lit === 'number' && Number.isNaN(lit)) {
        refined = D.bottom();
      } else {
        const isZeroLit = typeof lit === 'number' && lit === 0;
        const litType = lit === null ? 'null' : (lit === undefined ? 'undefined' : typeof lit);
        const typeNameMatchesLit = (tn) => {
          if (tn === 'String' || tn === 'string') return litType === 'string';
          if (tn === 'Number' || tn === 'number') return litType === 'number';
          if (tn === 'Boolean' || tn === 'boolean') return litType === 'boolean';
          if (tn === 'BigInt' || tn === 'bigint') return litType === 'bigint';
          if (tn === 'Symbol' || tn === 'symbol') return litType === 'symbol';
          if (tn === 'undefined') return litType === 'undefined';
          if (tn === 'null') return litType === 'null';
          return false;
        };
        const narrowStrictAtom = (v) => {
          if (!v || v.kind === D.V.BOTTOM || v.kind === D.V.CONCRETE || v.kind === D.V.ONE_OF) return v;
          if (v.kind === D.V.OBJECT || v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD || v.kind === D.V.KEY_LIST) {
            return D.bottom();
          }
          if (v.kind === D.V.INTERVAL) {
            if (typeof lit !== 'number') return D.bottom();
            if (lit < v.lo || lit > v.hi) return D.bottom();
            if (v.isInt !== false && !Number.isInteger(lit)) return D.bottom();
          } else if (v.kind === D.V.STR_PATTERN) {
            if (typeof lit !== 'string') return D.bottom();
            if (v.prefix && !lit.startsWith(v.prefix)) return D.bottom();
            if (v.suffix && !lit.endsWith(v.suffix)) return D.bottom();
            if (v.prefix && v.suffix && lit.length < v.prefix.length + v.suffix.length) return D.bottom();
            if (v.sanitizedFor && v.sanitizedFor.has('!' + lit)) return D.bottom();
          } else if (v.kind === D.V.OPAQUE) {
            if (v.typeNames && v.typeNames.size > 0) {
              let anyCompat = false;
              for (const tn of v.typeNames) {
                if (typeNameMatchesLit(tn)) { anyCompat = true; break; }
              }
              if (!anyCompat) return D.bottom();
            } else if (v.typeName) {
              if (!typeNameMatchesLit(v.typeName)) return D.bottom();
            }
            if (typeof lit === 'string') {
              if (v.sanitizedFor && v.sanitizedFor.has('!' + lit)) return D.bottom();
              if (v.strPattern) {
                const sp = v.strPattern;
                if (sp.prefix && !lit.startsWith(sp.prefix)) return D.bottom();
                if (sp.suffix && !lit.endsWith(sp.suffix)) return D.bottom();
                if (sp.exactLength !== undefined && lit.length !== sp.exactLength) return D.bottom();
                if (sp.minLength !== undefined && lit.length < sp.minLength) return D.bottom();
                if (sp.maxLength !== undefined && lit.length > sp.maxLength) return D.bottom();
              }
            }
          } else if (v.kind !== D.V.TOP) {
            return v;
          }
          // Tainted string values (`labels.size > 0`) stay `Opaque('String')` with an
          // exact-length `strPattern` (`{ prefix: lit, suffix: '', exactLength: lit.length }`)
          // so property lookups and strict comparisons know the exact key without
          // collapsing opaque source flows via `factsFromLiterals` at taint sinks.
          if (typeof lit === 'string' && v.labels && v.labels.size > 0) {
            let o = D.opaque(v.assumptionIds || [], 'String', v.provenance, v.labels);
            if (v.formula) o = D.withFormula(o, v.formula);
            if (v.sanitizedFor) o = D.withSanitizedFor(o, v.sanitizedFor);
            const extra = { strPattern: Object.freeze({ prefix: lit, suffix: '', exactLength: lit.length }) };
            if (v.jsonDecoded) extra.jsonDecoded = true;
            if (v.jsonOrProto) extra.jsonOrProto = true;
            if (v.singletonKeyId) extra.singletonKeyId = v.singletonKeyId;
            if (v.valId) extra.valId = v.valId;
            if (v.ownKeyOf) extra.ownKeyOf = v.ownKeyOf;
            if (v.forInOf) extra.forInOf = v.forInOf;
            if (v.keyFresh) extra.keyFresh = true;
            if (v._via && v._via.length > 0) extra._via = v._via;
            if (v._keySourceSym) extra._keySourceSym = v._keySourceSym;
            return Object.freeze(Object.assign({}, o, extra));
          }
          let c = isZeroLit
            ? D.oneOf([0, -0], 'number', v.provenance, v.labels)
            : D.concrete(lit, litType === 'null' || litType === 'undefined' ? undefined : litType, v.provenance, v.labels);
          if (v.formula) c = D.withFormula(c, v.formula);
          if (v.assumptionIds && v.assumptionIds.length > 0) c = D.withAssumptionIds(c, v.assumptionIds);
          if (v.sanitizedFor && c.labels && c.labels.size > 0) {
            c = D.withSanitizedFor(c, v.sanitizedFor);
          }
          if (v._via && v._via.length > 0) c = D.withVia(c, v._via);
          if (v._keySourceSym && litType === 'string' && c.labels && c.labels.size > 0) {
            c = Object.freeze(Object.assign({}, c, { _keySourceSym: v._keySourceSym }));
          }
          return c;
        };
        narrowStrictForVal = (val) => {
          let r = D.refineEq(val, lit);
          if (!r || r.kind === D.V.BOTTOM) return r;
          if (r.kind === D.V.DISJUNCT && Array.isArray(r.variants)) {
            let acc = D.bottom();
            let changed = false;
            for (let vi = 0; vi < r.variants.length; vi++) {
              const vv = r.variants[vi];
              const nv = narrowStrictAtom(vv);
              if (nv !== vv) changed = true;
              if (nv && nv.kind !== D.V.BOTTOM) acc = D.join(acc, nv);
            }
            if (changed) r = acc;
          } else {
            const nv = narrowStrictAtom(r);
            if (nv !== r) r = nv;
          }
          return r;
        };
        refined = narrowStrictForVal(varValue);
      }
    }
    // When `varValue` was a nullable `Disjunct` (e.g. `URLSearchParams.get`,
    // `Storage.getItem`), `buildBinOpFormula` omitted the comparison formula
    // because of `null`. Now that equality with non-nullish `lit` holds,
    // conjoin `fv === lit` into `state.path` so downstream SMT guards & PoCs
    // retain the constraint.
    if (varValue && varValue.kind === D.V.DISJUNCT &&
        lit !== null && lit !== undefined &&
        !(typeof lit === 'number' && !Number.isFinite(lit)) &&
        varValue.variants.some(vv => vv && vv.kind === D.V.CONCRETE &&
          (vv.value === null || vv.value === undefined))) {
      const matching = [];
      for (let vi = 0; vi < varValue.variants.length; vi++) {
        const vv = varValue.variants[vi];
        if (!vv || (vv.kind === D.V.CONCRETE && (vv.value === null || vv.value === undefined))) continue;
        const r = D.refineEq(vv, lit);
        if (r && r.kind !== D.V.BOTTOM) matching.push(vv);
      }
      if (matching.length === 1 && matching[0].formula && !matching[0].formula.incompatible) {
        const eqF = SMT.mkCmp('===', matching[0].formula, SMT.mkConst(lit));
        if (eqF && !eqF.incompatible) {
          state = D.withPath(state, state.path ? SMT.mkAnd(state.path, eqF) : eqF);
        }
      }
    }
  } else {
    refined = D.refineNeq(varValue, lit);
    if ((op === '===' || op === '!==' || looseAllSameType) && typeof lit === 'string' && refined && refined.kind !== D.V.BOTTOM) {
      const matchesExactLit = (v) => !!(v && v.kind === D.V.OPAQUE && v.strPattern &&
        typeof v.strPattern.exactLength === 'number' &&
        v.strPattern.exactLength === lit.length &&
        ((v.strPattern.prefix || '').length === lit.length ? (v.strPattern.prefix || '') === lit :
         (v.strPattern.suffix || '').length === lit.length && (v.strPattern.suffix || '') === lit));
      if (refined.kind === D.V.DISJUNCT && Array.isArray(refined.variants)) {
        const kept = refined.variants.filter(v => !matchesExactLit(v));
        if (kept.length !== refined.variants.length) {
          refined = kept.length === 0 ? D.bottom() : D.disjunct(kept, refined.provenance);
        }
      } else if (matchesExactLit(refined)) {
        refined = D.bottom();
      }
    }
  }
  if (refined !== varValue) {
    state = D.refineReg(state, varReg, refined);
    state = refineClosureCellIfRead(state, defs, varReg, refined);
  }
  if (wantEq && refined && refined.kind !== D.V.BOTTOM) {
    if (lit === null) {
      state = resetStatefulRegExpLastIndexOnNoMatch(state, ctx, defs, varReg, 'exec');
    } else if (lit === false) {
      state = resetStatefulRegExpLastIndexOnNoMatch(state, ctx, defs, varReg, 'test');
    }
  }
  // ECMA-262 §7.2.15 transitivity: if an immediate single-predecessor dominating
  // branch proved `varReg === peerReg` (e.g. `n === t ? 0 !== n || 1/n == 1/t`),
  // narrowing `varReg === lit` also narrows `peerReg === lit`.
  if (wantEq && narrowStrictForVal && refined && refined.kind !== D.V.BOTTOM &&
      blocks && defs && defs._refineCurBlockId != null) {
    let walkId = defs._refineCurBlockId;
    const seenWalk = new Set([walkId]);
    while (true) {
      const wb = blocks.get(walkId);
      if (!wb || !Array.isArray(wb.preds) || wb.preds.length !== 1) break;
      const pid = wb.preds[0];
      if (seenWalk.has(pid)) break;
      seenWalk.add(pid);
      const pb = blocks.get(pid);
      const pTerm = pb && pb.terminator;
      if (pTerm && pTerm.op === OP.BRANCH && pTerm.cond != null) {
        const pDef = defs.get(pTerm.cond);
        if (pDef && pDef.op === OP.BIN_OP &&
            ((pDef.operator === '===' && pTerm.trueTarget === walkId) ||
             (pDef.operator === '!==' && pTerm.falseTarget === walkId))) {
          const peerReg = pDef.left === varReg ? pDef.right : (pDef.right === varReg ? pDef.left : null);
          if (peerReg != null && peerReg !== varReg) {
            const pv = D.getReg(state, peerReg);
            if (pv && pv.kind !== D.V.BOTTOM) {
              const npv = narrowStrictForVal(pv);
              if (npv !== pv) {
                state = D.refineReg(state, peerReg, npv);
                state = refineClosureCellIfRead(state, defs, peerReg, npv);
              }
            }
          }
        }
      }
      walkId = pid;
    }
  }
  if (typeof lit === 'string' && refined && refined.kind !== D.V.BOTTOM) {
    let curInner = peelStringIdentityReg(state, defs, varReg);
    const eqSeen = new Set([varReg]);
    while (curInner != null && !eqSeen.has(curInner)) {
      eqSeen.add(curInner);
      const iv = D.getReg(state, curInner);
      if (iv && iv.kind !== D.V.BOTTOM) {
        const nextIv = wantEq ? D.refineEq(iv, lit, db) : D.refineNeq(iv, lit);
        if (nextIv !== iv) {
          state = D.refineReg(state, curInner, nextIv);
          state = refineClosureCellIfRead(state, defs, curInner, nextIv);
        }
        if (nextIv && nextIv.kind === D.V.BOTTOM) return state;
      }
      curInner = peelStringIdentityReg(state, defs, curInner);
    }
  }
  const specialFact = (!wantEq && typeof lit === 'string') ? SPECIAL_KEY_FACT_SETS.get(lit) : null;
  return refineSpecialAndToStringEq(state, ctx, defs, varReg, lit, op, wantEq, refined, specialFact);
}

module.exports = Object.freeze({
  refineEqualityBinOp,
});
