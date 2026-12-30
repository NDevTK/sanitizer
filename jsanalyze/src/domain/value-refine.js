// domain/value-refine.js — Value-level branch & type refinement: equality,
// numeric range, `typeof`, and `instanceof` narrowing.
//
// Pure functions over immutable Values; strictly iterative; zero catch; zero cycles.

'use strict';

const {
  V,
  carriesFacts,
  typeChainIncludes,
  typeNameToTypeof,
  isPrimitiveTypeName,
  hasTypeInDB,
  allTypeNames,
  canCarryProtoPath,
  canCarryKeySourceSym,
  notMatchReExcludesLiteral,
} = require('./product.js');
const {
  BOTTOM_VALUE,
  withTypeNames,
  concrete,
  oneOf,
  interval,
} = require('./value-core.js');
const {
  withSanitizedFor,
  withFormula,
  withAssumptionIds,
  withVia,
  withProtoPath,
  disjunct,
  disjunctMap,
} = require('./value.js');

function preserveValueMeta(orig, narrowed) {
  let out = narrowed;
  if (orig.formula && !(out.kind === V.CONCRETE && (out.value === null || out.value === undefined || typeof out.value === 'boolean'))) {
    out = withFormula(out, orig.formula);
  }
  if (orig.assumptionIds && orig.assumptionIds.length > 0) out = withAssumptionIds(out, orig.assumptionIds);
  if (orig.sanitizedFor && orig.sanitizedFor.size > 0 && carriesFacts(out, out.labels)) {
    out = withSanitizedFor(out, orig.sanitizedFor);
  }
  if (orig._via && orig._via.length > 0) out = withVia(out, orig._via);
  if (orig._protoPath && orig._protoPath.length > 0 && canCarryProtoPath(out)) out = withProtoPath(out, orig._protoPath);
  if (typeof orig._keySourceSym === 'string' && orig._keySourceSym.length > 0 && !out._keySourceSym && canCarryKeySourceSym(out)) {
    out = Object.freeze(Object.assign({}, out, { _keySourceSym: orig._keySourceSym }));
  }
  return out;
}

function strictEq(a, b) {
  if (a === null && b === null) return true;
  if (a === undefined && b === undefined) return true;
  if (typeof a !== typeof b) return false;
  if (typeof a === 'number') {
    if (Number.isNaN(a) || Number.isNaN(b)) return false;
    return a === b;
  }
  return a === b;
}

function refineEq(value, literal) {
  if (!value || value.kind === V.BOTTOM) return value;
  if (value.kind === V.DISJUNCT) {
    return disjunctMap(value, (v) => refineEq(v, literal));
  }
  if (value.kind === V.CONCRETE) {
    return strictEq(value.value, literal) ? value : BOTTOM_VALUE;
  }
  if (value.kind === V.ONE_OF) {
    const kept = [];
    for (let i = 0; i < value.values.length; i++) {
      if (strictEq(value.values[i], literal)) {
        kept.push(value.values[i]);
      }
    }
    if (kept.length === 0) return BOTTOM_VALUE;
    const base = kept.length === 1
      ? concrete(kept[0], value.typeName, value.provenance, value.labels)
      : oneOf(kept, value.typeName, value.provenance, value.labels);
    return preserveValueMeta(value, base);
  }
  if (literal === null && value.kind === V.OPAQUE) {
    if (value.notNull) return BOTTOM_VALUE;
    if (value.typeNames && value.typeNames.size > 0) {
      if (value.typeNames.has('null') || value.typeNames.has('Null')) {
        return preserveValueMeta(value, concrete(null, 'null', value.provenance, value.labels));
      }
      return BOTTOM_VALUE;
    }
    if (value.typeName && value.typeName !== 'null' && value.typeName !== 'Null') {
      return BOTTOM_VALUE;
    }
  }
  if (literal === undefined && value.kind === V.OPAQUE) {
    if (value.typeNames && value.typeNames.size > 0) {
      if (value.typeNames.has('undefined') || value.typeNames.has('Undefined')) {
        return preserveValueMeta(value, concrete(undefined, undefined, value.provenance, value.labels));
      }
      return BOTTOM_VALUE;
    }
    if (value.typeName && value.typeName !== 'undefined' && value.typeName !== 'Undefined') {
      return BOTTOM_VALUE;
    }
  }
  if (literal !== null && value.kind === V.OPAQUE && value.objectOrNull) {
    return BOTTOM_VALUE;
  }
  if (typeof literal === 'string') {
    if (value.kind === V.STR_PATTERN) {
      if (value.prefix && !literal.startsWith(value.prefix)) return BOTTOM_VALUE;
      if (value.suffix && !literal.endsWith(value.suffix)) return BOTTOM_VALUE;
      if (value.prefix && value.suffix && literal.length < value.prefix.length + value.suffix.length) return BOTTOM_VALUE;
      if (value.sanitizedFor && (value.sanitizedFor.has('!' + literal) || value.sanitizedFor.has('!str:' + literal))) return BOTTOM_VALUE;
    } else if (value.kind === V.OPAQUE && (value.typeName === 'String' || value.typeName === 'string')) {
      if (value.sanitizedFor && (value.sanitizedFor.has('!' + literal) || value.sanitizedFor.has('!str:' + literal))) return BOTTOM_VALUE;
      if (value.notMatchRe && notMatchReExcludesLiteral(value.notMatchRe, literal)) return BOTTOM_VALUE;
      if (value.strPattern) {
        const sp = value.strPattern;
        if (sp.prefix && !literal.startsWith(sp.prefix)) return BOTTOM_VALUE;
        if (sp.suffix && !literal.endsWith(sp.suffix)) return BOTTOM_VALUE;
        if (sp.exactLength !== undefined && literal.length !== sp.exactLength) return BOTTOM_VALUE;
        if (sp.minLength !== undefined && literal.length < sp.minLength) return BOTTOM_VALUE;
        if (sp.maxLength !== undefined && literal.length > sp.maxLength) return BOTTOM_VALUE;
      }
    }
  }
  if (value.kind === V.OPAQUE && value.typeName === 'Boolean' && !(value.typeNames && value.typeNames.size > 1)) {
    if (typeof literal === 'boolean') {
      return preserveValueMeta(value, concrete(literal, 'boolean', value.provenance, value.labels));
    }
    return BOTTOM_VALUE;
  }
  return value;
}

function jsRelationalCompare(v, op, literal) {
  if (typeof v === 'symbol') return false;
  switch (op) {
    case '<':  return v < literal;
    case '<=': return v <= literal;
    case '>':  return v > literal;
    case '>=': return v >= literal;
    default:   return true;
  }
}

function invertRangeOp(op) {
  switch (op) {
    case '<':  return '>=';
    case '<=': return '>';
    case '>':  return '<=';
    case '>=': return '<';
    default:   return op;
  }
}

function refineNumericRange(value, op, literal, negated) {
  if (!value || value.kind === V.BOTTOM) return value;
  if (typeof literal !== 'number' || !Number.isFinite(literal)) return value;
  const isNeg = !!negated;
  const satisfies = (v) => {
    const res = jsRelationalCompare(v, op, literal);
    return isNeg ? !res : res;
  };
  if (value.kind === V.CONCRETE) {
    return satisfies(value.value) ? value : BOTTOM_VALUE;
  }
  if (value.kind === V.ONE_OF) {
    const kept = value.values.filter(satisfies);
    if (kept.length === 0) return BOTTOM_VALUE;
    if (kept.length === 1) {
      return preserveValueMeta(value, concrete(kept[0], value.typeName, value.provenance, value.labels));
    }
    return preserveValueMeta(value, oneOf(kept, value.typeName, value.provenance, value.labels));
  }
  if (value.kind === V.INTERVAL) {
    const effOp = isNeg ? invertRangeOp(op) : op;
    let lo = value.lo;
    let hi = value.hi;
    const isInt = value.isInt !== false && Number.isInteger(literal);
    const nextIsInt = value.isInt !== false && Number.isInteger(literal);
    switch (effOp) {
      case '<':
        hi = isInt ? Math.min(hi, literal - 1) : Math.min(hi, literal);
        break;
      case '<=':
        hi = Math.min(hi, literal);
        break;
      case '>':
        lo = isInt ? Math.max(lo, literal + 1) : Math.max(lo, literal);
        break;
      case '>=':
        lo = Math.max(lo, literal);
        break;
    }
    if (lo > hi) return BOTTOM_VALUE;
    if (lo === hi && Number.isFinite(lo)) {
      return preserveValueMeta(value, concrete(lo, value.typeName, value.provenance, value.labels));
    }
    return preserveValueMeta(value, interval(lo, hi, value.provenance, value.labels, nextIsInt));
  }
  if (value.kind === V.OPAQUE && value.typeName === 'Number' && !isNeg) {
    let lo = -Infinity;
    let hi = Infinity;
    if (op === '<' || op === '<=') hi = literal;
    else if (op === '>' || op === '>=') lo = literal;
    else return value;
    return preserveValueMeta(value, interval(lo, hi, value.provenance, value.labels, false));
  }
  if (value.kind === V.DISJUNCT) {
    return disjunctMap(value, (v) => refineNumericRange(v, op, literal, isNeg));
  }
  return value;
}

function refineNeq(value, literal) {
  if (!value || value.kind === V.BOTTOM) return value;
  if (value.kind === V.DISJUNCT) {
    return disjunctMap(value, (v) => refineNeq(v, literal));
  }
  if (value.kind === V.CONCRETE) {
    return strictEq(value.value, literal) ? BOTTOM_VALUE : value;
  }
  if (value.kind === V.ONE_OF) {
    const remaining = [];
    for (let i = 0; i < value.values.length; i++) {
      if (!strictEq(value.values[i], literal)) remaining.push(value.values[i]);
    }
    if (remaining.length === 0) return BOTTOM_VALUE;
    if (remaining.length === 1) {
      return preserveValueMeta(value, concrete(remaining[0], value.typeName, value.provenance, value.labels));
    }
    return preserveValueMeta(value, oneOf(remaining, value.typeName, value.provenance, value.labels));
  }
  if (value.kind === V.INTERVAL && value.isInt === true &&
      typeof literal === 'number' && Number.isInteger(literal)) {
    let lo = value.lo;
    let hi = value.hi;
    if (literal === lo) lo = lo + 1;
    if (literal === hi) hi = hi - 1;
    if (lo > hi) return BOTTOM_VALUE;
    if (lo !== value.lo || hi !== value.hi) {
      if (lo === hi && Number.isFinite(lo)) {
        return preserveValueMeta(value, concrete(lo, value.typeName, value.provenance, value.labels));
      }
      return preserveValueMeta(value, interval(lo, hi, value.provenance, value.labels, true));
    }
  }
  if (typeof literal === 'boolean' && value.kind === V.OPAQUE && value.typeName === 'Boolean' &&
      !(value.typeNames && value.typeNames.size > 1)) {
    return preserveValueMeta(value, concrete(!literal, 'boolean', value.provenance, value.labels));
  }
  if ((literal === null || literal === undefined) && value.kind === V.OPAQUE &&
      value.typeNames && value.typeNames.size > 0) {
    const dropLo = literal === null ? 'null' : 'undefined';
    const dropHi = literal === null ? 'Null' : 'Undefined';
    if (value.typeNames.has(dropLo) || value.typeNames.has(dropHi)) {
      const kept = [];
      for (const tn of value.typeNames) {
        if (tn !== dropLo && tn !== dropHi) kept.push(tn);
      }
      if (kept.length === 0) return BOTTOM_VALUE;
      if (kept.length === 1 && (kept[0] === 'null' || kept[0] === 'Null')) {
        return preserveValueMeta(value, concrete(null, 'null', value.provenance, value.labels));
      }
      if (kept.length === 1 && (kept[0] === 'undefined' || kept[0] === 'Undefined')) {
        return preserveValueMeta(value, concrete(undefined, undefined, value.provenance, value.labels));
      }
      const nextPrimary = (value.typeName && kept.indexOf(value.typeName) >= 0) ? value.typeName : kept[0];
      const copy = Object.assign({}, value, { typeName: nextPrimary });
      delete copy.typeNames;
      if (Object.prototype.hasOwnProperty.call(copy, 'notNull')) delete copy.notNull;
      if (Object.prototype.hasOwnProperty.call(copy, 'objectOrNull')) delete copy.objectOrNull;
      return kept.length === 1 ? Object.freeze(copy) : withTypeNames(Object.freeze(copy), kept);
    }
  }
  if (literal === null && value.kind === V.OPAQUE && !value.typeName) {
    if (value.objectOrNull) {
      // ECMA-262 §13.5.3: `typeof x === "object"` AND `x !== null` proves non-null Object.
      const copy = Object.assign({}, value, { typeName: 'Object' });
      delete copy.objectOrNull;
      if (Object.prototype.hasOwnProperty.call(copy, 'notNull')) delete copy.notNull;
      return Object.freeze(copy);
    }
    if (!value.notNull) {
      return Object.freeze(Object.assign({}, value, { notNull: true }));
    }
  }
  if (literal === undefined && value.kind === V.OPAQUE && !value.typeName &&
      !(value.typeNames && value.typeNames.size > 0) &&
      value.jsonOrProto && !value.jsonDecoded) {
    const copy = Object.assign({}, value, { typeName: 'Object' });
    if (Object.prototype.hasOwnProperty.call(copy, 'notNull')) delete copy.notNull;
    if (Object.prototype.hasOwnProperty.call(copy, 'objectOrNull')) delete copy.objectOrNull;
    const names = value.notNull
      ? ['Object', 'String', 'Number', 'Boolean', 'Function']
      : ['Object', 'String', 'Number', 'Boolean', 'Function', 'null'];
    return withTypeNames(Object.freeze(copy), names);
  }
  return value;
}

// --- typeof / instanceof refinement ---------------------------------------

function jsTypeof(v) {
  if (v === null) return 'object';
  if (v === undefined) return 'undefined';
  return typeof v;
}

function refineByTypeCore(value, typeStr, db, negated) {
  if (!value || value.kind === V.BOTTOM) return value;
  if (value.kind === V.DISJUNCT) {
    return disjunctMap(value, (v) => refineByTypeCore(v, typeStr, db, negated));
  }
  const matches = (t) => (negated ? t !== typeStr : t === typeStr);
  if (value.kind === V.CONCRETE) {
    return matches(jsTypeof(value.value)) ? value : BOTTOM_VALUE;
  }
  if (value.kind === V.ONE_OF) {
    const remaining = [];
    for (let i = 0; i < value.values.length; i++) {
      if (matches(jsTypeof(value.values[i]))) remaining.push(value.values[i]);
    }
    if (remaining.length === 0) return BOTTOM_VALUE;
    if (remaining.length === 1) {
      return preserveValueMeta(value, concrete(remaining[0], value.typeName, value.provenance, value.labels));
    }
    return preserveValueMeta(value, oneOf(remaining, value.typeName, value.provenance, value.labels));
  }
  if (value.kind === V.OBJECT) {
    const t = ((value.typeName && value.typeName.startsWith('class:')) || value.objId === 'builtin:Function.prototype') ? 'function' : 'object';
    return matches(t) ? value : BOTTOM_VALUE;
  }
  if (value.kind === V.KEY_LIST) {
    return matches('object') ? value : BOTTOM_VALUE;
  }
  if (value.kind === V.CLOSURE || value.kind === V.BOUND_METHOD || value.boundCall) {
    return matches('function') ? value : BOTTOM_VALUE;
  }
  if (value.kind === V.INTERVAL)    return matches('number') ? value : BOTTOM_VALUE;
  if (value.kind === V.STR_PATTERN) return matches('string') ? value : BOTTOM_VALUE;
  if (value.kind === V.OPAQUE) {
    if (value.typeName && value.typeNames && value.typeNames.size > 0) {
      const tns = allTypeNames(value);
      const kept = [];
      for (const tn of tns) {
        const expected = typeNameToTypeof(tn, db);
        if (!expected || matches(expected)) kept.push(tn);
      }
      if (kept.length === 0) return BOTTOM_VALUE;
      if (kept.length === tns.size) return value;
      const nextPrimary = (value.typeName && kept.indexOf(value.typeName) >= 0) ? value.typeName : kept[0];
      const copy = Object.assign({}, value, { typeName: nextPrimary });
      delete copy.typeNames;
      if (Object.prototype.hasOwnProperty.call(copy, 'notNull')) delete copy.notNull;
      if (Object.prototype.hasOwnProperty.call(copy, 'objectOrNull')) delete copy.objectOrNull;
      return kept.length === 1 ? Object.freeze(copy) : withTypeNames(Object.freeze(copy), kept);
    }
    if (value.jsonDecoded && !negated &&
        (typeStr === 'function' || typeStr === 'symbol' || typeStr === 'bigint')) {
      return BOTTOM_VALUE;
    }
    if (value.jsonOrProto && !negated &&
        (typeStr === 'symbol' || typeStr === 'bigint')) {
      return BOTTOM_VALUE;
    }
    if (value.typeNames && value.typeNames.size > 0) {
      const kept = [];
      for (const tn of value.typeNames) {
        const exp = typeNameToTypeof(tn, db);
        if (!exp || matches(exp)) kept.push(tn);
      }
      if (kept.length === 0) return BOTTOM_VALUE;
      if (kept.length === value.typeNames.size && value.typeName) return value;
      const copy = Object.assign({}, value, { typeName: kept[0] });
      delete copy.typeNames;
      if (kept.every(isPrimitiveTypeName)) {
        if (Object.prototype.hasOwnProperty.call(copy, 'notNull')) delete copy.notNull;
        if (Object.prototype.hasOwnProperty.call(copy, 'notArray')) delete copy.notArray;
        if (Object.prototype.hasOwnProperty.call(copy, 'noStringProto')) delete copy.noStringProto;
        if (Object.prototype.hasOwnProperty.call(copy, 'objectOrNull')) delete copy.objectOrNull;
      }
      return kept.length === 1 ? Object.freeze(copy) : withTypeNames(Object.freeze(copy), kept);
    }
    if (!value.typeName && value.objectOrNull) {
      return matches('object') ? value : BOTTOM_VALUE;
    }
    // ECMA-262 §25.5.1 (JSON.parse) + §25.5.1.1 InternalizeJSONProperty
    // without a reviver: every JSON text value is `null`, an ordinary Object
    // / Array, a String, a Number, or a Boolean, so its `typeof` is one of
    // "object" | "string" | "number" | "boolean" (never "function",
    // "undefined", "symbol", "bigint"). When the refinement excludes
    // "object" the value is provably primitive; record the exact primitive
    // type set so later `[[Set]]` / `__proto__` writes treat it as such.
    if (!value.typeName && value.jsonDecoded) {
      const JSON_TYPEOF = ['object', 'string', 'number', 'boolean'];
      const keptT = JSON_TYPEOF.filter(matches);
      if (keptT.length === 0) return BOTTOM_VALUE;
      if (keptT.indexOf('object') === -1) {
        const names = keptT.map(t => (t === 'string' ? 'String' : (t === 'number' ? 'Number' : 'Boolean')));
        const copy = Object.assign({}, value, { typeName: names[0] });
        if (Object.prototype.hasOwnProperty.call(copy, 'notNull')) delete copy.notNull;
        if (Object.prototype.hasOwnProperty.call(copy, 'notArray')) delete copy.notArray;
        if (Object.prototype.hasOwnProperty.call(copy, 'noStringProto')) delete copy.noStringProto;
        return names.length === 1 ? Object.freeze(copy) : withTypeNames(Object.freeze(copy), names);
      }
      if (value.notNull && keptT.length < JSON_TYPEOF.length) {
        const names = keptT.map(t => (t === 'object' ? 'Object' : (t === 'string' ? 'String' : (t === 'number' ? 'Number' : 'Boolean'))));
        const copy = Object.assign({}, value, { typeName: names[0] });
        if (Object.prototype.hasOwnProperty.call(copy, 'notNull')) delete copy.notNull;
        if (Object.prototype.hasOwnProperty.call(copy, 'objectOrNull')) delete copy.objectOrNull;
        return names.length === 1 ? Object.freeze(copy) : withTypeNames(Object.freeze(copy), names);
      }
    }
    if (!value.typeName && value.jsonOrProto) {
      const JP_TYPEOF = ['object', 'string', 'number', 'boolean', 'function', 'undefined'];
      const keptT = JP_TYPEOF.filter(matches);
      if (keptT.length === 0) return BOTTOM_VALUE;
      if (keptT.indexOf('object') === -1 || (value.notNull && keptT.length < JP_TYPEOF.length)) {
        const parts = [];
        const names = [];
        for (let ki = 0; ki < keptT.length; ki++) {
          const kt = keptT[ki];
          if (kt === 'undefined') {
            parts.push(preserveValueMeta(value, concrete(undefined, undefined, value.provenance, value.labels)));
          } else {
            names.push(
              kt === 'object' ? 'Object' :
              (kt === 'string' ? 'String' : (kt === 'number' ? 'Number' : (kt === 'boolean' ? 'Boolean' : 'Function')))
            );
          }
        }
        if (names.length > 0) {
          const copy = Object.assign({}, value, { typeName: names[0] });
          if (Object.prototype.hasOwnProperty.call(copy, 'notNull')) delete copy.notNull;
          if (Object.prototype.hasOwnProperty.call(copy, 'objectOrNull')) delete copy.objectOrNull;
          if (keptT.indexOf('object') === -1) {
            if (Object.prototype.hasOwnProperty.call(copy, 'notArray')) delete copy.notArray;
            if (Object.prototype.hasOwnProperty.call(copy, 'noStringProto')) delete copy.noStringProto;
          }
          parts.push(names.length === 1 ? Object.freeze(copy) : withTypeNames(Object.freeze(copy), names));
        }
        return parts.length === 1 ? parts[0] : disjunct(parts, value.provenance, db);
      }
    }
    if (value.typeName) {
      const expected = typeNameToTypeof(value.typeName, db);
      if (expected && !matches(expected)) return BOTTOM_VALUE;
    } else if (!negated) {
      if (typeStr === 'undefined') {
        return preserveValueMeta(value, concrete(undefined, undefined, value.provenance, value.labels));
      }
      // ECMA-262 §13.5.3: `typeof x === "object"` iff `x === null` or `x` is
      // a non-callable Object. When `notNull` already excludes `null` (e.g.
      // `!!x && typeof x === "object"` or `x !== null && typeof x === "object"`),
      // narrow directly to `Object`; otherwise record `objectOrNull` so a
      // subsequent `x !== null` / `if (x)` guard completes the narrowing to `Object`.
      if (typeStr === 'object') {
        if (value.notNull) {
          const objCopy = Object.assign({}, value, { typeName: 'Object' });
          delete objCopy.notNull;
          if (Object.prototype.hasOwnProperty.call(objCopy, 'objectOrNull')) delete objCopy.objectOrNull;
          return Object.freeze(objCopy);
        }
        return Object.freeze(Object.assign({}, value, { objectOrNull: true }));
      }
      const typedName =
        typeStr === 'string' ? 'String' :
        typeStr === 'number' ? 'Number' :
        typeStr === 'boolean' ? 'Boolean' :
        typeStr === 'bigint' ? 'BigInt' :
        typeStr === 'symbol' ? 'Symbol' :
        typeStr === 'function' ? 'Function' : null;
      if (typedName) {
        const copy = Object.assign({}, value, { typeName: typedName });
        if (Object.prototype.hasOwnProperty.call(copy, 'notNull')) delete copy.notNull;
        if (Object.prototype.hasOwnProperty.call(copy, 'notArray')) delete copy.notArray;
        if (Object.prototype.hasOwnProperty.call(copy, 'noStringProto')) delete copy.noStringProto;
        if (Object.prototype.hasOwnProperty.call(copy, 'objectOrNull')) delete copy.objectOrNull;
        return Object.freeze(copy);
      }
    } else if (typeStr === 'object' && !value.notNull) {
      // ECMA-262 §13.5.3: `typeof null === "object"`, so `typeof x !== "object"`
      // proves `x !== null`.
      return Object.freeze(Object.assign({}, value, { notNull: true }));
    }
    return value;
  }
  return value;
}

function refineByType(value, typeStr, db) {
  return refineByTypeCore(value, typeStr, db, false);
}

function refineNotByType(value, typeStr, db) {
  return refineByTypeCore(value, typeStr, db, true);
}

function refineInstanceof(value, ctorName, db) {
  if (!value || value.kind === V.BOTTOM) return value;
  if (value.kind === V.DISJUNCT) {
    return disjunctMap(value, (v) => refineInstanceof(v, ctorName, db));
  }
  if (value.kind === V.CONCRETE) {
    if (value.value === null || typeof value.value !== 'object') return BOTTOM_VALUE;
    if (ctorName === 'Object' || !value.typeName) return value;
    if (typeChainIncludes(db, value.typeName, ctorName)) return value;
    return (hasTypeInDB(db, value.typeName) && hasTypeInDB(db, ctorName)) ? BOTTOM_VALUE : value;
  }
  if (value.kind === V.ONE_OF || value.kind === V.INTERVAL || value.kind === V.STR_PATTERN) {
    return BOTTOM_VALUE;
  }
  if (value.kind === V.OBJECT || value.kind === V.OPAQUE || value.kind === V.CLOSURE) {
    if (value.kind === V.OPAQUE && !value.typeNames && isPrimitiveTypeName(value.typeName)) return BOTTOM_VALUE;
    if (ctorName === 'Object') return value;
    if (ctorName === 'Function') {
      if (value.kind === V.CLOSURE) return value;
      if (value.kind === V.OBJECT) {
        return (typeof value.typeName === 'string' && value.typeName.startsWith('class:')) ? value : BOTTOM_VALUE;
      }
      if (value.jsonDecoded) return BOTTOM_VALUE;
      const cat = typeNameToTypeof(value.typeName, db);
      if (cat === 'function') return value;
      if (cat === 'object') return BOTTOM_VALUE;
      return value;
    }
    if (value.typeName && value.typeNames && value.typeNames.size > 0) {
      const tns = allTypeNames(value);
      const matched = [];
      let canNarrowToCtor = false;
      let hasUnknown = false;
      for (const tn of tns) {
        if (value.kind === V.OPAQUE && isPrimitiveTypeName(tn)) continue;
        if (typeChainIncludes(db, tn, ctorName)) {
          matched.push(tn);
        } else if (value.kind === V.OPAQUE && (typeChainIncludes(db, ctorName, tn) || (tn === 'Object' && hasTypeInDB(db, ctorName)))) {
          canNarrowToCtor = true;
        } else if (!hasTypeInDB(db, tn) || !hasTypeInDB(db, ctorName)) {
          hasUnknown = true;
          matched.push(tn);
        }
      }
      if (matched.length === 0 && !canNarrowToCtor && !hasUnknown) return BOTTOM_VALUE;
      if (matched.length === tns.size && !canNarrowToCtor) return value;
      const kept = matched.slice();
      if (canNarrowToCtor && kept.indexOf(ctorName) < 0) kept.push(ctorName);
      const nextPrimary = kept.indexOf(ctorName) >= 0 ? ctorName : kept[0];
      const narrowed = Object.assign({}, value, { typeName: nextPrimary });
      delete narrowed.typeNames;
      return withTypeNames(Object.freeze(narrowed), kept);
    }
    if (!value.typeName) return value;
    if (typeChainIncludes(db, value.typeName, ctorName)) return value;
    if (value.kind === V.OPAQUE) {
      if (typeChainIncludes(db, ctorName, value.typeName)) {
        const narrowed = Object.assign({}, value);
        narrowed.typeName = ctorName;
        return Object.freeze(narrowed);
      }
      if (value.typeName === 'Object') {
        if (hasTypeInDB(db, ctorName)) {
          const narrowed = Object.assign({}, value);
          narrowed.typeName = ctorName;
          return Object.freeze(narrowed);
        }
        return value;
      }
    }
    if (!hasTypeInDB(db, value.typeName) || !hasTypeInDB(db, ctorName)) {
      return value;
    }
    return BOTTOM_VALUE;
  }
  return value;
}

function refineNotInstanceof(value, ctorName, db) {
  if (!value || value.kind === V.BOTTOM) return value;
  if (value.kind === V.DISJUNCT) {
    return disjunctMap(value, (v) => refineNotInstanceof(v, ctorName, db));
  }
  if (value.kind === V.CONCRETE && value.value !== null && typeof value.value === 'object') {
    if (ctorName === 'Object') return BOTTOM_VALUE;
    return (value.typeName && typeChainIncludes(db, value.typeName, ctorName)) ? BOTTOM_VALUE : value;
  }
  if (value.kind === V.CONCRETE || value.kind === V.ONE_OF ||
      value.kind === V.INTERVAL || value.kind === V.STR_PATTERN) {
    return value;
  }
  if (value.kind === V.CLOSURE && ctorName === 'Function') return BOTTOM_VALUE;
  if (value.kind === V.OBJECT || value.kind === V.OPAQUE || value.kind === V.CLOSURE) {
    if (value.kind === V.OPAQUE && !value.typeNames && isPrimitiveTypeName(value.typeName)) return value;
    if (value.typeName && value.typeNames && value.typeNames.size > 0) {
      const tns = allTypeNames(value);
      const kept = [];
      for (const tn of tns) {
        if ((value.kind === V.OPAQUE && isPrimitiveTypeName(tn)) || !typeChainIncludes(db, tn, ctorName)) {
          kept.push(tn);
        }
      }
      if (kept.length === 0) return BOTTOM_VALUE;
      if (kept.length === tns.size) return value;
      const nextPrimary = kept.indexOf(value.typeName) >= 0 ? value.typeName : kept[0];
      const narrowed = Object.assign({}, value, { typeName: nextPrimary });
      delete narrowed.typeNames;
      return withTypeNames(Object.freeze(narrowed), kept);
    }
    if (!value.typeName) return value;
    if (typeChainIncludes(db, value.typeName, ctorName)) return BOTTOM_VALUE;
    return value;
  }
  return value;
}

module.exports = {
  preserveValueMeta,
  refineEq,
  refineNeq,
  refineNumericRange,
  refineByType,
  refineNotByType,
  refineInstanceof,
  refineNotInstanceof,
};
