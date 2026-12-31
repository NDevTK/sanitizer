// transfer/props/helpers.js — ECMA-262 built-in prototype property tables
// and pure key/pattern overlap helpers extracted from transfer/props.js.
//
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const D = require('../../domain.js');
const { REASONS } = require('../../assumptions.js');
const { EVENT_HANDLER_IDL_ATTRS } = require('../../html/entities.js');

const KNOWN_PRIM_PROTO_PROPS = D.KNOWN_PRIM_PROTO_PROPS;
const KNOWN_ERROR_PROTO_SET = KNOWN_PRIM_PROTO_PROPS.Error;
const CLOSED_ERROR_OPAQUE_TYPES = new Set([
  'Error', 'TypeError', 'RangeError', 'ReferenceError', 'SyntaxError',
  'URIError', 'EvalError', 'AggregateError',
]);
const PRIMITIVE_OPAQUE_TYPES = new Set([
  'String', 'Number', 'Boolean', 'BigInt', 'Symbol',
]);
const KNOWN_JSON_PROTO_PROPS = new Set([
  ...KNOWN_PRIM_PROTO_PROPS.String,
  ...KNOWN_PRIM_PROTO_PROPS.Number,
  ...KNOWN_PRIM_PROTO_PROPS.Boolean,
  ...Object.getOwnPropertyNames(Array.prototype),
  '__proto__',
]);

const FN_PROTO_KEYS = D.FN_PROTO_KEYS;

const TYPED_ARRAY_CTOR_KEYS = new Set([
  ...FN_PROTO_KEYS, 'BYTES_PER_ELEMENT', 'from', 'of',
]);

// Complete ECMA-262 static property sets for closed intrinsic constructors
// (plus Function.prototype + Object.prototype). Any absent property on these
// constructors (e.g. `Object.isBuffer` on plain `{}.constructor`) is guaranteed
// `undefined` unless user code installed it on the constructor or Function.prototype.
const KNOWN_BUILTIN_CTOR_PROPS = Object.freeze({
  GlobalObjectCtor: new Set([
    ...FN_PROTO_KEYS,
    'assign', 'create', 'defineProperties', 'defineProperty', 'entries',
    'freeze', 'fromEntries', 'getOwnPropertyDescriptor', 'getOwnPropertyDescriptors',
    'getOwnPropertyNames', 'getOwnPropertySymbols', 'getPrototypeOf', 'groupBy',
    'hasOwn', 'is', 'isExtensible', 'isFrozen', 'isSealed', 'keys',
    'preventExtensions', 'seal', 'setPrototypeOf', 'values',
  ]),
  GlobalArrayCtor: new Set([
    ...FN_PROTO_KEYS, 'from', 'fromAsync', 'isArray', 'of',
  ]),
  GlobalStringCtor: new Set([
    ...FN_PROTO_KEYS, 'fromCharCode', 'fromCodePoint', 'raw',
  ]),
  GlobalNumber: new Set([
    ...FN_PROTO_KEYS,
    'EPSILON', 'MAX_SAFE_INTEGER', 'MAX_VALUE', 'MIN_SAFE_INTEGER', 'MIN_VALUE',
    'NaN', 'NEGATIVE_INFINITY', 'POSITIVE_INFINITY',
    'isFinite', 'isInteger', 'isNaN', 'isSafeInteger', 'parseFloat', 'parseInt',
  ]),
  GlobalBoolean: new Set([...FN_PROTO_KEYS]),
  GlobalFunctionCtor: new Set([...FN_PROTO_KEYS]),
  GlobalAsyncFunctionCtor: new Set([...FN_PROTO_KEYS]),
  GlobalGeneratorFunctionCtor: new Set([...FN_PROTO_KEYS]),
  GlobalAsyncGeneratorFunctionCtor: new Set([...FN_PROTO_KEYS]),
  GlobalDateCtor: new Set([...FN_PROTO_KEYS, 'now', 'parse', 'UTC']),
  GlobalRegExpCtor: new Set([
    ...FN_PROTO_KEYS, 'escape', 'input', '$_', 'lastMatch', '$&', 'lastParen', '$+',
    'leftContext', '$`', 'rightContext', "$'",
    '$1', '$2', '$3', '$4', '$5', '$6', '$7', '$8', '$9',
  ]),
  GlobalMapCtor: new Set([...FN_PROTO_KEYS, 'groupBy']),
  GlobalSetCtor: new Set([...FN_PROTO_KEYS]),
  GlobalWeakMapCtor: new Set([...FN_PROTO_KEYS]),
  GlobalWeakSetCtor: new Set([...FN_PROTO_KEYS]),
  GlobalWeakRefCtor: new Set([...FN_PROTO_KEYS]),
  GlobalFinalizationRegistryCtor: new Set([...FN_PROTO_KEYS]),
  GlobalProxyCtor: new Set([...FN_PROTO_KEYS, 'revocable']),
  GlobalPromiseCtor: new Set([
    ...FN_PROTO_KEYS, 'all', 'allSettled', 'any', 'race', 'reject', 'resolve',
    'try', 'withResolvers',
  ]),
  GlobalSymbolCtor: new Set([
    ...FN_PROTO_KEYS, 'for', 'keyFor',
    'asyncDispose', 'asyncIterator', 'dispose', 'hasInstance', 'isConcatSpreadable',
    'iterator', 'match', 'matchAll', 'replace', 'search', 'species', 'split',
    'toPrimitive', 'toStringTag', 'unscopables',
  ]),
  GlobalBigInt: new Set([...FN_PROTO_KEYS, 'asIntN', 'asUintN']),
  GlobalArrayBufferCtor: new Set([...FN_PROTO_KEYS, 'isView']),
  GlobalSharedArrayBufferCtor: new Set([...FN_PROTO_KEYS]),
  GlobalDataViewCtor: new Set([...FN_PROTO_KEYS]),
  GlobalErrorCtor: new Set([
    ...FN_PROTO_KEYS, 'captureStackTrace', 'isError', 'prepareStackTrace', 'stackTraceLimit',
  ]),
  GlobalTypeErrorCtor: new Set([...FN_PROTO_KEYS]),
  GlobalRangeErrorCtor: new Set([...FN_PROTO_KEYS]),
  GlobalSyntaxErrorCtor: new Set([...FN_PROTO_KEYS]),
  GlobalReferenceErrorCtor: new Set([...FN_PROTO_KEYS]),
  GlobalURIErrorCtor: new Set([...FN_PROTO_KEYS]),
  GlobalEvalErrorCtor: new Set([...FN_PROTO_KEYS]),
  GlobalAggregateErrorCtor: new Set([...FN_PROTO_KEYS]),
  GlobalTypedArrayCtor: TYPED_ARRAY_CTOR_KEYS,
  GlobalUint8ArrayCtor: TYPED_ARRAY_CTOR_KEYS,
  GlobalInt8ArrayCtor: TYPED_ARRAY_CTOR_KEYS,
  GlobalUint8ClampedArrayCtor: TYPED_ARRAY_CTOR_KEYS,
  GlobalInt16ArrayCtor: TYPED_ARRAY_CTOR_KEYS,
  GlobalUint16ArrayCtor: TYPED_ARRAY_CTOR_KEYS,
  GlobalInt32ArrayCtor: TYPED_ARRAY_CTOR_KEYS,
  GlobalUint32ArrayCtor: TYPED_ARRAY_CTOR_KEYS,
  GlobalFloat16ArrayCtor: TYPED_ARRAY_CTOR_KEYS,
  GlobalFloat32ArrayCtor: TYPED_ARRAY_CTOR_KEYS,
  GlobalFloat64ArrayCtor: TYPED_ARRAY_CTOR_KEYS,
  GlobalBigInt64ArrayCtor: TYPED_ARRAY_CTOR_KEYS,
  GlobalBigUint64ArrayCtor: TYPED_ARRAY_CTOR_KEYS,
});

// ECMA-262 standard `@@toStringTag` own properties on built-in prototypes
// (`{ [[Writable]]: false, [[Enumerable]]: false, [[Configurable]]: true }`).
const BUILTIN_TO_STRING_TAG = Object.freeze({
  ArrayBuffer: 'ArrayBuffer',
  SharedArrayBuffer: 'SharedArrayBuffer',
  DataView: 'DataView',
  BigInt: 'BigInt',
  Symbol: 'Symbol',
  Map: 'Map',
  Set: 'Set',
  WeakMap: 'WeakMap',
  WeakSet: 'WeakSet',
  Promise: 'Promise',
  FinalizationRegistry: 'FinalizationRegistry',
  WeakRef: 'WeakRef',
  GeneratorFunction: 'GeneratorFunction',
  AsyncGeneratorFunction: 'AsyncGeneratorFunction',
  AsyncFunction: 'AsyncFunction',
  Generator: 'Generator',
  AsyncGenerator: 'AsyncGenerator',
  Iterator: 'Iterator',
  ArrayIterator: 'Array Iterator',
  MapIterator: 'Map Iterator',
  SetIterator: 'Set Iterator',
  StringIterator: 'String Iterator',
  RegExpStringIterator: 'RegExp String Iterator',
  URL: 'URL',
  URLSearchParams: 'URLSearchParams',
  Headers: 'Headers',
  Request: 'Request',
  Response: 'Response',
  FormData: 'FormData',
  Blob: 'Blob',
  AbortController: 'AbortController',
  AbortSignal: 'AbortSignal',
  DOMException: 'DOMException',
});

// ECMA-262 standard `@@toStringTag` own properties on built-in namespace objects
// (`{ [[Writable]]: false, [[Enumerable]]: false, [[Configurable]]: true }`).
const GLOBAL_TO_STRING_TAG = Object.freeze({
  GlobalMath: 'Math',
  GlobalJSON: 'JSON',
  GlobalReflect: 'Reflect',
  GlobalAtomics: 'Atomics',
  GlobalIntl: 'Intl',
});

// ECMA-262 §23.2.5.1: TypedArray constructor BYTES_PER_ELEMENT constants
// (`{ [[Writable]]: false, [[Enumerable]]: false, [[Configurable]]: false }`).
const GLOBAL_TYPED_ARRAY_BPE = Object.freeze({
  GlobalInt8ArrayCtor: 1,
  GlobalUint8ArrayCtor: 1,
  GlobalUint8ClampedArrayCtor: 1,
  GlobalInt16ArrayCtor: 2,
  GlobalUint16ArrayCtor: 2,
  GlobalFloat16ArrayCtor: 2,
  GlobalInt32ArrayCtor: 4,
  GlobalUint32ArrayCtor: 4,
  GlobalFloat32ArrayCtor: 4,
  GlobalFloat64ArrayCtor: 8,
  GlobalBigInt64ArrayCtor: 8,
  GlobalBigUint64ArrayCtor: 8,
});

const BPE_CONST_SET = new Set(['BYTES_PER_ELEMENT']);

const SYMBOL_WELL_KNOWN_CONSTANTS = new Set([
  'asyncIterator', 'hasInstance', 'isConcatSpreadable', 'iterator',
  'match', 'matchAll', 'replace', 'search', 'species', 'split',
  'toPrimitive', 'toStringTag', 'unscopables', 'dispose', 'asyncDispose',
]);

// ECMA-262 §21.1.2 / §21.3.1 / §20.4.2 / §23.2.5.1: non-writable, non-configurable built-in constants.
const GLOBAL_NON_WRITABLE_CONSTANTS = Object.freeze({
  GlobalMath: new Set(['E', 'LN10', 'LN2', 'LOG10E', 'LOG2E', 'PI', 'SQRT1_2', 'SQRT2']),
  GlobalNumber: new Set([
    'EPSILON', 'MAX_SAFE_INTEGER', 'MAX_VALUE', 'MIN_SAFE_INTEGER',
    'MIN_VALUE', 'NaN', 'NEGATIVE_INFINITY', 'POSITIVE_INFINITY',
  ]),
  GlobalSymbolCtor: SYMBOL_WELL_KNOWN_CONSTANTS,
  GlobalInt8ArrayCtor: BPE_CONST_SET,
  GlobalUint8ArrayCtor: BPE_CONST_SET,
  GlobalUint8ClampedArrayCtor: BPE_CONST_SET,
  GlobalInt16ArrayCtor: BPE_CONST_SET,
  GlobalUint16ArrayCtor: BPE_CONST_SET,
  GlobalFloat16ArrayCtor: BPE_CONST_SET,
  GlobalInt32ArrayCtor: BPE_CONST_SET,
  GlobalUint32ArrayCtor: BPE_CONST_SET,
  GlobalFloat32ArrayCtor: BPE_CONST_SET,
  GlobalFloat64ArrayCtor: BPE_CONST_SET,
  GlobalBigInt64ArrayCtor: BPE_CONST_SET,
  GlobalBigUint64ArrayCtor: BPE_CONST_SET,
});

// ECMA-262 built-in constructors with an own `[Symbol.species]` accessor getter
// (`{ get, set: undefined, enumerable: false, configurable: true }`).
const BUILTIN_SPECIES_CTORS = new Set([
  'GlobalArrayCtor', 'GlobalRegExpCtor', 'GlobalMapCtor', 'GlobalSetCtor',
  'GlobalPromiseCtor', 'GlobalArrayBufferCtor', 'GlobalSharedArrayBufferCtor',
  'GlobalTypedArrayCtor', 'GlobalInt8ArrayCtor', 'GlobalUint8ArrayCtor',
  'GlobalUint8ClampedArrayCtor', 'GlobalInt16ArrayCtor', 'GlobalUint16ArrayCtor',
  'GlobalInt32ArrayCtor', 'GlobalUint32ArrayCtor', 'GlobalFloat16ArrayCtor',
  'GlobalFloat32ArrayCtor', 'GlobalFloat64ArrayCtor',
  'GlobalBigInt64ArrayCtor', 'GlobalBigUint64ArrayCtor',
]);

const TYPED_ARRAY_TYPE_SET = new Set([
  'TypedArray', 'Int8Array', 'Uint8Array', 'Uint8ClampedArray',
  'Int16Array', 'Uint16Array', 'Int32Array', 'Uint32Array',
  'Float16Array', 'Float32Array', 'Float64Array',
  'BigInt64Array', 'BigUint64Array',
]);

// ECMA-262 standard `@@iterator` method identity per built-in type:
// Array/Arguments -> Array.prototype.values; TypedArray -> TypedArray.prototype.values;
// Set -> Set.prototype.values; Map/URLSearchParams/Headers/FormData -> *.prototype.entries;
// String/Generator/Iterator -> unique `@@iterator`.
// When `ownOnly` is true, concrete TypedArray prototypes (`Uint8Array.prototype`, …)
// return null because `@@iterator` is own only on `%TypedArray%.prototype` (§23.2.3.32).
function builtinIteratorSpec(typeName, defaultMethod, ownOnly) {
  if (typeName === 'Array' || typeName === 'Arguments') {
    return { ownerType: 'Array', methodName: 'values' };
  }
  if (typeName === 'Set') {
    return { ownerType: 'Set', methodName: 'values' };
  }
  if (TYPED_ARRAY_TYPE_SET.has(typeName)) {
    if (ownOnly && typeName !== 'TypedArray') return null;
    return { ownerType: 'TypedArray', methodName: 'values' };
  }
  if (typeName === 'Map' || typeName === 'URLSearchParams' ||
      typeName === 'Headers' || typeName === 'FormData') {
    return { ownerType: typeName, methodName: 'entries' };
  }
  if (typeName === 'String' || typeName === 'Generator' || typeName === 'Iterator') {
    return { ownerType: typeName, methodName: defaultMethod };
  }
  return null;
}

function boundMethodCellKey(v) {
  return 'dom:bound:' + (v.ownerType || '') + ':' + (v.namespaceName || '') + ':' + (v.methodName || '');
}

function protoRefTypeName(state, protoId) {
  if (protoId === 'builtin:Array.prototype') return 'Array';
  if (protoId === 'builtin:Function.prototype') return 'Function';
  if (state && state.heap && typeof protoId === 'string') {
    const pc = D.overlayGetStruct(state.heap, protoId);
    if (pc) {
      if (pc.typeName && pc.typeName !== 'Object' && pc.typeName !== 'object') return pc.typeName;
      if (pc.kind === 'Array') return 'Array';
      if (pc.kind === 'Function') return 'Function';
    }
  }
  return 'Object';
}

const _uniqueTagByDB = new WeakMap();

// Map an Element TypeDB subtype to its unique lowercase HTML tag name when
// exactly one entry in `db.tagMap` maps to that type (e.g. `HTMLButtonElement`
// -> `'button'`, `HTMLInputElement` -> `'input'`). Ambiguous types such as
// `HTMLElement` or `HTMLHeadingElement` return null.
function uniqueTagForElementType(db, typeName) {
  if (!db || !typeName || !db.tagMap) return null;
  let byType = _uniqueTagByDB.get(db);
  if (!byType) {
    byType = new Map();
    const counts = new Map();
    for (const tag in db.tagMap) {
      if (!Object.prototype.hasOwnProperty.call(db.tagMap, tag)) continue;
      const tn = db.tagMap[tag];
      if (!tn) continue;
      counts.set(tn, (counts.get(tn) || 0) + 1);
      if (counts.get(tn) === 1) byType.set(tn, tag);
      else byType.delete(tn);
    }
    if (Object.isFrozen(db) && Object.isFrozen(db.tagMap)) _uniqueTagByDB.set(db, byType);
  }
  return byType.get(typeName) || null;
}

function builtinProtoHasUnknown(state, primType, db) {
  if (!state || !state.heap) return false;
  const ids = [];
  const seen = new Set();
  const pushType = (tn) => {
    if (!tn || seen.has(tn)) return;
    seen.add(tn);
    ids.push('builtin:' + tn + '.prototype');
  };
  let cur = primType;
  if (cur === 'Document') pushType('HTMLDocument');
  while (cur && !seen.has(cur)) {
    pushType(cur);
    const td = db && db.types ? db.types[cur] : null;
    cur = td && td.extends ? td.extends : null;
  }
  pushType('Object');
  for (let i = 0; i < ids.length; i++) {
    const c = D.overlayGetStruct(state.heap, ids[i]);
    if (!c) continue;
    if (D.cellMeta(c, 'any') || D.cellMeta(c, 'widened') ||
        D.cellMeta(c, 'computedWrite') || D.cellMeta(c, 'opaqueSource') ||
        D.cellMeta(c, 'hasAccessor') ||
        (c.getters && Object.keys(c.getters).length > 0) ||
        c.protoUnknown || c.protos || c.proto !== undefined) {
      return true;
    }
  }
  return false;
}

// Like `builtinProtoHasUnknown`, except tracked `computedWrite` summaries are
// excluded when the caller explicitly consults `computedWrite` (or already ran
// `lookupUserBuiltinProto`).
function builtinProtoHasOpaqueMeta(state, primType) {
  if (!state || !state.heap) return false;
  const ids = ['builtin:' + primType + '.prototype', 'builtin:Object.prototype'];
  for (let i = 0; i < ids.length; i++) {
    const c = D.overlayGetStruct(state.heap, ids[i]);
    if (!c) continue;
    if (D.cellMeta(c, 'any') || D.cellMeta(c, 'widened') ||
        D.cellMeta(c, 'opaqueSource') || D.cellMeta(c, 'hasAccessor') ||
        (c.getters && Object.keys(c.getters).length > 0)) {
      return true;
    }
  }
  return false;
}

// ECMA-262 §6.2.5.6 PutValue on primitives (`prim[k] = v`) can only observe
// side effects through an inherited setter on `<Prim>.prototype` or
// `Object.prototype` (or an unknown/opaque prototype mutation); plain data
// `computedWrite` entries on built-in prototypes cannot install setters.
function builtinProtoHasWriteOpaqueMeta(state, primType) {
  if (!state || !state.heap) return false;
  const ids = ['builtin:' + primType + '.prototype', 'builtin:Object.prototype'];
  for (let i = 0; i < ids.length; i++) {
    const c = D.overlayGetStruct(state.heap, ids[i]);
    if (!c) continue;
    if (D.cellMeta(c, 'any') || D.cellMeta(c, 'widened') ||
        D.cellMeta(c, 'opaqueSource') || D.cellMeta(c, 'hasAccessor') ||
        (c.setters && Object.keys(c.setters).length > 0)) {
      return true;
    }
  }
  return false;
}

// ECMA-262 §6.1.7: String-keyed properties and dynamic string writes
// (`fields`/`any`/`computedWrite`) never collide with Symbol-keyed properties.
function builtinProtoHasUnknownSymbol(state, primType) {
  if (!state || !state.heap) return false;
  const ids = ['builtin:' + primType + '.prototype', 'builtin:Object.prototype'];
  for (let i = 0; i < ids.length; i++) {
    const c = D.overlayGetStruct(state.heap, ids[i]);
    if (!c) continue;
    if (D.cellMeta(c, 'anySymbol') || D.cellMeta(c, 'opaqueSource') ||
        D.cellMeta(c, 'hasAccessor') ||
        (c.symbolGetters && Object.keys(c.symbolGetters).length > 0)) {
      return true;
    }
  }
  return false;
}

function strPatternOfLeaf(key) {
  if (!key) return null;
  if (key.kind === D.V.CONCRETE) {
    if (typeof key.value === 'symbol') return null;
    if (key.value !== null && (typeof key.value === 'object' || typeof key.value === 'function')) return null;
    const s = String(key.value);
    return { prefix: s, suffix: s, exactLength: s.length, minLength: s.length, maxLength: s.length };
  }
  if (key.kind === D.V.ONE_OF && Array.isArray(key.values) && key.values.length > 0) {
    let prefix = null;
    let suffix = null;
    let minLen = Infinity;
    let maxLen = -1;
    for (let i = 0; i < key.values.length; i++) {
      const x = key.values[i];
      if (typeof x === 'symbol') return null;
      if (x !== null && (typeof x === 'object' || typeof x === 'function')) return null;
      const s = String(x);
      if (s.length < minLen) minLen = s.length;
      if (s.length > maxLen) maxLen = s.length;
      if (prefix === null) {
        prefix = s;
        suffix = s;
      } else {
        let pi = 0;
        const pLim = Math.min(prefix.length, s.length);
        while (pi < pLim && prefix.charCodeAt(pi) === s.charCodeAt(pi)) pi++;
        prefix = prefix.slice(0, pi);
        let si = 0;
        const sLim = Math.min(suffix.length, s.length);
        while (si < sLim && suffix.charCodeAt(suffix.length - 1 - si) === s.charCodeAt(s.length - 1 - si)) si++;
        suffix = si > 0 ? suffix.slice(suffix.length - si) : '';
      }
    }
    if (prefix === null) return null;
    const exactLength = minLen === maxLen ? minLen : undefined;
    return { prefix, suffix, exactLength, minLength: minLen, maxLength: maxLen };
  }
  if (key.kind === D.V.STR_PATTERN) {
    const sp = (key.pattern && typeof key.pattern === 'object') ? key.pattern : key;
    const p = sp.prefix || '';
    const s = sp.suffix || '';
    const hasLen = sp.exactLength !== undefined || sp.minLength !== undefined || sp.maxLength !== undefined;
    if (p.length > 0 || s.length > 0 || hasLen) {
      return {
        prefix: p,
        suffix: s,
        exactLength: sp.exactLength,
        minLength: sp.minLength,
        maxLength: sp.maxLength,
      };
    }
    return null;
  }
  if (key.kind === D.V.OPAQUE && key.strPattern && typeof key.strPattern === 'object') {
    const sp = key.strPattern;
    const p = sp.prefix || '';
    const s = sp.suffix || '';
    const hasLen = sp.exactLength !== undefined || sp.minLength !== undefined || sp.maxLength !== undefined;
    if (p.length > 0 || s.length > 0 || hasLen) {
      return {
        prefix: p,
        suffix: s,
        exactLength: sp.exactLength,
        minLength: sp.minLength,
        maxLength: sp.maxLength,
      };
    }
  }
  return null;
}

function strPatternOfKey(key) {
  if (!key) return null;
  if (key.kind !== D.V.DISJUNCT) return strPatternOfLeaf(key);
  const vars = D.disjunctVariants(key);
  let prefix = null;
  let suffix = null;
  let hasMin = true;
  let hasMax = true;
  let minLen = Infinity;
  let maxLen = -1;
  let sawAny = false;
  for (let i = 0; i < vars.length; i++) {
    const v = vars[i];
    if (!v || v.kind === D.V.BOTTOM) continue;
    const lp = strPatternOfLeaf(v);
    if (!lp) return null;
    sawAny = true;
    const p = lp.prefix || '';
    const s = lp.suffix || '';
    if (prefix === null) {
      prefix = p;
      suffix = s;
    } else {
      let pi = 0;
      const pLim = Math.min(prefix.length, p.length);
      while (pi < pLim && prefix.charCodeAt(pi) === p.charCodeAt(pi)) pi++;
      prefix = prefix.slice(0, pi);
      let si = 0;
      const sLim = Math.min(suffix.length, s.length);
      while (si < sLim && suffix.charCodeAt(suffix.length - 1 - si) === s.charCodeAt(s.length - 1 - si)) si++;
      suffix = si > 0 ? suffix.slice(suffix.length - si) : '';
    }
    const lo = lp.exactLength !== undefined ? lp.exactLength : lp.minLength;
    const hi = lp.exactLength !== undefined ? lp.exactLength : lp.maxLength;
    if (typeof lo === 'number') {
      if (lo < minLen) minLen = lo;
    } else {
      hasMin = false;
    }
    if (typeof hi === 'number') {
      if (hi > maxLen) maxLen = hi;
    } else {
      hasMax = false;
    }
  }
  if (!sawAny) return null;
  const outMin = hasMin && Number.isFinite(minLen) ? minLen : undefined;
  const outMax = hasMax && maxLen >= 0 ? maxLen : undefined;
  const outExact = (outMin !== undefined && outMin === outMax) ? outMin : undefined;
  if (prefix.length > 0 || suffix.length > 0 || outExact !== undefined || outMin !== undefined || outMax !== undefined) {
    return {
      prefix,
      suffix,
      exactLength: outExact,
      minLength: outMin,
      maxLength: outMax,
    };
  }
  return null;
}

function exactStrKey(key) {
  if (!key) return null;
  if (key.kind === D.V.CONCRETE) return String(key.value);
  if (key.kind === D.V.INTERVAL && key.isInt !== false &&
      Number.isFinite(key.lo) && key.lo === key.hi && Number.isInteger(key.lo)) {
    return String(key.lo);
  }
  if (key.kind === D.V.OPAQUE && key.strPattern && typeof key.strPattern.exactLength === 'number') {
    const p = key.strPattern.prefix || '';
    if (p.length === key.strPattern.exactLength) return p;
    const s = key.strPattern.suffix || '';
    if (s.length === key.strPattern.exactLength) return s;
  }
  return null;
}

function strPatternMatches(pat, name) {
  if (!pat) return true;
  if (typeof name !== 'string') return false;
  if (pat.exactLength !== undefined && name.length !== pat.exactLength) return false;
  if (pat.minLength !== undefined && name.length < pat.minLength) return false;
  if (pat.maxLength !== undefined && name.length > pat.maxLength) return false;
  if (name.length < pat.prefix.length + pat.suffix.length) return false;
  if (pat.prefix.length > 0 && !name.startsWith(pat.prefix)) return false;
  if (pat.suffix.length > 0 && !name.endsWith(pat.suffix)) return false;
  return true;
}

const SPECIAL_CW_META = Object.freeze({
  __proto__: 'cwProto',
  constructor: 'cwCtor',
  prototype: 'cwPrototype',
});

function isCanonicalArrayIdxName(propName) {
  return typeof propName === 'string' &&
    /^(?:0|[1-9]\d*)$/.test(propName) &&
    Number(propName) < 4294967295;
}

function cwKeyCouldMatchProp(cwKey, propName) {
  if (!cwKey) return true;
  if (typeof propName !== 'string') return true;
  const vs = D.disjunctVariants(cwKey);
  if (vs.length === 0) return true;
  const isNumProp = /^-?(?:\d+(?:\.\d*)?|\.\d+)(?:e[+-]?\d+)?$|^NaN$|^-?Infinity$/.test(propName);
  const isArrIdxProp = isCanonicalArrayIdxName(propName);
  for (let i = 0; i < vs.length; i++) {
    const kv = vs[i];
    if (!kv || kv.kind === D.V.BOTTOM) continue;
    if (kv.kind === D.V.CONCRETE) {
      if (kv.value === null || (typeof kv.value !== 'object' && typeof kv.value !== 'function')) {
        if (String(kv.value) === propName) return true;
        continue;
      }
      return true;
    }
    if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values) && kv.values.length > 0) {
      for (let vi = 0; vi < kv.values.length; vi++) {
        const x = kv.values[vi];
        if (x !== null && (typeof x === 'object' || typeof x === 'function')) return true;
        if (String(x) === propName) return true;
      }
      continue;
    }
    if (kv.kind === D.V.INTERVAL) {
      if (isNumProp) return true;
      continue;
    }
    if (kv.kind === D.V.STR_PATTERN) {
      const pat = strPatternOfKey(kv);
      if (pat && !strPatternMatches(pat, propName)) continue;
      if (kv.sanitizedFor && (kv.sanitizedFor.has('!' + propName) || kv.sanitizedFor.has('!str:' + propName))) continue;
      if (kv.sanitizedFor && kv.sanitizedFor.has('arr-idx') && !isArrIdxProp) continue;
      if (kv.sanitizedFor && kv.sanitizedFor.has('num') && !isNumProp && propName !== 'true' && propName !== 'false') continue;
      return true;
    }
    if (kv.kind === D.V.OPAQUE) {
      const pat = strPatternOfKey(kv);
      if (pat && !strPatternMatches(pat, propName)) continue;
      const isDefStr = (kv.typeName === 'String' || kv.typeName === 'string') &&
        !(kv.typeNames && kv.typeNames.size > 1);
      if (kv.typeName === 'Number' || kv.typeName === 'number') {
        if (!isNumProp) continue;
      } else if (kv.typeName === 'Boolean' || kv.typeName === 'boolean') {
        if (propName !== 'true' && propName !== 'false') continue;
      } else if (kv.typeName === 'Symbol' || kv.typeName === 'symbol') {
        continue;
      }
      if (kv.sanitizedFor && (kv.sanitizedFor.has('!' + propName) || (isDefStr && kv.sanitizedFor.has('!str:' + propName)))) continue;
      if (isDefStr && kv.notMatchRe && D.notMatchReExcludesLiteral(kv.notMatchRe, propName)) continue;
      if (isDefStr && kv.sanitizedFor && kv.sanitizedFor.has('arr-idx') && !isArrIdxProp) continue;
      if (isDefStr && kv.sanitizedFor && kv.sanitizedFor.has('num') && !isNumProp && propName !== 'true' && propName !== 'false') continue;
      return true;
    }
    return true;
  }
  return false;
}

function cellSpecialCwForProp(cell, propName) {
  if (!cell || typeof propName !== 'string') return null;
  const specMeta = Object.prototype.hasOwnProperty.call(SPECIAL_CW_META, propName)
    ? SPECIAL_CW_META[propName] : null;
  if (!specMeta) return null;
  if (!D.cellMeta(cell, 'cwSpecialTracked')) return null;
  const sv = D.cellMeta(cell, specMeta);
  return { tracked: true, value: (sv && sv.kind !== D.V.BOTTOM) ? sv : null };
}

const CW_SPECIAL_TRACKED_TRUE = D.concrete(true, 'boolean');

function buildComputedWriteMetaPatch(cell, writeVal, keyMetaVal, loc, typeDB, ctx, writeMayBeCallable, callableKeyOverride) {
  const prevCw = cell ? D.cellMeta(cell, 'computedWrite') : null;
  const effKey = (keyMetaVal && keyMetaVal.kind !== D.V.BOTTOM)
    ? keyMetaVal
    : D.opaque([], 'String', loc);
  const prevCwKey = cell ? D.cellMeta(cell, 'computedWriteKey') : null;
  const nextCw = prevCw ? D.join(prevCw, writeVal, typeDB) : writeVal;
  const nextCwKey = prevCw
    ? (prevCwKey ? D.join(prevCwKey, effKey, typeDB) : D.opaque([], 'String', loc))
    : effKey;
  const patch = {
    computedWrite: nextCw,
    computedWriteKey: nextCwKey,
  };
  const canTrackSpecial = !prevCw || !!D.cellMeta(cell, 'cwSpecialTracked');
  if (canTrackSpecial) {
    patch.cwSpecialTracked = CW_SPECIAL_TRACKED_TRUE;
    for (const propName in SPECIAL_CW_META) {
      if (!cwKeyCouldMatchProp(effKey, propName)) continue;
      const mk = SPECIAL_CW_META[propName];
      const prevSpec = cell ? D.cellMeta(cell, mk) : null;
      patch[mk] = prevSpec ? (prevSpec === prevCw ? nextCw : D.join(prevSpec, writeVal, typeDB)) : writeVal;
    }
  }
  const canTrackCallable = !prevCw || !!D.cellMeta(cell, 'cwCallableTracked');
  if (canTrackCallable && typeof writeMayBeCallable === 'boolean') {
    patch.cwCallableTracked = CW_SPECIAL_TRACKED_TRUE;
    if (writeMayBeCallable) {
      const ckIn = (callableKeyOverride && callableKeyOverride.kind !== D.V.BOTTOM) ? callableKeyOverride : effKey;
      const prevCk = cell ? D.cellMeta(cell, 'cwCallableKey') : null;
      patch.cwCallableKey = prevCk ? D.join(prevCk, ckIn, typeDB) : ckIn;
    }
  }
  if (cell && cell.meta && writeVal && writeVal.kind !== D.V.BOTTOM) {
    const writePat = ctx ? strPatternOfKey(effKey) : null;
    for (const mk in cell.meta) {
      if (!mk.startsWith('sk:')) continue;
      const existingPat = ctx && ctx.alloc ? ctx.alloc.singletonKeyPatterns.get(mk.slice(3)) : null;
      if (!ctx || !existingPat || !writePat || strPatternsCouldOverlap(existingPat, writePat)) {
        patch[mk] = D.join(cell.meta[mk], writeVal, typeDB);
      }
    }
  }
  return patch;
}

function strPatternsCouldOverlap(p1, p2) {
  if (!p1 || !p2) return true;
  const pre1 = p1.prefix || '';
  const pre2 = p2.prefix || '';
  if (pre1.length > 0 && pre2.length > 0 &&
      !pre1.startsWith(pre2) && !pre2.startsWith(pre1)) {
    return false;
  }
  const suf1 = p1.suffix || '';
  const suf2 = p2.suffix || '';
  if (suf1.length > 0 && suf2.length > 0 &&
      !suf1.endsWith(suf2) && !suf2.endsWith(suf1)) {
    return false;
  }
  return true;
}

function numericKeyCouldMatchProp(key, propName) {
  if (!key) return true;
  const vars = D.disjunctVariants(key);
  if (vars.length === 0) return true;
  for (let i = 0; i < vars.length; i++) {
    const kv = vars[i];
    if (!kv || kv.kind === D.V.BOTTOM) continue;
    if (kv.kind === D.V.INTERVAL) {
      if (propName === 'NaN') return true;
      if (propName === 'Infinity') { if (kv.hi === Infinity) return true; continue; }
      if (propName === '-Infinity') { if (kv.lo === -Infinity) return true; continue; }
      const n = Number(propName);
      if (Number.isNaN(n) || String(n) !== propName) continue;
      if (n < kv.lo || n > kv.hi) continue;
      if (kv.isInt && !Number.isInteger(n)) continue;
      return true;
    }
    if (kv.kind === D.V.OPAQUE && kv.typeName === 'Number') {
      if (propName === 'NaN' || propName === 'Infinity' || propName === '-Infinity') return true;
      const n = Number(propName);
      if (!Number.isNaN(n) && String(n) === propName) return true;
      continue;
    }
    if (kv.kind === D.V.OPAQUE && (kv.typeName === 'String' || kv.typeName === 'string') &&
        !(kv.typeNames && kv.typeNames.size > 1) && kv.sanitizedFor && kv.sanitizedFor.has('arr-idx')) {
      if (isCanonicalArrayIdxName(propName)) return true;
      continue;
    }
    if (kv.kind === D.V.CONCRETE && typeof kv.value === 'number') {
      if (String(kv.value) === propName) return true;
      continue;
    }
    return true;
  }
  return false;
}

// A top-level `var` / function declaration IS a property of the global
// object. The spellings the IR can see (`window.g`, `self.g`,
// `globalThis["g"]`, top-level `this.g`) are lowered as the variable
// itself (see global-alias.js). One that reaches the engine as a
// property access went through a route it could not: an alias
// (`var w = window; w.g`), a shadowed name. The variable and the
// property are then tracked separately, which can miss a flow — say so.
function globalVarAliasGap(ctx, obj, propName, loc, isWrite) {
  const names = ctx.module && ctx.module._globalVarNames;
  if (!names || !obj || obj.domCell !== 'dom:global:window' || typeof propName !== 'string') return null;
  if (!names.has(propName)) return null;
  return ctx.assumptions.raise(
    REASONS.UNIMPLEMENTED,
    'top-level variable `' + propName + '` is ' + (isWrite ? 'written' : 'read') +
      ' as a property of the global object through an alias — the property and the variable are tracked separately',
    loc
  );
}

function keyVariantDisjointFromPattern(kv, cwPat) {
  if (!kv || kv.kind === D.V.BOTTOM) return true;
  if (kv.kind === D.V.CONCRETE) {
    if (typeof kv.value === 'symbol') return true;
    if (kv.value !== null && (typeof kv.value === 'object' || typeof kv.value === 'function')) return false;
    return !strPatternMatches(cwPat, String(kv.value));
  }
  if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values) && kv.values.length > 0) {
    for (let i = 0; i < kv.values.length; i++) {
      const x = kv.values[i];
      if (typeof x === 'symbol') continue;
      if (x !== null && (typeof x === 'object' || typeof x === 'function')) return false;
      if (strPatternMatches(cwPat, String(x))) return false;
    }
    return true;
  }
  if (kv.kind === D.V.OPAQUE && (kv.typeName === 'Symbol' || kv.typeName === 'symbol')) {
    return true;
  }
  if (kv.kind === D.V.INTERVAL || (kv.kind === D.V.OPAQUE && kv.typeName === 'Number')) {
    return !!(
      (cwPat.prefix && /[^0-9.+\-eEInfinityNaN]/.test(cwPat.prefix)) ||
      (cwPat.suffix && /[^0-9.+\-eEInfinityNaN]/.test(cwPat.suffix))
    );
  }
  const vPat = strPatternOfKey(kv);
  return !!(vPat && !strPatternsCouldOverlap(cwPat, vPat));
}

function keyDisjointFromPattern(key, readPat, cwPat) {
  if (!cwPat) return false;
  if (readPat && !strPatternsCouldOverlap(cwPat, readPat)) return true;
  if (!key || key.kind === D.V.BOTTOM) return false;
  const kvs = D.disjunctVariants(key);
  if (kvs.length === 0) return false;
  for (let i = 0; i < kvs.length; i++) {
    if (!keyVariantDisjointFromPattern(kvs[i], cwPat)) return false;
  }
  return true;
}

function keyDeriveDisjoint(ctx, a, b) {
  if (!ctx || !ctx.alloc || !a || !b) return false;
  const da = a.keyDerive || (a.singletonKeyId
    ? { baseId: a.singletonKeyId, extraMin: 0, exactLen: true, pre: '', suf: '' }
    : null);
  const db = b.keyDerive || (b.singletonKeyId
    ? { baseId: b.singletonKeyId, extraMin: 0, exactLen: true, pre: '', suf: '' }
    : null);
  if (!da || !db || da.baseId !== db.baseId) return false;
  if (ctx.alloc.multiSingletonKeyIds && ctx.alloc.multiSingletonKeyIds.has(da.baseId)) return false;
  // Runtime string length invariant for single-allocation base string X:
  //   |a| >= |X| + da.extraMin (exact iff da.exactLen)
  //   |b| >= |X| + db.extraMin (exact iff db.exactLen)
  if (da.exactLen && db.exactLen && da.extraMin !== db.extraMin) return true;
  if (da.exactLen && db.extraMin > da.extraMin) return true;
  if (db.exactLen && da.extraMin > db.extraMin) return true;
  if (da.pre !== null && db.pre !== null && da.pre.length === db.pre.length && da.pre !== db.pre) return true;
  if (da.suf !== null && db.suf !== null && da.suf.length === db.suf.length && da.suf !== db.suf) return true;
  return false;
}

function opaqueWriteKeysDisjoint(ctx, key, readPat, cwKey) {
  if (!cwKey) return false;
  const exactReadName = (key && key.kind === D.V.CONCRETE &&
      key.value !== null && (typeof key.value === 'object' || typeof key.value === 'function'))
    ? null
    : exactStrKey(key);
  if (exactReadName !== null) {
    return !cwKeyCouldMatchProp(cwKey, exactReadName);
  }
  const readVars = key ? D.disjunctVariants(key) : null;
  if (readVars && readVars.length > 0) {
    let allFiniteReadDisjoint = true;
    let sawFiniteRead = false;
    for (let ri = 0; ri < readVars.length; ri++) {
      const rk = readVars[ri];
      if (!rk || rk.kind === D.V.BOTTOM) continue;
      const rkExact = (rk.kind === D.V.CONCRETE &&
          rk.value !== null && (typeof rk.value === 'object' || typeof rk.value === 'function'))
        ? null
        : exactStrKey(rk);
      if (rkExact !== null) {
        sawFiniteRead = true;
        if (cwKeyCouldMatchProp(cwKey, rkExact)) { allFiniteReadDisjoint = false; break; }
      } else if (rk.kind === D.V.ONE_OF && Array.isArray(rk.values) && rk.values.length > 0) {
        sawFiniteRead = true;
        for (let vi = 0; vi < rk.values.length; vi++) {
          const x = rk.values[vi];
          if (x !== null && (typeof x === 'object' || typeof x === 'function')) { allFiniteReadDisjoint = false; break; }
          if (cwKeyCouldMatchProp(cwKey, String(x))) { allFiniteReadDisjoint = false; break; }
        }
        if (!allFiniteReadDisjoint) break;
      } else {
        allFiniteReadDisjoint = false;
        break;
      }
    }
    if (sawFiniteRead && allFiniteReadDisjoint) return true;
  }
  const cwVars = D.disjunctVariants(cwKey);
  if (cwVars.length === 0) return false;
  for (let i = 0; i < cwVars.length; i++) {
    const kv = cwVars[i];
    if (!kv || kv.kind === D.V.BOTTOM) continue;
    const exactWriteName = (kv.kind === D.V.CONCRETE &&
        kv.value !== null && (typeof kv.value === 'object' || typeof kv.value === 'function'))
      ? null
      : exactStrKey(kv);
    if (exactWriteName !== null) {
      if (readPat && !strPatternMatches(readPat, exactWriteName)) continue;
      if (cwKeyCouldMatchProp(key, exactWriteName)) return false;
      continue;
    }
    if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values) && kv.values.length > 0) {
      for (let vi = 0; vi < kv.values.length; vi++) {
        const x = kv.values[vi];
        if (x !== null && (typeof x === 'object' || typeof x === 'function')) return false;
        const xs = String(x);
        if (readPat && !strPatternMatches(readPat, xs)) continue;
        if (cwKeyCouldMatchProp(key, xs)) return false;
      }
      continue;
    }
    if (readVars && readVars.length > 0 &&
        readVars.every(rk => !rk || rk.kind === D.V.BOTTOM || keyDeriveDisjoint(ctx, rk, kv))) {
      continue;
    }
    const cwPat = strPatternOfKey(kv);
    if (!keyDisjointFromPattern(key, readPat, cwPat)) return false;
  }
  return true;
}

function cwKeyCouldMatchPat(cwKey, keyPat) {
  if (!cwKey) return true;
  const wvs = D.disjunctVariants(cwKey);
  if (wvs.length === 0) return true;
  for (let i = 0; i < wvs.length; i++) {
    const wkv = wvs[i];
    if (!wkv || wkv.kind === D.V.BOTTOM) continue;
    if (wkv.kind === D.V.CONCRETE) {
      if (wkv.value === null || (typeof wkv.value !== 'object' && typeof wkv.value !== 'function')) {
        if (strPatternMatches(keyPat, String(wkv.value))) return true;
        continue;
      }
      return true;
    }
    if (wkv.kind === D.V.ONE_OF && Array.isArray(wkv.values) && wkv.values.length > 0) {
      for (let vi = 0; vi < wkv.values.length; vi++) {
        const x = wkv.values[vi];
        if (x !== null && (typeof x === 'object' || typeof x === 'function')) return true;
        if (strPatternMatches(keyPat, String(x))) return true;
      }
      continue;
    }
    if (wkv.kind === D.V.OPAQUE && (wkv.typeName === 'Symbol' || wkv.typeName === 'symbol')) {
      continue;
    }
    if (keyPat && keyPat.exactLength !== undefined && keyPat.prefix && keyPat.prefix.length === keyPat.exactLength) {
      if (cwKeyCouldMatchProp(wkv, keyPat.prefix)) return true;
      continue;
    }
    const wPat = strPatternOfKey(wkv);
    if (!wPat || strPatternsCouldOverlap(wPat, keyPat)) return true;
  }
  return false;
}

function readOpaqueWriteSummary(ctx, state, summaryCellId, objTypeName, key, readPat, excludeFunctionBucket) {
  if (!state.heap) return null;
  let scell;
  if (summaryCellId === 'dom:__untracked_writes__') {
    if (state.heap._readLog !== undefined) {
      const patTag = readPat
        ? ((readPat.prefix || '') + '\x01' + (readPat.suffix || '') + '\x01' + (readPat.exactLength != null ? readPat.exactLength : ''))
        : '';
      const keyTag = key ? D.valueFingerprint(key, true) : '';
      D.noteUntrackedWriteQuery(state.heap, {
        kind: 'read',
        objTypeName: objTypeName || null,
        key: key || null,
        readPat: readPat || null,
        excludeFunctionBucket: !!excludeFunctionBucket,
        dedupKey: 'r:' + (objTypeName || '*') + '\x02' + keyTag + '\x02' + patTag + (excludeFunctionBucket ? '\x02nf' : ''),
      });
    }
    scell = D.overlayGetRaw(state.heap, summaryCellId);
  } else {
    scell = D.overlayGet(state.heap, summaryCellId);
  }
  if (!scell || !scell.fields) return null;
  let acc = null;
  for (const bk in scell.fields) {
    const sep = bk.indexOf('\0');
    const ut = sep >= 0 ? bk.slice(0, sep) : bk;
    if (excludeFunctionBucket && (ut === 'Function' || ut.startsWith('Global'))) continue;
    if (ut === '*' || !objTypeName || ut === objTypeName ||
        D.typeChainIncludes(ctx.typeDB, objTypeName, ut) ||
        D.typeChainIncludes(ctx.typeDB, ut, objTypeName)) {
      const cwKey = D.cellMeta(scell, 'key:' + bk);
      if (opaqueWriteKeysDisjoint(ctx, key, readPat, cwKey)) continue;
      const uv = scell.fields[bk];
      if (uv && uv.kind !== D.V.BOTTOM) {
        acc = acc ? D.join(acc, uv, ctx.typeDB) : uv;
      }
    }
  }
  return acc;
}

function uwCellsEquivForQueries(ctx, curCell, cachedCell, queries, checkFlow, valueFlowMetaSig) {
  const normCur = curCell || null;
  const normCached = cachedCell || null;
  if (normCur === normCached) return true;
  if (!queries || queries.length === 0) return true;
  const curF = (normCur && normCur.fields) || null;
  const cachedF = (normCached && normCached.fields) || null;
  const curM = (normCur && normCur.meta) || null;
  const cachedM = (normCached && normCached.meta) || null;
  const valEq = (a, b) => {
    if (a === b) return true;
    if (!a || !b) return false;
    if (D.valueFingerprint(a, true) !== D.valueFingerprint(b, true)) return false;
    if (checkFlow && valueFlowMetaSig && valueFlowMetaSig(a) !== valueFlowMetaSig(b)) return false;
    return true;
  };
  let changed = null;
  const checkBucket = (bk) => {
    const hasCur = !!(curF && Object.prototype.hasOwnProperty.call(curF, bk));
    const hasCached = !!(cachedF && Object.prototype.hasOwnProperty.call(cachedF, bk));
    const cv = hasCur ? curF[bk] : undefined;
    const ov = hasCached ? cachedF[bk] : undefined;
    const mk = 'key:' + bk;
    const ck = (curM && Object.prototype.hasOwnProperty.call(curM, mk)) ? curM[mk] : undefined;
    const ok = (cachedM && Object.prototype.hasOwnProperty.call(cachedM, mk)) ? cachedM[mk] : undefined;
    if (hasCur === hasCached && valEq(cv, ov) && valEq(ck, ok)) return;
    if (!changed) changed = [];
    const sep = bk.indexOf('\0');
    changed.push({
      bk,
      ut: sep >= 0 ? bk.slice(0, sep) : bk,
      hasCur,
      hasCached,
      cv,
      ov,
      ck,
      ok,
    });
  };
  if (curF) {
    for (const bk in curF) {
      if (Object.prototype.hasOwnProperty.call(curF, bk)) checkBucket(bk);
    }
  }
  if (cachedF) {
    for (const bk in cachedF) {
      if (Object.prototype.hasOwnProperty.call(cachedF, bk) &&
          !(curF && Object.prototype.hasOwnProperty.call(curF, bk))) {
        checkBucket(bk);
      }
    }
  }
  if (!changed || changed.length === 0) return true;
  const db = ctx ? ctx.typeDB : null;
  for (let bi = 0; bi < changed.length; bi++) {
    const ch = changed[bi];
    const ut = ch.ut;
    for (let qi = 0; qi < queries.length; qi++) {
      const q = queries[qi];
      if (!q) continue;
      if (q.kind === 'bucket') {
        if (ch.bk === q.bucketKey) return false;
      } else if (q.kind === 'read') {
        if (q.excludeFunctionBucket && (ut === 'Function' || ut.startsWith('Global'))) continue;
        if (ut === '*' || !q.objTypeName || ut === q.objTypeName ||
            D.typeChainIncludes(db, q.objTypeName, ut) ||
            D.typeChainIncludes(db, ut, q.objTypeName)) {
          const cachedContrib = !!(ch.ov && ch.ov.kind !== D.V.BOTTOM && !opaqueWriteKeysDisjoint(ctx, q.key, q.readPat, ch.ok));
          const curContrib = !!(ch.cv && ch.cv.kind !== D.V.BOTTOM && !opaqueWriteKeysDisjoint(ctx, q.key, q.readPat, ch.ck));
          if (curContrib !== cachedContrib || (curContrib && !valEq(ch.cv, ch.ov))) {
            return false;
          }
        }
      } else if (q.kind === 'prop') {
        if (ut === '*' || ut === q.objTypeName ||
            D.typeChainIncludes(db, q.objTypeName, ut) ||
            D.typeChainIncludes(db, ut, q.objTypeName)) {
          const cachedHit = !!(ch.ov && ch.ov.kind !== D.V.BOTTOM && !(ch.ok && D.keyValueExcludesProp(ch.ok, q.propName)));
          const curHit = !!(ch.cv && ch.cv.kind !== D.V.BOTTOM && !(ch.ck && D.keyValueExcludesProp(ch.ck, q.propName)));
          if (curHit !== cachedHit) return false;
        }
      } else if (q.kind === 'fn') {
        if (ut === 'Function' || ut === '*') {
          const cachedCould = !!(ch.hasCached && !D.keyValueExcludesProp(ch.ok, q.propName, q.guardFact));
          const curCould = !!(ch.hasCur && !D.keyValueExcludesProp(ch.ck, q.propName, q.guardFact));
          if (cachedCould || curCould) return false;
        }
      } else if (q.kind === 'pat') {
        if (ut === '*' || !q.objTypeName || ut === q.objTypeName ||
            (db && (D.typeChainIncludes(db, q.objTypeName, ut) || D.typeChainIncludes(db, ut, q.objTypeName)))) {
          const cachedHit = !!(ch.hasCached && cwKeyCouldMatchPat(ch.ok, q.readPat));
          const curHit = !!(ch.hasCur && cwKeyCouldMatchPat(ch.ck, q.readPat));
          if (curHit !== cachedHit) return false;
        }
      } else {
        return false;
      }
    }
  }
  return true;
}

function isEventHandlerIdlAttr(ctx, propName) {
  if (typeof propName !== 'string' || propName.length <= 2 || !propName.startsWith('on')) {
    return false;
  }
  if (EVENT_HANDLER_IDL_ATTRS.has(propName)) return true;
  const db = ctx && ctx.typeDB;
  if (db) {
    if (db.attrSinks && db.attrSinks[propName] === 'code') return true;
    const evName = propName.slice(2).toLowerCase();
    if (db.eventMap && Object.prototype.hasOwnProperty.call(db.eventMap, evName)) return true;
  }
  return false;
}

function computePropTamperSig(ctx) {
  let pwVer = 0;
  if (ctx.tamper.protoWrites) {
    for (const [, list] of ctx.tamper.protoWrites) pwVer += (list._ver || 0);
  }
  return (ctx.tamper.epoch || 0) + ':' + pwVer + ':' + (
    (ctx.tamper.builtinProtoTouched ? 1 : 0) |
    (ctx.opaque.metaMutated ? 2 : 0) |
    (ctx.opaque.jsonPropMutated ? 4 : 0) |
    (ctx.opaque.jsonOrProtoMutated ? 8 : 0) |
    (ctx.opaque.arraySparseMutated ? 16 : 0) |
    (ctx.opaque.arrayNonIdxMutated ? 32 : 0) |
    (ctx.opaque.jsonPropCallableWritten ? 64 : 0) |
    (ctx.opaque.jsonOrProtoExoticWritten ? 128 : 0) |
    (ctx.opaque.jsonTreeMutated ? 256 : 0) |
    (ctx.opaque.jsonPropDeleted ? 512 : 0)
  ) + ':' + (ctx.opaque.jsonPropCallableKeysEpoch || 0);
}

function replayHeapReadLog(dst, src) {
  if (!dst || !src) return;
  for (const id of src) dst.add(id);
  if (src._full && dst._full) {
    for (const id of src._full) dst._full.add(id);
  }
  if (src._fields && dst._fields) {
    for (const [id, fset] of src._fields) {
      let df = dst._fields.get(id);
      if (!df) { df = new Set(); dst._fields.set(id, df); }
      for (const f of fset) df.add(f);
    }
  }
  if (src._auxMeta && dst._auxMeta) {
    for (const [id, bits] of src._auxMeta) {
      const prev = dst._auxMeta.get(id) || 0;
      if ((prev | bits) !== prev) dst._auxMeta.set(id, prev | bits);
    }
  }
  if (src._uwQueries && src._uwQueries.length > 0 && !(dst._full && dst._full.has('dom:__untracked_writes__'))) {
    if (!dst._uwQueries) {
      dst._uwQueries = [];
      dst._uwQueryKeys = new Set();
    }
    for (let i = 0; i < src._uwQueries.length; i++) {
      const q = src._uwQueries[i];
      const dk = q && q.dedupKey;
      if (dk) {
        if (dst._uwQueryKeys.has(dk)) continue;
        dst._uwQueryKeys.add(dk);
      }
      dst._uwQueries.push(q);
    }
  }
}

function isCallableCwTypeName(tn) {
  return tn === 'Function' || (typeof tn === 'string' &&
    (tn.endsWith('Ctor') || tn === 'GlobalNumber' || tn === 'GlobalBoolean' || tn === 'GlobalBigInt'));
}

function isDefinitelyCallableCwVariant(v) {
  if (!v || v.kind === D.V.BOTTOM) return false;
  if (v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD || v.boundCall) return true;
  if (v.kind === D.V.OBJECT && (v.typeName === 'Function' ||
      (typeof v.objId === 'string' && (v.objId.startsWith('fn:') || v.objId === 'builtin:Function.prototype')))) {
    return true;
  }
  if (v.kind === D.V.OPAQUE && isCallableCwTypeName(v.typeName) && !(v.typeNames && v.typeNames.size > 1)) {
    return true;
  }
  return false;
}

function stripCallableVariantsFromCw(effCw, loc, nonCallableJsonTypes) {
  const kept = [];
  const vars = D.disjunctVariants(effCw);
  for (let vi = 0; vi < vars.length; vi++) {
    const v = vars[vi];
    if (!v || v.kind === D.V.BOTTOM) continue;
    if (isDefinitelyCallableCwVariant(v)) continue;
    if (v.kind === D.V.OPAQUE) {
      if (v.typeNames && v.typeNames.size > 1) {
        let hasCallableTn = false;
        for (const tn of v.typeNames) {
          if (isCallableCwTypeName(tn)) { hasCallableTn = true; break; }
        }
        if (hasCallableTn) {
          const remTns = [];
          for (const tn of v.typeNames) {
            if (!isCallableCwTypeName(tn)) remTns.push(tn);
          }
          if (remTns.length === 0) continue;
          const nextPrimary = (v.typeName && !isCallableCwTypeName(v.typeName) && remTns.indexOf(v.typeName) !== -1)
            ? v.typeName
            : (remTns.length === 1 ? remTns[0] : null);
          const stripped = Object.assign({}, v, { typeName: nextPrimary });
          delete stripped.typeNames;
          kept.push(remTns.length === 1
            ? Object.freeze(stripped)
            : D.withTypeNames(Object.freeze(stripped), remTns));
          continue;
        }
      }
      if (nonCallableJsonTypes && !v.typeName && !(v.typeNames && v.typeNames.size > 0) &&
          v.jsonOrProto && !v.jsonDecoded) {
        kept.push(D.withTypeNames(v, nonCallableJsonTypes));
        continue;
      }
    }
    kept.push(v);
  }
  if (kept.length === 0) return null;
  return kept.length === 1 ? kept[0] : D.disjunct(kept, effCw.provenance || loc);
}

function narrowComputedWriteForProp(cell, cw, propName, loc, nonCallableJsonTypes) {
  if (!cw || cw.kind === D.V.BOTTOM) return null;
  if (typeof propName !== 'string' || propName.length === 0) return null;
  const specCw = cellSpecialCwForProp(cell, propName);
  let effCw = cw;
  if (specCw) {
    if (!specCw.value) return null;
    effCw = specCw.value;
  } else if (!cwKeyCouldMatchProp(D.cellMeta(cell, 'computedWriteKey'), propName)) {
    return null;
  }
  if (D.cellMeta(cell, 'cwCallableTracked')) {
    const cwCk = D.cellMeta(cell, 'cwCallableKey');
    const propMayBeCallable = !!(cwCk && cwCk.kind !== D.V.BOTTOM && cwKeyCouldMatchProp(cwCk, propName));
    if (!propMayBeCallable) {
      effCw = stripCallableVariantsFromCw(effCw, loc, nonCallableJsonTypes);
      if (!effCw) return null;
    }
  }
  const cf = cell && cell.cwCopiedFrom;
  if (cf && cf.fields) {
    if (Object.prototype.hasOwnProperty.call(cf.fields, propName)) {
      const sv = cf.fields[propName];
      if (!sv || sv.kind === D.V.BOTTOM) return null;
      const maybeAbs = !!(cf.maybeAbsentFields && cf.maybeAbsentFields.has(propName));
      if (!maybeAbs || cf.keyOwnOnly) return sv;
      if (cf.nullProto || D.OBJECT_PROTO_KEYS.indexOf(propName) === -1) {
        return D.join(sv, D.concrete(undefined, undefined, loc));
      }
      return effCw;
    }
    if (cf.keyOwnOnly) return null;
    if (cf.nullProto || D.OBJECT_PROTO_KEYS.indexOf(propName) === -1) {
      return D.concrete(undefined, undefined, loc);
    }
  }
  return effCw;
}

function narrowComputedWriteForKey(cell, cw, keyVal, loc, nonCallableJsonTypes) {
  if (!cw || cw.kind === D.V.BOTTOM) return null;
  if (!cell || !D.cellMeta(cell, 'cwCallableTracked')) return cw;
  const cwCk = D.cellMeta(cell, 'cwCallableKey');
  if (!cwCk || cwCk.kind === D.V.BOTTOM) {
    return stripCallableVariantsFromCw(cw, loc, nonCallableJsonTypes);
  }
  const cwVars = D.disjunctVariants(cwCk);
  if (cwVars.length === 0) return cw;
  const matchedKeys = new Set();
  for (let i = 0; i < cwVars.length; i++) {
    const cv = cwVars[i];
    if (!cv || cv.kind === D.V.BOTTOM) continue;
    if (cv.kind === D.V.CONCRETE && (cv.value === null || (typeof cv.value !== 'object' && typeof cv.value !== 'function' && typeof cv.value !== 'symbol'))) {
      const sk = String(cv.value);
      if (cwKeyCouldMatchProp(keyVal, sk)) matchedKeys.add(sk);
      continue;
    }
    if (cv.kind === D.V.ONE_OF && Array.isArray(cv.values) && cv.values.length > 0 &&
        cv.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function' && typeof x !== 'symbol'))) {
      for (let oi = 0; oi < cv.values.length; oi++) {
        const sk = String(cv.values[oi]);
        if (cwKeyCouldMatchProp(keyVal, sk)) matchedKeys.add(sk);
      }
      continue;
    }
    return cw;
  }
  if (matchedKeys.size === 0) {
    return stripCallableVariantsFromCw(cw, loc, nonCallableJsonTypes);
  }
  if (matchedKeys.size === 1) {
    const only = matchedKeys.values().next().value;
    if (only === 'constructor' || only === '__proto__' || only === 'prototype') {
      const vars = D.disjunctVariants(cw);
      let changed = false;
      const out = [];
      for (let vi = 0; vi < vars.length; vi++) {
        const v = vars[vi];
        if (!v || v.kind === D.V.BOTTOM) continue;
        if (isDefinitelyCallableCwVariant(v) && (v.kind === D.V.OPAQUE || v.kind === D.V.OBJECT) && v.implicitProtoKey !== only) {
          out.push(Object.freeze(Object.assign({}, v, { implicitProtoKey: only })));
          changed = true;
        } else {
          out.push(v);
        }
      }
      if (!changed) return cw;
      return out.length === 1 ? out[0] : D.disjunct(out, cw.provenance || loc);
    }
  }
  return cw;
}

function tagSpecialFieldImplicitKey(v, pk, loc, typeDB) {
  if (!v || v.kind === D.V.BOTTOM ||
      (pk !== 'constructor' && pk !== '__proto__' && pk !== 'prototype')) {
    return v;
  }
  const vars = D.disjunctVariants(v);
  let changed = false;
  const out = [];
  for (let i = 0; i < vars.length; i++) {
    const vv = vars[i];
    if (!vv || vv.kind === D.V.BOTTOM) continue;
    if ((vv.kind === D.V.OBJECT || vv.kind === D.V.OPAQUE) && vv.implicitProtoKey !== pk) {
      out.push(Object.freeze(Object.assign({}, vv, { implicitProtoKey: pk })));
      changed = true;
    } else {
      out.push(vv);
    }
  }
  if (!changed) return v;
  return out.length === 1 ? out[0] : D.disjunct(out, v.provenance || loc, typeDB);
}

function isDefinitelyNullishVariant(v) {
  if (!v) return false;
  if (v.kind === D.V.CONCRETE) return v.value === null || v.value === undefined;
  if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
    for (let i = 0; i < v.values.length; i++) {
      if (v.values[i] !== null && v.values[i] !== undefined) return false;
    }
    return true;
  }
  return false;
}

module.exports = Object.freeze({
  BUILTIN_SPECIES_CTORS,
  BUILTIN_TO_STRING_TAG,
  CLOSED_ERROR_OPAQUE_TYPES,
  FN_PROTO_KEYS,
  GLOBAL_NON_WRITABLE_CONSTANTS,
  GLOBAL_TO_STRING_TAG,
  GLOBAL_TYPED_ARRAY_BPE,
  KNOWN_BUILTIN_CTOR_PROPS,
  KNOWN_ERROR_PROTO_SET,
  KNOWN_JSON_PROTO_PROPS,
  KNOWN_PRIM_PROTO_PROPS,
  PRIMITIVE_OPAQUE_TYPES,
  boundMethodCellKey,
  buildComputedWriteMetaPatch,
  builtinIteratorSpec,
  builtinProtoHasOpaqueMeta,
  builtinProtoHasUnknown,
  builtinProtoHasUnknownSymbol,
  builtinProtoHasWriteOpaqueMeta,
  cellSpecialCwForProp,
  computePropTamperSig,
  cwKeyCouldMatchPat,
  cwKeyCouldMatchProp,
  exactStrKey,
  globalVarAliasGap,
  isDefinitelyNullishVariant,
  isEventHandlerIdlAttr,
  keyDisjointFromPattern,
  narrowComputedWriteForKey,
  narrowComputedWriteForProp,
  numericKeyCouldMatchProp,
  opaqueWriteKeysDisjoint,
  protoRefTypeName,
  readOpaqueWriteSummary,
  replayHeapReadLog,
  strPatternMatches,
  strPatternOfKey,
  strPatternsCouldOverlap,
  tagSpecialFieldImplicitKey,
  uniqueTagForElementType,
  uwCellsEquivForQueries,
});
