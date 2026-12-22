// transfer/props.js — property/index read, write, delete, prototype lookup,
// Proxy trap dispatch, and DOM state mirroring transfer functions.
//
// Strictly iterative, zero silent catches, zero circular requires (wired via
// createProps(deps) from transfer.js).

'use strict';

const { OP } = require('../ir.js');
const D = require('../domain.js');
const { REASONS } = require('../assumptions.js');
const TDB = require('../typedb.js');
const SMT = require('../smt.js');
const TF = require('../taint-facts.js');
const GEN = require('../generations.js');
const { applySmtCallOp } = require('./operators.js');
const { builtinCtorDefaultParent, noteArrayLengthShrunk } = require('./primitives.js');
const { noteAccessorClosures } = require('./effects.js');
const { profilerRecordPrecisionEvent } = require('../pipeline/context.js');

// Complete ECMA-262 + Annex B property name sets for primitive wrapper prototypes
// (plus Object.prototype). Any property outside these sets on a primitive
// receiver (e.g. `"#btn".nodeType`, `(1).nodeType`) is guaranteed `undefined`
// unless user code installed a computed/unknown property on the built-in proto.
const KNOWN_PRIM_PROTO_PROPS = Object.freeze({
  String: new Set([
    ...D.OBJECT_PROTO_KEYS,
    'length', 'anchor', 'at', 'big', 'blink', 'bold', 'charAt', 'charCodeAt',
    'codePointAt', 'concat', 'endsWith', 'fixed', 'fontcolor', 'fontsize',
    'includes', 'indexOf', 'isWellFormed', 'italics', 'lastIndexOf', 'link',
    'localeCompare', 'match', 'matchAll', 'normalize', 'padEnd', 'padStart',
    'repeat', 'replace', 'replaceAll', 'search', 'slice', 'small', 'split',
    'startsWith', 'strike', 'sub', 'substr', 'substring', 'sup',
    'toLocaleLowerCase', 'toLocaleUpperCase', 'toLowerCase', 'toString',
    'toUpperCase', 'toWellFormed', 'trim', 'trimEnd', 'trimLeft', 'trimRight',
    'trimStart', 'valueOf',
  ]),
  Number: new Set([
    ...D.OBJECT_PROTO_KEYS,
    'toExponential', 'toFixed', 'toLocaleString', 'toPrecision', 'toString', 'valueOf',
  ]),
  Boolean: new Set([
    ...D.OBJECT_PROTO_KEYS,
    'toString', 'valueOf',
  ]),
  BigInt: new Set([
    ...D.OBJECT_PROTO_KEYS,
    'toLocaleString', 'toString', 'valueOf',
  ]),
  Symbol: new Set([
    ...D.OBJECT_PROTO_KEYS,
    'description', 'toString', 'valueOf',
  ]),
  Error: new Set([
    ...D.OBJECT_PROTO_KEYS,
    'name', 'message', 'stack', 'cause', 'errors',
    'fileName', 'lineNumber', 'columnNumber', 'description', 'number',
  ]),
});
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

const FN_PROTO_KEYS = [
  ...D.OBJECT_PROTO_KEYS,
  'name', 'length', 'prototype', 'call', 'apply', 'bind', 'arguments', 'caller',
];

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

function boundMethodCellKey(v) {
  return 'dom:bound:' + (v.ownerType || '') + ':' + (v.namespaceName || '') + ':' + (v.methodName || '');
}

function protoRefTypeName(state, protoId) {
  if (protoId === 'builtin:Array.prototype') return 'Array';
  if (protoId === 'builtin:Function.prototype') return 'Function';
  if (state && state.heap && typeof protoId === 'string') {
    const pc = D.overlayGet(state.heap, protoId);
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

function builtinProtoHasUnknown(state, primType) {
  if (!state || !state.heap) return false;
  const ids = ['builtin:' + primType + '.prototype', 'builtin:Object.prototype'];
  for (let i = 0; i < ids.length; i++) {
    const c = D.overlayGet(state.heap, ids[i]);
    if (!c) continue;
    if (D.cellMeta(c, 'any') || D.cellMeta(c, 'widened') ||
        D.cellMeta(c, 'computedWrite') || D.cellMeta(c, 'opaqueSource')) {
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
    const c = D.overlayGet(state.heap, ids[i]);
    if (!c) continue;
    if (D.cellMeta(c, 'any') || D.cellMeta(c, 'widened') ||
        D.cellMeta(c, 'opaqueSource') || D.cellMeta(c, 'hasAccessor') ||
        (c.getters && Object.keys(c.getters).length > 0)) {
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
    const c = D.overlayGet(state.heap, ids[i]);
    if (!c) continue;
    if (D.cellMeta(c, 'anySymbol') || D.cellMeta(c, 'opaqueSource') ||
        D.cellMeta(c, 'hasAccessor') ||
        (c.symbolGetters && Object.keys(c.symbolGetters).length > 0)) {
      return true;
    }
  }
  return false;
}

function strPatternOfKey(key) {
  if (!key) return null;
  if (key.kind === D.V.STR_PATTERN) {
    const p = key.prefix || '';
    const s = key.suffix || '';
    return (p.length > 0 || s.length > 0) ? { prefix: p, suffix: s } : null;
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

function cwKeyCouldMatchProp(cwKey, propName) {
  if (!cwKey) return true;
  if (typeof propName !== 'string') return true;
  const vs = D.disjunctVariants(cwKey);
  if (vs.length === 0) return true;
  const isNumProp = /^-?(?:\d+(?:\.\d*)?|\.\d+)(?:e[+-]?\d+)?$|^NaN$|^-?Infinity$/.test(propName);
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
      return true;
    }
    return true;
  }
  return false;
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
    if (kv.kind === D.V.CONCRETE && typeof kv.value === 'number') {
      if (String(kv.value) === propName) return true;
      continue;
    }
    return true;
  }
  return false;
}

function createProps(deps) {
  const {
    hasOwn, dbRoot, dbType, mergeLabelSets, unwrapPromiseValue,
    accessorClosures, CLASS_PROTO_SUFFIX, classPrototypeCells, classBodyMember,
    classProtoParentId, intrinsicDefaultParentId, materializeProtoTargetCell, invokeAccessor, implicitCallInstr, iteratedElementType, iteratedElementTypeForValue,
    DEFAULT_ITERATOR_METHOD, RAW_TEXT_DOM_TYPES, RAW_TEXT_TAG_NAMES,
    markMayThrow, markDefiniteThrow, receiverNullishThrowKind,
    coerceObjectToPrimitive, markEscapedObjIds, markEscapedArgsValue,
    recordTaintEscape, formulaForValue, extractStringCandidates, writeHeapCell,
    allocSourceSym, allocChildSym, parentScopeFromSym, recordSourceDelivery,
    instrLoc, domCellKey, domCellRead, readTypeToSort, sourceLabelToReason,
    emitTaintFlow, maybeEmitSinkFlowForWrite, maybeEmitDynamicDomWriteSink,
    resolveCallDescriptor, recordDomMutationForWrite, isDomMutationType,
    recordStringLiteralSetProp, maybeRecordInnerHtmlAssignment,
    isArrayCell, collectSetElements, collectMapEntries, allocArrayFromValues,
    isClosedShapeCell, writeHeapMap, writeHeapField, writeHeapMeta,
    isDomStateHolder, domPoolKindOfProp, domPoolWrite, domStateFallbackRead,
    domCellSyncDatasetWrite, domCellDeleteDatasetKey,
    resolveProxyChain,
    maybeRegisterOnEventHandler, replaceHeapCell, invokeCalleeValue, siteObjId,
    getFunctionById, coerceTypedArrayWriteVal,
  } = deps;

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
                cell.fields && hasOwn(cell.fields, d.propName) &&
                !(cell.getters && hasOwn(cell.getters, d.propName))) {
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
              const c = D.overlayGet(state.heap, vv.objId);
              if (!c || (c.kind !== 'Object' && c.kind !== 'object') ||
                  !c.fields || !hasOwn(c.fields, d.propName) ||
                  (c.getters && hasOwn(c.getters, d.propName))) {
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

  function resolveDynRefWithDefs(state, defs, reg) {
    if (reg == null) return null;
    if (!defs) return { key: 'r:' + reg, reg, cellId: null };
    const direct = peelSimpleDynRef(state, defs, reg);
    if (direct.cellId != null) return direct;
    // Uniform-ref Phi (e.g. postfix `n++` merging bigint-branch `n` and
    // number-branch `+n`, both peeling to loop index `n` without expanding `n`).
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

  function resolveDynRef(ctx, state, reg) {
    if (reg == null) return null;
    const curFn = (ctx && ctx.module && ctx._currentFnId != null)
      ? getFunctionById(ctx.module, ctx._currentFnId)
      : null;
    const defs = curFn && curFn._defs;
    return resolveDynRefWithDefs(state, defs, reg);
  }

  // ECMA-262 §23-24: intrinsic getter-only prototype accessors (`set: undefined`)
  // modelled as fields on built-in exotic cells. Ordinary `[[Set]]` cannot
  // overwrite them (throws TypeError in strict mode, silent no-op in sloppy mode).
  function isIntrinsicGetterOnlyProp(cell, prop) {
    if (!cell) return false;
    if (cell.kind === 'TypedArray') {
      return prop === 'length' || prop === 'byteLength' || prop === 'byteOffset' || prop === 'buffer';
    }
    if (cell.kind === 'ArrayBuffer') return prop === 'byteLength';
    if (cell.kind === 'DataView') return prop === 'buffer' || prop === 'byteLength' || prop === 'byteOffset';
    if (cell.kind === 'Map' || cell.kind === 'Set') return prop === 'size';
    return false;
  }

  function resolveOwnKeyRefToken(ctx, state, reg, allocate) {
    let curRegIn = reg;
    if (curRegIn != null && ctx && ctx.module && ctx._currentFnId != null) {
      const topFn = getFunctionById(ctx.module, ctx._currentFnId);
      const topDefs = topFn && topFn._defs;
      if (topDefs) {
        const seenPeel = new Set();
        while (curRegIn != null && !seenPeel.has(curRegIn)) {
          seenPeel.add(curRegIn);
          const d = topDefs.get(curRegIn);
          if (!d) break;
          if (d.op === OP.COPY && d.src != null) { curRegIn = d.src; continue; }
          // ECMA-262 §20.1.1.1 / §7.1.18: `Object(x)` returns `x` itself for
          // every Object value and its primitive wrapper for non-nullish
          // primitives, whose own enumerable keys match `ToObject(x)`.
          if (d.op === OP.CALL && d.callee != null && Array.isArray(d.args) &&
              d.args.length >= 1 && d.args[0] != null &&
              !(d.spreadIndices && d.spreadIndices.length > 0)) {
            const cv = D.getReg(state, d.callee);
            if (cv && cv.kind === D.V.OPAQUE && cv.typeName === 'GlobalObjectCtor') {
              const av = D.getReg(state, d.args[0]);
              if (av && av.kind !== D.V.BOTTOM && receiverNullishThrowKind(av) === null) {
                curRegIn = d.args[0];
                continue;
              }
            }
          }
          break;
        }
      }
    }
    const ref = resolveDynRef(ctx, state, curRegIn);
    if (!ref) return null;
    if (ref.cellId != null && ref.key.startsWith('c:')) {
      const cell = (state && state.heap) ? D.overlayGet(state.heap, ref.cellId) : null;
      if (!cell) return null;
      if (!ctx._ownKeyCellUids) {
        if (!allocate) return null;
        ctx._ownKeyCellUids = new WeakMap();
      }
      let uid = ctx._ownKeyCellUids.get(cell);
      if (uid === undefined) {
        if (!allocate) return null;
        uid = ++ctx._ownKeyCellUidSeq;
        ctx._ownKeyCellUids.set(cell, uid);
      }
      return 'cell:' + ref.cellId + '#' + uid;
    }
    if (ref.reg != null && ctx && ctx.module && ctx._currentFnId != null) {
      const fnStack = ctx._fnStack;
      const actStack = ctx._fnActStack;
      if (!fnStack || !actStack || fnStack.length === 0 || fnStack.length !== actStack.length) return null;
      let curFn = getFunctionById(ctx.module, ctx._currentFnId);
      let curReg = ref.reg;
      const seen = new Set();
      while (curFn && curFn.captures && curFn.captures.length > 0 && !seen.has(curFn.id)) {
        seen.add(curFn.id);
        let matched = null;
        for (let ci = 0; ci < curFn.captures.length; ci++) {
          const cap = curFn.captures[ci];
          if (cap && !cap.boxed && cap.innerReg === curReg && cap.definingFn && cap.outerReg) {
            matched = cap;
            break;
          }
        }
        if (!matched) break;
        curFn = matched.definingFn;
        curReg = matched.outerReg;
      }
      if (!curFn) return null;
      let actId = null;
      for (let si = fnStack.length - 1; si >= 0; si--) {
        if (fnStack[si] && fnStack[si].id === curFn.id) {
          actId = actStack[si];
          break;
        }
      }
      if (actId == null) return null;
      return 'reg:' + curFn.id + '#' + actId + ':' + curReg;
    }
    return null;
  }

  function resolveSummaryArrRegToken(ctx, reg, state) {
    if (reg == null || !ctx || !ctx._fnStack || !ctx._fnActStack ||
        ctx._fnStack.length === 0 || ctx._fnStack.length !== ctx._fnActStack.length) {
      return null;
    }
    let curFn = ctx._fnStack[ctx._fnStack.length - 1];
    if (!curFn) return null;
    let cur = reg;
    const peelCopies = (fn, r, curState, isTopFrame) => {
      const defs = fn && fn._defs;
      if (!defs) return r;
      let x = r;
      const seen = new Set();
      const rawFb = isTopFrame ? ((curState && curState._fromBlock) || ctx._currentFromBlock) : null;
      const fb = (rawFb && rawFb !== '__backedge__') ? rawFb : null;
      const curBlk = (fb && ctx.currentBlockId != null && fn.cfg && fn.cfg.blocks)
        ? fn.cfg.blocks.get(ctx.currentBlockId) : null;
      while (x != null && !seen.has(x)) {
        seen.add(x);
        const d = defs.get(x);
        if (!d) break;
        if (d.op === OP.COPY && d.src != null) { x = d.src; continue; }
        if (fb && d.op === OP.PHI && Array.isArray(d.incoming) && d.incoming.length > 0) {
          let inCurBlk = !curBlk;
          if (curBlk && Array.isArray(curBlk.instructions)) {
            for (let ii = 0; ii < curBlk.instructions.length; ii++) {
              const ins = curBlk.instructions[ii];
              if (!ins || ins.op !== OP.PHI) break;
              if (ins === d) { inCurBlk = true; break; }
            }
          }
          if (inCurBlk) {
            let srcVal = null;
            let cnt = 0;
            for (let ii = 0; ii < d.incoming.length; ii++) {
              const inc = d.incoming[ii];
              if (inc && inc.pred === fb && inc.value != null) {
                srcVal = inc.value;
                cnt++;
              }
            }
            if (cnt === 1 && srcVal != null && srcVal !== x) {
              x = srcVal;
              continue;
            }
          }
        }
        break;
      }
      return x;
    };
    cur = peelCopies(curFn, cur, state, true);
    const seenCap = new Set();
    while (curFn && curFn.captures && curFn.captures.length > 0 && !seenCap.has(curFn.id)) {
      seenCap.add(curFn.id);
      let matched = null;
      for (let ci = 0; ci < curFn.captures.length; ci++) {
        const cap = curFn.captures[ci];
        if (cap && !cap.boxed && cap.innerReg === cur && cap.definingFn && cap.outerReg) {
          matched = cap;
          break;
        }
      }
      if (!matched) break;
      curFn = matched.definingFn;
      cur = peelCopies(curFn, matched.outerReg, null, false);
    }
    if (!curFn) return null;
    let actId = null;
    for (let si = ctx._fnStack.length - 1; si >= 0; si--) {
      if (ctx._fnStack[si] && ctx._fnStack[si].id === curFn.id) {
        actId = ctx._fnActStack[si];
        break;
      }
    }
    if (actId == null) return null;
    return 'sreg:' + curFn.id + '#' + actId + ':' + cur;
  }

  function canonicalSregRoot(ctx, tok) {
    if (!tok) return null;
    const m = ctx && ctx._fnParamSregMap;
    if (!m || m.size === 0) return tok;
    let cur = tok;
    let hops = 0;
    while (hops < 32 && m.has(cur)) {
      const next = m.get(cur);
      if (!next || next === cur) break;
      cur = next;
      hops++;
    }
    return cur;
  }

  function stripValidInBoundsShrinkEpoch(ctx, tok, cellHasLengthShrunk) {
    if (typeof tok !== 'string') return null;
    const seIdx = tok.indexOf('@se:');
    if (seIdx === -1) {
      return cellHasLengthShrunk ? null : tok;
    }
    const ep = Number(tok.slice(seIdx + 4));
    return (Number.isInteger(ep) && ep === ((ctx && ctx._arrShrinkEpoch) || 0))
      ? tok.slice(0, seIdx)
      : null;
  }

  function inBoundsSetMatchesToken(ctx, ibSet, targetTok, cellHasLengthShrunk) {
    if (!ibSet || ibSet.size === 0 || !targetTok) return false;
    if (!cellHasLengthShrunk && ibSet.has(targetTok)) return true;
    const m = ctx && ctx._fnParamSregMap;
    const targetRoot = (m && m.size > 0) ? canonicalSregRoot(ctx, targetTok) : null;
    for (const rawTok of ibSet) {
      const tok = stripValidInBoundsShrinkEpoch(ctx, rawTok, !!cellHasLengthShrunk);
      if (!tok) continue;
      if (tok === targetTok) return true;
      if (targetRoot && canonicalSregRoot(ctx, tok) === targetRoot) return true;
    }
    return false;
  }

  function isKeyInBoundsForDenseArray(ctx, cell, objId, objReg, keyVal) {
    if (!cell || cell.kind !== 'Array' || !keyVal || !keyVal.inBoundsOf) return false;
    if (D.cellMeta(cell, 'hasDeletedProp') || D.cellMeta(cell, 'hasHoles')) {
      return false;
    }
    const shrunk = !!D.cellMeta(cell, 'lengthShrunk');
    if (!cell.isSummary) {
      for (const rawTok of keyVal.inBoundsOf) {
        if (stripValidInBoundsShrinkEpoch(ctx, rawTok, shrunk) === objId) return true;
      }
    }
    const sTok = resolveSummaryArrRegToken(ctx, objReg);
    return !!(sTok && inBoundsSetMatchesToken(ctx, keyVal.inBoundsOf, sTok, shrunk));
  }

  function deletePropFromObjectCellResult(state, objVal, propName, weak, loc, propKind) {
    if (!objVal || objVal.kind !== D.V.OBJECT || objVal.objId == null) {
      return { state, result: D.opaque([], 'Boolean', loc), failed: false };
    }
    const isSym = propKind === 'symbol';
    const isUserCtorProto = typeof objVal.objId === 'string' &&
      objVal.objId.endsWith(':proto') &&
      (objVal.objId.startsWith('O:fn:') || objVal.objId.startsWith('O:cls:'));
    const cell = D.overlayGet(state.heap, objVal.objId);
    if (!cell) {
      if (isUserCtorProto && !isSym && propName === 'constructor') {
        const baseProto = Object.freeze({
          kind: 'object',
          fields: Object.freeze(Object.create(null)),
          typeName: 'Object',
          origin: loc,
        });
        const nextProto = D.cellWithMeta(baseProto, 'hasDeletedProp', D.concrete(true, 'boolean', loc));
        return { state: replaceHeapCell(state, objVal.objId, nextProto, false), result: D.concrete(true, 'boolean', loc), failed: false };
      }
      return { state, result: D.opaque([], 'Boolean', loc), failed: false };
    }
    const dataMap = isSym ? 'symbols' : 'fields';
    const getMap = isSym ? 'symbolGetters' : 'getters';
    const setMap = isSym ? 'symbolSetters' : 'setters';
    const hasData = !!(cell[dataMap] && hasOwn(cell[dataMap], propName));
    const hasGet = !!(cell[getMap] && hasOwn(cell[getMap], propName));
    const hasSet = !!(cell[setMap] && hasOwn(cell[setMap], propName));
    const hasImplicitCtor = isUserCtorProto && !isSym && propName === 'constructor' &&
      !D.cellMeta(cell, 'hasDeletedProp');
    const isNonConfig = !!(cell.frozen || cell.sealed ||
      (!isSym && cell.nonConfig && cell.nonConfig.has(propName)) ||
      (!isSym && cell.kind === 'Array' && propName === 'length'));
    if (isNonConfig) {
      if (hasData || hasGet || hasSet || hasImplicitCtor) {
        return { state, result: D.concrete(false, 'boolean', loc), failed: true };
      }
      return { state, result: D.concrete(true, 'boolean', loc), failed: false };
    }
    const appendRestOmit = (c) => {
      if (weak || isSym || c.isSummary ||
          !(D.cellMeta(c, 'opaqueSource') || D.cellMeta(c, 'computedWrite'))) {
        return c;
      }
      const prevOmit = D.cellMeta(c, 'restOmit');
      const token = '\0' + propName + '\0';
      const nextOmitStr = (prevOmit && prevOmit.kind === D.V.CONCRETE && typeof prevOmit.value === 'string')
        ? (prevOmit.value.indexOf(token) !== -1 ? prevOmit.value : prevOmit.value + propName + '\0')
        : token;
      return D.cellWithMeta(c, 'restOmit', D.concrete(nextOmitStr, 'string', loc));
    };
    if (!hasData && !hasGet && !hasSet) {
      const omitted = appendRestOmit(cell);
      if (omitted !== cell || hasImplicitCtor) {
        let nextC = omitted;
        if (!D.cellMeta(nextC, 'hasDeletedProp')) {
          nextC = D.cellWithMeta(nextC, 'hasDeletedProp', D.concrete(true, 'boolean', loc));
        }
        return { state: replaceHeapCell(state, objVal.objId, nextC, false), result: D.concrete(true, 'boolean', loc), failed: false };
      }
      return { state, result: D.concrete(true, 'boolean', loc), failed: false };
    }
    const patch = Object.create(null);
    if (weak) {
      if (!hasData) return { state, result: D.concrete(true, 'boolean', loc), failed: false };
      patch[dataMap] = { [propName]: D.join(cell[dataMap][propName], D.concrete(undefined, undefined, loc)) };
    } else {
      if (hasData) patch[dataMap] = { [propName]: undefined };
      if (hasGet) patch[getMap] = { [propName]: undefined };
      if (hasSet) patch[setMap] = { [propName]: undefined };
    }
    let nextCell = D.cellPatchMaps(cell, patch);
    if (!weak && isSym && cell.nonEnumSymbols && cell.nonEnumSymbols.has(propName)) {
      const nextObj = Object.assign({}, nextCell);
      const s = new Set(cell.nonEnumSymbols); s.delete(propName);
      if (s.size > 0) nextObj.nonEnumSymbols = D.freezeSet(s); else delete nextObj.nonEnumSymbols;
      nextCell = Object.freeze(nextObj);
    }
    if (!weak && !isSym && ((cell.nonEnum && cell.nonEnum.has(propName)) ||
        (cell.nonWritable && cell.nonWritable.has(propName)))) {
      const nextObj = Object.assign({}, nextCell);
      if (cell.nonEnum && cell.nonEnum.has(propName)) {
        const s = new Set(cell.nonEnum); s.delete(propName);
        if (s.size > 0) nextObj.nonEnum = D.freezeSet(s); else delete nextObj.nonEnum;
      }
      if (cell.nonWritable && cell.nonWritable.has(propName)) {
        const s = new Set(cell.nonWritable); s.delete(propName);
        if (s.size > 0) nextObj.nonWritable = D.freezeSet(s); else delete nextObj.nonWritable;
      }
      nextCell = Object.freeze(nextObj);
    }
    if (!isSym) {
      nextCell = appendRestOmit(nextCell);
      if (D.cellMeta(nextCell, 'splitSource') || D.cellMeta(nextCell, 'splitSep')) {
        nextCell = D.cellDeleteMeta(nextCell, 'splitSource', 'splitSep');
      }
      if (!D.cellMeta(nextCell, 'hasDeletedProp')) {
        nextCell = D.cellWithMeta(nextCell, 'hasDeletedProp', D.concrete(true, 'boolean', loc));
      }
    }
    if (nextCell.denseBounded) {
      const stripped = Object.assign({}, nextCell);
      delete stripped.denseBounded;
      nextCell = Object.freeze(stripped);
    }
    return { state: replaceHeapCell(state, objVal.objId, nextCell, false), result: D.concrete(true, 'boolean', loc), failed: false };
  }

  function deletePropFromObjectCell(state, objVal, propName, weak, loc, propKind) {
    return deletePropFromObjectCellResult(state, objVal, propName, weak, loc, propKind).state;
  }

  async function deletePropWithProxy(ctx, state, instr, objVal, propName, weak, loc, propKind, keyVal) {
    if (!objVal || objVal.kind !== D.V.OBJECT || !objVal.objId) {
      return { state, result: D.opaque([], 'Boolean', loc) };
    }
    const cell = D.overlayGet(state.heap, objVal.objId);
    if (cell && cell.kind === 'Proxy') {
      const chain = resolveProxyChain(state, objVal, 'deleteProperty');
      if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
        return { state: markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc), result: D.bottom() };
      }
      if (chain.revoked) state = markMayThrow(state);
      const multi = weak || (chain.traps.length + chain.targets.length > 1);
      let accRes = null;
      for (const tr of chain.traps) {
        const trapKey = propKind === 'symbol'
          ? (keyVal || Object.freeze(Object.assign({}, D.opaque([], 'Symbol', loc), { symbolName: propName })))
          : D.concrete(propName, 'string', loc);
        const r = await invokeCalleeValue(
          ctx, state, instr, tr.trap, tr.handler,
          [tr.target, trapKey], loc
        );
        state = r.state;
        const trBool = D.truthiness(r.value);
        const resV = trBool === null
          ? D.opaque([], 'Boolean', loc)
          : D.concrete(trBool, 'boolean', loc);
        if (trBool !== true) state = markMayThrow(state);
        accRes = accRes ? D.join(accRes, resV, ctx.typeDB) : resV;
      }
      for (const tgt of chain.targets) {
        const dr = deletePropFromObjectCellResult(state, tgt, propName, multi, loc, propKind);
        state = dr.state;
        if (dr.failed) state = markMayThrow(state);
        accRes = accRes ? D.join(accRes, dr.result, ctx.typeDB) : dr.result;
      }
      return { state, result: accRes || D.opaque([], 'Boolean', loc) };
    }
    if (typeof objVal.objId === 'string' && objVal.objId.startsWith('builtin:')) {
      if (ctx) ctx._builtinProtoTouched = true;
      const baseCell = cell || Object.freeze({
        kind: 'Object', fields: Object.freeze(Object.create(null)), typeName: 'Object', origin: null,
      });
      if (!D.cellMeta(baseCell, 'hasDeletedProp')) {
        state = replaceHeapCell(state, objVal.objId, D.cellWithMeta(baseCell, 'hasDeletedProp', D.concrete(true, 'boolean', loc)), false);
      }
    }
    const dr = deletePropFromObjectCellResult(state, objVal, propName, weak, loc, propKind);
    let nextState = dr.state;
    if (dr.failed) nextState = markMayThrow(nextState);
    return { state: nextState, result: dr.result };
  }

  function domCellDeleteSingletonKeys(ctx, state, domCell, delPat) {
    const dcell = D.overlayGet(state.heap, domCell);
    if (!dcell || !dcell.meta) return state;
    const delKeys = [];
    for (const mk in dcell.meta) {
      if (!mk.startsWith('sk:')) continue;
      const sid = mk.slice(3);
      const pat = ctx._singletonKeyPatterns ? ctx._singletonKeyPatterns.get(sid) : null;
      if (!delPat || strPatternsCouldOverlap(pat, delPat)) delKeys.push(mk);
    }
    if (delKeys.length === 0) return state;
    return replaceHeapCell(state, domCell, D.cellDeleteMeta(dcell, ...delKeys), false);
  }

  async function applyDeleteProp(ctx, state, instr) {
    const loc = instrLoc(ctx, instr);
    const obj = D.getReg(state, instr.object);
    if (!obj) return instr.dest != null ? D.setReg(state, instr.dest, D.opaque([], 'Boolean', loc)) : state;
    const nullThrow = receiverNullishThrowKind(obj);
    if (nullThrow === 'definite') {
      const st = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
      return instr.dest != null ? D.setReg(st, instr.dest, D.bottom()) : st;
    }
    if (nullThrow === 'may') state = markMayThrow(state);
    const variants = D.disjunctVariants(obj);
    const weak = variants.length > 1;
    let nextState = state;
    let accRes = null;
    for (const v of variants) {
      if (v && v.kind === D.V.OBJECT) {
        const r = await deletePropWithProxy(ctx, nextState, instr, v, instr.propName, weak, loc, instr.propKind);
        nextState = r.state;
        accRes = accRes ? D.join(accRes, r.result, ctx.typeDB) : r.result;
      } else if (v && v.kind === D.V.OPAQUE && v.domCell && instr.propKind !== 'symbol') {
        if (v.typeName === 'DOMStringMap') {
          nextState = domCellDeleteDatasetKey(nextState, v.domCell, instr.propName, weak, loc, ctx.typeDB);
          accRes = accRes ? D.join(accRes, D.concrete(true, 'boolean', loc), ctx.typeDB) : D.concrete(true, 'boolean', loc);
        } else {
          nextState = domCellDeleteSingletonKeys(ctx, nextState, v.domCell, { prefix: instr.propName, suffix: instr.propName });
          const resV = D.opaque([], 'Boolean', loc);
          accRes = accRes ? D.join(accRes, resV, ctx.typeDB) : resV;
        }
      } else if (v && v.kind !== D.V.BOTTOM &&
          !(v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined))) {
        if (ctx && instr.propKind !== 'symbol' &&
            (v.kind === D.V.TOP || (v.kind === D.V.OPAQUE && !v.domCell &&
              (v.jsonDecoded || v.jsonOrProto || !v.typeName || v.typeName === 'Object' || v.typeName === 'Array')))) {
          ctx._opaqueJsonPropMutated = true;
          if ((v.kind === D.V.TOP || (!v.notArray && (!v.typeName || v.typeName === 'Object' || v.typeName === 'Array'))) &&
              /^(?:0|[1-9]\d*)$/.test(instr.propName) && Number(instr.propName) < 4294967295) {
            ctx._opaqueArraySparseMutated = true;
          }
        }
        const resV = D.opaque([], 'Boolean', loc);
        accRes = accRes ? D.join(accRes, resV, ctx.typeDB) : resV;
      }
    }
    if (instr.dest != null) {
      nextState = D.setReg(nextState, instr.dest, accRes || D.concrete(true, 'boolean', loc));
    }
    return nextState;
  }

  async function applyDeleteIndex(ctx, state, instr) {
    const loc = instrLoc(ctx, instr);
    const obj = D.getReg(state, instr.object);
    let key = D.getReg(state, instr.key);
    if (!obj || !key) return instr.dest != null ? D.setReg(state, instr.dest, D.opaque([], 'Boolean', loc)) : state;
    const nullThrow = receiverNullishThrowKind(obj);
    if (nullThrow === 'definite') {
      const st = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
      return instr.dest != null ? D.setReg(st, instr.dest, D.bottom()) : st;
    }
    if (nullThrow === 'may') state = markMayThrow(state);
    if (key.kind === D.V.OBJECT && key.objId) {
      const kr = await coerceObjectToPrimitive(ctx, state, instr, key, 'string', loc);
      state = kr.state;
      if (kr.value) key = kr.value;
    }
    const isSymKey = !!(key.kind === D.V.OPAQUE && key.typeName === 'Symbol');
    let propNames = null;
    if (isSymKey) {
      propNames = [key.symbolName || 'any'];
    } else if (key.kind === D.V.CONCRETE) {
      propNames = [String(key.value)];
    } else if (key.kind === D.V.ONE_OF && key.values && key.values.length > 0) {
      propNames = key.values.map(v => String(v));
    }
    const variants = D.disjunctVariants(obj);
    if (!propNames) {
      let nextState = state;
      let accRes = null;
      for (const v of variants) {
        if (v && v.kind === D.V.OBJECT && v.objId) {
          const vc = D.overlayGet(nextState.heap, v.objId);
          if (vc && vc.kind === 'Proxy') {
            const chain = resolveProxyChain(nextState, v, 'deleteProperty');
            if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
              const st = markDefiniteThrow(ctx, nextState, D.opaque([], 'TypeError', loc), loc);
              return instr.dest != null ? D.setReg(st, instr.dest, D.bottom()) : st;
            }
            if (chain.revoked) nextState = markMayThrow(nextState);
            for (const tr of chain.traps) {
              const r = await invokeCalleeValue(ctx, nextState, instr, tr.trap, tr.handler, [tr.target, key], loc);
              nextState = r.state;
              const trBool = D.truthiness(r.value);
              const resV = trBool === null ? D.opaque([], 'Boolean', loc) : D.concrete(trBool, 'boolean', loc);
              if (trBool !== true) nextState = markMayThrow(nextState);
              accRes = accRes ? D.join(accRes, resV, ctx.typeDB) : resV;
            }
          } else if (vc && (vc.frozen || vc.sealed || vc.nonConfig)) {
            nextState = markMayThrow(nextState);
          } else if (!isSymKey && typeof v.objId === 'string' && v.objId.startsWith('builtin:')) {
            if (ctx) ctx._builtinProtoTouched = true;
            const baseVc = vc || Object.freeze({
              kind: 'Object', fields: Object.freeze(Object.create(null)), typeName: 'Object', origin: null,
            });
            if (!D.cellMeta(baseVc, 'hasDeletedProp')) {
              nextState = replaceHeapCell(nextState, v.objId, D.cellWithMeta(baseVc, 'hasDeletedProp', D.concrete(true, 'boolean', loc)), false);
            }
          } else if (vc && !isSymKey) {
            let nextVc = vc;
            if (D.cellMeta(nextVc, 'splitSource') || D.cellMeta(nextVc, 'splitSep')) {
              nextVc = D.cellDeleteMeta(nextVc, 'splitSource', 'splitSep');
            }
            if (!D.cellMeta(nextVc, 'hasDeletedProp')) {
              nextVc = D.cellWithMeta(nextVc, 'hasDeletedProp', D.concrete(true, 'boolean', loc));
            }
            if (nextVc !== vc) {
              nextState = replaceHeapCell(nextState, v.objId, nextVc, false);
            }
          } else if (!vc && !isSymKey && typeof v.objId === 'string' &&
              v.objId.endsWith(':proto') && (v.objId.startsWith('O:fn:') || v.objId.startsWith('O:cls:'))) {
            const baseProto = Object.freeze({
              kind: 'object',
              fields: Object.freeze(Object.create(null)),
              typeName: 'Object',
              origin: loc,
            });
            nextState = replaceHeapCell(nextState, v.objId, D.cellWithMeta(baseProto, 'hasDeletedProp', D.concrete(true, 'boolean', loc)), false);
          }
        } else if (!isSymKey && v && v.kind === D.V.OPAQUE && v.domCell) {
          nextState = domCellDeleteSingletonKeys(ctx, nextState, v.domCell, strPatternOfKey(key));
        } else if (ctx && !isSymKey && v &&
            (v.kind === D.V.TOP || (v.kind === D.V.OPAQUE && !v.domCell &&
              (v.jsonDecoded || v.jsonOrProto || !v.typeName || v.typeName === 'Object' || v.typeName === 'Array')))) {
          ctx._opaqueJsonPropMutated = true;
          if (v.kind === D.V.TOP || (!v.notArray && (!v.typeName || v.typeName === 'Object' || v.typeName === 'Array'))) {
            ctx._opaqueArraySparseMutated = true;
          }
        }
      }
      if (instr.dest != null) {
        nextState = D.setReg(nextState, instr.dest, accRes || D.opaque([], 'Boolean', loc));
      }
      return nextState;
    }
    const weak = variants.length > 1 || propNames.length > 1 || (isSymKey && !key.symbolName);
    let nextState = state;
    let accRes = null;
    for (const v of variants) {
      if (v && v.kind === D.V.OBJECT) {
        for (const pn of propNames) {
          const r = await deletePropWithProxy(ctx, nextState, instr, v, pn, weak, loc, isSymKey ? 'symbol' : undefined, isSymKey ? key : undefined);
          nextState = r.state;
          accRes = accRes ? D.join(accRes, r.result, ctx.typeDB) : r.result;
        }
      } else if (!isSymKey && v && v.kind === D.V.OPAQUE && v.domCell) {
        if (v.typeName === 'DOMStringMap') {
          for (const pn of propNames) {
            nextState = domCellDeleteDatasetKey(nextState, v.domCell, pn, weak, loc, ctx.typeDB);
          }
          accRes = accRes ? D.join(accRes, D.concrete(true, 'boolean', loc), ctx.typeDB) : D.concrete(true, 'boolean', loc);
        } else {
          for (const pn of propNames) {
            nextState = domCellDeleteSingletonKeys(ctx, nextState, v.domCell, { prefix: pn, suffix: pn });
          }
          const resV = D.opaque([], 'Boolean', loc);
          accRes = accRes ? D.join(accRes, resV, ctx.typeDB) : resV;
        }
      } else if (v && v.kind !== D.V.BOTTOM &&
          !(v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined))) {
        if (ctx && !isSymKey &&
            (v.kind === D.V.TOP || (v.kind === D.V.OPAQUE && !v.domCell &&
              (v.jsonDecoded || v.jsonOrProto || !v.typeName || v.typeName === 'Object' || v.typeName === 'Array')))) {
          ctx._opaqueJsonPropMutated = true;
          if ((v.kind === D.V.TOP || (!v.notArray && (!v.typeName || v.typeName === 'Object' || v.typeName === 'Array'))) &&
              propNames.some(pn => /^(?:0|[1-9]\d*)$/.test(pn) && Number(pn) < 4294967295)) {
            ctx._opaqueArraySparseMutated = true;
          }
        }
        const resV = D.opaque([], 'Boolean', loc);
        accRes = accRes ? D.join(accRes, resV, ctx.typeDB) : resV;
      }
    }
    if (instr.dest != null) {
      nextState = D.setReg(nextState, instr.dest, accRes || D.concrete(true, 'boolean', loc));
    }
    return nextState;
  }

  // --- GetProp / GetIndex -------------------------------------------------
  //
  // applyGetProp dispatches per-receiver-variant. When the receiver
  // is a Disjunct (e.g. `el = cond ? createElement('a') : createElement('iframe')`)
  // each variant has its own typeName and looks up its own
  // PropDescriptor. The result is rebuilt as a Disjunct so the
  // per-path type information survives the property read — a
  // downstream `el.src = ...` write sees both the iframe variant
  // (sink) and the anchor variant (no `src` property).

  const PROMISE_METHODS = new Set(['then', 'catch', 'finally']);

  async function applyGetProp(ctx, state, instr) {
    if (ctx && instr && instr.propName === 'length' && instr.dest != null && !instr.propKind) {
      if (!ctx._lenReadShrinkEpoch) ctx._lenReadShrinkEpoch = new Map();
      ctx._lenReadShrinkEpoch.set(instr.dest, ctx._arrShrinkEpoch || 0);
    }
    const loc = instrLoc(ctx, instr);
    let obj = D.getReg(state, instr.object);
    if (!obj) {
      return D.setReg(state, instr.dest, D.top(loc));
    }
    // Internal cell metadata lookup (e.g. `super()` reading `meta.ctor`):
    // bypasses getters, Proxies, and prototype chains completely.
    if (instr.propKind === 'meta') {
      const result = D.disjunctMap(obj, (variant) =>
        propLookupForVariant(ctx, state, variant, instr, loc));
      return D.setReg(state, instr.dest, result);
    }
    const propKind = instr.propKind || null;
    const propNs = propKind === 'symbol' ? 'symbol' : (propKind === 'private' ? 'private' : 'field');
    // `super.method` (both class `extends` and object-literal `{ __proto__, m() { super.x } }`):
    if (instr.superProp) {
      if (instr.superIsProtoObj) {
        // Object-literal `super.prop`: read directly from the prototype object `obj`,
        // invoking any inherited getter with `this = superFallbackThis`.
        const thisVal = instr.superFallbackThis != null ? D.getReg(state, instr.superFallbackThis) : obj;
        const gClosures = accessorClosures(state, obj, 'get', instr.propName, propNs);
        if (gClosures.length > 0) {
          let joined = null;
          let curSt = state;
          for (const fnVal of gClosures) {
            const r = await invokeAccessor(ctx, curSt, fnVal, thisVal, [], loc);
            curSt = r.state;
            joined = joined ? D.join(joined, r.value) : r.value;
          }
          return D.setReg(curSt, instr.dest, joined || D.concrete(undefined, undefined, loc));
        }
        const v = propLookupForVariant(ctx, state, obj, instr, loc);
        return D.setReg(state, instr.dest, v);
      }
      const protoValMap = propKind === 'symbol' ? 'protoSymbols' : 'protoFields';
      const protoGetMap = propKind === 'symbol' ? 'protoSymbolGetters' : 'protoGetters';
      let cur = obj;
      const seen = new Set();
      while (cur && cur.kind === D.V.OBJECT && !seen.has(cur.objId)) {
        seen.add(cur.objId);
        const cell = D.overlayGet(state.heap, cur.objId);
        if (cell) {
          const protoGetter = D.cellMapGet(cell, protoGetMap, instr.propName);
          if (protoGetter !== undefined) {
            const thisVal = instr.superFallbackThis != null ? D.getReg(state, instr.superFallbackThis) : obj;
            const r = await invokeAccessor(ctx, state, protoGetter, thisVal, [], loc);
            return D.setReg(r.state, instr.dest, r.value);
          }
          const protoMember = D.cellMapGet(cell, protoValMap, instr.propName);
          if (protoMember !== undefined) {
            return D.setReg(state, instr.dest, protoMember);
          }
        }
        cur = D.cellMeta(cell, 'parent') || null;
      }
      if (instr.superFallbackThis != null) {
        obj = D.getReg(state, instr.superFallbackThis);
        if (!obj) return D.setReg(state, instr.dest, D.top(loc));
      }
    }
    if (propNs !== 'field' || !PROMISE_METHODS.has(instr.propName)) {
      obj = unwrapPromiseValue(obj);
    }
    const nullThrow = receiverNullishThrowKind(obj);
    if (nullThrow === 'definite') {
      state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
      return D.setReg(state, instr.dest, D.bottom());
    }
    if (nullThrow === 'may') state = markMayThrow(state);
    if (!instr.superProp && propNs === 'field' && state.dynIdx && typeof instr.propName === 'string') {
      const oRef = resolveDynRef(ctx, state, instr.object);
      let dynHitKey = null;
      let dynHit = null;
      if (oRef) {
        const directK = oRef.key + '\0lit:' + instr.propName;
        if (hasOwn(state.dynIdx, directK)) {
          dynHitKey = directK;
          dynHit = state.dynIdx[directK];
        }
      }
      if (!dynHit && ctx && ctx.module && ctx._currentFnId != null) {
        const curFn = getFunctionById(ctx.module, ctx._currentFnId);
        const defs = curFn && curFn._defs;
        const objDef = defs ? defs.get(instr.object) : null;
        if (objDef && objDef.op === OP.GET_PROP && objDef.propKind == null &&
            typeof objDef.propName === 'string' && objDef.object != null) {
          const baseRef = resolveDynRefWithDefs(state, defs, objDef.object);
          const pk = baseRef ? ('p:' + baseRef.key + '.' + objDef.propName + '\0lit:' + instr.propName) : null;
          if (pk && hasOwn(state.dynIdx, pk)) {
            dynHitKey = pk;
            dynHit = state.dynIdx[pk];
          }
        }
      }
      if (dynHit && dynHitKey && ctx && ctx._entryDynIdxKeys && ctx._entryDynIdxKeys.has(dynHitKey)) {
        ctx._entryDynIdxHit = true;
      }
      if (dynHit && ctx._opaqueMetaMutated && dynHit.coveredObjIds &&
          (dynHit.coveredObjIds.indexOf(D.OPAQUE_JSON_COV_ID) !== -1 ||
           dynHit.coveredObjIds.indexOf(D.OPAQUE_JSON_OR_PROTO_COV_ID) !== -1)) {
        dynHit = null;
      }
      if (dynHit && dynHit.val && dynHit.val.kind !== D.V.BOTTOM) {
        return D.setReg(state, instr.dest, dynHit.val);
      }
    }
    // Accessor / Proxy path: only taken when some receiver variant
    // has a getter for this name or is a Proxy cell, so the plain
    // data-property path below is bit-for-bit what it always was.
    const rawVariants = D.disjunctVariants(obj);
    const nonNullishVariants = (obj && obj.kind === D.V.DISJUNCT)
      ? rawVariants.filter(v => !(v && v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined)))
      : rawVariants;
    const variants = nonNullishVariants.length > 0 ? nonNullishVariants : rawVariants;
    let hasSpecial = false;
    for (const v of variants) {
      if (accessorClosures(state, v, 'get', instr.propName, propNs).length > 0) {
        hasSpecial = true;
        break;
      }
      if (propNs !== 'private' && v && v.kind === D.V.OBJECT && v.objId) {
        const vc = (propNs !== 'symbol' && typeof instr.propName === 'string')
          ? D.overlayGetField(state.heap, v.objId, instr.propName)
          : D.overlayGet(state.heap, v.objId);
        if (vc && vc.kind === 'Proxy') {
          hasSpecial = true;
          break;
        }
      }
    }
    if (hasSpecial) {
      let joined = null;
      let newState = state;
      for (const variant of variants) {
        const vc = (variant && variant.kind === D.V.OBJECT && variant.objId)
          ? D.overlayGet(newState.heap, variant.objId)
          : null;
        if (propNs !== 'private' && vc && vc.kind === 'Proxy') {
          const chain = resolveProxyChain(newState, variant, 'get');
          if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
            newState = markDefiniteThrow(ctx, newState, D.opaque([], 'TypeError', loc), loc);
            return D.setReg(newState, instr.dest, D.bottom());
          }
          if (chain.revoked) newState = markMayThrow(newState);
          for (const tr of chain.traps) {
            const trapKey = propNs === 'symbol'
              ? Object.freeze(Object.assign({}, D.opaque([], 'Symbol', loc), { symbolName: instr.propName }))
              : D.concrete(instr.propName, 'string', loc);
            const r = await invokeCalleeValue(
              ctx, newState, instr, tr.trap, tr.handler,
              [tr.target, trapKey, tr.proxy], loc
            );
            newState = r.state;
            if (r.value && r.value.kind !== D.V.BOTTOM) {
              joined = joined ? D.join(joined, r.value) : r.value;
            }
          }
          for (const tv of chain.targets) {
            const tGetters = accessorClosures(newState, tv, 'get', instr.propName, propNs);
            if (tGetters.length > 0) {
              for (const g of tGetters) {
                const r = await invokeAccessor(ctx, newState, g, tv, [], loc);
                newState = r.state;
                const v = r.value || D.concrete(undefined, undefined, loc);
                if (v && v.kind !== D.V.BOTTOM) {
                  const rv = (variant._via && variant._via.length > 0) ? attachViaIfFlowCarrier(v, variant._via) : v;
                  joined = joined ? D.join(joined, rv) : rv;
                }
              }
              if (tGetters.mayMiss) {
                const v = propLookupForVariant(ctx, newState, tv, instr, loc);
                if (v && v.kind !== D.V.BOTTOM) {
                  const rv = (variant._via && variant._via.length > 0) ? attachViaIfFlowCarrier(v, variant._via) : v;
                  joined = joined ? D.join(joined, rv) : rv;
                }
              }
            } else {
              const v = propLookupForVariant(ctx, newState, tv, instr, loc);
              if (v && v.kind !== D.V.BOTTOM) {
                const rv = (variant._via && variant._via.length > 0) ? attachViaIfFlowCarrier(v, variant._via) : v;
                joined = joined ? D.join(joined, rv) : rv;
              }
            }
          }
          continue;
        }
        const getters = accessorClosures(newState, variant, 'get', instr.propName, propNs);
        if (getters.length > 0) {
          for (const getter of getters) {
            const r = await invokeAccessor(ctx, newState, getter, variant, [], loc);
            newState = r.state;
            const v = r.value || D.concrete(undefined, undefined, loc);
            if (v && v.kind !== D.V.BOTTOM) {
              const rv = (variant._via && variant._via.length > 0) ? attachViaIfFlowCarrier(v, variant._via) : v;
              joined = joined ? D.join(joined, rv) : rv;
            }
          }
          if (getters.mayMiss) {
            const v = propLookupForVariant(ctx, newState, variant, instr, loc);
            if (v && v.kind !== D.V.BOTTOM) {
              const rv = (variant._via && variant._via.length > 0) ? attachViaIfFlowCarrier(v, variant._via) : v;
              joined = joined ? D.join(joined, rv) : rv;
            }
          }
        } else {
          const v = propLookupForVariant(ctx, newState, variant, instr, loc);
          if (v && v.kind !== D.V.BOTTOM) {
            const rv = (variant._via && variant._via.length > 0) ? attachViaIfFlowCarrier(v, variant._via) : v;
            joined = joined ? D.join(joined, rv) : rv;
          }
        }
      }
      return D.setReg(newState, instr.dest, joined || D.bottom());
    }
    if (obj && obj.kind === D.V.DISJUNCT && variants.length !== rawVariants.length) {
      const vals = [];
      for (let i = 0; i < variants.length; i++) {
        const vv = variants[i];
        const v = propLookupForVariant(ctx, state, vv, instr, loc);
        if (v && v.kind !== D.V.BOTTOM) {
          vals.push((vv && vv._via && vv._via.length > 0) ? attachViaIfFlowCarrier(v, vv._via) : v);
        }
      }
      const joined = vals.length === 0 ? D.bottom() : (vals.length === 1 ? vals[0] : D.joinMany(vals, ctx ? ctx.typeDB : null));
      return D.setReg(state, instr.dest, joined);
    }
    const result = D.disjunctMap(obj, (variant) => {
      const v = propLookupForVariant(ctx, state, variant, instr, loc);
      return (variant && variant._via && variant._via.length > 0) ? attachViaIfFlowCarrier(v, variant._via) : v;
    });
    return D.setReg(state, instr.dest, result);
  }

  // Resolve a single (non-disjunct) receiver variant against a
  // property name. Returns a Value. Extracted so applyGetProp can
  // fan out over Disjuncts via disjunctMap.
  // Strictly iterative, cycle-safe prototype chain field lookup on heap cells.
  // Returns `{ found: true, value }` when an own property is found on an ancestor
  // prototype cell(s), `{ found: false, endsAtNull: true }` when every branch
  // ends at `null` (`Object.create(null)`), or `{ found: false, endsAtNull: false }`
  // when at least one branch reaches a standard built-in prototype.
  function lookupInProtoChain(state, startProtos, propName, mapName, ctx, loc) {
    if (!state || !state.heap || !startProtos || startProtos.length === 0) {
      return { found: false, endsAtNull: false, anyMissedNull: false, anyMissedBuiltin: false };
    }
    const targetMap = mapName || 'fields';
    const db = ctx ? ctx.typeDB : null;
    const visited = new Set();
    const work = [];
    let allEndAtNull = true;
    let foundVal = null;
    let anyFound = false;
    let anyMissedNull = false;
    let anyMissedBuiltin = false;
    for (let i = 0; i < startProtos.length; i++) {
      const p = startProtos[i];
      if (p === null) {
        anyMissedNull = true;
      } else if (typeof p === 'string') {
        work.push(p);
      } else {
        allEndAtNull = false;
        anyMissedBuiltin = true;
      }
    }
    const bodyMap = targetMap === 'symbols' ? 'protoSymbols' : 'protoFields';
    while (work.length > 0) {
      const curId = work.pop();
      if (visited.has(curId)) continue;
      visited.add(curId);
      const c = (targetMap === 'fields' && typeof propName === 'string')
        ? D.overlayGetField(state.heap, curId, propName)
        : D.overlayGet(state.heap, curId);
      const isBuiltinProto = typeof curId === 'string' && curId.startsWith('builtin:');
      if (c) {
        const hit = D.cellMapGet(c, targetMap, propName);
        if (hit !== undefined) {
          const taggedHit = isBuiltinProto ? tagProtoPollutionRead(ctx, hit, curId, propName, loc) : hit;
          foundVal = foundVal ? D.join(foundVal, taggedHit, db) : taggedHit;
          anyFound = true;
          const maybeAbsent = targetMap === 'fields' && !!(c.maybeAbsentFields && c.maybeAbsentFields.has(propName));
          if (!maybeAbsent) continue;
        }
        if (targetMap === 'fields' && typeof propName === 'string' && propName.length > 0) {
          const cw = D.cellMeta(c, 'computedWrite');
          if (cw && cw.kind !== D.V.BOTTOM) {
            const builtinOwner = isBuiltinProto ? curId.slice(8, curId.indexOf('.')) : null;
            const skipOrdinaryProtoCw = propName === '__proto__' &&
              !c.nullProto && !c.protoUnknown && !D.cellMeta(c, 'definedOwnProto');
            const skipBuiltinMember = isBuiltinProto && (
              propName === 'constructor' || propName === '__proto__' ||
              (builtinOwner && db && TDB.lookupMethod(db, builtinOwner, propName))
            );
            const cwKey = D.cellMeta(c, 'computedWriteKey');
            if (!skipOrdinaryProtoCw && !skipBuiltinMember && cwKeyCouldMatchProp(cwKey, propName)) {
              const taggedCw = isBuiltinProto ? tagProtoPollutionRead(ctx, cw, curId, propName, loc) : cw;
              foundVal = foundVal ? D.join(foundVal, taggedCw, db) : taggedCw;
              anyFound = true;
            }
          }
        }
      }
      if (typeof curId === 'string' && curId.endsWith(CLASS_PROTO_SUFFIX)) {
        const cls = D.overlayGet(state.heap, curId.slice(0, -CLASS_PROTO_SUFFIX.length));
        if (cls && cls.kind === 'Class') {
          const bodyHit = D.cellMapGet(cls, bodyMap, propName);
          if (bodyHit !== undefined) {
            foundVal = foundVal ? D.join(foundVal, bodyHit, db) : bodyHit;
            anyFound = true;
            continue;
          }
          const nextProtos = c ? D.cellProtos(c) : [];
          if (nextProtos.length > 0) {
            if (c.protoUnknown) { allEndAtNull = false; anyMissedBuiltin = true; }
            for (let i = 0; i < nextProtos.length; i++) {
              const np = nextProtos[i];
              if (np === null) anyMissedNull = true;
              else if (typeof np === 'string' && !visited.has(np)) work.push(np);
            }
          } else {
            const pp = classProtoParentId(state, curId);
            if (typeof pp === 'string') {
              if (!visited.has(pp)) work.push(pp);
            } else if (pp === null) {
              anyMissedNull = true;
            } else {
              allEndAtNull = false;
              anyMissedBuiltin = true;
            }
          }
          continue;
        }
      }
      if (!c) {
        allEndAtNull = false;
        anyMissedBuiltin = true;
        continue;
      }
      if (curId === 'builtin:Object.prototype') {
        allEndAtNull = false;
        anyMissedBuiltin = true;
        continue;
      }
      if (isBuiltinProto) {
        allEndAtNull = false;
        anyMissedBuiltin = true;
      }
      const nextProtos = D.cellProtos(c);
      if (nextProtos.length === 0 || c.protoUnknown) {
        allEndAtNull = false;
        anyMissedBuiltin = true;
      }
      let pushedAny = false;
      let sawNull = false;
      for (let i = 0; i < nextProtos.length; i++) {
        const np = nextProtos[i];
        if (np === null) {
          anyMissedNull = true;
          sawNull = true;
        } else if (typeof np === 'string' && !visited.has(np)) {
          work.push(np);
          pushedAny = true;
        }
      }
      if (!pushedAny && !sawNull && nextProtos.length > 0) {
        // Every outgoing prototype edge led back to an already-visited summary
        // cell (abstract cycle over distinct concrete objects); a miss along
        // the underlying acyclic concrete chain still reaches the built-in proto.
        allEndAtNull = false;
        anyMissedBuiltin = true;
      }
    }
    if (anyFound) {
      const val = anyMissedNull && foundVal
        ? D.join(foundVal, D.concrete(undefined, undefined, loc), db)
        : foundVal;
      return { found: true, value: val, endsAtNull: allEndAtNull, anyMissedNull, anyMissedBuiltin };
    }
    return { found: false, endsAtNull: allEndAtNull, anyMissedNull, anyMissedBuiltin };
  }

  function closureDefaultProtoId(ctx, obj) {
    if (obj && obj.kind === D.V.CLOSURE && obj.functionId && ctx && ctx.module) {
      const fn = getFunctionById(ctx.module, obj.functionId);
      if (fn) {
        if (fn.isAsync && fn.isGenerator) return 'builtin:AsyncGeneratorFunction.prototype';
        if (fn.isGenerator) return 'builtin:GeneratorFunction.prototype';
        if (fn.isAsync) return 'builtin:AsyncFunction.prototype';
      }
    }
    return 'builtin:Function.prototype';
  }

  function lookupFnCellCustomProto(ctx, state, fnHeapCell, propName, mapName, loc) {
    if (!fnHeapCell) return undefined;
    const protos = D.cellProtos(fnHeapCell);
    if (!fnHeapCell.nullProto && !fnHeapCell.protoUnknown && protos.length === 0) return undefined;
    const db = ctx ? ctx.typeDB : null;
    if (mapName !== 'symbols' && propName === '__proto__') {
      if (fnHeapCell.nullProto && !fnHeapCell.protoUnknown && protos.every(p => p === null)) {
        return D.concrete(undefined, undefined, loc);
      }
      const parts = [];
      for (let i = 0; i < protos.length; i++) {
        parts.push(protos[i] === null
          ? D.concrete(null, 'null', loc)
          : D.withProtoPath(D.objectRef(protos[i], protoRefTypeName(state, protos[i]), loc), ['__proto__']));
      }
      if (fnHeapCell.protoUnknown) {
        const po = D.cellMeta(fnHeapCell, 'protoOpaque');
        parts.push((po && po.kind !== D.V.BOTTOM)
          ? D.withProtoPath(po, ['__proto__'])
          : D.disjunct([D.opaque([], 'Object', loc), D.concrete(null, 'null', loc)], loc));
      }
      return parts.length > 0 ? D.joinMany(parts, db) : D.concrete(undefined, undefined, loc);
    }
    const res = lookupInProtoChain(state, protos, propName, mapName, ctx, loc);
    const parts = [];
    if (res.found && res.value && res.value.kind !== D.V.BOTTOM) parts.push(res.value);
    if (fnHeapCell.protoUnknown) {
      const po = D.cellMeta(fnHeapCell, 'protoOpaque');
      const isSymFnMap = mapName === 'symbols';
      parts.push((po && po.kind !== D.V.BOTTOM)
        ? protoOpaqueReadValue(ctx, state, po, loc, isSymFnMap)
        : D.opaque([], null, loc));
    }
    if (!res.endsAtNull && (!res.found || res.anyMissedBuiltin)) {
      const ch = dynamicProtoChainIds(ctx, state, fnHeapCell.protoUnknown ? [] : protos);
      const hasFnProto = ch.ids.indexOf('builtin:Function.prototype') !== -1;
      const bType = hasFnProto ? 'Function' : 'Object';
      let matchedBuiltin = false;
      const userDef = lookupUserBuiltinProto(ctx, state, bType, propName, mapName, loc);
      if (userDef !== undefined) { parts.push(userDef); matchedBuiltin = true; }
      if (mapName !== 'symbols' && propName === 'constructor') {
        const bc = builtinCtorValue(ctx, bType, loc);
        if (bc) { parts.push(D.withProtoPath(bc, ['constructor'])); matchedBuiltin = true; }
      }
      if (mapName !== 'symbols' && db && TDB.lookupMethod(db, bType, propName)) {
        parts.push(D.boundMethod(bType, propName, loc));
        matchedBuiltin = true;
      }
      if (ch.unknown) {
        const isSymFnMap = mapName === 'symbols';
        if (ch.unbounded || ch.opaques.length === 0) parts.push(D.opaque([], null, loc));
        for (let oi = 0; oi < ch.opaques.length; oi++) {
          parts.push(protoOpaqueReadValue(ctx, state, ch.opaques[oi], loc, isSymFnMap));
        }
        matchedBuiltin = true;
      }
      if (res.anyMissedBuiltin && !matchedBuiltin) {
        parts.push(D.concrete(undefined, undefined, loc));
      }
    }
    if (parts.length === 0) return D.concrete(undefined, undefined, loc);
    return D.joinMany(parts, db);
  }

  function propLookupForVariant(ctx, state, obj, instr, loc) {
    // Disjoint internal metadata read (`super()` reading `meta.ctor`, etc.):
    if (instr.propKind === 'meta') {
      if (instr.propName === 'ctor' && obj.kind !== D.V.OBJECT && TDB.builtinNameOf(ctx.typeDB, obj)) {
        return obj;
      }
      if (obj.kind === D.V.OBJECT && obj.objId) {
        const cell = D.overlayGet(state.heap, obj.objId);
        const mv = D.cellMeta(cell, instr.propName);
        if (mv !== undefined) return mv;
      }
      return D.concrete(undefined, undefined, loc);
    }
    // Private member read (`obj.#x`): lives exclusively in the disjoint
    // `privates` compartment and never falls through to string fields/prototypes.
    if (instr.propKind === 'private') {
      if (obj.kind === D.V.OBJECT && obj.objId) {
        const cell = D.overlayGet(state.heap, obj.objId);
        const pv = D.cellMapGet(cell, 'privates', instr.propName);
        if (pv !== undefined) return pv;
      }
      return D.concrete(undefined, undefined, loc);
    }
    // Symbol-keyed property read (`obj[Symbol.iterator]`, `obj[sym]`): lives
    // exclusively in the disjoint `symbols` / `protoSymbols` compartments.
    if (instr.propKind === 'symbol') {
      if (obj.kind === D.V.OBJECT && obj.objId) {
        const cell = D.overlayGet(state.heap, obj.objId);
        const protoCells = classPrototypeCells(state, cell);
        if (protoCells.length > 0 && D.cellMapGet(cell, 'symbols', instr.propName) === undefined) {
          for (let pi = 0; pi < protoCells.length; pi++) {
            const pv = D.cellMapGet(protoCells[pi], 'symbols', instr.propName);
            if (pv !== undefined) return pv;
          }
        }
        const ownSym = D.cellMapGet(cell, 'symbols', instr.propName);
        if (ownSym !== undefined) return ownSym;
        const viaClassBody = classBodyMember(state, obj.objId, instr.propName, 'protoSymbols');
        if (viaClassBody !== undefined) return viaClassBody;
        let endsAtNullProto = !!(cell && cell.nullProto && !cell.protoUnknown && obj.objId !== 'builtin:Object.prototype');
        const symProtos = cell ? D.cellProtos(cell) : [];
        let symAcc = null;
        if (cell && !endsAtNullProto && symProtos.length > 0) {
          const protoHit = lookupInProtoChain(state, symProtos, instr.propName, 'symbols', ctx, loc);
          if (protoHit.found) {
            if (!protoHit.anyMissedBuiltin && !cell.protoUnknown) return protoHit.value;
            symAcc = protoHit.value;
          }
          if (protoHit.endsAtNull && !cell.protoUnknown && obj.objId !== 'builtin:Object.prototype') endsAtNullProto = true;
        }
        if (cell && cell.protoUnknown) {
          const po = D.cellMeta(cell, 'protoOpaque');
          if (po && po.kind !== D.V.BOTTOM) {
            const poSym = propLookupForVariant(ctx, state, po, instr, loc);
            if (poSym && poSym.kind !== D.V.BOTTOM) symAcc = symAcc ? D.join(symAcc, poSym, ctx.typeDB) : poSym;
          } else {
            return D.opaque([], null, loc);
          }
        }
        const db = ctx.typeDB;
        const isClassCell = !!(cell && cell.kind === 'Class');
        const builtinType = isClassCell ? 'Function'
          : ((cell && cell.builtinBase) ? cell.builtinBase
            : (((cell && cell.kind === 'Array') || obj.typeName === 'Array') ? 'Array'
              : ((obj.typeName && dbType(db, obj.typeName)) ? obj.typeName
                : ((cell && cell.kind && cell.kind !== 'object' && dbType(db, cell.kind)) ? cell.kind : 'Object'))));
        if (!endsAtNullProto) {
          const userDef = lookupUserBuiltinProto(ctx, state, builtinType, instr.propName, 'symbols', loc);
          if (userDef !== undefined) return symAcc ? D.join(symAcc, userDef, db) : userDef;
        }
        if (instr.propName === 'iterator' && !endsAtNullProto &&
            (obj.objId === 'builtin:Array.prototype' || obj.objId === 'builtin:String.prototype' ||
             (cell && (cell.kind === 'Array' || cell.kind === 'Arguments' || cell.kind === 'TypedArray' ||
              cell.kind === 'Map' || cell.kind === 'Set' || cell.kind === 'Generator' ||
              cell.kind === 'Iterator' || cell.kind === 'URLSearchParams' ||
              cell.kind === 'Headers' || cell.kind === 'FormData' || builtinType === 'Array')))) {
          const itBase = obj.objId === 'builtin:String.prototype' ? 'String'
            : (obj.objId === 'builtin:Array.prototype' || builtinType === 'Object' ? 'Array' : builtinType);
          const it = D.boundMethod(itBase, DEFAULT_ITERATOR_METHOD,
            loc, obj.labels, obj.assumptionIds);
          return symAcc ? D.join(symAcc, it, db) : it;
        }
        if (instr.propName === 'hasInstance' && !endsAtNullProto &&
            obj.objId === 'builtin:Function.prototype') {
          const hi = Object.freeze(Object.assign({}, D.opaque(obj.assumptionIds || [], 'Function', loc), { jsonOrProto: true }));
          return symAcc ? D.join(symAcc, hi, db) : hi;
        }
        if (instr.propName === 'unscopables' && !endsAtNullProto &&
            (obj.objId === 'builtin:Array.prototype' || builtinType === 'Array')) {
          const arrProtoCell = state.heap ? D.overlayGet(state.heap, 'builtin:Array.prototype') : null;
          const arrUnscopOverridden = !!(arrProtoCell && (
            (arrProtoCell.symbols && hasOwn(arrProtoCell.symbols, 'unscopables')) ||
            (arrProtoCell.symbolGetters && hasOwn(arrProtoCell.symbolGetters, 'unscopables')) ||
            D.cellMeta(arrProtoCell, 'anySymbol')
          ));
          const unscopExtra = (!(ctx && (ctx._opaqueMetaMutated || ctx._opaqueJsonOrProtoMutated)) && !arrUnscopOverridden)
            ? { notArray: true, jsonOrProto: true }
            : { notArray: true };
          const unscop = Object.freeze(Object.assign({}, D.opaque(obj.assumptionIds || [], 'Object', loc), unscopExtra));
          return symAcc ? D.join(symAcc, unscop, db) : unscop;
        }
        return symAcc || D.concrete(undefined, undefined, loc);
      }
      if (obj.kind === D.V.CLOSURE && obj.fnCell) {
        const fnHeapCell = D.overlayGet(state.heap, obj.fnCell);
        const ownSym = D.cellMapGet(fnHeapCell, 'symbols', instr.propName);
        if (ownSym !== undefined) return ownSym;
        const customSym = lookupFnCellCustomProto(ctx, state, fnHeapCell, instr.propName, 'symbols', loc);
        if (customSym !== undefined) return customSym;
        const userFn = lookupUserBuiltinProto(ctx, state, 'Function', instr.propName, 'symbols', loc);
        if (userFn !== undefined) return userFn;
        return D.concrete(undefined, undefined, loc);
      }
      if (obj.kind === D.V.OPAQUE) {
        if (obj.boundCall && obj.fnCell) {
          const fnHeapCell = D.overlayGet(state.heap, obj.fnCell);
          const ownSym = D.cellMapGet(fnHeapCell, 'symbols', instr.propName);
          if (ownSym !== undefined) return ownSym;
          const customSym = lookupFnCellCustomProto(ctx, state, fnHeapCell, instr.propName, 'symbols', loc);
          if (customSym !== undefined) return customSym;
        }
        if (obj.domCell) {
          const domHeapCell = D.overlayGet(state.heap, obj.domCell);
          const domSym = D.cellMapGet(domHeapCell, 'symbols', instr.propName);
          if (domSym !== undefined) return domSym;
        }
        if (obj.typeName) {
          const userDef = lookupUserBuiltinProto(ctx, state, obj.typeName, instr.propName, 'symbols', loc);
          if (userDef !== undefined) return userDef;
          if (instr.propName === 'iterator' &&
              (obj.typeName === 'URLSearchParams' || obj.typeName === 'Headers' ||
               obj.typeName === 'FormData' || obj.typeName === 'Array' ||
               obj.typeName === 'Set' || obj.typeName === 'Map' || obj.typeName === 'String')) {
            return D.boundMethod(obj.typeName, DEFAULT_ITERATOR_METHOD, loc, obj.labels, obj.assumptionIds);
          }
          const closedGlobalCtorInst = obj.typeName === 'GlobalObjectCtor' ? 'Object'
            : obj.typeName === 'GlobalArrayCtor' ? 'Array'
            : obj.typeName === 'GlobalFunctionCtor' ? 'Function'
            : obj.typeName === 'GlobalStringCtor' ? 'String'
            : obj.typeName === 'GlobalNumber' ? 'Number'
            : obj.typeName === 'GlobalBoolean' ? 'Boolean'
            : null;
          if (closedGlobalCtorInst && instr.propName !== 'any' && !builtinProtoHasUnknownSymbol(state, 'Function')) {
            const gc = state.heap ? D.overlayGet(state.heap, 'dom:global:' + closedGlobalCtorInst) : null;
            const gcBad = !!(gc && (D.cellMeta(gc, 'anySymbol') || D.cellMeta(gc, 'opaqueSource') ||
              D.cellMeta(gc, 'hasAccessor') || (gc.symbolGetters && Object.keys(gc.symbolGetters).length > 0)));
            if (!gcBad) {
              const ownG = D.cellMapGet(gc, 'symbols', instr.propName);
              if (ownG !== undefined) return ownG;
              const userFn = lookupUserBuiltinProto(ctx, state, 'Function', instr.propName, 'symbols', loc);
              if (userFn !== undefined) return userFn;
              if (instr.propName === 'species' && closedGlobalCtorInst === 'Array') {
                return D.opaque(obj.assumptionIds || [], 'GlobalArrayCtor', loc);
              }
              if (instr.propName === 'hasInstance') {
                return Object.freeze(Object.assign({}, D.opaque(obj.assumptionIds || [], 'Function', loc), { jsonOrProto: true }));
              }
              return D.concrete(undefined, undefined, loc);
            }
          }
        }
        const isJsonOrProtoSym = !!(obj.jsonOrProto && !(ctx && ctx._opaqueJsonOrProtoMutated));
        const symCleanForProp = instr.propName === 'toStringTag'
          ? !(ctx && ctx._opaqueToStringTagMutated)
          : !(ctx && ctx._opaqueMetaMutated);
        if ((obj.jsonDecoded || isJsonOrProtoSym) && symCleanForProp &&
            instr.propName !== 'any' &&
            (!obj.typeName || obj.typeName === 'Object' || obj.typeName === 'Array' ||
             obj.typeName === 'String' || obj.typeName === 'Number' || obj.typeName === 'Boolean' ||
             (isJsonOrProtoSym && obj.typeName === 'Function'))) {
          const candTypes = obj.typeName === 'Array' ? ['Array']
            : obj.typeName === 'String' ? ['String']
            : obj.typeName === 'Number' ? ['Number']
            : obj.typeName === 'Boolean' ? ['Boolean']
            : obj.typeName === 'Function' ? ['Function']
            : (obj.typeName === 'Object' || obj.objectOrNull)
              ? (isJsonOrProtoSym
                  ? (obj.notArray ? ['Object', 'Function'] : ['Object', 'Array', 'Function'])
                  : (obj.notArray ? ['Object'] : ['Object', 'Array']))
              : (isJsonOrProtoSym
                  ? (obj.notArray ? ['Object', 'Function', 'String', 'Number', 'Boolean'] : ['Object', 'Array', 'Function', 'String', 'Number', 'Boolean'])
                  : (obj.notArray ? ['Object', 'String', 'Number', 'Boolean'] : ['Object', 'Array', 'String', 'Number', 'Boolean']));
          let bailed = false;
          const results = [];
          for (let ci = 0; ci < candTypes.length; ci++) {
            const jt = candTypes[ci];
            if (builtinProtoHasUnknownSymbol(state, jt)) { bailed = true; break; }
            if (jt === 'Function' && isJsonOrProtoSym && state.heap) {
              const gNames = ['Object', 'Array', 'Function', 'String', 'Number', 'Boolean'];
              for (let gi = 0; gi < gNames.length; gi++) {
                const gc = D.overlayGet(state.heap, 'dom:global:' + gNames[gi]);
                if (!gc) continue;
                if (D.cellMeta(gc, 'anySymbol') || D.cellMeta(gc, 'opaqueSource') ||
                    D.cellMeta(gc, 'hasAccessor') || (gc.symbolGetters && Object.keys(gc.symbolGetters).length > 0)) {
                  bailed = true;
                  break;
                }
                const gSym = D.cellMapGet(gc, 'symbols', instr.propName);
                if (gSym !== undefined) results.push(gSym);
              }
              if (bailed) break;
            }
            const userDef = lookupUserBuiltinProto(ctx, state, jt, instr.propName, 'symbols', loc);
            if (userDef !== undefined) {
              results.push(userDef);
              continue;
            }
            if (instr.propName === 'iterator' && (jt === 'Array' || jt === 'String')) {
              results.push(D.boundMethod(jt, DEFAULT_ITERATOR_METHOD, loc, obj.labels, obj.assumptionIds));
            } else if (instr.propName === 'unscopables' && jt === 'Array') {
              const unscopExtra = (!(ctx && (ctx._opaqueMetaMutated || ctx._opaqueJsonOrProtoMutated)))
                ? { notArray: true, jsonOrProto: true }
                : { notArray: true };
              results.push(Object.freeze(Object.assign({}, D.opaque(obj.assumptionIds || [], 'Object', loc), unscopExtra)));
            } else if (instr.propName === 'hasInstance' && jt === 'Function') {
              results.push(Object.freeze(Object.assign({}, D.opaque(obj.assumptionIds || [], 'Function', loc), { jsonOrProto: true })));
            } else if (instr.propName === 'species' && jt === 'Function') {
              results.push(D.opaque(obj.assumptionIds || [], 'GlobalArrayCtor', loc));
              results.push(D.concrete(undefined, undefined, loc));
            } else {
              results.push(D.concrete(undefined, undefined, loc));
            }
          }
          if (!bailed && results.length > 0) {
            return D.joinMany(results, ctx.typeDB);
          }
        }
        return D.opaque(obj.assumptionIds || [], null, loc, obj.labels);
      }
      const primType = primitiveTypeOfValue(obj);
      if (primType) {
        const userDef = lookupUserBuiltinProto(ctx, state, primType, instr.propName, 'symbols', loc);
        if (userDef !== undefined) return userDef;
        if (instr.propName === 'iterator' && primType === 'String') {
          return D.boundMethod('String', DEFAULT_ITERATOR_METHOD, loc, obj.labels, obj.assumptionIds);
        }
      }
      return D.concrete(undefined, undefined, loc);
    }
    if (obj.kind === D.V.KEY_LIST) {
      if (instr.propName === 'length') {
        return D.concrete(obj.keys.length, 'number', loc);
      }
      const idx = Number(instr.propName);
      if (Number.isInteger(idx) && idx >= 0 && idx < obj.keys.length && String(idx) === instr.propName) {
        return D.concrete(obj.keys[idx], 'string', loc);
      }
      return D.concrete(undefined, undefined, loc);
    }
    if (obj.kind === D.V.BOUND_METHOD) {
      const db = ctx.typeDB;
      const ownBound = domCellRead(state, boundMethodCellKey(obj), instr.propName);
      if (ownBound) return ownBound;
      const userFn = lookupUserBuiltinProto(ctx, state, 'Function', instr.propName, undefined, loc);
      if (userFn !== undefined) return userFn;
      if (db && TDB.lookupMethod(db, 'Function', instr.propName)) {
        return D.boundMethod('Function', instr.propName, loc);
      }
      return functionMemberFallback(ctx, obj, instr.propName, loc);
    }
    if (obj.kind === D.V.OBJECT) {
      if (!instr.propKind && typeof instr.propName === 'string' &&
          obj.refinedProps && hasOwn(obj.refinedProps, instr.propName) &&
          GEN.refinementLive(ctx, obj.refinedProps)) {
        return obj.refinedProps[instr.propName];
      }
      const cell = (!instr.propKind && typeof instr.propName === 'string')
        ? D.overlayGetField(state.heap, obj.objId, instr.propName)
        : D.overlayGet(state.heap, obj.objId);
      if (cell && !instr.propKind && typeof instr.propName === 'string' &&
          (cell.kind === 'Array' || cell.kind === 'Arguments' || cell.kind === 'TypedArray') &&
          /^\d+$/.test(instr.propName)) {
        D.overlayGetField(state.heap, obj.objId, 'length');
      }
      if (instr.propName === '__proto__' && (!cell || !hasOwn(cell.fields, '__proto__'))) {
        if (obj.objId === 'builtin:Object.prototype') {
          return D.concrete(null, 'null', loc);
        }
        const protos = cell ? D.cellProtos(cell) : [];
        // §10.1.1 OrdinaryGetPrototypeOf over an unknown/opaque [[Prototype]]:
        // a non-ObjectRef prototype (closure, `Object`, opaque) is kept in
        // `meta.protoOpaque`; without it the prototype is unbounded.
        const unknownProtoVal = () => {
          const po = D.cellMeta(cell, 'protoOpaque');
          if (po && po.kind !== D.V.BOTTOM) return D.withProtoPath(po, ['__proto__']);
          return D.opaque([], null, loc);
        };
        const withOwnDefinedProtoCw = (acc) => {
          if (cell && D.cellMeta(cell, 'definedOwnProto')) {
            const ownCw = D.cellMeta(cell, 'computedWrite');
            if (ownCw && ownCw.kind !== D.V.BOTTOM &&
                cwKeyCouldMatchProp(D.cellMeta(cell, 'computedWriteKey'), '__proto__')) {
              return acc ? D.join(acc, ownCw, ctx.typeDB) : ownCw;
            }
          }
          return acc;
        };
        if (protos.length > 0) {
          let pAcc = null;
          for (let pi = 0; pi < protos.length; pi++) {
            const pid = protos[pi];
            if (pid === null) {
              const pVal = D.concrete(null, 'null', loc);
              pAcc = pAcc ? D.join(pAcc, pVal, ctx.typeDB) : pVal;
              continue;
            }
            // ECMA-262 §10.1.8.1 + §B.2.2.1.1: an own `'__proto__'` data
            // property on any prototype in `[[Prototype]]` shadows the
            // inherited `Object.prototype.__proto__` getter.
            const pHit = lookupInProtoChain(state, [pid], '__proto__', 'fields', ctx, loc);
            if (pHit.found && pHit.value && pHit.value.kind !== D.V.BOTTOM) {
              pAcc = pAcc ? D.join(pAcc, pHit.value, ctx.typeDB) : pHit.value;
            }
            if (!pHit.found || pHit.anyMissedBuiltin) {
              const pVal = D.withProtoPath(D.objectRef(pid, protoRefTypeName(state, pid), loc), ['__proto__']);
              pAcc = pAcc ? D.join(pAcc, pVal, ctx.typeDB) : pVal;
            }
          }
          if (cell.protoUnknown) {
            const defP = D.withProtoPath(D.objectRef('builtin:Object.prototype', 'Object', loc), ['__proto__']);
            pAcc = pAcc ? D.join(pAcc, defP, ctx.typeDB) : defP;
            pAcc = D.join(pAcc, unknownProtoVal(), ctx.typeDB);
          }
          return withOwnDefinedProtoCw(pAcc);
        }
        if (cell && cell.protoUnknown) {
          const defP = D.withProtoPath(D.objectRef('builtin:Object.prototype', 'Object', loc), ['__proto__']);
          return withOwnDefinedProtoCw(D.join(defP, unknownProtoVal(), ctx.typeDB));
        }
        if (typeof obj.objId === 'string' && obj.objId.startsWith('builtin:')) {
          const bp = intrinsicDefaultParentId(ctx.typeDB, obj.objId);
          if (bp === null) return withOwnDefinedProtoCw(D.concrete(null, 'null', loc));
          if (typeof bp === 'string') {
            return withOwnDefinedProtoCw(D.withProtoPath(D.objectRef(bp, bp === 'builtin:Function.prototype' ? 'Function' : 'Object', loc), ['__proto__']));
          }
          return withOwnDefinedProtoCw(D.withProtoPath(D.objectRef('builtin:Object.prototype', 'Object', loc), ['__proto__']));
        }
        if (cell) {
          return withOwnDefinedProtoCw(D.withProtoPath(D.objectRef('builtin:Object.prototype', 'Object', loc), ['__proto__']));
        }
      }
      // A member added to a class's prototype object after the class was
      // declared overrides the class-body method copied onto instances.
      const protoCells = classPrototypeCells(state, cell);
      if (protoCells.length > 0 && !(cell.fields && cell.fields[instr.propName] !== undefined &&
          !(cell.nonEnum && cell.nonEnum.has(instr.propName)))) {
        for (let pi = 0; pi < protoCells.length; pi++) {
          const pf = protoCells[pi].fields;
          if (pf && pf[instr.propName] !== undefined) return pf[instr.propName];
        }
      }
      const propAbsentOwn = !!(cell && cell.absentOwn && cell.absentOwn.has(instr.propName));
      const lookupAfterOwn = (skipOwnNumericSummary, skipAnyForProto) => {
        // `C.prototype` of a class, and class-body members read through it.
        if (cell && cell.kind === 'Class' && instr.propName === 'prototype') {
          return D.objectRef(obj.objId + CLASS_PROTO_SUFFIX, 'Object', loc);
        }
        const viaClassBody = classBodyMember(state, obj.objId, instr.propName, 'protoFields');
        if (viaClassBody !== undefined) return viaClassBody;
        const isNumericPropName = /^\d+$/.test(instr.propName);
        const anyVal = D.cellMeta(cell, 'any');
        // ECMA-262 §10.1.8.1 (OrdinaryGet) + §10.4.5.4 (TypedArray.[[Get]]):
        // Own array/TypedArray numeric elements are consulted BEFORE `[[Prototype]]`.
        // In-bounds dense elements shadow `Object.prototype` completely; TypedArray
        // canonical numeric indices NEVER delegate to `[[Prototype]]`; potentially
        // out-of-bounds plain Array indices join own elements with prototype lookup.
        if (!skipAnyForProto && !propAbsentOwn && cell &&
            (cell.kind === 'Array' || cell.kind === 'Arguments' || cell.kind === 'TypedArray') &&
            isNumericPropName && (!skipOwnNumericSummary || !!D.cellMeta(cell, 'widened'))) {
          let taAny = anyVal;
          if (cell.kind === 'TypedArray' &&
              cell.fields && cell.fields.buffer && cell.fields.buffer.kind === D.V.OBJECT && cell.fields.buffer.objId) {
            const bc = D.overlayGet(state.heap, cell.fields.buffer.objId);
            const bAny = bc && bc.kind === 'ArrayBuffer' ? D.cellMeta(bc, 'any') : null;
            if (bAny) taAny = taAny ? D.join(taAny, bAny) : bAny;
          }
          if (taAny) {
            const numIdx = Number(instr.propName);
            const lenV = cell.fields ? cell.fields.length : null;
            const definitelyInBounds = !D.cellMeta(cell, 'hasDeletedProp') &&
              !D.cellMeta(cell, 'hasHoles') && (
                (!!instr.keyInBounds && cell.kind === 'Array') ||
                !!(lenV && (
                  (lenV.kind === D.V.CONCRETE && typeof lenV.value === 'number' && numIdx < lenV.value) ||
                  (lenV.kind === D.V.INTERVAL && typeof lenV.lo === 'number' && numIdx < lenV.lo)
                ))
              );
            if (definitelyInBounds) return taAny;
            if (cell.kind === 'TypedArray') return D.join(taAny, D.concrete(undefined, undefined, loc));
            const protoFb = lookupAfterOwn(true, true);
            return protoFb && protoFb.kind !== D.V.BOTTOM
              ? D.join(taAny, protoFb, ctx.typeDB)
              : D.join(taAny, D.concrete(undefined, undefined, loc));
          }
        }
        // ECMA-262 §10.4.5.4: numeric index reads on a TypedArray never walk `[[Prototype]]`.
        const skipProtoForTypedArray = !!(cell && cell.kind === 'TypedArray' && isNumericPropName);
        // Walk live `cell.proto` / `cell.protos` prototype DAG (`Object.create(p)`,
        // `new UserCtor()`, `Object.setPrototypeOf(o, p)`) before built-in prototype methods.
        // `builtin:Object.prototype` has `proto: null` (top of the prototype chain),
        // yet its own built-in `Object.prototype.*` methods still resolve via TypeDB.
        let endsAtNullProto = !!(cell && cell.nullProto && !cell.protoUnknown && obj.objId !== 'builtin:Object.prototype');
        const fieldProtos = cell ? D.cellProtos(cell) : [];
        let protoFoundVal = null;
        if (cell && !skipProtoForTypedArray && !endsAtNullProto && fieldProtos.length > 0) {
          const protoHit = lookupInProtoChain(state, fieldProtos, instr.propName, 'fields', ctx, loc);
          if (protoHit.found) {
            if (!protoHit.anyMissedBuiltin && !cell.protoUnknown) {
              let combined = protoHit.value;
              if (!propAbsentOwn) {
                const ownCw = D.cellMeta(cell, 'computedWrite');
                if (ownCw && ownCw.kind !== D.V.BOTTOM &&
                    typeof instr.propName === 'string' && instr.propName.length > 0) {
                  const cwKey = D.cellMeta(cell, 'computedWriteKey');
                  const omitVal = !D.cellMeta(cell, 'protoOpaque') ? D.cellMeta(cell, 'restOmit') : null;
                  if (cwKeyCouldMatchProp(cwKey, instr.propName) &&
                      !(omitVal && omitVal.kind === D.V.CONCRETE && typeof omitVal.value === 'string' &&
                        omitVal.value.indexOf('\0' + instr.propName + '\0') !== -1)) {
                    combined = D.join(combined, ownCw, ctx.typeDB);
                  }
                }
                const ownOs = D.cellMeta(cell, 'opaqueSource');
                if (ownOs && typeof instr.propName === 'string' && instr.propName.length > 0) {
                  const osVal = propLookupForVariant(ctx, state, ownOs, instr, loc);
                  if (osVal && osVal.kind !== D.V.BOTTOM) {
                    const tos = (ownOs._via && ownOs._via.length > 0) ? attachViaIfFlowCarrier(osVal, ownOs._via) : osVal;
                    combined = D.join(combined, tos, ctx.typeDB);
                  }
                }
              }
              return combined;
            }
            protoFoundVal = protoHit.value;
          }
          if (protoHit.endsAtNull && !cell.protoUnknown && obj.objId !== 'builtin:Object.prototype') endsAtNullProto = true;
        }
        const finishAfterCustomProto = () => {
        // The built-in type whose prototype this object inherits from.
        const db = ctx.typeDB;
        const isClassCell = !!(cell && cell.kind === 'Class');
        const builtinType = isClassCell ? 'Function'
          : ((cell && cell.builtinBase) ? cell.builtinBase
            : (((cell && cell.kind === 'Array') || obj.typeName === 'Array') ? 'Array'
              : ((obj.typeName && dbType(db, obj.typeName)) ? obj.typeName
                : ((cell && cell.kind && cell.kind !== 'object' && dbType(db, cell.kind)) ? cell.kind : 'Object'))));
        if (!skipProtoForTypedArray && !endsAtNullProto) {
          const userDef = lookupUserBuiltinProto(ctx, state, builtinType, instr.propName, undefined, loc);
          if (userDef !== undefined) {
            // Preserve own `computedWrite` / `opaqueSource` alongside inherited
            // `Object.prototype` properties per ECMA-262 §10.1.8.1 (an own write
            // may shadow the polluted prototype property).
            let combined = userDef;
            if (!propAbsentOwn && cell) {
              const ownCw = D.cellMeta(cell, 'computedWrite');
              if (ownCw && ownCw.kind !== D.V.BOTTOM &&
                  typeof instr.propName === 'string' && instr.propName.length > 0) {
                const cwKey = D.cellMeta(cell, 'computedWriteKey');
                const omitVal = !D.cellMeta(cell, 'protoOpaque') ? D.cellMeta(cell, 'restOmit') : null;
                if (cwKeyCouldMatchProp(cwKey, instr.propName) &&
                    !(omitVal && omitVal.kind === D.V.CONCRETE && typeof omitVal.value === 'string' &&
                      omitVal.value.indexOf('\0' + instr.propName + '\0') !== -1)) {
                  combined = D.join(combined, ownCw, db);
                }
              }
              const ownOs = D.cellMeta(cell, 'opaqueSource');
              if (ownOs && typeof instr.propName === 'string' && instr.propName.length > 0) {
                const osVal = propLookupForVariant(ctx, state, ownOs, instr, loc);
                if (osVal && osVal.kind !== D.V.BOTTOM) {
                  const tos = (ownOs._via && ownOs._via.length > 0) ? attachViaIfFlowCarrier(osVal, ownOs._via) : osVal;
                  combined = D.join(combined, tos, db);
                }
              }
            }
            return combined;
          }
        }
        // Static members a class inherits from a built-in parent
        // (`class Q extends Array {}; Q.from(x)`, `class P extends Promise {}; P.resolve(v)`).
        if (isClassCell) {
          const seenCls = new Set([obj.objId]);
          let parent = D.cellMeta(cell, 'parent') || null;
          while (parent && parent.kind === D.V.OBJECT && parent.objId && !seenCls.has(parent.objId)) {
            seenCls.add(parent.objId);
            const pc = D.overlayGet(state.heap, parent.objId);
            parent = D.cellMeta(pc, 'parent') || null;
          }
          if (parent && parent.kind !== D.V.OBJECT && parent.kind !== D.V.BOTTOM &&
              TDB.builtinNameOf(db, parent)) {
            const inherited = propLookupForVariant(ctx, state, parent, instr, loc);
            if (inherited && !inherited.unknownMemberOf &&
                !(inherited.kind === D.V.CONCRETE && inherited.value === undefined)) {
              return inherited;
            }
          }
        }
        // If the heap object carries a known non-plain TypeDB type
        // (e.g. a host instance subclass), consult the TypeDB before
        // falling back to `undefined`.
        if (db && obj.typeName && obj.typeName !== 'Object' && obj.typeName !== 'Array' &&
            !(obj.objId === 'builtin:String.prototype' && instr.propName === 'length') &&
            !(obj.objId === 'builtin:Function.prototype' && (instr.propName === 'length' || instr.propName === 'name')) &&
            dbType(db, obj.typeName)) {
          const desc = TDB.lookupProp(db, obj.typeName, instr.propName);
          if (desc) {
            return propLookupForVariant(ctx, state,
              D.opaque(obj.assumptionIds || [], obj.typeName, loc, obj.labels), instr, loc);
          }
          const mdesc = TDB.lookupMethod(db, obj.typeName, instr.propName);
          if (mdesc) {
            return D.boundMethod(obj.typeName, instr.propName, loc, obj.labels, obj.assumptionIds);
          }
        }
        if (!propAbsentOwn && cell && D.cellMeta(cell, 'urlParamsBacked') &&
            typeof instr.propName === 'string' && instr.propName.length > 0 &&
            instr.propName !== '__proto__') {
          const paramName = instr.propName;
          const chainIds = obj.assumptionIds ? obj.assumptionIds.slice() : [];
          const assumption = ctx.assumptions.raise(
            REASONS.ATTACKER_INPUT,
            'Object.fromEntries(URLSearchParams).' + paramName + ' reads attacker-controlled query parameter',
            loc,
            { affects: paramName, chain: chainIds.length > 0 ? chainIds : undefined }
          );
          chainIds.push(assumption.id);
          recordSourceDelivery(ctx, 'url', 'location-search', assumption.id, paramName);
          const sym = allocSourceSym(
            ctx, 'url', loc, 'URLSearchParams.get:' + paramName, 'String', 'page',
            { delivery: 'location-search', queryParam: paramName, typeName: 'URLSearchParams', prop: 'get' }
          );
          return D.withFormula(D.opaque(chainIds, 'String', loc, ['url']), sym);
        }
        const opaqueSrc = !propAbsentOwn ? D.cellMeta(cell, 'opaqueSource') : null;
        if (opaqueSrc && typeof instr.propName === 'string' && instr.propName.length > 0) {
          const omitVal = !D.cellMeta(cell, 'protoOpaque') ? D.cellMeta(cell, 'restOmit') : null;
          if (omitVal && omitVal.kind === D.V.CONCRETE && typeof omitVal.value === 'string' &&
              omitVal.value.indexOf('\0' + instr.propName + '\0') !== -1) {
            return D.concrete(undefined, undefined, loc);
          }
          // Unwrap opaqueSource chains iteratively with a visited objId set so
          // loop-merged `{ ...o }` self-cycles never recurse infinitely.
          const seenOpaque = new Set([obj.objId]);
          const opStack = D.disjunctVariants(opaqueSrc).slice().reverse();
          let opJoined = null;
          while (opStack.length > 0) {
            const curSrc = opStack.pop();
            if (!curSrc || curSrc.kind === D.V.BOTTOM) continue;
            if (curSrc.kind === D.V.OBJECT && curSrc.objId) {
              if (seenOpaque.has(curSrc.objId)) continue;
              seenOpaque.add(curSrc.objId);
              const sc = D.overlayGet(state.heap, curSrc.objId);
              const nextOs = D.cellMeta(sc, 'opaqueSource');
              if (nextOs && (!sc || !sc.fields || !hasOwn(sc.fields, instr.propName))) {
                const nv = D.disjunctVariants(nextOs);
                for (let ni = nv.length - 1; ni >= 0; ni--) opStack.push(nv[ni]);
                continue;
              }
            }
            const v = propLookupForVariant(ctx, state, curSrc, instr, loc);
            if (v && v.kind !== D.V.BOTTOM) {
              const tv = (curSrc._via && curSrc._via.length > 0) ? attachViaIfFlowCarrier(v, curSrc._via) : v;
              opJoined = opJoined ? D.join(opJoined, tv) : tv;
            }
          }
          return opJoined || D.opaque(obj.assumptionIds || [], null, loc, obj.labels);
        }
        // Standard prototype method lookup via TypeDB (`Object.prototype.*`,
        // `Array.prototype.*` inheriting from `Object` via `extends`), skipped
        // for null-prototype objects (`Object.create(null)`).
        if (!endsAtNullProto && db) {
          const isArr = !!((cell && cell.kind === 'Array') || obj.typeName === 'Array');
          if (isArr && TDB.lookupMethod(db, 'Array', instr.propName)) {
            const owner = (dbType(db, 'Array') && dbType(db, 'Array').methods &&
              hasOwn(dbType(db, 'Array').methods, instr.propName)) ? 'Array' : 'Object';
            return D.boundMethod(owner, instr.propName, loc, obj.labels, obj.assumptionIds);
          }
          if (TDB.lookupMethod(db, 'Object', instr.propName)) {
            return D.boundMethod('Object', instr.propName, loc, obj.labels, obj.assumptionIds);
          }
          // Members of the built-in base the object inherits from
          // (`class Q extends Array`, class constructors → Function).
          if (builtinType !== 'Object' && builtinType !== 'Array' && builtinType !== obj.typeName &&
              !(obj.objId === 'builtin:String.prototype' && instr.propName === 'length') &&
              !(obj.objId === 'builtin:Function.prototype' && (instr.propName === 'length' || instr.propName === 'name'))) {
            const bdesc = TDB.lookupProp(db, builtinType, instr.propName);
            if (bdesc) {
              return D.opaque(obj.assumptionIds || [], bdesc.readType || null, loc, obj.labels);
            }
            if (TDB.lookupMethod(db, builtinType, instr.propName)) {
              return D.boundMethod(builtinType, instr.propName, loc, obj.labels, obj.assumptionIds);
            }
          }
        }
        let absentOwnFallback = null;
        if (!endsAtNullProto && instr.propName === 'constructor') {
          if (obj.objId === 'builtin:Generator.prototype') {
            return D.objectRef('builtin:GeneratorFunction.prototype', 'GeneratorFunction', loc);
          }
          if (obj.objId === 'builtin:AsyncGenerator.prototype') {
            return D.objectRef('builtin:AsyncGeneratorFunction.prototype', 'AsyncGeneratorFunction', loc);
          }
          const selfBuiltinProto = typeof obj.objId === 'string'
            ? /^builtin:([^.]+)\.prototype$/.exec(obj.objId) : null;
          // Instance of a user class: the class object itself.
          if (cell && Array.isArray(cell.classChain) && cell.classChain.length > 0) {
            const clsId = cell.classChain[cell.classChain.length - 1];
            const clsCell = D.overlayGet(state.heap, clsId);
            absentOwnFallback = D.objectRef(clsId, 'class:' + ((clsCell && clsCell.typeName) || 'anon'), loc);
          } else if (selfBuiltinProto) {
            const selfCtor = builtinCtorValue(ctx, selfBuiltinProto[1], loc);
            if (selfCtor) absentOwnFallback = D.withProtoPath(selfCtor, ['constructor']);
          }
          if (!absentOwnFallback) {
            // Walk the explicit prototype chain per ECMA-262 §10.1.8 + §10.2.5:
            // only a user constructor's `:proto` object (which carries an
            // implicit own `constructor`) or an unknown/opaque prototype yields
            // an untracked constructor; plain objects (`{}`, `Object.create(p)`)
            // inherit the `constructor` of the built-in prototype(s) they reach.
            let hasUserCtorProto = false;
            const reachedBuiltinTypes = new Set();
            const opaqueProtoCtors = [];
            let mayReachDefault = !cell || (D.cellProtoIds(cell).length === 0 && !cell.protoUnknown);
            let mayReachNull = false;
            if (cell) {
              if (cell.protoUnknown) {
                const cpo = D.cellMeta(cell, 'protoOpaque');
                if (cpo && cpo.kind !== D.V.BOTTOM) {
                  const poCtor = propLookupForVariant(ctx, state, cpo, instr, loc);
                  if (poCtor && poCtor.kind !== D.V.BOTTOM) opaqueProtoCtors.push(poCtor);
                } else {
                  hasUserCtorProto = true;
                }
              }
              if (!hasUserCtorProto) {
                const pSeen = new Set([obj.objId]);
                const rawProtos = D.cellProtos(cell);
                const pQueue = [];
                for (let pi = 0; pi < rawProtos.length; pi++) {
                  if (rawProtos[pi] === null) mayReachNull = true;
                  else if (typeof rawProtos[pi] === 'string') pQueue.push(rawProtos[pi]);
                }
                for (let pi = 0; pi < pQueue.length; pi++) {
                  const pid = pQueue[pi];
                  if (pSeen.has(pid)) continue;
                  pSeen.add(pid);
                  if (pid.startsWith('builtin:')) {
                    const m = /^builtin:([^.]+)\.prototype$/.exec(pid);
                    if (m) reachedBuiltinTypes.add(m[1]);
                    else hasUserCtorProto = true;
                    continue;
                  }
                  if (pid.endsWith(':proto')) { hasUserCtorProto = true; break; }
                  const pc = state.heap ? D.overlayGet(state.heap, pid) : null;
                  if (!pc) {
                    hasUserCtorProto = true; break;
                  }
                  if (pc.fields && hasOwn(pc.fields, 'constructor') &&
                      !(pc.maybeAbsentFields && pc.maybeAbsentFields.has('constructor'))) {
                    // ECMA-262 §10.1.8.1: a definite own `constructor` on `pc`
                    // was already returned by `lookupInProtoChain` and stops
                    // further delegation along this prototype branch.
                    continue;
                  }
                  // On Array/TypedArray/Arguments cells, `meta.any` tracks only
                  // numeric index elements, never string property `"constructor"`.
                  const isArrLikeProto = pc.kind === 'Array' || pc.kind === 'TypedArray' || pc.kind === 'Arguments';
                  if (D.cellMeta(pc, 'opaqueSource') || (!isArrLikeProto && D.cellMeta(pc, 'any'))) {
                    hasUserCtorProto = true; break;
                  }
                  if (Array.isArray(pc.classChain) && pc.classChain.length > 0) {
                    const clsId = pc.classChain[pc.classChain.length - 1];
                    const clsCell = D.overlayGet(state.heap, clsId);
                    opaqueProtoCtors.push(
                      D.objectRef(clsId, 'class:' + ((clsCell && clsCell.typeName) || 'anon'), loc)
                    );
                    continue;
                  }
                  if (pc.protoUnknown) {
                    const pcpo = D.cellMeta(pc, 'protoOpaque');
                    if (pcpo && pcpo.kind !== D.V.BOTTOM) {
                      const poCtor = propLookupForVariant(ctx, state, pcpo, instr, loc);
                      if (poCtor && poCtor.kind !== D.V.BOTTOM) opaqueProtoCtors.push(poCtor);
                    } else {
                      hasUserCtorProto = true; break;
                    }
                  }
                  const nextRaw = D.cellProtos(pc);
                  if (nextRaw.length === 0) {
                    if (pc.nullProto) {
                      mayReachNull = true;
                    } else if (!pc.protoUnknown) {
                      // ECMA-262 §10.1.8.1: a prototype cell without explicit
                      // `protos` delegates to its own intrinsic prototype (e.g.
                      // `Array.prototype` for an Array cell), not the receiver's.
                      const pcBuiltin = (pc.kind === 'Class' || pc.kind === 'Function') ? 'Function'
                        : (pc.builtinBase ? pc.builtinBase
                          : (pc.kind === 'Array' ? 'Array'
                            : ((pc.kind && pc.kind !== 'object' && db && dbType(db, pc.kind)) ? pc.kind : 'Object')));
                      reachedBuiltinTypes.add(pcBuiltin);
                    }
                  } else {
                    for (let npi = 0; npi < nextRaw.length; npi++) {
                      const np = nextRaw[npi];
                      if (np === null) mayReachNull = true;
                      else if (typeof np === 'string' && !pSeen.has(np)) pQueue.push(np);
                    }
                  }
                }
              }
            }
            if (hasUserCtorProto) {
              absentOwnFallback = unknownBuiltinMember(obj, builtinType, instr.propName, loc);
            } else {
              if (mayReachDefault || (reachedBuiltinTypes.size === 0 && opaqueProtoCtors.length === 0 && !mayReachNull)) {
                reachedBuiltinTypes.add(builtinType);
              }
              const ctorParts = opaqueProtoCtors.slice();
              for (const bt of reachedBuiltinTypes) {
                const cv = builtinCtorValue(ctx, bt, loc);
                if (cv) ctorParts.push(D.withProtoPath(cv, ['constructor']));
                else ctorParts.push(unknownBuiltinMember(obj, bt, instr.propName, loc));
                const bp = state && state.heap ? D.overlayGet(state.heap, builtinProtoId(bt)) : null;
                const bpCw = bp ? D.cellMeta(bp, 'computedWrite') : null;
                if (bpCw && bpCw.kind !== D.V.BOTTOM &&
                    cwKeyCouldMatchProp(D.cellMeta(bp, 'computedWriteKey'), 'constructor')) {
                  ctorParts.push(tagProtoPollutionRead(ctx, bpCw, builtinProtoId(bt), 'constructor', loc));
                }
              }
              if (mayReachNull) ctorParts.push(D.concrete(undefined, undefined, loc));
              absentOwnFallback = ctorParts.length > 0
                ? D.joinMany(ctorParts, db)
                : unknownBuiltinMember(obj, builtinType, instr.propName, loc);
            }
          }
        }
        // ECMA-262 §23.1.3 / §22.1.3 / §20.2.3: intrinsic own data properties on
        // `%Array.prototype%` (an Array exotic object with own non-configurable
        // `length: 0`, §10.4.2.4), `%String.prototype%` (a String exotic object
        // with non-writable, non-configurable `length: 0`), and
        // `%Function.prototype%` (built-in function with configurable `length: 0`,
        // `name: ""`).
        if (obj.objId === 'builtin:String.prototype' && instr.propName === 'length') {
          return D.concrete(0, 'number', loc);
        }
        if (obj.objId === 'builtin:Array.prototype' && instr.propName === 'length') {
          const cwLen = (!propAbsentOwn && cell) ? D.cellMeta(cell, 'computedWrite') : null;
          const cwMayHitLen = !!(cwLen && cwLen.kind !== D.V.BOTTOM &&
            cwKeyCouldMatchProp(D.cellMeta(cell, 'computedWriteKey'), 'length'));
          const hasMutatedElems = !!(cwMayHitLen || (cell && (
            D.cellMeta(cell, 'any') || D.cellMeta(cell, 'widened') ||
            (cell.fields && Object.keys(cell.fields).some(k => /^\d+$/.test(k)))
          )));
          return hasMutatedElems
            ? D.interval(0, 0xFFFFFFFF, loc, cwMayHitLen ? cwLen.labels : undefined, true)
            : D.concrete(0, 'number', loc);
        }
        if (obj.objId === 'builtin:Function.prototype' && !propAbsentOwn) {
          const hasDel = !!(cell && D.cellMeta(cell, 'hasDeletedProp'));
          if (instr.propName === 'length') {
            absentOwnFallback = hasDel
              ? D.join(D.concrete(0, 'number', loc), D.concrete(undefined, undefined, loc))
              : D.concrete(0, 'number', loc);
          } else if (instr.propName === 'name') {
            absentOwnFallback = hasDel
              ? D.join(D.concrete('', 'string', loc), D.concrete(undefined, undefined, loc))
              : D.concrete('', 'string', loc);
          }
        }
        const computedW = (!propAbsentOwn && cell) ? D.cellMeta(cell, 'computedWrite') : null;
        if (computedW && computedW.kind !== D.V.BOTTOM &&
            typeof instr.propName === 'string' && instr.propName.length > 0) {
          const cwKey = D.cellMeta(cell, 'computedWriteKey');
          const omitVal = !D.cellMeta(cell, 'protoOpaque') ? D.cellMeta(cell, 'restOmit') : null;
          if (cwKeyCouldMatchProp(cwKey, instr.propName) &&
              !(omitVal && omitVal.kind === D.V.CONCRETE && typeof omitVal.value === 'string' &&
                omitVal.value.indexOf('\0' + instr.propName + '\0') !== -1)) {
            let cwOut = D.join(computedW, absentOwnFallback || D.concrete(undefined, undefined, loc));
            if (obj.labels && obj.labels.size > 0 && instr.propName !== 'constructor') {
              cwOut = D.join(cwOut, D.opaque(obj.assumptionIds || [], null, loc, obj.labels));
            }
            return cwOut;
          }
        }
        // ECMA-262 §10.1.8: when no own `constructor` or matching computedWrite
        // exists on a heap cell, `.constructor` resolves strictly via its
        // `[[Prototype]]` chain (`absentOwnFallback`), even when the ObjectRef
        // itself carries taint labels (e.g. `new Array(taintedLen)` or recursive
        // summary materialization).
        if (absentOwnFallback) return absentOwnFallback;
        // Boxed primitive wrappers (`Object(prim)` / `new String/Number/Boolean`)
        // carry taint on the wrapper for their boxed primitive value, never on
        // arbitrary absent properties.
        if (cell && (cell.kind === 'String' || cell.kind === 'Number' || cell.kind === 'Boolean')) {
          if (!propAbsentOwn && cell.kind === 'String' && /^\d+$/.test(instr.propName)) {
            const bp = D.cellMeta(cell, 'primitiveValue');
            if (bp && bp.kind === D.V.CONCRETE && typeof bp.value === 'string') {
              const idx = Number(instr.propName);
              return idx < bp.value.length
                ? D.concrete(bp.value[idx], 'string', loc, bp.labels)
                : D.concrete(undefined, undefined, loc);
            }
            const anyStr = D.cellMeta(cell, 'any');
            if (anyStr && anyStr.kind !== D.V.BOTTOM) {
              return D.join(anyStr, D.concrete(undefined, undefined, loc));
            }
            if (bp && bp.kind !== D.V.BOTTOM) {
              return D.join(
                D.opaque(bp.assumptionIds || [], 'String', loc, bp.labels),
                D.concrete(undefined, undefined, loc)
              );
            }
          }
          return D.concrete(undefined, undefined, loc);
        }
        // An element index of an array / typed array. When the array's
        // length is exact, a missing index is a hole. When it is not (the
        // array was built in a loop, filtered by an undecidable predicate,
        // widened), the elements are only known as a set: any index may
        // hold any of them. When looking up the absent fallback of an
        // explicitly modelled own index on a non-widened array (e.g.
        // symbolic `split`), absence falls through to `undefined` rather
        // than smearing unrelated indices into this slot.
        if (!propAbsentOwn && cell && cell.builtinBase === 'String' && /^\d+$/.test(instr.propName)) {
          const bp = D.cellMeta(cell, 'primitiveValue');
          if (bp && bp.kind === D.V.CONCRETE && typeof bp.value === 'string') {
            const idx = Number(instr.propName);
            return idx < bp.value.length
              ? D.concrete(bp.value[idx], 'string', loc, bp.labels)
              : D.concrete(undefined, undefined, loc);
          }
          if (bp && bp.kind !== D.V.BOTTOM) {
            return D.join(
              D.opaque(bp.assumptionIds || [], 'String', loc, bp.labels),
              D.concrete(undefined, undefined, loc)
            );
          }
        }
        if (!propAbsentOwn && cell && (cell.kind === 'Array' || cell.kind === 'TypedArray') && /^\d+$/.test(instr.propName)) {
          const lenV = cell.fields ? cell.fields.length : null;
          const exactLen = !!(lenV && lenV.kind === D.V.CONCRETE && typeof lenV.value === 'number');
          const isWidened = !!D.cellMeta(cell, 'widened');
          if (cell.fields && (!exactLen || isWidened)) {
            let any = (!skipOwnNumericSummary || isWidened) ? (anyVal || null) : null;
            if (!skipOwnNumericSummary || isWidened) {
              for (const k in cell.fields) {
                if (/^\d+$/.test(k)) any = any ? D.join(any, cell.fields[k]) : cell.fields[k];
              }
            }
            if (any) {
              if (obj.labels && obj.labels.size > 0) any = D.withLabels(any, obj.labels);
              return D.join(any, D.concrete(undefined, undefined, loc));
            }
          }
          if (obj.labels && obj.labels.size > 0) {
            return D.opaque(obj.assumptionIds || [], null, loc, obj.labels);
          }
          return D.concrete(undefined, undefined, loc);
        }
        if (cell && cell.kind === 'Array' && !/^\d+$/.test(instr.propName) &&
            isClosedShapeCell(ctx, state, obj, cell, instr.propName)) {
          return D.concrete(undefined, undefined, loc);
        }
        if (obj.labels && obj.labels.size > 0) {
          return D.opaque(obj.assumptionIds || [], null, loc, obj.labels);
        }
        if (endsAtNullProto) return D.concrete(undefined, undefined, loc);
        // ECMA-262 §27.5.2 / §27.6.2: intrinsic `.prototype` links on
        // `%GeneratorFunction.prototype%` and `%AsyncGeneratorFunction.prototype%`
        // (and `%GeneratorPrototype%` / `%AsyncGeneratorPrototype%` methods).
        if (obj.objId === 'builtin:GeneratorFunction.prototype' && instr.propName === 'prototype') {
          return D.objectRef('builtin:Generator.prototype', 'Object', loc);
        }
        if (obj.objId === 'builtin:AsyncGeneratorFunction.prototype' && instr.propName === 'prototype') {
          return D.objectRef('builtin:AsyncGenerator.prototype', 'Object', loc);
        }
        if ((obj.objId === 'builtin:Generator.prototype' || obj.objId === 'builtin:AsyncGenerator.prototype') &&
            (instr.propName === 'next' || instr.propName === 'return' || instr.propName === 'throw')) {
          return D.boundMethod('Generator', instr.propName, loc, obj.labels, obj.assumptionIds);
        }
        // No cell at all: an object the engine never saw initialised
        // (an empty prototype object, a lazily created function cell).
        if (!cell) return D.concrete(undefined, undefined, loc);
        if (isClassCell || isClosedShapeCell(ctx, state, obj, cell, instr.propName)) {
          return D.concrete(undefined, undefined, loc);
        }
        // A built-in instance (Map, Date, Error, DOM object …) or an
        // object with a built-in base: the name has no model, which is
        // not the same as the property being absent.
        return unknownBuiltinMember(obj, builtinType, instr.propName, loc);
        };
        const afterCustom = finishAfterCustomProto();
        return protoFoundVal ? D.join(protoFoundVal, afterCustom, ctx.typeDB) : afterCustom;
      };
      if (!propAbsentOwn && cell && cell.fields && cell.fields[instr.propName] !== undefined) {
        let fv = cell.fields[instr.propName];
        if (cell.kind === 'TypedArray' && /^\d+$/.test(instr.propName) &&
            cell.fields.buffer && cell.fields.buffer.kind === D.V.OBJECT && cell.fields.buffer.objId) {
          const bc = D.overlayGet(state.heap, cell.fields.buffer.objId);
          if (bc && bc.kind === 'ArrayBuffer') {
            const bAny = D.cellMeta(bc, 'any');
            const bWriter = D.cellMeta(bc, 'writer');
            const exclusiveSelf = !!(bWriter && bWriter.kind === D.V.CONCRETE && bWriter.value === obj.objId);
            if (!exclusiveSelf && bAny && bAny.labels && bAny.labels.size > 0) {
              fv = D.join(fv, bAny);
            }
          }
        }
        if (cell.maybeAbsentFields && cell.maybeAbsentFields.has(instr.propName)) {
          if (instr.keyInBounds && cell.kind === 'Array' &&
              /^\d+$/.test(instr.propName) &&
              !D.cellMeta(cell, 'hasDeletedProp') && !D.cellMeta(cell, 'hasHoles')) {
            const anyV = D.cellMeta(cell, 'any');
            return anyV && anyV.kind !== D.V.BOTTOM ? D.join(fv, anyV, ctx.typeDB) : fv;
          }
          const fb = lookupAfterOwn(true);
          return fb && fb.kind !== D.V.BOTTOM ? D.join(fv, fb, ctx.typeDB) : fv;
        }
        return fv;
      }
      return lookupAfterOwn(false);
    }
    if (obj.kind === D.V.OPAQUE) {
      const db = ctx.typeDB;
      if (obj.typeName === 'Symbol' && instr.propName === 'description' &&
          obj.symbolName && obj.symbolName !== 'any') {
        const descStr = obj.symbolName.startsWith('for:')
          ? obj.symbolName.slice(4)
          : ('Symbol.' + obj.symbolName);
        let dv = D.withFormula(D.concrete(descStr, 'string', loc, obj.labels), SMT.mkConst(descStr));
        if (obj.assumptionIds && obj.assumptionIds.length > 0) dv = D.withAssumptionIds(dv, obj.assumptionIds);
        return dv;
      }
      if (obj.boundCall && obj.fnCell) {
        const fnHeapCell = D.overlayGet(state.heap, obj.fnCell);
        if (fnHeapCell && fnHeapCell.fields && fnHeapCell.fields[instr.propName] !== undefined) {
          return fnHeapCell.fields[instr.propName];
        }
        if (fnHeapCell) {
          const cw = D.cellMeta(fnHeapCell, 'computedWrite');
          if (cw && cw.kind !== D.V.BOTTOM && cwKeyCouldMatchProp(D.cellMeta(fnHeapCell, 'computedWriteKey'), instr.propName)) {
            const customP = lookupFnCellCustomProto(ctx, state, fnHeapCell, instr.propName, 'fields', loc);
            return D.join(cw, customP !== undefined ? customP : D.concrete(undefined, undefined, loc), db);
          }
          const customP = lookupFnCellCustomProto(ctx, state, fnHeapCell, instr.propName, 'fields', loc);
          if (customP !== undefined) return customP;
        }
      }
      // DOM state channel: a value analyzed code wrote through
      // this same access path wins over the opaque read. The
      // stored value carries its own labels and formula, so taint
      // and symbolic reasoning flow through the DOM unbroken.
      const tracked = domCellRead(state, obj.domCell, instr.propName);
      if (tracked) return tracked;
      if (!obj.domCell && ctx && ctx._builtinProtoTouched && db && obj.typeName) {
        const tdG = dbType(db, obj.typeName);
        if (tdG && typeof tdG.builtinName === 'string') {
          const gTracked = domCellRead(state, 'dom:global:' + tdG.builtinName, instr.propName);
          if (gTracked) return gTracked;
        }
      }
      const aliasGap = globalVarAliasGap(ctx, obj, instr.propName, loc, false);
      if (aliasGap) return D.opaque([aliasGap.id], null, loc, obj.labels);
      if (obj.refinedProps && hasOwn(obj.refinedProps, instr.propName) &&
          GEN.refinementLive(ctx, obj.refinedProps)) {
        return obj.refinedProps[instr.propName];
      }
      const viaDom = domStateFallbackRead(ctx, state, obj, instr.propName, loc);
      if (viaDom) return viaDom;
      const buildElemTypesValue = (chainIds, sym) => {
        if (!obj.elemTypes || obj.typeName !== 'Array') return null;
        const parts = obj.elemTypes.split('|');
        const nextJd = nextJsonDepthForRead(ctx, state, obj, !!instr.isOwnKey);
        const outVars = [];
        for (let pi = 0; pi < parts.length; pi++) {
          let v = D.opaque(chainIds, parts[pi], loc, obj.labels);
          if (obj.jsonDecoded && !(ctx && (ctx._opaqueMetaMutated || ctx._opaqueJsonPropMutated))) {
            v = Object.freeze(Object.assign({}, v, nextJd !== null ? { jsonDecoded: true, jsonDepth: nextJd } : { jsonDecoded: true }));
          } else if ((obj.jsonDecoded || obj.jsonOrProto) && !(ctx && ctx._opaqueJsonOrProtoMutated)) {
            v = Object.freeze(Object.assign({}, v, { jsonOrProto: true }));
          }
          if (sym && parts[pi] === 'String') v = D.withFormula(v, sym);
          outVars.push(v);
        }
        return outVars.length === 1 ? outVars[0] : D.disjunct(outVars, loc);
      };
      const opaqueOwnFallback = () => {
        const chainIds = obj.assumptionIds ? obj.assumptionIds.slice() : [];
        const isArrNumProp = obj.typeName === 'Array' && /^\d+$/.test(instr.propName);
        const canPropagateJsonOrProto = () => !!(
          (obj.jsonDecoded || obj.jsonOrProto) &&
          !(ctx && ctx._opaqueJsonOrProtoMutated) &&
          instr.propKind !== 'symbol' &&
          (!obj.typeName || obj.typeName === 'Object' || obj.typeName === 'Array' || obj.typeName === 'Function') &&
          protoCellStaysInJsonClosure(state, 'builtin:Object.prototype', false, true) &&
          protoCellStaysInJsonClosure(state, 'builtin:Array.prototype', false, true) &&
          protoCellStaysInJsonClosure(state, 'builtin:Function.prototype', false, true) &&
          (obj.typeName ? true : (
            protoCellStaysInJsonClosure(state, 'builtin:String.prototype', false, true) &&
            protoCellStaysInJsonClosure(state, 'builtin:Number.prototype', false, true) &&
            protoCellStaysInJsonClosure(state, 'builtin:Boolean.prototype', false, true)))
        );
        if (obj.formula && obj.formula.symName &&
            obj.labels && obj.labels.size > 0) {
          const parentName = obj.formula.symName;
          const scope = parentScopeFromSym(ctx, parentName);
          const childName = parentName + '.' + instr.propName;
          const childMeta = obj.jsonDecoded ? { jsonEncoded: true } : undefined;
          const childSym = allocChildSym(ctx, childName, parentName, instr.propName, scope, childMeta);
          if (isArrNumProp && obj.elemTypes) {
            const etv = buildElemTypesValue(chainIds, childSym);
            if (etv) return etv;
          }
          let v = D.opaque(chainIds, null, loc, obj.labels);
          if (obj.jsonDecoded && !(ctx && (ctx._opaqueMetaMutated || ctx._opaqueJsonPropMutated)) &&
              (instr.isOwnKey || !KNOWN_JSON_PROTO_PROPS.has(instr.propName))) {
            const nextJd = nextJsonDepthForRead(ctx, state, obj, !!instr.isOwnKey);
            v = Object.freeze(Object.assign({}, v, nextJd !== null ? { jsonDecoded: true, jsonDepth: nextJd } : { jsonDecoded: true }));
          } else if (canPropagateJsonOrProto()) {
            v = Object.freeze(Object.assign({}, v, { jsonOrProto: true }));
          }
          return D.withFormula(v, childSym);
        }
        if (isArrNumProp && obj.elemTypes) {
          const etv = buildElemTypesValue(chainIds, null);
          if (etv) return etv;
        }
        if (obj.formula) {
          const a = ctx.assumptions.raise(
            REASONS.UNSOLVABLE_MATH,
            'property `' + instr.propName + '` on ' +
            (obj.typeName || 'opaque') + ' not in TypeDB; ' +
            'receiver formula cannot be propagated',
            loc,
            { chain: chainIds.length > 0 ? chainIds : undefined }
          );
          chainIds.push(a.id);
        }
        if (isArrNumProp && obj.innerType) {
          return D.opaque(chainIds, obj.innerType, loc, obj.labels);
        }
        let out = D.opaque(chainIds, null, loc, obj.labels);
        if (obj.jsonDecoded && !(ctx && (ctx._opaqueMetaMutated || ctx._opaqueJsonPropMutated)) &&
            (instr.isOwnKey || !KNOWN_JSON_PROTO_PROPS.has(instr.propName))) {
          const nextJd = nextJsonDepthForRead(ctx, state, obj, !!instr.isOwnKey);
          out = Object.freeze(Object.assign({}, out, nextJd !== null ? { jsonDecoded: true, jsonDepth: nextJd } : { jsonDecoded: true }));
        } else if (canPropagateJsonOrProto()) {
          out = Object.freeze(Object.assign({}, out, { jsonOrProto: true }));
        }
        return out;
      };
      if (db && obj.typeName) {
        if (instr.propName === '__proto__') {
          const tdG = dbType(db, obj.typeName);
          const gCellKey = (tdG && typeof tdG.builtinName === 'string') ? ('dom:global:' + tdG.builtinName) : null;
          const gc = gCellKey && state && state.heap ? D.overlayGet(state.heap, gCellKey) : null;
          if (gc) {
            const gProtos = D.cellProtos(gc);
            const gPo = D.cellMeta(gc, 'protoOpaque');
            if (gProtos.length > 0 || gc.protoUnknown) {
              let gAcc = null;
              for (let gi = 0; gi < gProtos.length; gi++) {
                const pv = gProtos[gi] === null
                  ? D.concrete(null, 'null', loc)
                  : D.withProtoPath(D.objectRef(gProtos[gi], protoRefTypeName(state, gProtos[gi]), loc), ['__proto__']);
                gAcc = gAcc ? D.join(gAcc, pv, db) : pv;
              }
              if (gc.protoUnknown) {
                const unkP = (gPo && gPo.kind !== D.V.BOTTOM)
                  ? D.withProtoPath(gPo, ['__proto__'])
                  : D.opaque([], null, loc);
                gAcc = gAcc ? D.join(gAcc, unkP, db) : unkP;
              }
              return gAcc;
            }
          }
          const ctorParent = builtinCtorDefaultParent(db, obj.typeName);
          if (ctorParent) {
            const pVal = ctorParent.kind === 'opaque'
              ? D.opaque([], ctorParent.typeName, loc)
              : D.objectRef(ctorParent.objId, ctorParent.typeName, loc);
            return D.withProtoPath(pVal, ['__proto__']);
          }
        }
        if (instr.propName === 'prototype') {
          // `X.prototype` of a built-in constructor is a real heap object
          // analysed code can extend (`String.prototype.fmt = …`).
          const tdP = dbType(db, obj.typeName);
          if (tdP && tdP.noPrototype) {
            return D.concrete(undefined, undefined, loc);
          }
          const instType = builtinInstanceTypeOfCtor(db, obj);
          if (instType) {
            const viaCtor = !!((obj._protoPath && obj._protoPath.indexOf('constructor') !== -1) ||
              obj.implicitProtoKey === 'constructor');
            const ref = D.objectRef(builtinProtoId(instType), instType, loc);
            return D.withProtoPath(ref, [viaCtor ? 'constructor.prototype' : (instType + '.prototype')]);
          }
        }
        // ECMA-262 §10.4.2.4 (Array) & §10.4.3.5 (String): `length` is an own
        // non-configurable data property on every Array/String exotic object
        // and can never inherit from Array.prototype/String.prototype/Object.prototype.
        const isOwnNonConfigLength = instr.propName === 'length' && !obj.domCell &&
          (obj.typeName === 'Array' || obj.typeName === 'String');
        // ECMA-262 §10.1.8.1 (OrdinaryGet): own properties always take
        // precedence over [[Prototype]]. Proven own keys (`Object.keys(o)`)
        // never consult built-in prototypes; Opaque receivers that may hold
        // arbitrary own properties (JSON.parse results, generic Objects,
        // indexed Strings/Arrays, or tainted non-primitive objects) must join
        // their own-property fallback with any inherited prototype value.
        const userDef = (instr.isOwnKey || isOwnNonConfigLength)
          ? undefined
          : lookupUserBuiltinProto(ctx, state, obj.typeName, instr.propName, undefined, loc);
        const makeStrIdxChar = () => {
          let ch = D.opaque(obj.assumptionIds ? obj.assumptionIds.slice() : [], 'String', loc, obj.labels);
          if (obj.labels && obj.labels.size > 0) {
            const subF = TF.propagate('substring', TF.factsOfValue(obj));
            if (subF) ch = D.withSanitizedFor(ch, subF);
          }
          return Object.freeze(Object.assign({}, ch, {
            strPattern: Object.freeze({ prefix: '', suffix: '', exactLength: 1 }),
          }));
        };
        const strIdxCheck = obj.typeName === 'String' && /^(0|[1-9]\d*)$/.test(instr.propName)
          ? Number(instr.propName) : -1;
        if (strIdxCheck >= 0 && strIdxCheck < 0x1fffffffffffff) {
          const sp = obj.strPattern;
          const defIn = !!(sp && ((typeof sp.exactLength === 'number' && strIdxCheck < sp.exactLength) ||
            (typeof sp.minLength === 'number' && strIdxCheck < sp.minLength)));
          const defOut = !!(sp && ((typeof sp.exactLength === 'number' && strIdxCheck >= sp.exactLength) ||
            (typeof sp.maxLength === 'number' && strIdxCheck >= sp.maxLength)));
          if (defIn) return makeStrIdxChar();
          if (defOut) {
            if (userDef !== undefined) return userDef;
            if (!builtinProtoHasOpaqueMeta(state, 'String')) {
              return D.concrete(undefined, undefined, loc);
            }
          }
          if (!defOut && userDef !== undefined) {
            return D.join(makeStrIdxChar(), userDef, db);
          }
        }
        if (userDef !== undefined) {
          const isStrIdx = obj.typeName === 'String' && /^\d+$/.test(instr.propName);
          const isJsonArrNonIdx = !!(obj.typeName === 'Array' &&
            (obj.jsonDecoded || (obj.jsonOrProto && !(ctx && ctx._opaqueJsonOrProtoMutated))) &&
            !(ctx && ctx._opaqueArrayNonIdxMutated) && !/^\d+$/.test(instr.propName));
          const mayHaveUnknownOwn = !isJsonArrNonIdx && !!(
            isStrIdx ||
            obj.jsonDecoded ||
            obj.typeName === 'Object' ||
            (obj.typeName === 'Array' && (/^\d+$/.test(instr.propName) || (obj.labels && obj.labels.size > 0))) ||
            (obj.labels && obj.labels.size > 0 && !PRIMITIVE_OPAQUE_TYPES.has(obj.typeName))
          );
          if (!mayHaveUnknownOwn) return userDef;
          return D.join(opaqueOwnFallback(), userDef, db);
        }
        // Standard DOM Node/Element metadata derivable directly from the TypeDB
        // inheritance chain and `db.tagMap` (e.g. `HTMLButtonElement.nodeType === 1`,
        // `HTMLButtonElement.nodeName === 'BUTTON'`, `Document.nodeType === 9`).
        // Evaluated before generic TypeDB prop fallback so concrete tag/nodeType
        // values take precedence over `Node.nodeType: Number` / `Element.tagName: String`.
        if (instr.propName === 'nodeType' || instr.propName === 'nodeName' ||
            instr.propName === 'tagName' || instr.propName === 'localName') {
          let curT = obj.typeName;
          let isElement = false;
          let isDocument = false;
          const seenT = new Set();
          while (curT && !seenT.has(curT)) {
            seenT.add(curT);
            if (curT === 'Element') { isElement = true; break; }
            if (curT === 'Document') { isDocument = true; break; }
            const td = dbType(db, curT);
            curT = td && td.extends ? td.extends : null;
          }
          if (instr.propName === 'nodeType') {
            if (isElement) return D.concrete(1, 'number', loc);
            if (isDocument) return D.concrete(9, 'number', loc);
            if (obj.typeName === 'DocumentFragment' || obj.typeName === 'ShadowRoot') return D.concrete(11, 'number', loc);
            if (obj.typeName === 'Text') return D.concrete(3, 'number', loc);
            if (obj.typeName === 'Comment') return D.concrete(8, 'number', loc);
            if (obj.typeName === 'Attr') return D.concrete(2, 'number', loc);
          } else if (isElement) {
            let uniqueTag = uniqueTagForElementType(db, obj.typeName);
            if (!uniqueTag && obj.domCell && ctx.htmlDomIndex && ctx.htmlDomIndex.byId) {
              const m = /^dom:(?:[A-Za-z]*\.?)?getElementById\(([^()]+)\)$/.exec(obj.domCell);
              if (m) {
                const tags = ctx.htmlDomIndex.byId.get(m[1]);
                if (tags && tags.size === 1) uniqueTag = tags.values().next().value;
              }
            }
            if (uniqueTag) {
              const s = instr.propName === 'localName' ? uniqueTag : uniqueTag.toUpperCase();
              return D.concrete(s, 'string', loc);
            }
          } else if (isDocument) {
            if (instr.propName === 'nodeName') return D.concrete('#document', 'string', loc);
            if (instr.propName === 'tagName') return D.concrete(undefined, undefined, loc);
          }
        }
        const desc = TDB.lookupProp(db, obj.typeName, instr.propName);
        if (desc) {
          // A sub-object of a tracked element (`el.dataset`) is
          // itself tracked, keyed by the receiver's cell plus the
          // property name.
          const derivedCell = desc.domIdentity
            ? domCellKey(desc.domIdentity, obj.typeName, instr.propName,
                null, obj.domCell)
            : null;
          if (derivedCell) {
            let dv = D.withDomCell(
              D.opaque(obj.assumptionIds || [], desc.readType || null, loc,
                obj.labels),
              derivedCell);
            if (desc.nullable === true) dv = D.disjunct([dv, D.concrete(null, 'null', loc)], loc);
            return dv;
          }
          const resultType = desc.readType || null;
          const existingLabels = obj.labels || D.EMPTY_LABELS;
          let resultLabels = existingLabels;
          const chainIds = obj.assumptionIds ? obj.assumptionIds.slice() : [];
          let resultFormula = null;
          if (desc.source) {
            const reason = sourceLabelToReason(desc.source);
            const assumption = ctx.assumptions.raise(
              reason,
              'read `' + instr.propName + '` from ' + obj.typeName +
                ' (TypeDB source: ' + desc.source + ')',
              loc,
              {
                affects: instr.propName,
                chain: chainIds.length > 0 ? chainIds : undefined,
              }
            );
            const merged = new Set(existingLabels);
            merged.add(desc.source);
            resultLabels = D.freezeSet(merged);
            chainIds.push(assumption.id);
            // Allocate an SMT symbol for this source read. The
            // discriminator combines the receiver type and prop
            // name; `location.hash` and `location.search` get
            // distinct syms. Scope decides whether two reads of
            // THE SAME property share a sym:
            //
            //   'page' (default): YES — `location.hash` is a
            //     stable per-page value, so correlation is sound.
            //   'call':           NO — `MessageEvent.data` is
            //     per-invocation, so each syntactic read site
            //     gets its own sym (two message handlers reading
            //     event.data must be independent in Z3 — they
            //     receive different postMessages).
            //
            // The source scope can be declared on the type itself
            // (`sourceScope` on the type descriptor) or on the
            // property descriptor. Property-level overrides the
            // type-level default.
            const typeDesc = dbType(db, obj.typeName);
            const scope = (desc.sourceScope != null ? desc.sourceScope :
              (typeDesc && typeDesc.sourceScope != null ? typeDesc.sourceScope : 'page'));
            let inheritedCookieKey = null;
            if (desc.delivery === 'cookie' && obj.formula && obj.formula.symName &&
                ctx._symbolTable && ctx._symbolTable[obj.formula.symName] &&
                ctx._symbolTable[obj.formula.symName].cookieKey) {
              inheritedCookieKey = ctx._symbolTable[obj.formula.symName].cookieKey;
            }
            const propDisc = obj.typeName + '.' + instr.propName +
              (inheritedCookieKey ? ':' + inheritedCookieKey : '');
            const propSymMeta = {
              delivery: desc.delivery || null,
              typeName: obj.typeName, prop: instr.propName,
              receiverIds: obj.assumptionIds || null,
            };
            if (inheritedCookieKey) propSymMeta.cookieKey = inheritedCookieKey;
            resultFormula = allocSourceSym(ctx, desc.source, loc,
              propDisc,
              readTypeToSort(desc.readType), scope,
              propSymMeta);
            // Record the delivery declared on this specific
            // descriptor so flow emission can attribute the
            // correct delivery mechanism to the source. For
            // Location.hash this is 'location-fragment'; for
            // MessageEvent.data it is 'postMessage:data'.
            if (desc.delivery) {
              recordSourceDelivery(ctx, desc.source, desc.delivery, assumption.id, null,
                inheritedCookieKey ? { cookieKey: inheritedCookieKey } : null);
            }
          }
          // Derived-formula propagation for non-source props (e.g.
          // `.length` on a String). When the prop descriptor names
          // an `smtOp` AND the receiver carries a formula, build a
          // formula for the read's result so `str.length > N` style
          // path conditions stay symbolic. When the op is
          // unmodelled and the receiver had a formula, raise
          // unsolvable-math so the precision drop is visible.
          if (!resultFormula && desc.smtOp) {
            const recvFormula = formulaForValue(ctx, obj, loc);
            if (recvFormula) {
              const derived = applySmtCallOp(desc.smtOp, recvFormula, []);
              if (derived) {
                resultFormula = derived;
              } else {
                const opLabel = desc.smtOp.indexOf('unmodelled:') === 0
                  ? desc.smtOp.slice('unmodelled:'.length)
                  : desc.smtOp;
                const a = ctx.assumptions.raise(
                  REASONS.UNSOLVABLE_MATH,
                  'SMT model for property `' + instr.propName +
                  '` (op: ' + opLabel + ') not yet implemented; ' +
                  'downstream PoC synthesis loses precision here',
                  loc,
                  { chain: chainIds.length > 0 ? chainIds : undefined }
                );
                chainIds.push(a.id);
              }
            }
          }
          let v = D.opaque(chainIds, resultType, loc, resultLabels);
          if (resultType === 'Symbol' && TDB.builtinNameOf(db, obj) === 'Symbol') {
            v = Object.freeze(Object.assign({}, v, { symbolName: instr.propName }));
          }
          if (desc.innerType) {
            v = Object.freeze(Object.assign({}, v, { innerType: desc.innerType }));
          }
          if ((resultType === 'Number' || resultType === 'Boolean' || resultType === 'BigInt') &&
              v.labels && v.labels.size > 0) {
            v = D.withSanitizedFor(v, TF.NUM_ATOM);
          } else if (!desc.source && obj.sanitizedFor && v.labels && v.labels.size > 0) {
            v = D.withSanitizedFor(v, obj.sanitizedFor);
          }
          if (desc.source === 'url' && desc.delivery === 'location-href' &&
              (instr.propName === 'href' || instr.propName === 'origin' ||
               instr.propName === 'URL' || instr.propName === 'documentURI' ||
               instr.propName === 'baseURI') &&
              v.labels && v.labels.size > 0) {
            v = D.withSanitizedFor(v, TF.closeAtom([TF.U_PREFIX + 'W']));
          }
          if (resultFormula) v = D.withFormula(v, resultFormula);
          if (obj.domCell === 'dom:global:document' && instr.propName === 'defaultView') {
            return D.withDomCell(D.opaque(chainIds, 'Window', loc, resultLabels), 'dom:global:window');
          }
          if (desc.nullable === true) {
            v = D.disjunct([v, D.concrete(null, 'null', loc)], loc);
          }
          return v;
        }
        // Method lookup: preserve the resolved (ownerType, methodName)
        // on the returned value so computed calls (`window["eval"](h)`,
        // `document["write"](h)`) and detached aliases (`var w = document.write; w(h)`)
        // still resolve to their TypeDB method descriptor at call time.
        const mdesc = TDB.lookupMethod(db, obj.typeName, instr.propName);
        if (mdesc) {
          const td = dbType(db, obj.typeName);
          const nsName = (td && typeof td.builtinName === 'string') ? td.builtinName : null;
          return D.boundMethod(obj.typeName, instr.propName, loc, obj.labels, obj.assumptionIds, nsName);
        }
        // ECMA-262 §9.3.1 / HTML Window: every global root binding (e.g.
        // TypeError, BigInt, Float64Array, URL, parseInt) is an own property
        // of the global object (`window` / `globalThis` / `self`).
        if (obj.typeName === 'Window' && typeof instr.propName === 'string') {
          const rootType = dbRoot(db, instr.propName);
          if (rootType && dbType(db, rootType)) {
            if (rootType === 'Window') {
              return D.withDomCell(D.opaque(obj.assumptionIds || [], 'Window', loc, obj.labels), 'dom:global:window');
            }
            return D.opaque(obj.assumptionIds || [], rootType, loc, obj.labels);
          }
          // WHATWG HTML Window: Node.js / core-js-only runtime globals (`process`,
          // `Buffer`, `require`, `__core-js_shared__`) are not defined on browser
          // `Window` unless assigned by analyzed code (checked via `domCellRead`
          // above), declared in a custom TypeDB, exposed via a DOM `id`/`name`,
          // or potentially installed by an unloaded external script/module.
          if (instr.propName === 'process' || instr.propName === 'Buffer' ||
              instr.propName === 'require' || instr.propName === '__core-js_shared__') {
            const winCell = state && state.heap ? D.overlayGet(state.heap, 'dom:global:window') : null;
            const winUnknown = !!(winCell && (D.cellMeta(winCell, 'any') || D.cellMeta(winCell, 'widened') ||
              D.cellMeta(winCell, 'computedWrite') || D.cellMeta(winCell, 'opaqueSource')));
            const domIdx = ctx.htmlDomIndex;
            const domHasNamed = !!(domIdx && (
              domIdx.hasUnloadedExternalScripts ||
              (domIdx.byId && domIdx.byId.has(instr.propName)) ||
              (domIdx.byName && domIdx.byName.has(instr.propName))
            ));
            const hasUnloadedExt = !!(ctx.externalScripts &&
              ctx.externalScripts.some(es => es && es.status && es.status !== 'fetched'));
            if (!winUnknown && !domHasNamed && !hasUnloadedExt && !builtinProtoHasUnknown(state, 'Window')) {
              return D.concrete(undefined, undefined, loc);
            }
          }
        }
        // Callable TypeDB globals (`Object`, `Array`, `String`, `XMLHttpRequest`, etc.)
        // inherit `Function.prototype` methods (`call`, `apply`, `bind`, `toString`).
        const tdCallable = dbType(db, obj.typeName);
        if (tdCallable && (tdCallable.call || tdCallable.construct) && TDB.lookupMethod(db, 'Function', instr.propName)) {
          return D.boundMethod('Function', instr.propName, loc);
        }
        if (obj.typeName === 'HTMLCollection' && instr.propName !== 'length' &&
            instr.propName !== 'constructor' && instr.propName !== 'toString' &&
            instr.propName !== '__proto__') {
          const elemType = iteratedElementTypeForValue(ctx, obj);
          if (elemType) {
            return D.opaque(obj.assumptionIds || [], elemType, loc, obj.labels);
          }
        }
        // Standard WHATWG DOM Living Standard invariants on Document:
        // a Document is always the root of its node tree (never has a parent
        // node/element or ownerDocument).
        if (obj.typeName === 'Document' &&
            (instr.propName === 'parentNode' || instr.propName === 'parentElement' || instr.propName === 'ownerDocument')) {
          return D.concrete(null, 'null', loc);
        }
        if (instr.propName === 'constructor' &&
            (KNOWN_PRIM_PROTO_PROPS[obj.typeName] || obj.typeName === 'Function')) {
          const ownP = state && state.heap ? D.overlayGet(state.heap, 'builtin:' + obj.typeName + '.prototype') : null;
          const ownPOpaque = !!(ownP && (D.cellMeta(ownP, 'any') || D.cellMeta(ownP, 'widened') ||
            D.cellMeta(ownP, 'opaqueSource') || D.cellMeta(ownP, 'hasAccessor') ||
            (ownP.getters && Object.keys(ownP.getters).length > 0) ||
            (ownP.deleted && ownP.deleted.has('constructor'))));
          if (!ownPOpaque) {
            const ctorVal = builtinCtorValue(ctx, obj.typeName, loc);
            if (ctorVal) {
              const ownCw = ownP ? D.cellMeta(ownP, 'computedWrite') : null;
              const ownCwMatch = !!(ownCw && ownCw.kind !== D.V.BOTTOM &&
                cwKeyCouldMatchProp(D.cellMeta(ownP, 'computedWriteKey'), 'constructor'));
              if (ownCwMatch) {
                const tagged = tagProtoPollutionRead(ctx, ownCw, 'builtin:' + obj.typeName + '.prototype', 'constructor', loc);
                return D.join(tagged, ctorVal, db);
              }
              return ctorVal;
            }
          }
        }
        // ECMA-262 §25.5.1 + §23.1.3.1: JSON.parse arrays (and Array.prototype)
        // have no non-standard own `constructor`, and `Array.prototype.constructor`
        // shadows `Object.prototype.constructor`.
        if (instr.propName === 'constructor' && obj.typeName === 'Array' &&
            (obj.jsonDecoded || (obj.jsonOrProto && !(ctx && ctx._opaqueJsonOrProtoMutated))) &&
            !(ctx && (ctx._opaqueMetaMutated || ctx._opaqueArrayNonIdxMutated))) {
          const ac = state && state.heap ? D.overlayGet(state.heap, 'builtin:Array.prototype') : null;
          const arrProtoUnknown = !!(ac && (D.cellMeta(ac, 'any') || D.cellMeta(ac, 'widened') ||
            D.cellMeta(ac, 'opaqueSource') || D.cellMeta(ac, 'hasAccessor') ||
            (ac.getters && Object.keys(ac.getters).length > 0) ||
            (ac.deleted && ac.deleted.has('constructor'))));
          if (!arrProtoUnknown) {
            const ctorVal = builtinCtorValue(ctx, 'Array', loc);
            if (ctorVal) {
              const arrCw = ac ? D.cellMeta(ac, 'computedWrite') : null;
              if (arrCw && arrCw.kind !== D.V.BOTTOM &&
                  cwKeyCouldMatchProp(D.cellMeta(ac, 'computedWriteKey'), 'constructor')) {
                const tagged = tagProtoPollutionRead(ctx, arrCw, 'builtin:Array.prototype', 'constructor', loc);
                return D.join(tagged, ctorVal, db);
              }
              return ctorVal;
            }
          }
        }
        const knownOpaquePrim = KNOWN_PRIM_PROTO_PROPS[obj.typeName] ||
          (CLOSED_ERROR_OPAQUE_TYPES.has(obj.typeName) ? KNOWN_ERROR_PROTO_SET : null);
        if (knownOpaquePrim && !knownOpaquePrim.has(instr.propName) &&
            !builtinProtoHasOpaqueMeta(state, obj.typeName) &&
            !(CLOSED_ERROR_OPAQUE_TYPES.has(obj.typeName) && builtinProtoHasOpaqueMeta(state, 'Error'))) {
          if (strIdxCheck >= 0 && strIdxCheck < 0x1fffffffffffff) {
            return D.join(makeStrIdxChar(), D.concrete(undefined, undefined, loc), db);
          }
          const isStrIdx = obj.typeName === 'String' && /^\d+$/.test(instr.propName);
          if (!isStrIdx) {
            return D.concrete(undefined, undefined, loc);
          }
        }
        if (strIdxCheck >= 0 && strIdxCheck < 0x1fffffffffffff) {
          return D.join(makeStrIdxChar(), opaqueOwnFallback(), db);
        }
        const knownCtorProps = KNOWN_BUILTIN_CTOR_PROPS[obj.typeName];
        if (knownCtorProps) {
          const tdCtor = dbType(db, obj.typeName);
          const globalCellKey = (tdCtor && typeof tdCtor.builtinName === 'string')
            ? ('dom:global:' + tdCtor.builtinName) : null;
          const globalCellVal = globalCellKey ? domCellRead(state, globalCellKey, instr.propName) : null;
          if (globalCellVal) return globalCellVal;
          const gc = globalCellKey && state.heap ? D.overlayGet(state.heap, globalCellKey) : null;
          const gcHasOpaqueMeta = !!(gc && (D.cellMeta(gc, 'any') || D.cellMeta(gc, 'widened') ||
            D.cellMeta(gc, 'opaqueSource') || D.cellMeta(gc, 'hasAccessor') ||
            (gc.getters && Object.keys(gc.getters).length > 0)));
          const gcCw = gc ? D.cellMeta(gc, 'computedWrite') : null;
          const gcCwMatch = !!(gcCw && gcCw.kind !== D.V.BOTTOM &&
            cwKeyCouldMatchProp(D.cellMeta(gc, 'computedWriteKey'), instr.propName));
          if (!gcHasOpaqueMeta && !builtinProtoHasOpaqueMeta(state, 'Function')) {
            const fnProtoHit = lookupUserBuiltinProto(ctx, state, 'Function', instr.propName, undefined, loc);
            if (!knownCtorProps.has(instr.propName)) {
              let outV = fnProtoHit !== undefined ? fnProtoHit : D.concrete(undefined, undefined, loc);
              if (gcCwMatch) outV = D.join(gcCw, outV, db);
              return outV;
            }
            if (instr.propName === 'constructor') {
              let baseCtor = fnProtoHit !== undefined ? fnProtoHit : builtinCtorValue(ctx, 'Function', loc);
              const fpc = state.heap ? D.overlayGet(state.heap, 'builtin:Function.prototype') : null;
              const fpCw = fpc ? D.cellMeta(fpc, 'computedWrite') : null;
              if (fpCw && fpCw.kind !== D.V.BOTTOM && cwKeyCouldMatchProp(D.cellMeta(fpc, 'computedWriteKey'), 'constructor')) {
                const tFpCw = tagProtoPollutionRead(ctx, fpCw, 'builtin:Function.prototype', 'constructor', loc);
                baseCtor = baseCtor ? D.join(tFpCw, baseCtor, db) : tFpCw;
              }
              if (baseCtor) return gcCwMatch ? D.join(gcCw, baseCtor, db) : baseCtor;
            }
            if (instr.propName === 'name' && tdCtor && typeof tdCtor.builtinName === 'string') {
              const baseName = D.concrete(tdCtor.builtinName, 'string', loc);
              return gcCwMatch ? D.join(gcCw, baseName, db) : baseName;
            }
            if (instr.propName === 'length') {
              const baseLen = D.opaque([], 'Number', loc);
              return gcCwMatch ? D.join(gcCw, baseLen, db) : baseLen;
            }
          }
        }
        // ECMA-262 §10.3 / §20.2.4: built-in non-constructor methods (`O:Function:JP`)
        // have only own `name` (String) and `length` (Number), `[[Prototype]] === Function.prototype`,
        // and no `.prototype` property; any absent property resolves through
        // `Function.prototype` / `Object.prototype` and `dom:__untracked_writes__['Function']`.
        if (obj.jsonOrProto && obj.typeName === 'Function' && !obj.domCell &&
            !(obj.typeNames && obj.typeNames.size > 1) &&
            !(ctx && ctx._opaqueMetaMutated) &&
            !builtinProtoHasOpaqueMeta(state, 'Function')) {
          const propKeyVal = D.concrete(instr.propName, 'string', loc);
          const untrackedW = readOpaqueWriteSummary(ctx, state, 'dom:__untracked_writes__', 'Function', propKeyVal, null);
          const fnProtoHit = lookupUserBuiltinProto(ctx, state, 'Function', instr.propName, undefined, loc);
          const fnL = obj.labels;
          let outV = null;
          if (instr.propName === 'name') {
            outV = D.opaque(obj.assumptionIds || [], 'String', loc, fnL);
          } else if (instr.propName === 'length') {
            outV = D.interval(0, Infinity, loc, fnL, true);
          } else if (instr.propName === 'constructor') {
            outV = fnProtoHit !== undefined ? fnProtoHit : builtinCtorValue(ctx, 'Function', loc);
            if (outV && fnL && fnL.size > 0) outV = D.withLabels(outV, fnL);
          } else if (instr.propName === 'prototype' || !FN_PROTO_KEYS.includes(instr.propName)) {
            outV = fnProtoHit !== undefined ? fnProtoHit : D.concrete(undefined, undefined, loc, fnL);
          } else {
            outV = fnProtoHit !== undefined
              ? fnProtoHit
              : Object.freeze(Object.assign({}, D.opaque(obj.assumptionIds || [], 'Function', loc, fnL), { jsonOrProto: true }));
          }
          const fpc = state.heap ? D.overlayGet(state.heap, 'builtin:Function.prototype') : null;
          const fpCw = fpc ? D.cellMeta(fpc, 'computedWrite') : null;
          if (fpCw && fpCw.kind !== D.V.BOTTOM && cwKeyCouldMatchProp(D.cellMeta(fpc, 'computedWriteKey'), instr.propName)) {
            const tFpCw = tagProtoPollutionRead(ctx, fpCw, 'builtin:Function.prototype', instr.propName, loc);
            outV = outV ? D.join(tFpCw, outV, db) : tFpCw;
          }
          if (untrackedW && untrackedW.kind !== D.V.BOTTOM) {
            outV = outV ? D.join(untrackedW, outV, db) : untrackedW;
          }
          if (outV) return outV;
        }
      }
      // No TypeDB info. If the receiver has a source formula AND
      // a source label, model this as a symbolic object-field
      // read: mint a CHILD SMT symbol representing the specific
      // property. Path conditions like `ev.data.action === 'run'`
      // and exploits like `ev.data.payload === 'alert(1)'` become
      // directly solvable; Z3's witness supplies each field's
      // value, and the PoC consumer reconstructs the object
      // shape from the parent-child relation recorded on ctx.
      //
      // This is the right model for opaque attacker-controlled
      // objects (postMessage payloads, storage values, network
      // responses). The parent sym's scope (page vs call) is
      // inherited by the child — two message handlers' children
      // of `ev.data.foo` stay independent.
      //
      // When the receiver has a formula but NO source label
      // (e.g. a typed-object value that happens to carry an SMT
      // sym from some other op), we fall back to the
      // unsolvable-math announcement — we don't know enough to
      // reason about its shape.
      // ECMA-262 §25.5.1: an untyped or `Object`-tagged `jsonDecoded` value
      // may be a JSON String, Array, plain Object, Number, Boolean, or null.
      // When reading a known prototype property (e.g. `e.split`, `e.trim`,
      // `e.flat`, `e.hasOwnProperty`), materialize the matching built-in
      // prototype methods alongside the non-callable own JSON property value
      // instead of dropping `jsonDecoded` and falling through to opaque-call.
      if (db && obj.jsonDecoded && !(ctx && (ctx._opaqueMetaMutated || ctx._opaqueJsonPropMutated)) &&
          !instr.isOwnKey && (!obj.typeName || obj.typeName === 'Object' || obj.typeName === 'Array') &&
          KNOWN_JSON_PROTO_PROPS.has(instr.propName) &&
          instr.propName !== 'length') {
        const candTypes = obj.typeName === 'Array'
          ? ['Array']
          : ((obj.typeName === 'Object' || obj.objectOrNull)
            ? (obj.notArray ? ['Object'] : ['Object', 'Array'])
            : (obj.notArray ? ['String', 'Object', 'Number', 'Boolean'] : ['String', 'Array', 'Object', 'Number', 'Boolean']));
        const protoSafeForProp = (pid) => {
          const pc = state && state.heap ? D.overlayGet(state.heap, pid) : null;
          if (!pc) return true;
          if (D.cellMeta(pc, 'widened') || D.cellMeta(pc, 'opaqueSource') ||
              D.cellMeta(pc, 'hasAccessor')) return false;
          if ((pc.getters && Object.keys(pc.getters).length > 0) ||
              (pc.symbolGetters && Object.keys(pc.symbolGetters).length > 0)) return false;
          if (pc.protoUnknown || pc.protos) return false;
          if (pid === 'builtin:Object.prototype') {
            if (pc.proto !== undefined && pc.proto !== null) return false;
          } else if (pc.proto !== undefined && pc.proto !== null && pc.proto !== 'builtin:Object.prototype') {
            return false;
          }
          return true;
        };
        const protoMembers = [];
        let bailed = !protoSafeForProp('builtin:Object.prototype');
        const ocObjProto = !bailed && state && state.heap ? D.overlayGet(state.heap, 'builtin:Object.prototype') : null;
        const collectProtoCwForProp = (pid, pc) => {
          if (!pc) return;
          const anyV = D.cellMeta(pc, 'any');
          if (anyV && anyV.kind !== D.V.BOTTOM) {
            protoMembers.push(tagProtoPollutionRead(ctx, anyV, pid, instr.propName, loc));
          }
          const cw = D.cellMeta(pc, 'computedWrite');
          if (cw && cw.kind !== D.V.BOTTOM) {
            const skipProtoCw = instr.propName === '__proto__' && !D.cellMeta(pc, 'definedOwnProto');
            if (!skipProtoCw) {
              const cwKey = D.cellMeta(pc, 'computedWriteKey');
              if (cwKeyCouldMatchProp(cwKey, instr.propName)) {
                protoMembers.push(tagProtoPollutionRead(ctx, cw, pid, instr.propName, loc));
              }
            }
          }
        };
        let objProtoCwCollected = false;
        const collectObjProtoCwOnce = () => {
          if (objProtoCwCollected || !ocObjProto) return;
          objProtoCwCollected = true;
          collectProtoCwForProp('builtin:Object.prototype', ocObjProto);
        };
        const isDeletedOnProto = (pc, prop) => !!(pc && ((pc.deleted && pc.deleted.has(prop)) || D.cellMeta(pc, 'hasDeletedProp')));
        const builtinProtoNativeObj = (jt) => {
          if (jt === 'Array') return Array.prototype;
          if (jt === 'String') return String.prototype;
          if (jt === 'Number') return Number.prototype;
          if (jt === 'Boolean') return Boolean.prototype;
          return null;
        };
        for (let ci = 0; !bailed && ci < candTypes.length; ci++) {
          const jt = candTypes[ci];
          const pid = builtinProtoId(jt);
          if (pid !== 'builtin:Object.prototype' && !protoSafeForProp(pid)) {
            bailed = true;
            break;
          }
          const pCell = state && state.heap ? D.overlayGet(state.heap, pid) : null;
          if (pid === 'builtin:Object.prototype') {
            collectObjProtoCwOnce();
          } else {
            if (pCell) collectProtoCwForProp(pid, pCell);
            const ownOnSubProto = !!(
              (pCell && pCell.fields && hasOwn(pCell.fields, instr.propName)) ||
              (!isDeletedOnProto(pCell, instr.propName) && (
                instr.propName === 'constructor' ||
                (builtinProtoNativeObj(jt) && hasOwn(builtinProtoNativeObj(jt), instr.propName))
              ))
            );
            if (!ownOnSubProto) collectObjProtoCwOnce();
          }
          if (pCell && pCell.fields && hasOwn(pCell.fields, instr.propName)) {
            protoMembers.push(tagProtoPollutionRead(ctx, pCell.fields[instr.propName], pid, instr.propName, loc));
            continue;
          }
          if (instr.propName === '__proto__') {
            if (ocObjProto && ocObjProto.fields && hasOwn(ocObjProto.fields, '__proto__')) {
              protoMembers.push(tagProtoPollutionRead(ctx, ocObjProto.fields['__proto__'], 'builtin:Object.prototype', '__proto__', loc));
              continue;
            }
            if (ocObjProto && ((ocObjProto.deleted && ocObjProto.deleted.has('__proto__')) ||
                D.cellMeta(ocObjProto, 'hasDeletedProp'))) {
              protoMembers.push(D.concrete(undefined, undefined, loc));
              continue;
            }
            protoMembers.push(D.withProtoPath(D.objectRef(pid, jt, loc), ['__proto__']));
            continue;
          }
          if (instr.propName === 'constructor') {
            const defDelCtor = !!(pCell && pCell.deleted && pCell.deleted.has('constructor'));
            if (isDeletedOnProto(pCell, 'constructor')) {
              if (jt !== 'Object') {
                collectObjProtoCwOnce();
                if (ocObjProto && ocObjProto.fields && hasOwn(ocObjProto.fields, 'constructor')) {
                  protoMembers.push(tagProtoPollutionRead(ctx, ocObjProto.fields['constructor'], 'builtin:Object.prototype', 'constructor', loc));
                } else if (isDeletedOnProto(ocObjProto, 'constructor')) {
                  protoMembers.push(D.concrete(undefined, undefined, loc));
                  if (!(ocObjProto && ocObjProto.deleted && ocObjProto.deleted.has('constructor'))) {
                    const objCtor = builtinCtorValue(ctx, 'Object', loc);
                    if (objCtor) protoMembers.push(D.withProtoPath(objCtor, ['constructor']));
                  }
                } else {
                  const objCtor = builtinCtorValue(ctx, 'Object', loc);
                  if (objCtor) protoMembers.push(D.withProtoPath(objCtor, ['constructor']));
                }
              } else {
                protoMembers.push(D.concrete(undefined, undefined, loc));
              }
              if (defDelCtor) continue;
            }
            const ctorVal = builtinCtorValue(ctx, jt, loc);
            if (ctorVal) protoMembers.push(D.withProtoPath(ctorVal, ['constructor']));
            continue;
          }
          const td = dbType(db, jt);
          if (td && td.methods && hasOwn(td.methods, instr.propName)) {
            protoMembers.push(D.boundMethod(jt, instr.propName, loc, obj.labels, obj.assumptionIds));
            continue;
          }
          const isUnmodelledPrimMethod =
            (jt !== 'Object' && jt !== 'Array' &&
             KNOWN_PRIM_PROTO_PROPS[jt] && KNOWN_PRIM_PROTO_PROPS[jt].has(instr.propName) &&
             !D.OBJECT_PROTO_KEYS.includes(instr.propName) &&
             !(td && td.props && hasOwn(td.props, instr.propName))) ||
            (jt === 'Array' && hasOwn(Array.prototype, instr.propName) &&
             !D.OBJECT_PROTO_KEYS.includes(instr.propName) &&
             !(td && td.props && hasOwn(td.props, instr.propName)));
          if (isUnmodelledPrimMethod) {
            protoMembers.push(unknownBuiltinMember(obj, jt, instr.propName, loc));
          }
        }
        if (!bailed) {
          const isJsonArrNonIdx = !!(obj.typeName === 'Array' &&
            !(ctx && ctx._opaqueArrayNonIdxMutated) && !/^\d+$/.test(instr.propName));
          if (isJsonArrNonIdx) {
            return protoMembers.length > 0
              ? D.joinMany(protoMembers, db)
              : D.concrete(undefined, undefined, loc);
          }
          let ownVal = opaqueOwnFallback();
          if (ownVal && ownVal.kind === D.V.OPAQUE && !ownVal.jsonDecoded &&
              !(ctx && ctx._opaqueJsonPropMutated)) {
            const nextJd = nextJsonDepthForRead(ctx, state, obj, true);
            const copy = Object.assign({}, ownVal, nextJd !== null ? { jsonDecoded: true, jsonDepth: nextJd } : { jsonDecoded: true });
            if (hasOwn(copy, 'jsonOrProto')) delete copy.jsonOrProto;
            ownVal = Object.freeze(copy);
          }
          return protoMembers.length > 0 ? D.joinMany([ownVal, ...protoMembers], db) : ownVal;
        }
      }
      if (obj.jsonDecoded && obj.typeName === 'Array' &&
          !(ctx && (ctx._opaqueMetaMutated || ctx._opaqueJsonPropMutated || ctx._opaqueArrayNonIdxMutated)) &&
          !/^\d+$/.test(instr.propName) && instr.propName !== 'length' &&
          !KNOWN_JSON_PROTO_PROPS.has(instr.propName) &&
          !hasOwn(Array.prototype, instr.propName) &&
          !hasOwn(Object.prototype, instr.propName) &&
          !builtinProtoHasOpaqueMeta(state, 'Array')) {
        return D.concrete(undefined, undefined, loc);
      }
      return opaqueOwnFallback();
    }
    // Property access on a primitive: model autoboxing via the
    // TypeDB's wrapper type when available.
    const primType = primitiveTypeOfValue(obj);
    if (primType) {
      if (obj.kind === D.V.CONCRETE && typeof obj.value === 'string') {
        if (instr.propName === 'length') {
          return D.concrete(obj.value.length, 'number', loc, obj.labels);
        }
        const idx = Number(instr.propName);
        if (Number.isInteger(idx) && idx >= 0 && String(idx) === instr.propName) {
          return idx < obj.value.length
            ? D.concrete(obj.value[idx], 'string', loc, obj.labels)
            : D.concrete(undefined, undefined, loc);
        }
      }
      if (obj.kind === D.V.CONCRETE && primType === 'RegExp') {
        const reProp = concreteRegExpProp(obj, instr.propName, loc);
        if (reProp) return reProp;
      }
      const userDef = lookupUserBuiltinProto(ctx, state, primType, instr.propName, undefined, loc);
      if (userDef !== undefined) {
        if (primType === 'String' && /^\d+$/.test(instr.propName)) {
          return D.join(unknownBuiltinMember(obj, primType, instr.propName, loc), userDef, ctx.typeDB);
        }
        return userDef;
      }
      const db = ctx.typeDB;
      if (db) {
        const desc = TDB.lookupProp(db, primType, instr.propName);
        if (desc) {
          return D.opaque(obj.assumptionIds || [], desc.readType || null, loc,
            obj.labels);
        }
        const mdesc = TDB.lookupMethod(db, primType, instr.propName);
        if (mdesc) {
          return D.boundMethod(primType, instr.propName, loc, obj.labels, obj.assumptionIds);
        }
      }
      if (instr.propName === 'constructor') {
        const ctorVal = builtinCtorValue(ctx, primType, loc);
        if (ctorVal) return D.withProtoPath(ctorVal, ['constructor']);
      }
      const knownSet = KNOWN_PRIM_PROTO_PROPS[primType];
      if (knownSet && !knownSet.has(instr.propName) && !builtinProtoHasOpaqueMeta(state, primType)) {
        const isStrIdx = primType === 'String' && /^\d+$/.test(instr.propName);
        if (!isStrIdx) {
          return D.concrete(undefined, undefined, loc);
        }
      }
      // No model for this name on a built-in prototype: NOT `undefined`.
      return unknownBuiltinMember(obj, primType, instr.propName, loc);
    }
    if (obj.kind === D.V.CONCRETE) {
      // `null` / `undefined` receivers never get here (applyGetProp
      // raises the TypeError); any other concrete has a wrapper type.
      return D.concrete(undefined, undefined, loc);
    }
    // Function-as-object own property lookup (`fn.prop`, `jQuery.ajax`,
    // `fn.prototype`, etc.) via the closure's lazy heap cell `fnCell`.
    if (obj.kind === D.V.CLOSURE && obj.fnCell) {
      const fnHeapCell = D.overlayGet(state.heap, obj.fnCell);
      if (fnHeapCell && fnHeapCell.fields && fnHeapCell.fields[instr.propName] !== undefined) {
        return fnHeapCell.fields[instr.propName];
      }
      const fnCw = fnHeapCell ? D.cellMeta(fnHeapCell, 'computedWrite') : null;
      const fnCwMatch = (fnCw && fnCw.kind !== D.V.BOTTOM &&
        instr.propName !== '__proto__' && instr.propName !== 'prototype' &&
        cwKeyCouldMatchProp(D.cellMeta(fnHeapCell, 'computedWriteKey'), instr.propName)) ? fnCw : null;
      if (instr.propName === '__proto__') {
        const customProto = lookupFnCellCustomProto(ctx, state, fnHeapCell, '__proto__', 'fields', loc);
        if (customProto !== undefined) return customProto;
        const defP = closureDefaultProtoId(ctx, obj);
        return D.withProtoPath(D.objectRef(defP, defP === 'builtin:Function.prototype' ? 'Function' : 'Object', loc), ['__proto__']);
      }
      if (instr.propName === 'prototype') {
        const fn = obj.functionId && ctx && ctx.module ? getFunctionById(ctx.module, obj.functionId) : null;
        if (fn && fn.isAsync && !fn.isGenerator) {
          return D.concrete(undefined, undefined, loc);
        }
        // Every constructible / generator JS function has an own `.prototype` object.
        const protoId = obj.fnCell + ':proto';
        return D.objectRef(protoId, 'Object', loc);
      }
      if (instr.propName === 'length') {
        const deleted = fnHeapCell && fnHeapCell.meta && fnHeapCell.meta.restOmit &&
          fnHeapCell.meta.restOmit.kind === D.V.CONCRETE && typeof fnHeapCell.meta.restOmit.value === 'string' &&
          fnHeapCell.meta.restOmit.value.split('\0').includes('length');
        if (!deleted) {
          const fn = obj.functionId && ctx && ctx.module ? getFunctionById(ctx.module, obj.functionId) : null;
          if (fn && Array.isArray(fn.paramNodes)) {
            let expected = 0;
            for (let pi = 0; pi < fn.paramNodes.length; pi++) {
              const pn = fn.paramNodes[pi];
              if (!pn || pn.type === 'AssignmentPattern' || pn.type === 'RestElement') break;
              expected++;
            }
            return D.withFormula(D.concrete(expected, 'number', loc), SMT.mkConst(expected));
          }
        }
      }
      if (instr.propName === 'name') {
        const deleted = fnHeapCell && fnHeapCell.meta && fnHeapCell.meta.restOmit &&
          fnHeapCell.meta.restOmit.kind === D.V.CONCRETE && typeof fnHeapCell.meta.restOmit.value === 'string' &&
          fnHeapCell.meta.restOmit.value.split('\0').includes('name');
        if (!deleted) {
          const fn = obj.functionId && ctx && ctx.module ? getFunctionById(ctx.module, obj.functionId) : null;
          if (fn && typeof fn.name === 'string' && fn.name.length > 0 && fn.name !== '<top>') {
            return D.withFormula(D.concrete(fn.name, 'string', loc), SMT.mkConst(fn.name));
          }
        }
      }
      const customVal = lookupFnCellCustomProto(ctx, state, fnHeapCell, instr.propName, 'fields', loc);
      if (customVal !== undefined) {
        return fnCwMatch ? D.join(fnCwMatch, customVal, ctx.typeDB) : customVal;
      }
      const userFn = lookupUserBuiltinProto(ctx, state, 'Function', instr.propName, undefined, loc);
      if (userFn !== undefined) return fnCwMatch ? D.join(fnCwMatch, userFn, ctx.typeDB) : userFn;
      const db = ctx.typeDB;
      if (db && TDB.lookupMethod(db, 'Function', instr.propName)) {
        const bm = D.boundMethod('Function', instr.propName, loc);
        return fnCwMatch ? D.join(fnCwMatch, bm, db) : bm;
      }
      const fb = functionMemberFallback(ctx, obj, instr.propName, loc);
      return fnCwMatch ? D.join(fnCwMatch, fb, db) : fb;
    }
    if (obj.kind === D.V.ONE_OF && Array.isArray(obj.values) && obj.values.length > 0) {
      const parts = [];
      for (let i = 0; i < obj.values.length; i++) {
        const val = obj.values[i];
        if (val === null || val === undefined) continue;
        let cv = D.concrete(val, typeof val, loc, obj.labels);
        if (obj.assumptionIds && obj.assumptionIds.length > 0) {
          cv = D.withAssumptionIds(cv, obj.assumptionIds);
        }
        const r = propLookupForVariant(ctx, state, cv, instr, loc);
        if (r && r.kind !== D.V.BOTTOM) parts.push(r);
      }
      return parts.length > 0 ? D.joinMany(parts, ctx.typeDB) : D.bottom();
    }
    // Top: opaque result.
    const a = ctx.assumptions.raise(
      REASONS.UNIMPLEMENTED,
      'property access on ' + obj.kind + ' value not yet modeled',
      loc,
      { affects: instr.propName }
    );
    return D.opaque([a.id], null, loc, obj.labels);
  }

  // Map a JS primitive value to its TypeDB wrapper type. Returns
  // null for null/undefined (no wrapper) or unmodeled types.
  function primitiveWrapperType(v) {
    if (v === null || v === undefined) return null;
    switch (typeof v) {
      case 'string':  return 'String';
      case 'number':  return 'Number';
      case 'boolean': return 'Boolean';
      case 'bigint':  return 'BigInt';
      case 'symbol':  return 'Symbol';
      case 'object':
        // Concrete regex literal / `new RegExp("…")` (see buildConcreteRegExpValue).
        if (v instanceof RegExp || typeof v.pattern === 'string' || v.value instanceof RegExp) return 'RegExp';
        return null;
      default: return null;
    }
  }

  // Wrapper type of a primitive-valued abstract Value of any lattice
  // kind (Concrete, Interval, StrPattern, single-typed OneOf), or null.
  function primitiveTypeOfValue(v) {
    if (!v) return null;
    if (v.kind === D.V.CONCRETE) return primitiveWrapperType(v.value);
    if (v.kind === D.V.INTERVAL) return 'Number';
    if (v.kind === D.V.STR_PATTERN) return 'String';
    if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
      let t = null;
      for (let i = 0; i < v.values.length; i++) {
        const wt = primitiveWrapperType(v.values[i]);
        if (!wt) return null;
        if (t === null) t = wt;
        else if (t !== wt) return null;
      }
      return t;
    }
    return null;
  }

  // Exact accessor properties of a concrete RegExp value.
  function concreteRegExpProp(obj, propName, loc) {
    const rv = obj.value;
    const src = rv instanceof RegExp ? rv.source
      : (rv && rv.value instanceof RegExp ? rv.value.source : rv.pattern);
    const flags = rv instanceof RegExp ? rv.flags
      : (rv && rv.value instanceof RegExp ? rv.value.flags : (rv.flags || ''));
    if (typeof src !== 'string') return null;
    const mk = (val, type) => {
      let out = D.concrete(val, type, loc, obj.labels);
      if (obj.assumptionIds && obj.assumptionIds.length > 0) out = D.withAssumptionIds(out, obj.assumptionIds);
      return out;
    };
    switch (propName) {
      case 'source':      return mk(src, 'string');
      case 'flags':       return mk(flags, 'string');
      case 'global':      return mk(flags.indexOf('g') !== -1, 'boolean');
      case 'ignoreCase':  return mk(flags.indexOf('i') !== -1, 'boolean');
      case 'multiline':   return mk(flags.indexOf('m') !== -1, 'boolean');
      case 'dotAll':      return mk(flags.indexOf('s') !== -1, 'boolean');
      case 'unicode':     return mk(flags.indexOf('u') !== -1, 'boolean');
      case 'unicodeSets': return mk(flags.indexOf('v') !== -1, 'boolean');
      case 'sticky':      return mk(flags.indexOf('y') !== -1, 'boolean');
      case 'hasIndices':  return mk(flags.indexOf('d') !== -1, 'boolean');
      default: return null;
    }
  }

  const NON_GLOBAL_INTRINSIC_CTORS = Object.freeze({
    AsyncFunction: 'GlobalAsyncFunctionCtor',
    GeneratorFunction: 'GlobalGeneratorFunctionCtor',
    AsyncGeneratorFunction: 'GlobalAsyncGeneratorFunctionCtor',
    TypedArray: 'GlobalTypedArrayCtor',
  });

  // The constructor global of a built-in instance type (`"".constructor`
  // is `String`), resolved through the TypeDB roots and non-global intrinsics.
  function builtinCtorValue(ctx, instanceType, loc) {
    const db = ctx.typeDB;
    const rootType = dbRoot(db, instanceType) ||
      (hasOwn(NON_GLOBAL_INTRINSIC_CTORS, instanceType) ? NON_GLOBAL_INTRINSIC_CTORS[instanceType] : null);
    if (rootType && dbType(db, rootType)) return D.opaque([], rootType, loc);
    return null;
  }

  // Members every function object has beyond its own properties and
  // the TypeDB's `Function` methods. `Function.prototype` is a closed,
  // spec-frozen set, so an unknown name here really is `undefined`.
  function functionMemberFallback(ctx, obj, propName, loc) {
    const db = ctx.typeDB;
    if (db) {
      const desc = TDB.lookupProp(db, 'Function', propName);
      if (desc) return D.opaque(obj.assumptionIds || [], desc.readType || null, loc, obj.labels);
    }
    if (propName === 'constructor') {
      let fnCtorType = 'Function';
      if (obj && obj.kind === D.V.CLOSURE && obj.functionId && ctx && ctx.module) {
        const fn = getFunctionById(ctx.module, obj.functionId);
        if (fn) {
          if (fn.isAsync && fn.isGenerator) fnCtorType = 'AsyncGeneratorFunction';
          else if (fn.isGenerator) fnCtorType = 'GeneratorFunction';
          else if (fn.isAsync) fnCtorType = 'AsyncFunction';
        }
      }
      const ctorVal = builtinCtorValue(ctx, fnCtorType, loc);
      if (ctorVal) return ctorVal;
    }
    return D.concrete(undefined, undefined, loc);
  }

  // --- Built-in prototypes: user extensions and unmodelled members ------------
  //
  // The TypeDB is the engine's knowledge of what built-in prototypes
  // contain, and that knowledge is partial by construction: the
  // platform grows, and nobody lists every member. So a name the
  // TypeDB does not know on a BUILT-IN receiver (a primitive, an
  // Array, a Map, a DOM node …) is not evidence that the property is
  // absent. Treating it as `undefined` made `(1.5).toFixed(2)` a
  // TypeError and silently discarded the rest of the program.
  //
  // The rule, applied by `propLookupForVariant`:
  //
  //   1. A property analysed code installed on the built-in prototype
  //      (`Array.prototype.last = function () {…}`) is found first.
  //   2. A TypeDB descriptor is used when there is one.
  //   3. Otherwise the result is an Opaque "unknown built-in member"
  //      that keeps the receiver's labels. Calling it is an ordinary
  //      unresolved call (`opaque-call`, soundness) whose result keeps
  //      receiver and argument labels.
  //
  // Only objects whose whole shape the engine tracks — plain user
  // objects and closures, whose only built-in ancestors are
  // `Object.prototype` / `Function.prototype` — answer `undefined`
  // for a name nobody defined.

  function builtinProtoId(typeName) {
    return 'builtin:' + typeName + '.prototype';
  }

  // Instance type → the chain of built-in prototypes it inherits from:
  // the type itself, its TypeDB `extends` ancestors, then `Object`.
  function builtinProtoChain(db, typeName) {
    const chain = [];
    const seen = new Set();
    let cur = typeName;
    while (typeof cur === 'string' && cur && !seen.has(cur)) {
      seen.add(cur);
      chain.push(cur);
      const td = dbType(db, cur);
      cur = (td && typeof td.extends === 'string') ? td.extends : null;
    }
    if (!seen.has('Object')) chain.push('Object');
    return chain;
  }

  // ECMA-262 §10.1.8.1 OrdinaryGet walks the *current* [[Prototype]] chain:
  // an intrinsic keeps its spec default parent (`intrinsicDefaultParentId`)
  // until analysed code replaces it via `Object.setPrototypeOf`,
  // `Reflect.setPrototypeOf` or the Annex B `__proto__` setter, which record
  // explicit `proto`/`protos`/`protoUnknown` on the heap cell.
  // Every object on the [[Prototype]] chain(s) starting at `startIds`, in
  // breadth-first order, following each heap cell's recorded prototypes (or
  // the intrinsic / allocation-kind default when none are recorded).
  // `unknown` is set when some link is a Proxy (§10.5.1 [[GetPrototypeOf]] /
  // §10.5.8 [[Get]] traps), an unknown [[Prototype]] (`protoUnknown`), or an
  // untracked non-intrinsic object, so callers must join an opaque value
  // (`protoOpaque` when recorded) for the unknown suffix of the chain.
  function dynamicProtoChainIds(ctx, state, startIds) {
    const db = ctx ? ctx.typeDB : null;
    const ids = [];
    const opaques = [];
    let unknown = false;
    let unbounded = false;
    const seen = new Set();
    const work = startIds.slice();
    for (let wi = 0; wi < work.length; wi++) {
      const id = work[wi];
      if (id === null) continue;
      if (typeof id !== 'string') { unknown = true; unbounded = true; continue; }
      if (seen.has(id)) continue;
      seen.add(id);
      ids.push(id);
      const c = state && state.heap ? D.overlayGet(state.heap, id) : null;
      if (c && c.kind === 'Proxy') { unknown = true; unbounded = true; continue; }
      if (c && c.protoUnknown) {
        unknown = true;
        const po = D.cellMeta(c, 'protoOpaque');
        if (po && po.kind !== D.V.BOTTOM) opaques.push(po);
        else unbounded = true;
      }
      if (id === 'builtin:Object.prototype') continue;
      let next = c ? D.cellProtos(c) : [];
      if (next.length === 0 && !(c && c.protoUnknown)) {
        const dp = intrinsicDefaultParentId(db, id);
        const cp = dp === undefined ? classProtoParentId(state, id) : undefined;
        if (dp !== undefined) {
          next = [dp];
        } else if (cp !== undefined) {
          // Class body members live in the Class cell's `protoFields`, which
          // field-map consumers of this chain do not read: report unknown.
          unknown = true;
          unbounded = true;
          next = [cp];
        } else if (c && typeof c.kind === 'string' && /^[A-Z]/.test(c.kind)) {
          next = [builtinProtoId(c.kind)];
        } else if (c && c.kind === 'object') {
          next = ['builtin:Object.prototype'];
        } else {
          unknown = true;
          unbounded = true;
        }
      }
      for (let ni = 0; ni < next.length; ni++) work.push(next[ni]);
    }
    return { ids, unknown, unbounded, opaques };
  }

  // Whether `protoId`'s heap cell records a [[Prototype]] other than its spec
  // default, i.e. `dynamicProtoChainIds` must replace a static TypeDB chain.
  function intrinsicProtoReplaced(ctx, state, protoId) {
    const c = state && state.heap ? D.overlayGet(state.heap, protoId) : null;
    if (!c) return false;
    if (c.kind === 'Proxy' || c.protoUnknown) return true;
    const ps = D.cellProtos(c);
    if (ps.length === 0) return false;
    const dp = intrinsicDefaultParentId(ctx ? ctx.typeDB : null, protoId);
    return !(ps.length === 1 && ps[0] === dp);
  }

  function flushDirectIndexOut(ctx, key, out) {
    const bulk = ctx && ctx._idxProtoDedup && ctx._idxProtoDedup.key === key &&
      ctx._idxProtoDedup.directBuf ? ctx._idxProtoDedup : null;
    if (bulk) {
      for (let i = 0; i < out.length; i++) {
        const v = out[i];
        if (v && v.kind !== D.V.BOTTOM && !bulk.directSeen.has(v)) {
          bulk.directSeen.add(v);
          bulk.directBuf.push(v);
        }
      }
      return D.bottom();
    }
    return D.joinMany(out, ctx.typeDB);
  }

  // Push every value a computed-key read `recv[key]` may inherit from the
  // objects on the current [[Prototype]] chain starting at `startIds` (own
  // data fields, `any` / computed-write summaries, accessors as opaque), plus
  // an opaque value for any unknown link. Returns the walked chain.
  function indexKeyCouldBeSymbol(ctx, state, key) {
    if (!key || key.kind === D.V.BOTTOM) return false;
    const protoNoCustomToPrim = (pid) => {
      if (!state || !state.heap) return true;
      const pc = D.overlayGet(state.heap, pid);
      if (!pc) return true;
      if (D.cellMeta(pc, 'anySymbol')) return false;
      if (pc.symbols && (hasOwn(pc.symbols, 'toPrimitive') || hasOwn(pc.symbols, 'any'))) return false;
      if (pc.symbolGetters && (hasOwn(pc.symbolGetters, 'toPrimitive') || hasOwn(pc.symbolGetters, 'any'))) return false;
      return true;
    };
    const jsonClosureClean = !(ctx && (ctx._opaqueMetaMutated || ctx._opaqueJsonOrProtoMutated)) &&
      protoCellStaysInJsonClosure(state, 'builtin:Object.prototype', false, true) &&
      protoCellStaysInJsonClosure(state, 'builtin:Array.prototype', false, true) &&
      protoCellStaysInJsonClosure(state, 'builtin:Function.prototype', false, true) &&
      protoCellStaysInJsonClosure(state, 'builtin:String.prototype', false, true) &&
      protoCellStaysInJsonClosure(state, 'builtin:Number.prototype', false, true) &&
      protoCellStaysInJsonClosure(state, 'builtin:Boolean.prototype', false, true) &&
      protoNoCustomToPrim('builtin:Object.prototype') &&
      protoNoCustomToPrim('builtin:Array.prototype') &&
      protoNoCustomToPrim('builtin:Function.prototype') &&
      protoNoCustomToPrim('builtin:String.prototype') &&
      protoNoCustomToPrim('builtin:Number.prototype') &&
      protoNoCustomToPrim('builtin:Boolean.prototype');
    const kvs = D.disjunctVariants(key);
    for (let i = 0; i < kvs.length; i++) {
      const kv = kvs[i];
      if (!kv || kv.kind === D.V.BOTTOM) continue;
      if (kv.kind === D.V.CONCRETE) {
        if (typeof kv.value === 'symbol') return true;
        continue;
      }
      if (kv.kind === D.V.ONE_OF) {
        if (!Array.isArray(kv.values) || kv.values.some(x => typeof x === 'symbol')) return true;
        continue;
      }
      if (kv.kind === D.V.INTERVAL || kv.kind === D.V.STR_PATTERN) continue;
      if (kv.kind === D.V.BOUND_METHOD && jsonClosureClean &&
          protoNoCustomToPrim(boundMethodCellKey(kv))) continue;
      if (kv.kind === D.V.OPAQUE) {
        if (kv.typeName === 'Symbol' || kv.typeName === 'symbol') return true;
        if (kv.jsonDecoded) continue;
        if (kv.jsonOrProto && jsonClosureClean) continue;
        const tns = (kv.typeName || (kv.typeNames && kv.typeNames.size > 0)) ? D.allTypeNames(kv) : null;
        if (tns && tns.size > 0) {
          let anySym = false;
          for (const tn of tns) {
            if (tn === 'String' || tn === 'string' || tn === 'Number' || tn === 'number' ||
                tn === 'Boolean' || tn === 'boolean' || tn === 'BigInt' || tn === 'bigint') continue;
            if (jsonClosureClean && (
                tn === 'GlobalObjectCtor' || tn === 'GlobalArrayCtor' || tn === 'GlobalFunctionCtor' ||
                tn === 'GlobalStringCtor' || tn === 'GlobalNumber' || tn === 'GlobalBoolean')) {
              const tdG = dbType(ctx ? ctx.typeDB : null, tn);
              const gKey = tdG && typeof tdG.builtinName === 'string' ? ('dom:global:' + tdG.builtinName) : null;
              if (!gKey || protoCellStaysInJsonClosure(state, gKey, false, true)) continue;
            }
            anySym = true;
            break;
          }
          if (!anySym) continue;
        }
        return true;
      }
      if (kv.kind === D.V.OBJECT && jsonClosureClean && valueStaysInJsonClosure(state, kv, true)) {
        continue;
      }
      return true;
    }
    return false;
  }

  function protoOpaqueReadValue(ctx, state, po, loc, isSymKey) {
    const poVars = po ? D.disjunctVariants(po) : [];
    if (!isSymKey && poVars.length > 0 && !(ctx && ctx._opaqueMetaMutated)) {
      const fpc = state && state.heap ? D.overlayGet(state.heap, 'builtin:Function.prototype') : null;
      const opc = state && state.heap ? D.overlayGet(state.heap, 'builtin:Object.prototype') : null;
      const badAcc = (c) => !!(c && (
        D.cellMeta(c, 'hasAccessor') || D.cellMeta(c, 'opaqueSource') ||
        (c.getters && Object.keys(c.getters).length > 0) ||
        (c.symbolGetters && Object.keys(c.symbolGetters).length > 0)
      ));
      const CLOSED_PO_CTORS = {
        GlobalObjectCtor:   { name: 'Object',   inst: 'Object',   numConsts: false },
        GlobalArrayCtor:    { name: 'Array',    inst: 'Array',    numConsts: false },
        GlobalFunctionCtor: { name: 'Function', inst: 'Function', numConsts: false },
        GlobalStringCtor:   { name: 'String',   inst: 'String',   numConsts: false },
        GlobalNumber:       { name: 'Number',   inst: 'Number',   numConsts: true  },
        GlobalBoolean:      { name: 'Boolean',  inst: 'Boolean',  numConsts: false },
      };
      if (!badAcc(fpc) && !badAcc(opc)) {
        const parts = [];
        let allClosed = true;
        for (let vi = 0; vi < poVars.length; vi++) {
          const pv = poVars[vi];
          if (!pv || pv.kind === D.V.BOTTOM) continue;
          if ((pv.kind === D.V.BOUND_METHOD) ||
              (pv.kind === D.V.OPAQUE && pv.jsonOrProto && pv.typeName === 'Function' &&
              !pv.domCell && !(pv.typeNames && pv.typeNames.size > 1))) {
            const pL = pv.labels;
            parts.push(
              D.concrete(undefined, undefined, loc, pL),
              Object.freeze(Object.assign({}, D.opaque(pv.assumptionIds || [], 'Function', loc, pL), { jsonOrProto: true })),
              D.opaque(pv.assumptionIds || [], 'String', loc, pL),
              D.interval(0, Infinity, loc, pL, true),
              D.opaque(pv.assumptionIds || [], 'GlobalFunctionCtor', loc, pL),
              D.objectRef('builtin:Function.prototype', 'Function', loc, pL)
            );
            const uw = readOpaqueWriteSummary(ctx, state, 'dom:__untracked_writes__', 'Function', D.opaque([], 'String', loc), null);
            if (uw && uw.kind !== D.V.BOTTOM) parts.push(pL && pL.size > 0 ? D.withLabels(uw, pL) : uw);
            continue;
          }
          if (pv.kind === D.V.OPAQUE && pv.typeName && hasOwn(CLOSED_PO_CTORS, pv.typeName) &&
              !pv.domCell && !(pv.typeNames && pv.typeNames.size > 1)) {
            const cm = CLOSED_PO_CTORS[pv.typeName];
            const gc = state && state.heap ? D.overlayGet(state.heap, 'dom:global:' + cm.name) : null;
            if (!badAcc(gc)) {
              const pL = pv.labels;
              parts.push(
                D.concrete(undefined, undefined, loc, pL),
                Object.freeze(Object.assign({}, D.opaque(pv.assumptionIds || [], 'Function', loc, pL), { jsonOrProto: true })),
                D.concrete(cm.name, 'string', loc, pL),
                cm.numConsts ? D.opaque(pv.assumptionIds || [], 'Number', loc, pL) : D.concrete(1, 'number', loc, pL),
                D.objectRef(builtinProtoId(cm.inst), cm.inst, loc, pL),
                D.objectRef('builtin:Function.prototype', 'Function', loc, pL),
                D.opaque(pv.assumptionIds || [], 'GlobalFunctionCtor', loc, pL)
              );
              if (gc && gc.fields) {
                for (const fk in gc.fields) {
                  if (gc.fields[fk] && gc.fields[fk].kind !== D.V.BOTTOM) {
                    parts.push(pL && pL.size > 0 ? D.withLabels(gc.fields[fk], pL) : gc.fields[fk]);
                  }
                }
              }
              const gCw = gc ? D.cellMeta(gc, 'computedWrite') : null;
              if (gCw && gCw.kind !== D.V.BOTTOM) parts.push(pL && pL.size > 0 ? D.withLabels(gCw, pL) : gCw);
              const uw = readOpaqueWriteSummary(ctx, state, 'dom:__untracked_writes__', pv.typeName, D.opaque([], 'String', loc), null);
              if (uw && uw.kind !== D.V.BOTTOM) parts.push(pL && pL.size > 0 ? D.withLabels(uw, pL) : uw);
              continue;
            }
          }
          allClosed = false;
          break;
        }
        if (allClosed && parts.length > 0) {
          return D.joinMany(parts, ctx ? ctx.typeDB : null);
        }
      }
    }
    const base = D.opaque((po && po.assumptionIds) || [], null, loc, po && po.labels);
    if (!isSymKey && po && !(ctx && ctx._opaqueJsonOrProtoMutated) &&
        valueStaysInJsonClosure(state, po, true) &&
        protoCellStaysInJsonClosure(state, 'builtin:Object.prototype', false, true) &&
        protoCellStaysInJsonClosure(state, 'builtin:Array.prototype', false, true) &&
        protoCellStaysInJsonClosure(state, 'builtin:Function.prototype', false, true) &&
        protoCellStaysInJsonClosure(state, 'builtin:String.prototype', false, true) &&
        protoCellStaysInJsonClosure(state, 'builtin:Number.prototype', false, true) &&
        protoCellStaysInJsonClosure(state, 'builtin:Boolean.prototype', false, true)) {
      return Object.freeze(Object.assign({}, base, { jsonOrProto: true }));
    }
    return base;
  }

  function pushProtoChainIndexMatches(ctx, state, startIds, key, readPat, out, loc) {
    const ch = dynamicProtoChainIds(ctx, state, startIds);
    const dedup = ctx && ctx._idxProtoDedup && ctx._idxProtoDedup.heap === state.heap &&
      ctx._idxProtoDedup.key === key ? ctx._idxProtoDedup : null;
    for (let pi = 0; pi < ch.ids.length; pi++) {
      const pid = ch.ids[pi];
      if (dedup) {
        const dkN = 'W:N:' + pid;
        const dk = readPat ? ('W:P:' + pid) : dkN;
        if (dedup.seen.has(dkN) || (readPat && dedup.seen.has(dk))) continue;
        dedup.seen.add(dk);
      }
      const pc = state.heap ? D.overlayGet(state.heap, pid) : null;
      if (!pc) continue;
      if (pc.fields) {
        for (const pk in pc.fields) {
          if (readPat && !strPatternMatches(readPat, pk)) continue;
          if (!numericKeyCouldMatchProp(key, pk)) continue;
          const fv = pc.fields[pk];
          if (fv && fv.kind !== D.V.BOTTOM) out.push(tagProtoPollutionRead(ctx, fv, pid, pk, loc));
        }
      }
      const anyV = D.cellMeta(pc, 'any');
      if (anyV && anyV.kind !== D.V.BOTTOM) out.push(tagProtoPollutionRead(ctx, anyV, pid, null, loc));
      const pCw = D.cellMeta(pc, 'computedWrite');
      if (pCw && pCw.kind !== D.V.BOTTOM) {
        const pCwKey = D.cellMeta(pc, 'computedWriteKey');
        const pCwPat = pCwKey ? strPatternOfKey(pCwKey) : null;
        if (!keyDisjointFromPattern(key, readPat, pCwPat)) {
          out.push(tagProtoPollutionRead(ctx, pCw, pid, null, loc));
        }
      }
      if (pc.getters) {
        for (const pk in pc.getters) {
          if (readPat && !strPatternMatches(readPat, pk)) continue;
          if (!numericKeyCouldMatchProp(key, pk)) continue;
          out.push(D.opaque([], null, loc));
        }
      }
    }
    if (ch.unknown) {
      if (ch.unbounded || ch.opaques.length === 0) out.push(D.opaque([], null, loc));
      const keyMayBeSym = indexKeyCouldBeSymbol(ctx, state, key);
      for (let oi = 0; oi < ch.opaques.length; oi++) {
        out.push(protoOpaqueReadValue(ctx, state, ch.opaques[oi], loc, keyMayBeSym));
      }
    }
    return ch;
  }

  // [[Prototype]] chain start of a standard global constructor object whose
  // own properties live on `dom:global:<Name>` (`gc`): %Function.prototype%
  // unless analysed code replaced it (an unknown replacement pushes an opaque
  // member value into `out`).
  function ctorGlobalProtoStart(gc, out, loc, ctx, state, isSymKey) {
    if (!gc) return ['builtin:Function.prototype'];
    if (gc.kind === 'Proxy') {
      out.push(D.opaque([], null, loc));
    } else if (gc.protoUnknown) {
      const po = D.cellMeta(gc, 'protoOpaque');
      out.push((po && po.kind !== D.V.BOTTOM && ctx && state)
        ? protoOpaqueReadValue(ctx, state, po, loc, isSymKey)
        : D.opaque([], null, loc));
    }
    const gps = D.cellProtos(gc);
    return gps.length > 0 ? gps : ['builtin:Function.prototype'];
  }

  // `X.prototype` for a TypeDB constructor / interface global: the
  // instance type is what `new X()` returns, else the declared
  // `builtinName`.
  function builtinInstanceTypeOfCtor(db, ctorVal) {
    if (!db || !ctorVal || !ctorVal.typeName) return null;
    const td = dbType(db, ctorVal.typeName);
    if (!td || td.noPrototype) return null;
    if (typeof td.prototypeName === 'string') return td.prototypeName;
    if (typeof td.builtinName === 'string' && (td.construct || td.call) && dbType(db, td.builtinName)) {
      return td.builtinName;
    }
    if (td.construct && typeof td.construct.returnType === 'string') return td.construct.returnType;
    if (td.call && typeof td.call.returnType === 'string' && typeof td.builtinName === 'string') {
      return td.call.returnType;
    }
    if (typeof td.builtinName === 'string' && (td.construct || td.call)) return td.builtinName;
    return null;
  }

  function resolveSplitRootForSym(ctx, symName) {
    if (!ctx || !ctx._symbolTable || !symName) return symName;
    const meta = ctx._symbolTable[symName];
    if (meta && meta.parent && ctx._symbolTable[meta.parent] && ctx._symbolTable[meta.parent].splitRoot) {
      return meta.parent;
    }
    if (meta && meta.splitRoot) return symName;
    for (const k in ctx._symbolTable) {
      const m = ctx._symbolTable[k];
      if (m && m.splitRoot && m.splitSourceSorts && hasOwn(m.splitSourceSorts, symName)) {
        return k;
      }
    }
    return symName;
  }

  function extractWriteKeySymbol(ctx, keyVal) {
    if (!keyVal) return null;
    const rawSymFromFormula = (f) => {
      if (!f) return null;
      if (f.symName) return f.symName;
      if (f.sorts) {
        const ks = Object.keys(f.sorts);
        if (ks.length === 1) return ks[0];
      }
      return null;
    };
    const resolveKeySym = (symName) => {
      if (!symName || !ctx || !ctx._symbolTable) return symName || null;
      const meta = ctx._symbolTable[symName];
      // Preserve a non-zero split element (e.g. `pointer.split('/').slice(1)`
      // yields elements starting at splitIndex=1) so PoC synthesis knows a
      // leading separator is required; index 0 collapses to the split root.
      if (meta && meta.parent && ctx._symbolTable[meta.parent] &&
          ctx._symbolTable[meta.parent].splitRoot) {
        return (typeof meta.splitIndex === 'number' && meta.splitIndex > 0)
          ? symName
          : meta.parent;
      }
      return resolveSplitRootForSym(ctx, symName);
    };
    const directRaw = rawSymFromFormula(D.valueFormula(keyVal));
    if (directRaw) return resolveKeySym(directRaw);
    if (typeof keyVal._keySourceSym === 'string' && keyVal._keySourceSym.length > 0) {
      return resolveKeySym(keyVal._keySourceSym);
    }
    if (keyVal.kind === D.V.DISJUNCT && Array.isArray(keyVal.variants)) {
      let commonSplitRoot = null;
      let minSplitIdx = Infinity;
      let minSplitSym = null;
      let allSplit = false;
      let commonOther = null;
      let commonKeySrc = null;
      for (let i = 0; i < keyVal.variants.length; i++) {
        const v = keyVal.variants[i];
        const raw = rawSymFromFormula(D.valueFormula(v));
        if (raw && ctx && ctx._symbolTable) {
          const m = ctx._symbolTable[raw];
          if (m && m.parent && ctx._symbolTable[m.parent] && ctx._symbolTable[m.parent].splitRoot) {
            if (commonSplitRoot === null) { commonSplitRoot = m.parent; allSplit = true; }
            else if (commonSplitRoot !== m.parent) { allSplit = false; commonSplitRoot = ''; }
            const idx = typeof m.splitIndex === 'number' ? m.splitIndex : 0;
            if (idx < minSplitIdx) { minSplitIdx = idx; minSplitSym = raw; }
          } else {
            const s = resolveSplitRootForSym(ctx, raw);
            if (s) {
              if (commonOther === null) commonOther = s;
              else if (commonOther !== s) commonOther = '';
            }
          }
        }
        if (v && typeof v._keySourceSym === 'string' && v._keySourceSym.length > 0) {
          if (commonKeySrc === null) commonKeySrc = v._keySourceSym;
          else if (commonKeySrc !== v._keySourceSym) commonKeySrc = '';
        }
      }
      if (allSplit && commonSplitRoot) {
        return (minSplitIdx > 0 && minSplitIdx < Infinity && minSplitSym)
          ? minSplitSym
          : commonSplitRoot;
      }
      if (commonOther) return commonOther;
      if (commonKeySrc) return resolveKeySym(commonKeySrc);
    }
    // Fallback for loop-widened split/key strings: trace assumptionIds back to
    // the originating source delivery & symbol table entry (e.g. `path.split('.')`).
    const ids = keyVal.assumptionIds;
    if (ctx && ctx._deliveryByAssumptionId && ctx._symbolTable && ids && ids.length > 0) {
      for (let i = ids.length - 1; i >= 0; i--) {
        const deliv = ctx._deliveryByAssumptionId[ids[i]];
        if (!deliv) continue;
        for (const symName in ctx._symbolTable) {
          const m = ctx._symbolTable[symName];
          if (!m || m.parent || m.splitRoot) continue;
          if (deliv.queryParam && m.queryParam === deliv.queryParam && m.delivery === deliv.delivery) {
            return resolveSplitRootForSym(ctx, symName);
          }
          if (deliv.storageKey && m.storageKey === deliv.storageKey && m.delivery === deliv.delivery) {
            return resolveSplitRootForSym(ctx, symName);
          }
          if (deliv.cookieKey && m.cookieKey === deliv.cookieKey && m.delivery === deliv.delivery) {
            return resolveSplitRootForSym(ctx, symName);
          }
          if (!deliv.queryParam && !deliv.storageKey && !deliv.cookieKey &&
              deliv.delivery && m.delivery === deliv.delivery) {
            return resolveSplitRootForSym(ctx, symName);
          }
        }
      }
    }
    return null;
  }

  function inferProtoKeyPaths(targetObjId, targetVariant) {
    const byKey = new Map();
    const pushPath = (arr, coercedNonString) => {
      const k = arr.join('.');
      const prev = byKey.get(k);
      if (!prev) {
        byKey.set(k, { keyPath: Object.freeze(arr), keyCoercedNonString: !!coercedNonString });
      } else if (prev.keyCoercedNonString && !coercedNonString) {
        // Direct string path is reachable, so non-string coercion is not required.
        byKey.set(k, { keyPath: prev.keyPath, keyCoercedNonString: false });
      }
    };
    const pps = targetVariant && Array.isArray(targetVariant._protoPath) ? targetVariant._protoPath : null;
    if (pps && pps.length > 0) {
      for (let i = 0; i < pps.length; i++) {
        const rawTag = pps[i];
        const coerced = typeof rawTag === 'string' && rawTag.endsWith(':coerced');
        const tag = coerced ? rawTag.slice(0, -':coerced'.length) : rawTag;
        if (tag === '__proto__') pushPath(['__proto__'], coerced);
        else if (tag === 'constructor.prototype') pushPath(['constructor', 'prototype'], coerced);
        else if (tag) pushPath([tag], coerced);
      }
    }
    if (byKey.size === 0 && targetVariant && targetVariant.implicitProtoKey) {
      if (targetVariant.implicitProtoKey === '__proto__') pushPath(['__proto__'], false);
      else if (targetVariant.implicitProtoKey === 'prototype') pushPath(['constructor', 'prototype'], false);
    }
    if (byKey.size === 0) {
      const fallbackName = (typeof targetObjId === 'string' && targetObjId.startsWith('builtin:'))
        ? targetObjId.slice('builtin:'.length)
        : 'Object.prototype';
      pushPath([fallbackName], false);
    }
    return Array.from(byKey.values());
  }

  function valueHasObjectRef(v) {
    if (!v || v.kind === D.V.BOTTOM) return false;
    if (v.kind === D.V.OBJECT || v.kind === D.V.CLOSURE || v.boundCall) return true;
    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      for (let i = 0; i < v.variants.length; i++) {
        const vv = v.variants[i];
        if (vv && (vv.kind === D.V.OBJECT || vv.kind === D.V.CLOSURE || vv.boundCall)) return true;
      }
    }
    return false;
  }

  const attachViaIfFlowCarrier = D.attachViaIfFlowCarrier;

  // Record provenance whenever a tainted value or object/array container write
  // mutates a built-in prototype cell (`builtin:Object.prototype`,
  // `builtin:Array.prototype`, …). Zero overhead when built-in prototypes are
  // untouched.
  function recordProtoPollutionWrite(ctx, targetObjId, targetVariant, propName, keyVal, val, loc) {
    if (!ctx || typeof targetObjId !== 'string' || !targetObjId.startsWith('builtin:')) return;
    const hasDirectLabels = !!(val && val.labels && val.labels.size > 0);
    const hasObjRef = !!(val && valueHasObjectRef(val));
    if (!hasDirectLabels && !hasObjRef) return;
    if (!ctx._protoWrites) ctx._protoWrites = new Map();
    let list = ctx._protoWrites.get(targetObjId);
    if (!list) {
      list = [];
      ctx._protoWrites.set(targetObjId, list);
    }
    const targetName = targetObjId.slice('builtin:'.length);
    const writeProp = (typeof propName === 'string' && propName.length > 0) ? propName : null;
    const writeKeySymbol = writeProp === null ? extractWriteKeySymbol(ctx, keyVal) : null;
    const keyPaths = inferProtoKeyPaths(targetObjId, targetVariant);
    const valLabels = hasDirectLabels ? Array.from(val.labels) : [];
    const locKey = loc ? (loc.file + ':' + loc.pos) : '';
    for (let ki = 0; ki < keyPaths.length; ki++) {
      const kpInfo = keyPaths[ki];
      const kp = kpInfo.keyPath;
      const dupKey = targetName + '|' + (writeProp || '') + '|' + kp.join('.') + '|' + locKey + '|' + (writeKeySymbol || '');
      let existing = null;
      for (let i = 0; i < list.length; i++) {
        if (list[i]._key === dupKey) { existing = list[i]; break; }
      }
      if (existing) {
        const prevSize = existing.valLabels.size;
        for (let li = 0; li < valLabels.length; li++) existing.valLabels.add(valLabels[li]);
        let mutated = existing.valLabels.size !== prevSize;
        if (hasObjRef && !existing.hasObjWrite) {
          existing.hasObjWrite = true;
          mutated = true;
        }
        if (!kpInfo.keyCoercedNonString && existing.keyCoercedNonString) {
          existing.keyCoercedNonString = false;
          mutated = true;
        }
        if (mutated) list._ver = (list._ver || 0) + 1;
      } else {
        list.push({
          _key: dupKey,
          target: targetName,
          keyPath: kp,
          keyCoercedNonString: !!kpInfo.keyCoercedNonString,
          writeProp,
          writeKeySymbol,
          writeLoc: loc || null,
          valLabels: new Set(valLabels),
          hasObjWrite: hasObjRef,
        });
        list._ver = (list._ver || 0) + 1;
      }
    }
  }

  // Tag a tainted value or object/array reference inherited from a polluted
  // built-in prototype cell with structured `prototype-pollution` `ViaStep`
  // records so both direct and nested (`({}).nested.html`, `({}).arr`) reads
  // carry prototype-pollution provenance.
  function tagProtoPollutionRead(ctx, val, protoObjId, propName, loc) {
    if (!ctx || !ctx._protoWrites || !val || val.kind === D.V.BOTTOM) return val;
    const hasDirectLabels = !!(val.labels && val.labels.size > 0);
    const hasObjRef = valueHasObjectRef(val);
    if (!hasDirectLabels && !hasObjRef) return val;
    if (typeof protoObjId !== 'string' || !protoObjId.startsWith('builtin:')) return val;
    const writes = ctx._protoWrites.get(protoObjId);
    if (!writes || writes.length === 0) return val;
    const readProp = (typeof propName === 'string' && propName.length > 0) ? propName : null;
    const labelSig = !hasDirectLabels ? ''
      : (val.labels.size === 1
        ? val.labels.values().next().value
        : Array.from(val.labels).sort().join('\x01'));
    const locKey = loc ? ((loc.file || '') + ':' + (loc.pos != null ? loc.pos : '')) : '';
    const ver = writes._ver || 0;
    const cacheKey = protoObjId + '\0' + (readProp || '') + '\0' + locKey + '\0' + ver + '\0' + labelSig + '\0' + (hasObjRef ? '1' : '0');
    let cache = ctx._protoReadCache;
    if (!cache) {
      cache = new Map();
      ctx._protoReadCache = cache;
    } else if (cache.size > 8192) {
      cache.clear();
    }
    let entry = cache.get(cacheKey);
    if (entry === undefined) {
      const steps = [];
      for (let i = 0; i < writes.length; i++) {
        const w = writes[i];
        if (w.writeProp !== null && readProp !== null && w.writeProp !== readProp) continue;
        let matched = !!(hasObjRef && w.hasObjWrite);
        if (!matched && hasDirectLabels) {
          for (const l of val.labels) {
            if (w.valLabels.has(l)) { matched = true; break; }
          }
        }
        if (!matched) continue;
        const step = {
          kind: 'prototype-pollution',
          target: w.target,
          property: readProp || w.writeProp || null,
          keyPath: w.keyPath,
          writeLoc: w.writeLoc || null,
          readLoc: loc || null,
          writeKeySymbol: w.writeKeySymbol || null,
        };
        if (w.keyCoercedNonString) step.keyCoercedNonString = true;
        steps.push(Object.freeze(step));
      }
      entry = steps.length > 0
        ? { steps: Object.freeze(steps), valMap: new WeakMap() }
        : { steps: null, valMap: null };
      cache.set(cacheKey, entry);
    }
    if (!entry.steps) return val;
    const cachedVal = entry.valMap.get(val);
    if (cachedVal !== undefined) return cachedVal;
    const tagged = attachViaIfFlowCarrier(val, entry.steps);
    entry.valMap.set(val, tagged);
    return tagged;
  }

  // A property that analysed code defined on a built-in prototype the
  // receiver inherits from. Returns the stored Value or undefined.
  // Gated on `ctx._builtinProtoTouched`, which is set the first time
  // the program evaluates any `X.prototype` of a built-in.
  function lookupUserBuiltinProto(ctx, state, typeName, propName, mapName, loc) {
    if (!ctx || !ctx._builtinProtoTouched || !typeName || !state || !state.heap) return undefined;
    const targetMap = mapName || 'fields';
    const chain = builtinProtoChain(ctx.typeDB, typeName);
    const db = ctx.typeDB;
    const hasSpecMember = !!(db && typeof propName === 'string' &&
      (TDB.lookupProp(db, typeName, propName) || TDB.lookupMethod(db, typeName, propName)));
    for (let i = 0; i < chain.length; i++) {
      const protoId = builtinProtoId(chain[i]);
      const cell = D.overlayGet(state.heap, protoId);
      const hit = D.cellMapGet(cell, targetMap, propName);
      if (hit !== undefined) {
        return tagProtoPollutionRead(ctx, hit, protoId, propName, loc);
      }
      // ECMA-262 §10.1.8.1: own built-in properties/methods on `chain[i].prototype`
      // (e.g. `Array.prototype.forEach`, `String.prototype.slice`) resolve on
      // `chain[i].prototype` itself before walking its `[[Prototype]]`, so
      // mutating `chain[i].prototype.__proto__` never shadows or deletes them.
      if (targetMap === 'fields' && typeof propName === 'string' && propName.length > 0) {
        const ownTd = db ? dbType(db, chain[i]) : null;
        const ownSpecOnLink = propName === 'constructor' ||
          !!(ownTd && ((ownTd.methods && hasOwn(ownTd.methods, propName)) ||
                       (ownTd.props && hasOwn(ownTd.props, propName))));
        if (ownSpecOnLink) return undefined;
      }
      const replaced = !!cell && protoId !== 'builtin:Object.prototype' && intrinsicProtoReplaced(ctx, state, protoId);
      let cwPart = null;
      if (targetMap === 'fields' && cell && typeof propName === 'string' && propName.length > 0 &&
          !hasSpecMember && propName !== 'constructor' && propName !== '__proto__') {
        const cw = D.cellMeta(cell, 'computedWrite');
        if (cw && cw.kind !== D.V.BOTTOM) {
          const cwKey = D.cellMeta(cell, 'computedWriteKey');
          if (cwKeyCouldMatchProp(cwKey, propName)) {
            const taggedCw = tagProtoPollutionRead(ctx, cw, protoId, propName, loc);
            if (!replaced) return D.join(taggedCw, D.concrete(undefined, undefined, null), db);
            cwPart = taggedCw;
          }
        }
      }
      // ECMA-262 §10.1.8.1: once analysed code replaced this intrinsic's
      // [[Prototype]], the rest of the lookup follows the recorded chain
      // (joining every candidate link soundly over-approximates shadowing).
      if (replaced) {
        const parts = cwPart ? [cwPart] : [];
        const ch = dynamicProtoChainIds(ctx, state, cell.protoUnknown ? [] : D.cellProtos(cell));
        for (let ci = 0; ci < ch.ids.length; ci++) {
          const cid = ch.ids[ci];
          const cc = D.overlayGet(state.heap, cid);
          const cHit = D.cellMapGet(cc, targetMap, propName);
          if (cHit !== undefined) parts.push(tagProtoPollutionRead(ctx, cHit, cid, propName, loc));
          if (cc && cc.getters && targetMap === 'fields' && hasOwn(cc.getters, propName)) parts.push(D.opaque([], null, loc));
          const isIntrinsic = cid.startsWith('builtin:') && cid.endsWith('.prototype');
          const owner = isIntrinsic ? cid.slice(8, -10) : null;
          const specMember = !!(owner && (propName === 'constructor' || propName === '__proto__' ||
            (db && typeof propName === 'string' && (TDB.lookupProp(db, owner, propName) || TDB.lookupMethod(db, owner, propName)))));
          if (specMember && cHit === undefined) {
            const isStdJsonOwner = owner === 'Object' || owner === 'Array' || owner === 'Function' ||
              owner === 'String' || owner === 'Number' || owner === 'Boolean';
            let sv = D.opaque([], null, loc);
            if (isStdJsonOwner && targetMap === 'fields' && !(ctx && ctx._opaqueJsonOrProtoMutated)) {
              sv = Object.freeze(Object.assign({}, sv, { jsonOrProto: true }));
            }
            parts.push(sv);
          }
          if (cc && targetMap === 'fields' && !specMember && typeof propName === 'string' && propName.length > 0) {
            const ccw = D.cellMeta(cc, 'computedWrite');
            if (ccw && ccw.kind !== D.V.BOTTOM && cwKeyCouldMatchProp(D.cellMeta(cc, 'computedWriteKey'), propName)) {
              parts.push(tagProtoPollutionRead(ctx, ccw, cid, propName, loc));
            }
          }
        }
        if (cell.kind === 'Proxy' || cell.protoUnknown || ch.unknown) {
          const pos = ch.opaques.slice();
          const po = D.cellMeta(cell, 'protoOpaque');
          const cellUnbounded = cell.kind === 'Proxy' || (cell.protoUnknown && !(po && po.kind !== D.V.BOTTOM));
          if (po && po.kind !== D.V.BOTTOM) pos.push(po);
          if (cellUnbounded || ch.unbounded || pos.length === 0) parts.push(D.opaque([], null, loc));
          const isSymMap = targetMap === 'symbols';
          for (let oi = 0; oi < pos.length; oi++) parts.push(protoOpaqueReadValue(ctx, state, pos[oi], loc, isSymMap));
        }
        if (parts.length === 0) return undefined;
        parts.push(D.concrete(undefined, undefined, loc));
        return D.joinMany(parts, db);
      }
    }
    return undefined;
  }

  // Opaque stand-in for a member of a built-in the TypeDB has no
  // descriptor for. Keeps the receiver's labels so a derived value
  // (`re.source`, `n.toFixed(2)`) stays tainted.
  function unknownBuiltinMember(obj, ownerType, propName, loc) {
    return Object.freeze(Object.assign(
      {},
      D.opaque(obj.assumptionIds || [], null, loc, obj.labels),
      { unknownMemberOf: ownerType || null, unknownMemberName: propName }
    ));
  }

  // Helper for applyGetIndex: largest integer key present in a
  // heap-cell fields map, or null if none. Used by the Interval
  // narrowing path to decide whether the interval's upper bound
  // escapes the cell and the `undefined`-on-out-of-bounds join
  // should be added.
  function highestNumericKey(fields) {
    let hi = null;
    for (const k in fields) {
      const n = Number(k);
      if (!Number.isFinite(n) || !Number.isInteger(n)) continue;
      if (hi === null || n > hi) hi = n;
    }
    return hi;
  }

  // applyGetIndex — `obj[key]`. Fans out over Disjunct receivers
  // the same way applyGetProp does, then joins the per-variant
  // results.
  //
  // The fan-out is not cosmetic. An imprecise read over an array
  // joins EVERY field, and an array cell holds `length` alongside
  // its elements — so `arr[k]` with an unknown key yields
  // Disjunct(element, number). Without fanning out, a second read
  // on that value (`arr[j][k]`, or any nested container walked by
  // a for-of) hit the "unresolved target" fallback and dropped the
  // taint entirely.
  function getMultiUseRegSet(fn) {
    if (!fn || !fn.cfg || !fn.cfg.blocks) return null;
    if (fn._multiUseRegSet !== undefined) return fn._multiUseRegSet;
    const counts = new Map();
    const bump = (r) => {
      if (typeof r === 'string' && r.length > 1 && r.charCodeAt(0) === 37) {
        counts.set(r, (counts.get(r) || 0) + 1);
      }
    };
    const scanObj = (obj, skipDest) => {
      if (!obj || typeof obj !== 'object') return;
      for (const k in obj) {
        if (skipDest && k === 'dest') continue;
        const v = obj[k];
        if (typeof v === 'string') {
          bump(v);
        } else if (Array.isArray(v)) {
          for (let i = 0; i < v.length; i++) {
            const it = v[i];
            if (typeof it === 'string') bump(it);
            else if (it && typeof it === 'object') {
              if (typeof it.value === 'string') bump(it.value);
              if (typeof it.key === 'string') bump(it.key);
            }
          }
        }
      }
    };
    const blocks = fn.cfg.blocks;
    const iter = (blocks instanceof Map) ? blocks.values() : Object.values(blocks);
    for (const blk of iter) {
      if (!blk) continue;
      if (Array.isArray(blk.instructions)) {
        for (let i = 0; i < blk.instructions.length; i++) {
          scanObj(blk.instructions[i], true);
        }
      }
      if (blk.terminator) scanObj(blk.terminator, false);
    }
    const multi = new Set();
    for (const [r, c] of counts) {
      if (c >= 2) multi.add(r);
    }
    fn._multiUseRegSet = multi;
    return multi;
  }

  async function applyGetIndex(ctx, state, instr, noSplit) {
    const loc = instrLoc(ctx, instr);
    let obj = D.getReg(state, instr.object);
    let key = D.getReg(state, instr.key);
    if (key && ((key.kind === D.V.OBJECT && key.objId) ||
        (key.kind === D.V.DISJUNCT && D.disjunctVariants(key).some(v => v && v.kind === D.V.OBJECT && v.objId)))) {
      const kr = await coerceObjectToPrimitive(ctx, state, instr, key, 'string', loc);
      state = kr.state;
      if (kr.value && kr.value !== key) key = kr.value;
    }
    if (instr.superProp && key) {
      const isSymKey = !!(key.kind === D.V.OPAQUE && key.typeName === 'Symbol');
      const keyCands = isSymKey
        ? [key.symbolName || 'any']
        : extractStringCandidates(key);
      if (keyCands.length > 0) {
        let joined = null;
        let curSt = state;
        for (const ks of keyCands) {
          const subInstr = {
            op: OP.GET_PROP,
            dest: instr.dest,
            object: instr.object,
            propName: ks,
            propKind: isSymKey ? 'symbol' : undefined,
            superProp: true,
            superFallbackThis: instr.superFallbackThis,
            superIsProtoObj: instr.superIsProtoObj,
            _id: instr._id,
          };
          curSt = await applyGetProp(ctx, curSt, subInstr);
          const v = D.getReg(curSt, instr.dest);
          if (v && v.kind !== D.V.BOTTOM) joined = joined ? D.join(joined, v) : v;
        }
        return D.setReg(curSt, instr.dest, joined || D.concrete(undefined, undefined, loc));
      }
    }
    const keyIsPromiseMethod = key && key.kind === D.V.CONCRETE &&
      typeof key.value === 'string' && PROMISE_METHODS.has(key.value);
    if (obj && !keyIsPromiseMethod) {
      obj = unwrapPromiseValue(obj);
    }
    const nullThrow = receiverNullishThrowKind(obj);
    if (nullThrow === 'definite') {
      state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
      return D.setReg(state, instr.dest, D.bottom());
    }
    if (nullThrow === 'may') state = markMayThrow(state);
    let dynEntry = null;
    let dynKeyHit = null;
    if (!instr.superProp && state.dynIdx) {
      const oRef = resolveDynRef(ctx, state, instr.object);
      const kRef = resolveDynRef(ctx, state, instr.key);
      if (oRef && kRef) {
        const dk = oRef.key + '\0' + kRef.key;
        if (hasOwn(state.dynIdx, dk)) {
          dynEntry = state.dynIdx[dk];
          dynKeyHit = dk;
          if (ctx && ctx._entryDynIdxKeys && ctx._entryDynIdxKeys.has(dk)) {
            ctx._entryDynIdxHit = true;
          }
          // `_opaqueMetaMutated` is flow-insensitive and may have been set
          // after the entry was made: JSON-opaque coverage no longer holds.
          if (ctx._opaqueMetaMutated && dynEntry.coveredObjIds &&
              (dynEntry.coveredObjIds.indexOf(D.OPAQUE_JSON_COV_ID) !== -1 ||
               dynEntry.coveredObjIds.indexOf(D.OPAQUE_JSON_OR_PROTO_COV_ID) !== -1)) {
            dynEntry = null;
            dynKeyHit = null;
          }
        }
        if (dynEntry) {
          if (!dynEntry.partial) {
            let hitSt = D.setReg(state, instr.dest, dynEntry.val);
            if (instr.dest != null && instr.dest !== instr.object && instr.dest !== instr.key) {
              hitSt = D.addDynIdxSameValReg(hitSt, dk, instr.dest);
            }
            return hitSt;
          }
        }
      }
    }
    const splitDisjunctSpecialReceiver = async (baseSt, spKeyStr) => {
      if (spKeyStr !== 'constructor' && spKeyStr !== '__proto__' && spKeyStr !== 'prototype') return null;
      const curObj = D.getReg(baseSt, instr.object);
      if (!curObj || curObj.kind !== D.V.DISJUNCT ||
          !Array.isArray(curObj.variants) || curObj.variants.length < 2) {
        return null;
      }
      const curFn = (ctx && ctx.module && ctx._currentFnId != null)
        ? getFunctionById(ctx.module, ctx._currentFnId)
        : null;
      const multiSet = getMultiUseRegSet(curFn);
      if (!multiSet || !multiSet.has(instr.object)) return null;
      const buckets = new Map();
      let hasIntact = false;
      for (let vi = 0; vi < curObj.variants.length; vi++) {
        const v = curObj.variants[vi];
        if (!v || v.kind === D.V.BOTTOM) continue;
        let bKey = 'other';
        if (v.kind === D.V.OBJECT && v.objId) {
          const cell = D.overlayGet(baseSt.heap, v.objId);
          const hasOwnField = !!(cell && cell.fields && cell.fields[spKeyStr] !== undefined);
          const hasMatchCw = !!(cell && D.cellMeta(cell, 'computedWrite') &&
            cwKeyCouldMatchProp(D.cellMeta(cell, 'computedWriteKey'), spKeyStr));
          const hasOpaqueSrc = !!(cell && D.cellMeta(cell, 'opaqueSource'));
          const isArrLike = !!(cell && (cell.kind === 'Array' || cell.kind === 'TypedArray' || cell.kind === 'Arguments'));
          const hasNonIdxAny = !!(cell && !isArrLike && D.cellMeta(cell, 'any'));
          const isBuiltinId = v.objId.startsWith('builtin:');
          const hasCustomProto = !!(cell && (
            cell.protoUnknown ||
            (cell.nullProto && v.objId !== 'builtin:Object.prototype') ||
            (!isBuiltinId && D.cellProtos(cell).length > 0) ||
            (isBuiltinId && v.objId !== 'builtin:Object.prototype' &&
              D.cellProtos(cell).some(p => p !== 'builtin:Object.prototype'))
          ));
          if (!hasOwnField && !hasMatchCw && !hasOpaqueSrc && !hasNonIdxAny && !hasCustomProto) {
            if (isBuiltinId) {
              bKey = 'intact:' + v.objId;
            } else {
              const bk = (cell && cell.kind === 'Array') || v.typeName === 'Array' ? 'Array'
                : ((cell && cell.kind === 'Function') ? 'Function' : 'Object');
              bKey = 'intact:' + bk;
            }
            hasIntact = true;
          } else {
            bKey = 'custom';
          }
        }
        let arr = buckets.get(bKey);
        if (!arr) { arr = []; buckets.set(bKey, arr); }
        arr.push(v);
      }
      if (!hasIntact || buckets.size < 2 || buckets.size > 4) return null;
      const frozenBase = D.freezeState(baseSt);
      const outSplits = [];
      for (const bVars of buckets.values()) {
        const bVal = bVars.length === 1 ? bVars[0] : D.disjunct(bVars, loc);
        let bSt = D.refineReg(frozenBase, instr.object, bVal);
        bSt = await applyGetIndex(ctx, bSt, instr, true);
        outSplits.push(bSt);
      }
      return outSplits.length >= 2 ? outSplits : null;
    };
    // ECMA-262 §14.7.5.9 (EnumerateObjectProperties) + §B.2.2.1.2 (`__proto__`
    // setter on `Object.prototype`): intrinsic `Object.prototype.__proto__`,
    // `*.prototype.constructor`, and `Function.prototype` are non-enumerable.
    // When `key` is proven to be an enumerable property name of `instr.object`
    // (`ownKeyOf` or `forInOf`) and is narrowed to `'__proto__'`, `'constructor'`,
    // or `'prototype'`, drop any `ObjectRef` receiver variant that definitely
    // cannot yield an enumerable property of that name.
    const canCellHaveOwnEnumSpecialKey = (st, cell, objId, sk) => {
      if (!cell) {
        if (typeof objId === 'string' && objId.startsWith('builtin:') && objId.endsWith('.prototype')) {
          return false;
        }
        return true;
      }
      if (cell.kind === 'Proxy' || D.cellMeta(cell, 'opaqueSource') ||
          D.cellMeta(cell, 'widened') || D.cellMeta(cell, 'hasDeletedProp')) {
        return true;
      }
      const isArrLike = cell.kind === 'Array' || cell.kind === 'TypedArray' || cell.kind === 'Arguments';
      if (!isArrLike && D.cellMeta(cell, 'any')) return true;
      if (cell.fields && hasOwn(cell.fields, sk) && !(cell.nonEnum && cell.nonEnum.has(sk))) return true;
      if (cell.getters && hasOwn(cell.getters, sk) && !(cell.nonEnum && cell.nonEnum.has(sk))) return true;
      const cw = D.cellMeta(cell, 'computedWrite');
      if (cw && cw.kind !== D.V.BOTTOM) {
        const cwKey = D.cellMeta(cell, 'computedWriteKey');
        if (cwKeyCouldMatchProp(cwKey, sk)) {
          if (sk !== '__proto__') return true;
          // ECMA-262 §10.1.9.1 + §B.2.2.1.2: ordinary `o[k] = v` only creates
          // an own `'__proto__'` when `definedOwnProto`, `nullProto`,
          // `protoUnknown`, mutated `Object.prototype.__proto__`, or a prototype
          // branch that does not reach intact `Object.prototype.__proto__`.
          const opCell = st.heap ? D.overlayGet(st.heap, 'builtin:Object.prototype') : null;
          if (cell.nullProto || cell.protoUnknown || D.cellMeta(cell, 'definedOwnProto') ||
              (opCell && ((opCell.fields && hasOwn(opCell.fields, '__proto__')) ||
                D.cellMeta(opCell, 'hasDeletedProp') ||
                D.cellMeta(opCell, 'definedOwnProto') ||
                D.cellMeta(opCell, 'opaqueSource')))) {
            return true;
          }
          const cSeen = new Set([objId]);
          const cQueue = D.cellProtos(cell).slice();
          for (let qi = 0; qi < cQueue.length; qi++) {
            const pid = cQueue[qi];
            if (pid === null) return true;
            if (pid === 'builtin:Object.prototype' || cSeen.has(pid)) continue;
            cSeen.add(pid);
            if (typeof pid !== 'string') return true;
            const pc = st.heap ? D.overlayGet(st.heap, pid) : null;
            if (!pc) {
              if (pid.startsWith('builtin:') && pid.endsWith('.prototype')) continue;
              return true;
            }
            if (pc.nullProto || pc.protoUnknown ||
                (pc.fields && hasOwn(pc.fields, '__proto__')) ||
                (pc.getters && hasOwn(pc.getters, '__proto__')) ||
                (pc.setters && hasOwn(pc.setters, '__proto__')) ||
                D.cellMeta(pc, 'definedOwnProto') || D.cellMeta(pc, 'opaqueSource')) {
              return true;
            }
            const nps = D.cellProtos(pc);
            for (let ni = 0; ni < nps.length; ni++) cQueue.push(nps[ni]);
          }
        }
      }
      return false;
    };
    const canObjRefYieldEnumSpecialKey = (st, ov, sk, ownOnly) => {
      if (ov && ov.kind === D.V.CONCRETE && (ov.value === null || ov.value === undefined)) return false;
      if (!ov || ov.kind !== D.V.OBJECT || !ov.objId || !st || !st.heap) return true;
      const cell = D.overlayGet(st.heap, ov.objId);
      if (canCellHaveOwnEnumSpecialKey(st, cell, ov.objId, sk)) return true;
      if (ownOnly) return false;
      if (!cell) return !(ov.objId.startsWith('builtin:') && ov.objId.endsWith('.prototype'));
      if (cell.protoUnknown || D.cellMeta(cell, 'hadProtoReplaced')) return true;
      const pushDefaultBuiltinProtos = (c, oid, q) => {
        if (!c || c.nullProto || oid === 'builtin:Object.prototype') return;
        if (c.kind === 'Array') q.push('builtin:Array.prototype');
        else if (c.kind === 'Function' || c.kind === 'Class') q.push('builtin:Function.prototype');
        else if (c.kind && c.kind !== 'object' && c.kind !== 'Object' && ctx && ctx.typeDB && dbType(ctx.typeDB, c.kind)) {
          q.push('builtin:' + c.kind + '.prototype');
        }
        q.push('builtin:Object.prototype');
      };
      const pSeen = new Set([ov.objId]);
      const pQueue = D.cellProtos(cell).slice();
      if (pQueue.length === 0) pushDefaultBuiltinProtos(cell, ov.objId, pQueue);
      for (let pi = 0; pi < pQueue.length; pi++) {
        const pid = pQueue[pi];
        if (pid === null || pSeen.has(pid)) continue;
        pSeen.add(pid);
        if (typeof pid !== 'string') return true;
        const pc = D.overlayGet(st.heap, pid);
        if (canCellHaveOwnEnumSpecialKey(st, pc, pid, sk)) return true;
        if (pc) {
          if (pc.protoUnknown || D.cellMeta(pc, 'hadProtoReplaced')) return true;
          const nps = D.cellProtos(pc);
          if (nps.length > 0) {
            for (let ni = 0; ni < nps.length; ni++) pQueue.push(nps[ni]);
          } else {
            pushDefaultBuiltinProtos(pc, pid, pQueue);
          }
        } else if (pid.startsWith('builtin:') && pid.endsWith('.prototype') && pid !== 'builtin:Object.prototype') {
          pQueue.push('builtin:Object.prototype');
        }
      }
      return false;
    };
    const narrowObjByEnumerableSpecialKey = (st, keyVal, sk) => {
      if (!st || !keyVal || (sk !== '__proto__' && sk !== 'constructor' && sk !== 'prototype')) {
        return { state: st, narrowed: false, infeasible: false };
      }
      const recvTok = resolveOwnKeyRefToken(ctx, st, instr.object, false);
      if (!recvTok) return { state: st, narrowed: false, infeasible: false };
      const kvs = D.disjunctVariants(keyVal);
      if (kvs.length === 0) return { state: st, narrowed: false, infeasible: false };
      const isOwnKey = kvs.every(kv => kv && kv.ownKeyOf && kv.ownKeyOf.has(recvTok));
      const isForInKey = !isOwnKey && kvs.every(kv => kv && kv.forInOf && kv.forInOf.has(recvTok));
      if (!isOwnKey && !isForInKey) return { state: st, narrowed: false, infeasible: false };
      const curObj = D.getReg(st, instr.object);
      const ovs = D.disjunctVariants(curObj);
      if (ovs.length === 0) return { state: st, narrowed: false, infeasible: false };
      const kept = [];
      for (let vi = 0; vi < ovs.length; vi++) {
        if (canObjRefYieldEnumSpecialKey(st, ovs[vi], sk, isOwnKey)) kept.push(ovs[vi]);
      }
      if (kept.length === ovs.length) return { state: st, narrowed: false, infeasible: false };
      if (kept.length === 0) return { state: st, narrowed: true, infeasible: true };
      const nextObj = kept.length === 1 ? kept[0] : D.disjunct(kept, curObj.provenance || loc);
      return { state: D.refineReg(st, instr.object, nextObj), narrowed: true, infeasible: false };
    };
    const maybeSplitSpecialProtoKeyRead = async (outState) => {
      if (noSplit || !ctx || ctx._callSplitStates != null ||
          instr.superProp || !outState || outState.heap !== state.heap ||
          D.isDefiniteThrow(outState) || instr.dest == null ||
          instr.object == null || instr.key == null ||
          instr.dest === instr.key || instr.dest === instr.object) {
        return null;
      }
      if (key && key.kind === D.V.CONCRETE && typeof key.value === 'string' &&
          (key.value === '__proto__' || key.value === 'constructor' || key.value === 'prototype')) {
        const nr = narrowObjByEnumerableSpecialKey(state, key, key.value);
        const baseSt = (nr.narrowed && !nr.infeasible) ? nr.state : state;
        const recvSplits = await splitDisjunctSpecialReceiver(baseSt, key.value);
        if (recvSplits) {
          ctx._callSplitStates = recvSplits;
          return recvSplits[0];
        }
        if (nr.narrowed && !nr.infeasible) {
          return await applyGetIndex(ctx, baseSt, instr, true);
        }
        return null;
      }
      const curFn = (ctx && ctx.module && ctx._currentFnId != null)
        ? getFunctionById(ctx.module, ctx._currentFnId)
        : null;
      const multiSet = getMultiUseRegSet(curFn);
      if (!multiSet || !multiSet.has(instr.key)) return null;
      if (!key || key.kind === D.V.BOTTOM || key.kind === D.V.CONCRETE || key.freshExpando) return null;
      const keyVars = D.disjunctVariants(key);
      if (keyVars.length === 0) return null;
      const keyExplicitSp = [];
      for (let ki = 0; ki < keyVars.length; ki++) {
        const kv = keyVars[ki];
        if (!kv || kv.kind === D.V.BOTTOM) continue;
        if (kv.kind === D.V.CONCRETE && typeof kv.value === 'string') {
          if (kv.value === '__proto__' || kv.value === 'constructor' || kv.value === 'prototype') {
            if (keyExplicitSp.indexOf(kv.value) === -1) keyExplicitSp.push(kv.value);
          }
          continue;
        }
        if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values) && kv.values.length > 0 &&
            kv.values.every(x => typeof x === 'string')) {
          for (let oi = 0; oi < kv.values.length; oi++) {
            const ov = kv.values[oi];
            if (ov === '__proto__' || ov === 'constructor' || ov === 'prototype') {
              if (keyExplicitSp.indexOf(ov) === -1) keyExplicitSp.push(ov);
            }
          }
          continue;
        }
        const okStr = kv.kind === D.V.STR_PATTERN ||
          (kv.kind === D.V.OPAQUE && (kv.typeName === 'String' || kv.typeName === 'string') &&
            !(kv.typeNames && kv.typeNames.size > 1));
        if (!okStr) return null;
      }
      const resVal = D.getReg(outState, instr.dest);
      if (!resVal || resVal.kind !== D.V.DISJUNCT ||
          !Array.isArray(resVal.variants) || resVal.variants.length < 2) {
        return null;
      }
      const presentSp = keyExplicitSp.slice();
      let hasOther = false;
      for (let vi = 0; vi < resVal.variants.length; vi++) {
        const vv = resVal.variants[vi];
        if (!vv || vv.kind === D.V.BOTTOM) continue;
        const ipk = vv.implicitProtoKey;
        if (ipk === '__proto__' || ipk === 'constructor' || ipk === 'prototype') {
          if (presentSp.indexOf(ipk) === -1 && cwKeyCouldMatchProp(key, ipk)) presentSp.push(ipk);
        } else {
          hasOther = true;
        }
      }
      if (presentSp.length === 0 || (!hasOther && presentSp.length < 2)) return null;
      // ECMA-262 §10.1.8: partition primitive String key into exact special
      // names (`'__proto__'`, `'constructor'`, `'prototype'`) and their
      // complement (`!__proto__`, `!constructor`, `!prototype`) so downstream
      // correlated reads/writes on the same key never mix prototype-escape
      // objects (`Object.prototype`, `Object`) with ordinary property values.
      const baseFrozen = D.freezeState(state);
      const splits = [];
      const mergedLabels = key.labels;
      const mergedIds = key.assumptionIds;
      const mergedVia = key._via;
      const singleFormula = (key.formula && !key.formula.incompatible) ? key.formula : null;
      for (let si = 0; si < presentSp.length; si++) {
        const sk = presentSp[si];
        let concKey = D.concrete(sk, 'string', loc, mergedLabels);
        if (mergedIds && mergedIds.length > 0) concKey = D.withAssumptionIds(concKey, mergedIds);
        if (mergedVia && mergedVia.length > 0) concKey = D.withVia(concKey, mergedVia);
        const ex = {};
        let hasEx = false;
        if (key.ownKeyOf) { ex.ownKeyOf = key.ownKeyOf; hasEx = true; }
        if (key.forInOf) { ex.forInOf = key.forInOf; hasEx = true; }
        if (key._keySourceSym) { ex._keySourceSym = key._keySourceSym; hasEx = true; }
        if (hasEx) concKey = Object.freeze(Object.assign({}, concKey, ex));
        let spState = D.refineReg(baseFrozen, instr.key, concKey);
        const nr = narrowObjByEnumerableSpecialKey(spState, concKey, sk);
        if (nr.infeasible) continue;
        if (nr.narrowed) spState = nr.state;
        if (singleFormula) {
          const eqF = SMT.mkCmp('===', singleFormula, SMT.mkConst(sk));
          if (eqF && !eqF.incompatible) {
            spState = D.withPath(spState, spState.path ? SMT.mkAnd(spState.path, eqF) : eqF);
          }
        }
        const recvSplits = await splitDisjunctSpecialReceiver(spState, sk);
        if (recvSplits) {
          for (let ri = 0; ri < recvSplits.length; ri++) splits.push(recvSplits[ri]);
        } else {
          spState = await applyGetIndex(ctx, spState, instr, true);
          splits.push(spState);
        }
      }
      const exclFacts = D.freezeSet(presentSp.map(sk => '!' + sk));
      const otherKey = D.disjunctMap(key, (kv) => {
        if (!kv || kv.kind === D.V.BOTTOM) return kv;
        if (kv.kind === D.V.CONCRETE && typeof kv.value === 'string') {
          return presentSp.indexOf(kv.value) !== -1 ? D.bottom() : kv;
        }
        if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values)) {
          const rem = kv.values.filter(x => presentSp.indexOf(x) === -1);
          if (rem.length === 0) return D.bottom();
          if (rem.length === kv.values.length) return kv;
          let nv = rem.length === 1
            ? D.concrete(rem[0], 'string', kv.provenance || loc, kv.labels)
            : D.oneOf(rem, 'string', kv.provenance || loc, kv.labels);
          if (kv.assumptionIds && kv.assumptionIds.length > 0) nv = D.withAssumptionIds(nv, kv.assumptionIds);
          if (kv._via && kv._via.length > 0) nv = D.withVia(nv, kv._via);
          return nv;
        }
        return D.withSanitizedFor(kv, TF.unionFacts(exclFacts, kv.sanitizedFor));
      });
      if (otherKey && otherKey.kind !== D.V.BOTTOM) {
        let otherState = D.refineReg(baseFrozen, instr.key, otherKey);
        if (singleFormula) {
          for (let si = 0; si < presentSp.length; si++) {
            const neqF = SMT.mkCmp('!==', singleFormula, SMT.mkConst(presentSp[si]));
            if (neqF && !neqF.incompatible) {
              otherState = D.withPath(otherState, otherState.path ? SMT.mkAnd(otherState.path, neqF) : neqF);
            }
          }
        }
        otherState = await applyGetIndex(ctx, otherState, instr, true);
        splits.push(otherState);
      }
      if (splits.length >= 2) {
        ctx._callSplitStates = splits;
        return splits[0];
      }
      if (splits.length === 1) return splits[0];
      return null;
    };
    const recordPureDynRead = (outState) => {
      if (instr.superProp || !outState || outState.heap !== state.heap ||
          D.isDefiniteThrow(outState) || instr.dest == null ||
          instr.object == null || instr.key == null ||
          instr.dest === instr.object || instr.dest === instr.key) {
        return outState;
      }
      if (dynEntry) {
        if (dynKeyHit && dynEntry.specialOnly &&
            (dynEntry.protoStable || dynEntry.ctorStable ||
             (dynEntry.stableProps && dynEntry.stableProps.length > 0))) {
          return D.addDynIdxSameValReg(outState, dynKeyHit, instr.dest);
        }
        return outState;
      }
      if (!key || key.kind === D.V.BOTTOM ||
          (key.kind === D.V.CONCRETE && (!obj || obj.kind !== D.V.DISJUNCT))) return outState;
      const resVal = D.getReg(outState, instr.dest);
      if (!resVal || resVal.kind === D.V.BOTTOM || resVal.kind === D.V.CONCRETE) return outState;
      const ovs = D.disjunctVariants(obj);
      if (ovs.length === 0) return outState;
      const isFnJpPure = (v) => !!(v && v.kind === D.V.OPAQUE && v.jsonOrProto &&
        v.typeName === 'Function' && !v.domCell && !(v.typeNames && v.typeNames.size > 1) &&
        !(ctx && ctx._opaqueMetaMutated));
      for (let oi = 0; oi < ovs.length; oi++) {
        const ov = ovs[oi];
        if (!ov || ov.kind === D.V.BOTTOM) continue;
        if (ov.kind === D.V.CONCRETE && (ov.value === null || ov.value === undefined)) continue;
        if (ov.kind === D.V.OBJECT && ov.objId) continue;
        if (ov.kind === D.V.BOUND_METHOD) continue;
        if (ov.kind === D.V.OPAQUE && ov.typeName && !ov.typeNames &&
            hasOwn(D.DYN_IDX_STD_CTORS, ov.typeName)) continue;
        if (isFnJpPure(ov)) continue;
        return outState;
      }
      const oRef = resolveDynRef(ctx, outState, instr.object);
      const kRef = resolveDynRef(ctx, outState, instr.key);
      if (!oRef || !kRef) return outState;
      const dk = oRef.key + '\0' + kRef.key;
      if (outState.dynIdx && hasOwn(outState.dynIdx, dk)) return outState;
      const meta = D.dynIdxKeyAndMeta(ctx, outState, obj, key, oRef, kRef, false, null);
      if (!meta || meta.partial || (meta.coveredObjIds && (
          meta.coveredObjIds.indexOf(D.OPAQUE_JSON_COV_ID) !== -1 ||
          meta.coveredObjIds.indexOf(D.OPAQUE_JSON_OR_PROTO_COV_ID) !== -1))) {
        return outState;
      }
      return D.setDynIdx(outState, meta.dynKey, {
        val: resVal,
        objIds: meta.objIds,
        coveredObjIds: meta.coveredObjIds,
        partial: false,
        regs: meta.regs,
        cells: meta.cells,
        aliasReg: null,
        sameValRegs: [instr.dest],
      });
    };
    if (obj && obj.kind === D.V.DISJUNCT) {
      // Disjunct of compiler-internal `KEY_LIST`s from `for (k in objOrNull)`:
      // the IR loop only indexes `%keys[%idx]` after guarding `%idx < %keys.length`,
      // so any `KEY_LIST` variant with `kl.keys.length <= idx` cannot reach this read.
      if (obj.variants.length > 0 && obj.variants.every(v => v && v.kind === D.V.KEY_LIST)) {
        if (key && key.kind === D.V.CONCRETE) {
          const idx = Number(key.value);
          if (Number.isInteger(idx) && idx >= 0) {
            const ks = [];
            for (let vi = 0; vi < obj.variants.length; vi++) {
              const kl = obj.variants[vi].keys;
              if (idx < kl.length && ks.indexOf(kl[idx]) < 0) ks.push(kl[idx]);
            }
            if (ks.length === 1) return D.setReg(state, instr.dest, D.concrete(ks[0], 'string', loc));
            if (ks.length > 1) return D.setReg(state, instr.dest, D.oneOf(ks, 'string', loc));
            return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
          }
        }
        const allKs = [];
        for (let vi = 0; vi < obj.variants.length; vi++) {
          const kl = obj.variants[vi].keys;
          for (let ki = 0; ki < kl.length; ki++) {
            if (allKs.indexOf(kl[ki]) < 0) allKs.push(kl[ki]);
          }
        }
        if (allKs.length === 0) return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
        if (allKs.length === 1) return D.setReg(state, instr.dest, D.concrete(allKs[0], 'string', loc));
        return D.setReg(state, instr.dest, D.oneOf(allKs, 'string', loc));
      }
      const nonNullish = obj.variants.filter(
        v => !(v && v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined))
      );
      const iterVariants = nonNullish.length > 0 ? nonNullish : obj.variants;
      const collected = [];
      let usedDynCovered = false;
      let allDynCovered = !!(dynEntry && !dynEntry.specialOnly && dynEntry.coveredObjIds && iterVariants.length > 0);
      let newState = state;
      const dynCovId = (v) => {
        if (!v) return null;
        if (v.kind === D.V.OBJECT && v.objId) return v.objId;
        if (v.kind === D.V.OPAQUE && v.typeName && hasOwn(D.DYN_IDX_STD_CTORS, v.typeName)) {
          return 'ctor:' + v.typeName;
        }
        if (v.kind === D.V.BOUND_METHOD) return 'bm:' + boundMethodCellKey(v);
        if (v.kind === D.V.OPAQUE && v.jsonOrProto && v.typeName === 'Function' &&
            !v.domCell && !(v.typeNames && v.typeNames.size > 1) && !(ctx && ctx._opaqueMetaMutated)) {
          return 'fn:jp';
        }
        if (isJsonOpaqueCovered(ctx, v)) return D.OPAQUE_JSON_COV_ID;
        if (isJsonOrProtoOpaqueCovered(ctx, v)) return D.OPAQUE_JSON_OR_PROTO_COV_ID;
        if (v.kind === D.V.STR_PATTERN) return 'prim:String';
        if (v.kind === D.V.INTERVAL) return 'prim:Number';
        if (v.kind === D.V.OPAQUE && !v.domCell && v.typeName && PRIMITIVE_OPAQUE_TYPES.has(v.typeName)) {
          return 'prim:' + v.typeName;
        }
        if (v.kind === D.V.CONCRETE) {
          const wt = primitiveWrapperType(v.value);
          if (wt) return 'prim:' + wt;
        }
        if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
          const wt = primitiveWrapperType(v.values[0]);
          if (wt && v.values.every(x => primitiveWrapperType(x) === wt)) return 'prim:' + wt;
        }
        return null;
      };
      const prevDedup = ctx._idxProtoDedup;
      const dedup = iterVariants.length > 1
        ? { heap: newState.heap, key, seen: new Set(), objSeen: new Map(),
            impreciseBuf: [], impreciseSeen: new Set(),
            directBuf: [], directSeen: new Set() }
        : null;
      ctx._idxProtoDedup = dedup;
      let bufRecvVia = null;
      try {
        for (const variant of iterVariants) {
          const vVia = (variant && variant._via && variant._via.length > 0) ? variant._via : null;
          const covId = (dynEntry && !dynEntry.specialOnly && dynEntry.coveredObjIds) ? dynCovId(variant) : null;
          if (covId && dynEntry.coveredObjIds.indexOf(covId) !== -1) {
            if (!usedDynCovered || vVia) {
              usedDynCovered = true;
              if (dynEntry.val && dynEntry.val.kind !== D.V.BOTTOM) {
                collected.push(vVia ? attachViaIfFlowCarrier(dynEntry.val, vVia) : dynEntry.val);
              }
            }
            continue;
          }
          allDynCovered = false;
          if (dedup && newState.heap !== dedup.heap) {
            dedup.heap = newState.heap;
            dedup.seen.clear();
            dedup.objSeen.clear();
          }
          const impBefore = dedup ? dedup.impreciseBuf.length : 0;
          const dirBefore = dedup ? dedup.directBuf.length : 0;
          newState = await indexLookupForVariant(ctx, newState, variant, instr, loc, key);
          if (vVia && dedup && (dedup.impreciseBuf.length > impBefore || dedup.directBuf.length > dirBefore)) {
            bufRecvVia = D.mergeVia(bufRecvVia, vVia);
          }
          const v = D.getReg(newState, instr.dest);
          if (v && v.kind !== D.V.BOTTOM) {
            collected.push(vVia ? attachViaIfFlowCarrier(v, vVia) : v);
          }
        }
      } finally {
        ctx._idxProtoDedup = prevDedup;
      }
      if (dedup && dedup.impreciseBuf.length > 0) {
        let joinedImp = D.joinMany(dedup.impreciseBuf, ctx.typeDB);
        if (bufRecvVia) joinedImp = attachViaIfFlowCarrier(joinedImp, bufRecvVia);
        const a = ctx.assumptions.raise(
          REASONS.UNIMPLEMENTED,
          'imprecise-index: computed index read with opaque key, joining every field as a sound over-approximation',
          loc
        );
        collected.push(D.withAssumptionIds(joinedImp, [a.id]));
      }
      if (dedup && dedup.directBuf.length > 0) {
        for (let di = 0; di < dedup.directBuf.length; di++) {
          const dv = dedup.directBuf[di];
          collected.push(bufRecvVia ? attachViaIfFlowCarrier(dv, bufRecvVia) : dv);
        }
      }
      let disjOut = D.setReg(newState, instr.dest, collected.length > 0 ? D.joinMany(collected, ctx.typeDB) : D.bottom());
      const splitDisj = await maybeSplitSpecialProtoKeyRead(disjOut);
      if (splitDisj) return splitDisj;
      if (allDynCovered && dynKeyHit && !dynEntry.partial && instr.dest != null && instr.dest !== instr.object && instr.dest !== instr.key) {
        disjOut = D.addDynIdxSameValReg(disjOut, dynKeyHit, instr.dest);
        return disjOut;
      }
      if (dynEntry && dynEntry.specialOnly && dynKeyHit && !D.isDefiniteThrow(disjOut) &&
          disjOut.heap === state.heap && instr.dest != null && instr.dest !== instr.object && instr.dest !== instr.key) {
        disjOut = D.addDynIdxSameValReg(disjOut, dynKeyHit, instr.dest);
        return disjOut;
      }
      return recordPureDynRead(disjOut);
    }
    const singleObjVia = (obj && obj._via && obj._via.length > 0) ? obj._via : null;
    const singleCovId = (dynEntry && !dynEntry.specialOnly && dynEntry.coveredObjIds)
      ? ((obj && obj.kind === D.V.OBJECT && obj.objId) ? obj.objId
        : (obj && obj.kind === D.V.OPAQUE && obj.typeName && hasOwn(D.DYN_IDX_STD_CTORS, obj.typeName) ? ('ctor:' + obj.typeName)
          : (obj && obj.kind === D.V.BOUND_METHOD ? ('bm:' + boundMethodCellKey(obj))
            : ((obj && obj.kind === D.V.OPAQUE && obj.jsonOrProto && obj.typeName === 'Function' &&
                !obj.domCell && !(obj.typeNames && obj.typeNames.size > 1) && !(ctx && ctx._opaqueMetaMutated)) ? 'fn:jp'
              : (isJsonOpaqueCovered(ctx, obj) ? D.OPAQUE_JSON_COV_ID
                : (isJsonOrProtoOpaqueCovered(ctx, obj) ? D.OPAQUE_JSON_OR_PROTO_COV_ID : null))))))
      : null;
    if (singleCovId && dynEntry.coveredObjIds.indexOf(singleCovId) !== -1) {
      const hitVal = singleObjVia ? attachViaIfFlowCarrier(dynEntry.val, singleObjVia) : dynEntry.val;
      let hitSt = D.setReg(state, instr.dest, hitVal);
      if (dynKeyHit && !dynEntry.partial && instr.dest != null && instr.dest !== instr.object && instr.dest !== instr.key) {
        hitSt = D.addDynIdxSameValReg(hitSt, dynKeyHit, instr.dest);
      }
      return hitSt;
    }
    let singleOut = await indexLookupForVariant(ctx, state, obj, instr, loc, key);
    if (singleObjVia) {
      const sv = D.getReg(singleOut, instr.dest);
      const taggedSv = attachViaIfFlowCarrier(sv, singleObjVia);
      if (taggedSv !== sv) singleOut = D.setReg(singleOut, instr.dest, taggedSv);
    }
    const splitSingle = await maybeSplitSpecialProtoKeyRead(singleOut);
    if (splitSingle) return splitSingle;
    if (dynEntry && dynEntry.specialOnly && dynKeyHit && !D.isDefiniteThrow(singleOut) &&
        singleOut.heap === state.heap && instr.dest != null && instr.dest !== instr.object && instr.dest !== instr.key) {
      singleOut = D.addDynIdxSameValReg(singleOut, dynKeyHit, instr.dest);
      return singleOut;
    }
    return recordPureDynRead(singleOut);
  }

  // A JSON-decoded opaque Object/Array receiver whose pure reads a `dynIdx`
  // entry may cover (mirrors `dynIdxKeyAndMeta`'s `OPAQUE_JSON_COV_ID` case).
  function isJsonOpaqueCovered(ctx, v) {
    return !!(v && v.kind === D.V.OPAQUE && v.jsonDecoded && !v.domCell &&
      !(v.typeNames && v.typeNames.size > 1) &&
      (!v.typeName || v.typeName === 'Object' || v.typeName === 'Array') &&
      !(ctx && ctx._opaqueMetaMutated));
  }

  // A `jsonOrProto` opaque receiver whose pure reads a `dynIdx` entry may cover
  // under its dedicated `OPAQUE_JSON_OR_PROTO_COV_ID` (never aliasing writes).
  function isJsonOrProtoOpaqueCovered(ctx, v) {
    return !!(v && v.kind === D.V.OPAQUE && v.jsonOrProto && !v.jsonDecoded && !v.domCell &&
      !(v.typeNames && v.typeNames.size > 1) &&
      (!v.typeName || v.typeName === 'Object' || v.typeName === 'Array' || v.typeName === 'Function') &&
      !(ctx && ctx._opaqueMetaMutated));
  }

  // Resolve a computed index read against a single (non-disjunct)
  // receiver. Writes the result into `instr.dest` and returns the
  // new state, so the caller can join across variants.
  function keyCouldBeSpecial(kv, propName, guardFact) {
    if (!kv || kv.kind === D.V.BOTTOM) return false;
    if (kv.kind === D.V.DISJUNCT && Array.isArray(kv.variants)) {
      return kv.variants.some((v) => keyCouldBeSpecial(v, propName, guardFact));
    }
    if (!(kv.labels && kv.labels.size > 0)) return false;
    if (kv.kind === D.V.CONCRETE || kv.kind === D.V.ONE_OF || kv.kind === D.V.INTERVAL) return false;
    if (kv.kind === D.V.OPAQUE && kv.typeName &&
        kv.typeName !== 'String' && kv.typeName !== 'Object') {
      return false;
    }
    if (kv.sanitizedFor && (kv.sanitizedFor.has(guardFact) || kv.sanitizedFor.has('num'))) return false;
    const kp = strPatternOfKey(kv);
    if (kp && !strPatternMatches(kp, propName)) return false;
    return true;
  }

  function keyMatchesSpecialOnlyCoerced(keyVal, propName, guardFact, recvObj) {
    if (recvObj && Array.isArray(recvObj._protoPath) && recvObj._protoPath.length > 0 &&
        recvObj._protoPath.every(p => typeof p === 'string' && p.endsWith(':coerced'))) {
      return true;
    }
    const strExcl = '!str:' + propName;
    const kvs = D.disjunctVariants(keyVal);
    let matched = false;
    for (let ki = 0; ki < kvs.length; ki++) {
      const kv = kvs[ki];
      if (!keyCouldBeSpecial(kv, propName, guardFact)) continue;
      matched = true;
      const exclDirect = !!(
        (kv.sanitizedFor && kv.sanitizedFor.has(strExcl)) ||
        kv.kind === D.V.OBJECT ||
        (kv.kind === D.V.OPAQUE && kv.typeName && kv.typeName !== 'String' && kv.typeName !== 'string')
      );
      if (!exclDirect) return false;
    }
    return matched;
  }

  async function indexLookupForVariant(ctx, state, obj, instr, loc, resolvedKey) {
    const key = resolvedKey !== undefined ? resolvedKey : D.getReg(state, instr.key);

    // First-class immutable for-in key list (`CAST('forInKeys', obj)`).
    if (obj && obj.kind === D.V.KEY_LIST) {
      const kl = obj.keys;
      if (key && key.kind === D.V.CONCRETE) {
        const idx = Number(key.value);
        if (Number.isInteger(idx) && idx >= 0 && idx < kl.length) {
          return D.setReg(state, instr.dest, D.concrete(kl[idx], 'string', loc));
        }
        return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
      }
      if (kl.length === 0) {
        return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
      }
      if (kl.length === 1) {
        return D.setReg(state, instr.dest, D.concrete(kl[0], 'string', loc));
      }
      return D.setReg(state, instr.dest, D.oneOf(kl, 'string', loc));
    }

    // Proxy computed index access (`proxy[k]`): invoke `handler.get` trap if
    // present, otherwise forward to non-Proxy targets without revisiting cycles.
    if (obj && obj.kind === D.V.OBJECT && obj.objId) {
      const pCell = D.overlayGet(state.heap, obj.objId);
      if (pCell && pCell.kind === 'Proxy') {
        const chain = resolveProxyChain(state, obj, 'get');
        if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
          state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
          return D.setReg(state, instr.dest, D.bottom());
        }
        if (chain.revoked) state = markMayThrow(state);
        let outState = null;
        let outVal = null;
        let trapKey = key || D.concrete(undefined, undefined, loc);
        if (trapKey.kind === D.V.CONCRETE && typeof trapKey.value !== 'string') {
          let sk = D.concrete(String(trapKey.value), 'string', loc, trapKey.labels);
          if (trapKey.assumptionIds && trapKey.assumptionIds.length > 0) {
            sk = D.withAssumptionIds(sk, trapKey.assumptionIds);
          }
          trapKey = sk;
        }
        for (const tr of chain.traps) {
          const r = await invokeCalleeValue(
            ctx, state, instr, tr.trap, tr.handler,
            [tr.target, trapKey, tr.proxy], loc
          );
          outState = outState ? D.joinStates(outState, r.state, ctx.typeDB) : r.state;
          outVal = outVal ? D.join(outVal, r.value, ctx.typeDB) : r.value;
        }
        for (const tgt of chain.targets) {
          const st2 = await indexLookupForVariant(ctx, state, tgt, instr, loc, key);
          const v2 = D.getReg(st2, instr.dest);
          outState = outState ? D.joinStates(outState, st2, ctx.typeDB) : st2;
          outVal = outVal ? D.join(outVal, v2, ctx.typeDB) : v2;
        }
        if (outState) {
          return D.setReg(outState, instr.dest, outVal || D.concrete(undefined, undefined, loc));
        }
        return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
      }
    }

    if (key && key.kind === D.V.DISJUNCT && Array.isArray(key.variants) && key.variants.length > 0 &&
        key.variants.every(kv => kv && kv.kind === D.V.OPAQUE && kv.typeName === 'Symbol' && kv.symbolName)) {
      let accState = state;
      const vals = [];
      for (let ki = 0; ki < key.variants.length; ki++) {
        accState = await indexLookupForVariant(ctx, accState, obj, instr, loc, key.variants[ki]);
        const v = D.getReg(accState, instr.dest);
        if (v && v.kind !== D.V.BOTTOM) vals.push(v);
      }
      return D.setReg(accState, instr.dest, vals.length > 0 ? D.joinMany(vals, ctx.typeDB) : D.bottom());
    }

    const exactKStr = exactStrKey(key);
    // Case 1: concrete heap object, concrete scalar key (or well-known Symbol key
    // or exact-length strPattern Opaque key).
    // Honour getters before falling back to direct field/symbol lookup.
    if (obj && obj.kind === D.V.OBJECT && key &&
        (exactKStr !== null || (key.kind === D.V.OPAQUE && key.typeName === 'Symbol'))) {
      const isSymKey = key.kind === D.V.OPAQUE && key.typeName === 'Symbol';
      const keyStr = isSymKey ? (key.symbolName || 'any') : exactKStr;
      const cell1 = state.heap ? D.overlayGet(state.heap, obj.objId) : null;
      const keyInBounds1 = !isSymKey && /^\d+$/.test(keyStr) &&
        isKeyInBoundsForDenseArray(ctx, cell1, obj.objId, instr.object, key);
      const getters = accessorClosures(state, obj, 'get', keyStr, isSymKey ? 'symbol' : 'field');
      if (getters.length > 0) {
        let joined = null;
        let newState = state;
        for (const getter of getters) {
          const r = await invokeAccessor(ctx, newState, getter, obj, [], loc);
          newState = r.state;
          const v = r.value || D.concrete(undefined, undefined, loc);
          if (v && v.kind !== D.V.BOTTOM) {
            joined = joined ? D.join(joined, v) : v;
          }
        }
        if (getters.mayMiss) {
          const fv = propLookupForVariant(ctx, newState, obj, {
            object: instr.object,
            propName: keyStr,
            propKind: isSymKey ? 'symbol' : undefined,
            dest: instr.dest,
            keyInBounds: keyInBounds1,
          }, loc);
          if (fv && fv.kind !== D.V.BOTTOM) {
            joined = joined ? D.join(joined, fv) : fv;
          }
        }
        return D.setReg(newState, instr.dest, joined || D.concrete(undefined, undefined, loc));
      }
      const v = propLookupForVariant(ctx, state, obj, {
        object: instr.object,
        propName: keyStr,
        propKind: isSymKey ? 'symbol' : undefined,
        dest: instr.dest,
        keyInBounds: keyInBounds1,
      }, loc);
      return D.setReg(state, instr.dest, v);
    }

    // Case 1b: Closure or bound-function own-property computed lookup (`fn[k]`).
    if (obj && (obj.kind === D.V.CLOSURE || obj.boundCall) && obj.fnCell && key &&
        (exactKStr !== null || (key.kind === D.V.OPAQUE && key.typeName === 'Symbol'))) {
      const isSymKey = key.kind === D.V.OPAQUE && key.typeName === 'Symbol';
      const keyStr = isSymKey ? (key.symbolName || 'any') : exactKStr;
      if (isSymKey) {
        const v = propLookupForVariant(ctx, state, obj, {
          object: instr.object, propName: keyStr, propKind: 'symbol', dest: instr.dest,
        }, loc);
        return D.setReg(state, instr.dest, v);
      }
      const cell = D.overlayGet(state.heap, obj.fnCell);
      if (cell && cell.fields && cell.fields[keyStr] !== undefined) {
        return D.setReg(state, instr.dest, cell.fields[keyStr]);
      }
      if (keyStr === 'prototype') {
        return D.setReg(state, instr.dest, D.objectRef(obj.fnCell + ':proto', 'Object', loc));
      }
      // `fn["call"]`, `fn["length"]`, … resolve exactly like the dotted form.
      const v = propLookupForVariant(ctx, state, obj, {
        object: instr.object, propName: keyStr, dest: instr.dest,
      }, loc);
      return D.setReg(state, instr.dest, v);
    }

    // Concrete string indexed by concrete integer (`"abc"[0]`) or property / Symbol.
    if (obj && obj.kind === D.V.CONCRETE && key &&
        (exactKStr !== null || (key.kind === D.V.OPAQUE && key.typeName === 'Symbol'))) {
      const isSymKey = key.kind === D.V.OPAQUE && key.typeName === 'Symbol';
      if (!isSymKey && typeof obj.value === 'string') {
        const idx = Number(exactKStr);
        if (Number.isInteger(idx) && idx >= 0 && idx < obj.value.length && String(idx) === exactKStr) {
          return D.setReg(state, instr.dest, D.concrete(obj.value[idx], 'string', loc, obj.labels));
        }
      }
      const v = propLookupForVariant(ctx, state, obj, {
        object: instr.object,
        propName: isSymKey ? (key.symbolName || 'any') : exactKStr,
        propKind: isSymKey ? 'symbol' : undefined,
        dest: instr.dest,
      }, loc);
      return D.setReg(state, instr.dest, v);
    }
    if (obj && obj.kind === D.V.ONE_OF && Array.isArray(obj.values) && obj.values.length > 0 && key &&
        (exactKStr !== null || (key.kind === D.V.OPAQUE && key.typeName === 'Symbol'))) {
      const isSymKey = key.kind === D.V.OPAQUE && key.typeName === 'Symbol';
      const parts = [];
      let sawNullish = false;
      for (let i = 0; i < obj.values.length; i++) {
        const val = obj.values[i];
        if (val === null || val === undefined) { sawNullish = true; continue; }
        if (!isSymKey && typeof val === 'string') {
          const idx = Number(exactKStr);
          if (Number.isInteger(idx) && idx >= 0 && idx < val.length && String(idx) === exactKStr) {
            let ch = D.concrete(val[idx], 'string', loc, obj.labels);
            if (obj.assumptionIds && obj.assumptionIds.length > 0) ch = D.withAssumptionIds(ch, obj.assumptionIds);
            parts.push(ch);
            continue;
          }
        }
        let cv = D.concrete(val, typeof val, loc, obj.labels);
        if (obj.assumptionIds && obj.assumptionIds.length > 0) cv = D.withAssumptionIds(cv, obj.assumptionIds);
        const r = propLookupForVariant(ctx, state, cv, {
          object: instr.object,
          propName: isSymKey ? (key.symbolName || 'any') : exactKStr,
          propKind: isSymKey ? 'symbol' : undefined,
          dest: instr.dest,
        }, loc);
        if (r && r.kind !== D.V.BOTTOM) parts.push(r);
      }
      if (sawNullish) {
        if (parts.length === 0) {
          return D.setReg(markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc), instr.dest, D.bottom());
        }
        state = markMayThrow(state);
      }
      return D.setReg(state, instr.dest, parts.length > 0 ? D.joinMany(parts, ctx.typeDB) : D.bottom());
    }
    if (obj && obj.kind === D.V.CONCRETE && typeof obj.value === 'string' && key) {
      const kPat = strPatternOfKey(key);
      if (kPat && !builtinProtoHasUnknown(state, 'String')) {
        let canMatch = false;
        const knownProps = KNOWN_PRIM_PROTO_PROPS.String;
        for (const p of knownProps) {
          if (strPatternMatches(kPat, p)) { canMatch = true; break; }
        }
        if (!canMatch) {
          for (let si = 0; si < obj.value.length && si < 128; si++) {
            if (strPatternMatches(kPat, String(si))) { canMatch = true; break; }
          }
          if (!canMatch && obj.value.length >= 128 &&
              (kPat.prefix.length === 0 || /^\d+$/.test(kPat.prefix)) &&
              (kPat.suffix.length === 0 || /^\d+$/.test(kPat.suffix))) {
            canMatch = true;
          }
        }
        if (!canMatch && state.heap) {
          const strChain = dynamicProtoChainIds(ctx, state, ['builtin:String.prototype']);
          if (strChain.unknown) canMatch = true;
          const protoIds = strChain.ids;
          for (let pi = 0; pi < protoIds.length && !canMatch; pi++) {
            const pc = D.overlayGet(state.heap, protoIds[pi]);
            if (!pc) continue;
            if (D.cellMeta(pc, 'any') || D.cellMeta(pc, 'computedWrite')) { canMatch = true; break; }
            if (pc.fields) {
              for (const pk in pc.fields) {
                if (strPatternMatches(kPat, pk)) { canMatch = true; break; }
              }
            }
            if (!canMatch && pc.getters) {
              for (const pk in pc.getters) {
                if (strPatternMatches(kPat, pk)) { canMatch = true; break; }
              }
            }
          }
        }
        if (!canMatch) {
          return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
        }
      }
    }

    // Cases 2-4: concrete heap object, NARROWABLE non-concrete
    // key. We use the key's may-be lattice to enumerate only
    // the fields the read can actually pick. When the
    // enumeration covers a finite set of keys, the result is
    // the join of ONLY those fields — no assumption needed,
    // the read is precise with respect to the lattice. We
    // only fall back to "join every field + raise
    // imprecise-index" when the key is truly opaque.
    //
    // Supported narrowing:
    //
    //   * Case 2  key: OneOf [v1, v2, …] (primitive values) →
    //             look up each value as a string key.
    //   * Case 3  key: Interval(lo, hi) → look up each integer
    //             in [lo, hi] clipped to field existence.
    //   * Case 4  key: StrPattern (future) — currently falls
    //             through to the opaque fallback.
    //
    // Cases 2 and 3 DO NOT raise any assumption. They are as
    // precise as the lattice allows and produce the exact set
    // of values the read can return.
    if (obj && obj.kind === D.V.OBJECT) {
      // ECMA-262 §§20.1.3, 20.2.3, 23.1.3, 22.1.3, 21.1.3, 20.3.3:
      // Closed standard built-in prototypes (`Object.prototype`, `Function.prototype`,
      // `Array.prototype`, `String.prototype`, `Number.prototype`, `Boolean.prototype`)
      // have well-defined built-in members even before any user write allocates a
      // heap cell for them. Handle dynamic non-Symbol indexing directly so
      // `Object.prototype[k]` / `Function.prototype[k]` never fall through to an
      // untyped `Opaque(null)` with `REASONS.UNIMPLEMENTED`.
      if (typeof obj.objId === 'string' && obj.objId.startsWith('builtin:') &&
          obj.objId.endsWith('.prototype')) {
        const bpType = obj.objId.slice('builtin:'.length, -'.prototype'.length);
        const STD_CLOSED_PROTOS = {
          Object: true, Function: true, Array: true, String: true, Number: true, Boolean: true,
        };
        if (hasOwn(STD_CLOSED_PROTOS, bpType) && key && key.kind !== D.V.BOTTOM) {
          if (key.kind === D.V.ONE_OF && Array.isArray(key.values)) {
            const collected = [];
            let newState = state;
            for (const kv of key.values) {
              const ks = String(kv);
              const getters = accessorClosures(newState, obj, 'get', ks, 'field');
              if (getters.length > 0) {
                for (const getter of getters) {
                  const r = await invokeAccessor(ctx, newState, getter, obj, [], loc);
                  newState = r.state;
                  collected.push(r.value || D.concrete(undefined, undefined, loc));
                }
                if (getters.mayMiss) {
                  collected.push(propLookupForVariant(ctx, newState, obj, {
                    object: instr.object, propName: ks, dest: instr.dest,
                  }, loc));
                }
              } else {
                collected.push(propLookupForVariant(ctx, newState, obj, {
                  object: instr.object, propName: ks, dest: instr.dest,
                }, loc));
              }
            }
            if (collected.length > 0) {
              const joined = D.joinMany(collected, ctx.typeDB);
              if (joined && joined.kind !== D.V.BOTTOM) return D.setReg(newState, instr.dest, joined);
            }
          }
          const keyCouldBeSymBp = indexKeyCouldBeSymbol(ctx, state, key);
          {
            const readPatBp = strPatternOfKey(key);
            const bpCell0 = state.heap ? D.overlayGet(state.heap, obj.objId) : null;
            const bpHasDeleted = !!(bpCell0 && D.cellMeta(bpCell0, 'hasDeletedProp'));
            const bpRecvRefTok = (instr && instr.object != null)
              ? resolveOwnKeyRefToken(ctx, state, instr.object, false)
              : null;
            const bpKeyVars = D.disjunctVariants(key);
            const bpIsOwnKey = !bpHasDeleted && bpKeyVars.length > 0 &&
              bpKeyVars.every((kv) => !!(kv && kv.ownKeyOf && (
                kv.ownKeyOf.has(obj.objId) || (bpRecvRefTok && kv.ownKeyOf.has(bpRecvRefTok))
              )));
            const opCell0 = (!bpIsOwnKey && bpType !== 'Object' && state.heap)
              ? D.overlayGet(state.heap, 'builtin:Object.prototype')
              : null;
            const bpChainHasDeleted = bpHasDeleted || !!(opCell0 && D.cellMeta(opCell0, 'hasDeletedProp'));
            // ECMA-262 §17 & §14.7.5.9: every built-in property on standard
            // intrinsic prototypes (`constructor`, `__proto__`, methods,
            // `length`, `name`) is non-enumerable. When `key` is proven to come
            // from `for..in` or `Object.keys` on this receiver (with no
            // intervening `delete` or opaque metadata mutation), only user-added
            // enumerable properties on the prototype (or its chain if not
            // `ownKeyOf`) can be read.
            const bpIsEnumKey = !bpChainHasDeleted && !(ctx && ctx._opaqueMetaMutated) &&
              bpKeyVars.length > 0 &&
              bpKeyVars.every((kv) => !!(kv && kv.forInOf && (
                kv.forInOf.has(obj.objId) || (bpRecvRefTok && kv.forInOf.has(bpRecvRefTok))
              )));
            const bpQueue = [obj.objId];
            if (!bpIsOwnKey && bpType !== 'Object') bpQueue.push('builtin:Object.prototype');
            const bpVisited = new Set(bpQueue);
            let bpChainDynEnum = false;
            let bpHasUndefEnumField = false;
            const bpEnumPropSet = bpIsEnumKey ? new Set() : null;
            if (bpIsEnumKey) {
              // Pre-walk the materialized cells in `bpQueue` (including any
              // user prototypes installed via `setPrototypeOf`) so we know
              // whether any intrinsic was redefined enumerable or dynamically written.
              for (let qi = 0; qi < bpQueue.length; qi++) {
                const pid = bpQueue[qi];
                const pc = state.heap ? D.overlayGet(state.heap, pid) : null;
                if (!pc) continue;
                if (D.cellMeta(pc, 'hasDeletedProp') || D.cellMeta(pc, 'hasAccessor') ||
                    D.cellMeta(pc, 'computedWrite') || D.cellMeta(pc, 'any') ||
                    D.cellMeta(pc, 'opaqueSource') || pc.protoUnknown) {
                  bpChainDynEnum = true;
                }
                if (pc.fields) {
                  for (const pk in pc.fields) {
                    if (pc.nonEnum && pc.nonEnum.has(pk)) continue;
                    bpEnumPropSet.add(pk);
                    const fv = pc.fields[pk];
                    if (fv && fv.kind === D.V.CONCRETE && fv.value === undefined) {
                      bpHasUndefEnumField = true;
                    }
                  }
                }
                if (pc.getters) {
                  for (const pk in pc.getters) {
                    if (pc.nonEnum && pc.nonEnum.has(pk)) continue;
                    bpEnumPropSet.add(pk);
                  }
                }
                if (!bpIsOwnKey) {
                  const nextProtos = D.cellProtos(pc);
                  for (let npi = 0; npi < nextProtos.length; npi++) {
                    const np = nextProtos[npi];
                    if (np && !bpVisited.has(np)) { bpVisited.add(np); bpQueue.push(np); }
                  }
                }
              }
            }
            const out = [];
            if (!bpIsEnumKey || bpChainDynEnum) {
              out.push(D.concrete(undefined, undefined, loc));
            }
            if (!isDefinitelyNumberVal(key) && (!bpIsEnumKey || bpChainDynEnum || bpHasUndefEnumField)) {
              out.push(Object.freeze(Object.assign({}, D.opaque(obj.assumptionIds || [], 'Function', loc), { jsonOrProto: true })));
            }
            if (keyCouldBeSymBp && bpType === 'Array' && !bpIsEnumKey) {
              // ECMA-262 §23.1.3.37: %Array.prototype%[@@unscopables] is an
              // OrdinaryObjectCreate(null) with only boolean `true` own data
              // properties (no Symbol keys, no custom @@toStringTag). When
              // opaque metadata/closure flags are unmutated, it remains strictly
              // inside the `jsonOrProto` closure.
              const arrProtoCell = state.heap ? D.overlayGet(state.heap, 'builtin:Array.prototype') : null;
              const arrUnscopOverridden = !!(arrProtoCell && (
                (arrProtoCell.symbols && hasOwn(arrProtoCell.symbols, 'unscopables')) ||
                (arrProtoCell.symbolGetters && hasOwn(arrProtoCell.symbolGetters, 'unscopables')) ||
                D.cellMeta(arrProtoCell, 'anySymbol')
              ));
              const unscopExtra = (!(ctx && (ctx._opaqueMetaMutated || ctx._opaqueJsonOrProtoMutated)) && !arrUnscopOverridden)
                ? { notArray: true, jsonOrProto: true }
                : { notArray: true };
              out.push(Object.freeze(Object.assign({}, D.opaque(obj.assumptionIds || [], 'Object', loc), unscopExtra)));
            }
            const keyIsPrimBp = !!(key && key.kind !== D.V.BOTTOM &&
              D.disjunctVariants(key).every((kv) => {
                if (!kv || kv.kind === D.V.BOTTOM) return true;
                if (kv.kind === D.V.CONCRETE) return kv.value === null || (typeof kv.value !== 'object' && typeof kv.value !== 'function');
                if (kv.kind === D.V.ONE_OF) return Array.isArray(kv.values) && kv.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'));
                if (kv.kind === D.V.INTERVAL || kv.kind === D.V.STR_PATTERN) return true;
                if (kv.kind === D.V.OPAQUE && (kv.typeName === 'String' || kv.typeName === 'string' ||
                    kv.typeName === 'Number' || kv.typeName === 'number' ||
                    kv.typeName === 'Boolean' || kv.typeName === 'boolean' ||
                    kv.typeName === 'Symbol' || kv.typeName === 'symbol' ||
                    kv.typeName === 'BigInt' || kv.typeName === 'bigint')) return true;
                return false;
              }));
            if ((!bpIsEnumKey || bpChainDynEnum || bpEnumPropSet.has('constructor')) &&
                keyCouldBeSpecial(key, 'constructor', '!constructor') &&
                (!readPatBp || strPatternMatches(readPatBp, 'constructor')) &&
                numericKeyCouldMatchProp(key, 'constructor')) {
              const ctorV = builtinCtorValue(ctx, bpType, loc);
              if (ctorV) {
                const taggedCtor = (keyIsPrimBp && !(bpCell0 && bpCell0.fields && hasOwn(bpCell0.fields, 'constructor')))
                  ? Object.freeze(Object.assign({}, ctorV, { implicitProtoKey: 'constructor' }))
                  : ctorV;
                out.push(taggedCtor);
              }
            }
            if ((!bpIsEnumKey || bpChainDynEnum || bpEnumPropSet.has('__proto__')) &&
                keyCouldBeSpecial(key, '__proto__', '!__proto__') &&
                (!readPatBp || strPatternMatches(readPatBp, '__proto__')) &&
                numericKeyCouldMatchProp(key, '__proto__')) {
              const bpProtoTag = [keyMatchesSpecialOnlyCoerced(key, '__proto__', '!__proto__', obj) ? '__proto__:coerced' : '__proto__'];
              const tagBpProto = (v) => (keyIsPrimBp && !(bpCell0 && bpCell0.fields && hasOwn(bpCell0.fields, '__proto__')) &&
                v && (v.kind === D.V.OBJECT || v.kind === D.V.OPAQUE))
                ? Object.freeze(Object.assign({}, v, { implicitProtoKey: '__proto__' }))
                : v;
              // §10.1.1 [[GetPrototypeOf]] of the intrinsic reflects any
              // setPrototypeOf / Annex B `__proto__` mutation recorded on its cell.
              const bpCell = bpCell0;
              const bpProtos = bpCell ? D.cellProtos(bpCell) : [];
              if (bpCell && (bpProtos.length > 0 || bpCell.protoUnknown || bpCell.nullProto)) {
                for (let bpi = 0; bpi < bpProtos.length; bpi++) {
                  out.push(bpProtos[bpi] === null
                    ? D.concrete(null, 'null', loc)
                    : tagBpProto(D.withProtoPath(D.objectRef(bpProtos[bpi], protoRefTypeName(state, bpProtos[bpi]), loc), bpProtoTag)));
                }
                if (bpCell.nullProto) out.push(D.concrete(null, 'null', loc));
                if (bpCell.protoUnknown) {
                  const bpPo = D.cellMeta(bpCell, 'protoOpaque');
                  out.push(tagBpProto((bpPo && bpPo.kind !== D.V.BOTTOM) ? D.withProtoPath(bpPo, bpProtoTag) : D.opaque([], null, loc)));
                }
              } else if (bpType === 'Object') {
                out.push(D.concrete(null, 'null', loc));
              } else {
                out.push(tagBpProto(D.withProtoPath(D.objectRef('builtin:Object.prototype', 'Object', loc), bpProtoTag)));
              }
            }
            if ((!bpIsEnumKey || bpChainDynEnum || bpEnumPropSet.has('length')) &&
                (bpType === 'Function' || bpType === 'Array' || bpType === 'String') &&
                (!readPatBp || strPatternMatches(readPatBp, 'length')) &&
                numericKeyCouldMatchProp(key, 'length')) {
              out.push(D.concrete(0, 'number', loc));
            }
            if ((!bpIsEnumKey || bpChainDynEnum || bpEnumPropSet.has('name')) &&
                bpType === 'Function' &&
                (!readPatBp || strPatternMatches(readPatBp, 'name')) &&
                numericKeyCouldMatchProp(key, 'name')) {
              out.push(D.concrete('', 'string', loc));
            }
            const bpDedup = (!bpIsEnumKey && !bpIsOwnKey && ctx && ctx._idxProtoDedup &&
              ctx._idxProtoDedup.heap === state.heap && ctx._idxProtoDedup.key === key)
              ? ctx._idxProtoDedup : null;
            for (let bqi = 0; bqi < bpQueue.length; bqi++) {
              const pid = bpQueue[bqi];
              const pc = state.heap ? D.overlayGet(state.heap, pid) : null;
              if (!pc) continue;
              if (bpDedup) {
                const dkS = 'B:S:' + pid;
                const dk = keyCouldBeSymBp ? dkS : ('B:N:' + pid);
                if (bpDedup.seen.has(dkS) || (!keyCouldBeSymBp && bpDedup.seen.has(dk))) {
                  const nextProtos = D.cellProtos(pc);
                  for (let npi = 0; npi < nextProtos.length; npi++) {
                    const np = nextProtos[npi];
                    if (np && !bpVisited.has(np)) { bpVisited.add(np); bpQueue.push(np); }
                  }
                  continue;
                }
                bpDedup.seen.add(dk);
              }
              const isBuiltinPid = typeof pid === 'string' && pid.startsWith('builtin:');
              if (D.cellMeta(pc, 'hasAccessor')) {
                out.push(D.opaque([], null, loc));
              } else if (pc.protoUnknown) {
                const pcPo = D.cellMeta(pc, 'protoOpaque');
                if (pcPo && pcPo.kind !== D.V.BOTTOM) {
                  out.push(protoOpaqueReadValue(ctx, state, pcPo, loc, keyCouldBeSymBp));
                } else {
                  out.push(D.opaque([], null, loc));
                }
              }
              if (pc.fields) {
                for (const pk in pc.fields) {
                  if (bpIsEnumKey && pc.nonEnum && pc.nonEnum.has(pk)) continue;
                  if (readPatBp && !strPatternMatches(readPatBp, pk)) continue;
                  if (!numericKeyCouldMatchProp(key, pk)) continue;
                  if (!cwKeyCouldMatchProp(key, pk)) continue;
                  const fv = pc.fields[pk];
                  if (fv && fv.kind !== D.V.BOTTOM) {
                    out.push(isBuiltinPid ? tagProtoPollutionRead(ctx, fv, pid, pk, loc) : fv);
                  }
                }
              }
              if (pc.getters) {
                for (const pk in pc.getters) {
                  if (bpIsEnumKey && pc.nonEnum && pc.nonEnum.has(pk)) continue;
                  if (readPatBp && !strPatternMatches(readPatBp, pk)) continue;
                  if (!numericKeyCouldMatchProp(key, pk)) continue;
                  if (!cwKeyCouldMatchProp(key, pk)) continue;
                  out.push(D.opaque([], null, loc));
                }
              }
              const pOpaqueSrc = D.cellMeta(pc, 'opaqueSource');
              if (pOpaqueSrc && pOpaqueSrc.kind !== D.V.BOTTOM) {
                out.push(isBuiltinPid ? tagProtoPollutionRead(ctx, pOpaqueSrc, pid, null, loc) : pOpaqueSrc);
              }
              const pAny = D.cellMeta(pc, 'any');
              if (pAny && pAny.kind !== D.V.BOTTOM) {
                out.push(isBuiltinPid ? tagProtoPollutionRead(ctx, pAny, pid, null, loc) : pAny);
              }
              const pCw = D.cellMeta(pc, 'computedWrite');
              if (pCw && pCw.kind !== D.V.BOTTOM) {
                const pCwKey = D.cellMeta(pc, 'computedWriteKey');
                const pCwPat = pCwKey ? strPatternOfKey(pCwKey) : null;
                if (!keyDisjointFromPattern(key, readPatBp, pCwPat)) {
                  out.push(isBuiltinPid ? tagProtoPollutionRead(ctx, pCw, pid, null, loc) : pCw);
                }
              }
              if (keyCouldBeSymBp && !bpIsEnumKey) {
                if (pc.symbols) {
                  for (const sk in pc.symbols) {
                    const sv = pc.symbols[sk];
                    if (sv && sv.kind !== D.V.BOTTOM) out.push(sv);
                  }
                }
                if (pc.symbolGetters && Object.keys(pc.symbolGetters).length > 0) {
                  out.push(D.opaque([], null, loc));
                }
                const pAnySym = D.cellMeta(pc, 'anySymbol');
                if (pAnySym && pAnySym.kind !== D.V.BOTTOM) out.push(pAnySym);
              }
              if (!bpIsOwnKey) {
                const nextProtos = D.cellProtos(pc);
                for (let npi = 0; npi < nextProtos.length; npi++) {
                  const np = nextProtos[npi];
                  if (np && !bpVisited.has(np)) { bpVisited.add(np); bpQueue.push(np); }
                }
              }
            }
            if (out.length === 0) return D.setReg(state, instr.dest, D.bottom());
            return D.setReg(state, instr.dest, flushDirectIndexOut(ctx, key, out));
          }
        }
      }
      const cell = D.overlayGet(state.heap, obj.objId);
      if (cell && cell.fields) {
        const keyInBoundsDense = isKeyInBoundsForDenseArray(ctx, cell, obj.objId, instr.object, key);
        const lookup = (keyStr) => propLookupForVariant(ctx, state, obj, {
          object: instr.object,
          propName: keyStr,
          dest: instr.dest,
          keyInBounds: keyInBoundsDense && /^\d+$/.test(keyStr),
        }, loc);

        // Case 2: OneOf key.
        if (key && key.kind === D.V.ONE_OF && Array.isArray(key.values)) {
          const collected = [];
          let newState = state;
          for (const kv of key.values) {
            const ks = String(kv);
            const getters = accessorClosures(newState, obj, 'get', ks, 'field');
            if (getters.length > 0) {
              for (const getter of getters) {
                const r = await invokeAccessor(ctx, newState, getter, obj, [], loc);
                newState = r.state;
                collected.push(r.value || D.concrete(undefined, undefined, loc));
              }
              if (getters.mayMiss) collected.push(lookup(ks));
            } else {
              collected.push(lookup(ks));
            }
          }
          if (collected.length > 0) {
            const joined = D.joinMany(collected, ctx.typeDB);
            if (joined && joined.kind !== D.V.BOTTOM) return D.setReg(newState, instr.dest, joined);
          }
        }

        // Case 3: Interval key. We iterate the CELL's existing
        // numeric-named fields, not the interval indices —
        // that way the cost is bounded by heap structure (the
        // number of fields the cell actually holds) rather
        // than by a magic cap on interval width, and an
        // Interval(0, +Infinity) on a 3-element array does
        // the right thing: it picks up fields 0/1/2 and unions
        // `undefined` when bounds extend outside the populated range.
        if (key && key.kind === D.V.INTERVAL &&
            typeof key.lo === 'number' && typeof key.hi === 'number') {
          const collected = [];
          let inRangeCount = 0;
          for (const k in cell.fields) {
            const n = Number(k);
            if (!Number.isFinite(n) || !Number.isInteger(n) || String(n) !== k) continue;
            if (n < key.lo || n > key.hi) continue;
            const fv = cell.fields[k];
            if (!fv) continue;
            collected.push(fv);
            inRangeCount++;
          }
          const cellAny = (cell.kind === 'Array' || cell.kind === 'Arguments' || cell.kind === 'TypedArray')
            ? D.cellMeta(cell, 'any') : null;
          if (cellAny) collected.push(cellAny);
          const maxFieldKey = highestNumericKey(cell.fields);
          const coveredInBounds = keyInBoundsDense && collected.length > 0 &&
            (!!cellAny || !!cell.denseBounded || (maxFieldKey !== null && key.lo >= 0 && key.hi <= maxFieldKey));
          const rangeSpansMissing = !coveredInBounds && (
            maxFieldKey === null ||
            key.lo < 0 ||
            key.hi > maxFieldKey ||
            (Number.isFinite(key.lo) && Number.isFinite(key.hi) &&
              (Math.floor(key.hi) - Math.ceil(key.lo) + 1) > inRangeCount)
          );
          if (rangeSpansMissing) {
            collected.push(D.concrete(undefined, undefined, loc));
          }
          if (collected.length > 0) return D.setReg(state, instr.dest, D.joinMany(collected, ctx.typeDB));
        }

        // Case 5 (fallback): key is Opaque / Top / StrPattern /
        // an unbounded Interval. Handle Set and Map iteration
        // cleanly, and otherwise join every data field as a sound
        // over-approximation.
        if (cell.kind === 'Set' || cell.kind === 'Generator' || cell.kind === 'Iterator') {
          const elems = collectSetElements(cell);
          if (elems.joined) {
            return D.setReg(state, instr.dest, elems.joined);
          }
          return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
        }
        if (cell.kind === 'Map' || cell.kind === 'WeakMap') {
          const info = collectMapEntries(cell, loc);
          if (info.joinedVals) {
            const pair = allocArrayFromValues(
              ctx, state, instr, 'me',
              [info.joinedKeys || D.opaque([], null, loc), info.joinedVals], 2, loc
            );
            return D.setReg(pair.state, instr.dest, pair.ref);
          }
          return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
        }
        if (cell.kind === 'URLSearchParams' || cell.kind === 'FormData' || cell.kind === 'Headers') {
          const fallbackLabel = cell.kind === 'URLSearchParams' ? 'url'
            : (cell.kind === 'FormData' ? 'postMessage' : 'network');
          let joinedK = null;
          let joinedV = null;
          if (cell.entries) {
            for (const k in cell.entries) {
              const kv = D.concrete(k, 'string', loc);
              const fv = cell.entries[k];
              joinedK = joinedK ? D.join(joinedK, kv) : kv;
              joinedV = joinedV ? D.join(joinedV, fv) : fv;
            }
          }
          const anyEntry = D.cellMeta(cell, 'any');
          const keysEntry = D.cellMeta(cell, 'keys');
          if (keysEntry) {
            joinedK = joinedK ? D.join(joinedK, keysEntry) : keysEntry;
          }
          if (anyEntry) {
            if (!keysEntry) joinedK = joinedK ? D.join(joinedK, D.opaque([], 'String', loc)) : D.opaque([], 'String', loc);
            joinedV = joinedV ? D.join(joinedV, anyEntry) : anyEntry;
          }
          if (D.cellMeta(cell, 'tainted')) {
            const taintedVal = D.opaque(obj.assumptionIds || [], 'String', loc,
              mergeLabelSets(obj.labels, D.freezeSet([fallbackLabel])));
            joinedK = joinedK ? D.join(joinedK, taintedVal) : taintedVal;
            joinedV = joinedV ? D.join(joinedV, taintedVal) : taintedVal;
          }
          if (joinedV || joinedK) {
            const pair = allocArrayFromValues(
              ctx, state, instr, 'pe',
              [joinedK || D.opaque([], 'String', loc), joinedV || D.opaque([], 'String', loc)], 2, loc
            );
            return D.setReg(pair.state, instr.dest, pair.ref);
          }
          return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
        }
        // ECMA-262 §10.4.5.4 (`TypedArray.[[Get]]`): canonical numeric index
        // reads on a TypedArray NEVER delegate to `[[Prototype]]`; valid
        // integer indices return the element (Number/BigInt) and out-of-bounds
        // or non-integer numeric indices return `undefined`.
        if (cell.kind === 'TypedArray' && key && key.kind !== D.V.BOTTOM) {
          const isNumVariant = (kv) => {
            if (!kv || kv.kind === D.V.BOTTOM) return true;
            if (kv.kind === D.V.INTERVAL) return true;
            if (kv.kind === D.V.CONCRETE) return typeof kv.value === 'number';
            if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values) && kv.values.length > 0) {
              return kv.values.every(x => typeof x === 'number');
            }
            if (kv.kind === D.V.OPAQUE && kv.typeName === 'Number') return true;
            return false;
          };
          if (D.disjunctVariants(key).every(isNumVariant)) {
            const taCollected = [];
            for (const k in cell.fields) {
              if (!/^\d+$/.test(k)) continue;
              const fv = cell.fields[k];
              if (fv && fv.kind !== D.V.BOTTOM) taCollected.push(fv);
            }
            const taAny = D.cellMeta(cell, 'any');
            if (taAny && taAny.kind !== D.V.BOTTOM) taCollected.push(taAny);
            if (cell.fields && cell.fields.buffer && cell.fields.buffer.kind === D.V.OBJECT && cell.fields.buffer.objId) {
              const bc = D.overlayGet(state.heap, cell.fields.buffer.objId);
              if (bc && bc.kind === 'ArrayBuffer') {
                const bAny = D.cellMeta(bc, 'any');
                const bWriter = D.cellMeta(bc, 'writer');
                const exclusiveSelf = !!(bWriter && bWriter.kind === D.V.CONCRETE && bWriter.value === obj.objId);
                if (!exclusiveSelf && bAny && bAny.kind !== D.V.BOTTOM) taCollected.push(bAny);
              }
            }
            if (taCollected.length === 0) {
              const elemType = (obj.typeName === 'BigInt64Array' || obj.typeName === 'BigUint64Array')
                ? 'BigInt' : 'Number';
              taCollected.push(D.opaque(obj.assumptionIds || [], elemType, loc, obj.labels));
            }
            taCollected.push(D.concrete(undefined, undefined, loc));
            return D.setReg(state, instr.dest, D.joinMany(taCollected, ctx.typeDB));
          }
        }
        const isArrayCell = cell.kind === 'Array' || cell.kind === 'Arguments' || obj.typeName === 'Array';
        const readKeyPat = strPatternOfKey(key);
        const collected = [];
        let protoDedupHit = false;
        for (const k in cell.fields) {
          if (isArrayCell && k === 'length') continue;
          if (readKeyPat && !strPatternMatches(readKeyPat, k)) continue;
          if (!numericKeyCouldMatchProp(key, k)) continue;
          const fv = cell.fields[k];
          if (!fv) continue;
          collected.push(fv);
        }
        if (cell.getters) {
          for (const gk in cell.getters) {
            if (isArrayCell && gk === 'length') continue;
            if (readKeyPat && !strPatternMatches(readKeyPat, gk)) continue;
            if (!numericKeyCouldMatchProp(key, gk)) continue;
            const gVal = cell.getters[gk];
            const gVars = gVal ? D.disjunctVariants(gVal) : [];
            let invokedAny = false;
            let hasNonClosure = false;
            for (let gi = 0; gi < gVars.length; gi++) {
              const gv = gVars[gi];
              if (!gv || gv.kind === D.V.BOTTOM) continue;
              if (gv.kind === D.V.CLOSURE || gv.kind === D.V.BOUND_METHOD || gv.boundCall) {
                invokedAny = true;
                const savedGetterThrew = ctx._instrThrew;
                ctx._instrThrew = false;
                const gr = await invokeAccessor(ctx, state, gv, obj, [], loc);
                const gDefThrow = !!(ctx._instrThrew || (gr.state && D.isDefiniteThrow(gr.state)));
                ctx._instrThrew = savedGetterThrew;
                if (gr.state && gr.state !== state) {
                  if (gDefThrow) {
                    const pt = gr.state.throws && gr.state.throws.pending;
                    let nonDef = D.setMayThrow(D.clearThrows(gr.state), true);
                    if (pt && pt.kind !== D.V.BOTTOM) nonDef = D.addPendingThrown(nonDef, pt, ctx.typeDB);
                    state = D.joinStates(state, nonDef, ctx.typeDB);
                  } else {
                    state = D.joinStates(state, gr.state, ctx.typeDB);
                  }
                }
                if (gr.value && gr.value.kind !== D.V.BOTTOM) {
                  collected.push(gr.value);
                }
              } else if (!(gv.kind === D.V.CONCRETE && gv.value === undefined)) {
                hasNonClosure = true;
              }
            }
            if (!invokedAny || hasNonClosure) {
              collected.push(D.opaque([], null, loc));
            }
          }
        }
        // ECMA-262 §B.2.2.1 (`Object.prototype.__proto__`) and §20.1.3.1
        // (`Object.prototype.constructor`): reading `obj[key]` on a plain object
        // inheriting from `Object.prototype` with an unguarded attacker-controlled
        // string key can resolve the object's [[Prototype]] or `%Object%`.
        // When `key` is guaranteed to be an own key of this exact non-summary
        // object (e.g. from `Object.keys(obj)` with no intervening `delete`),
        // ECMA-262 §10.1.8 resolves strictly to an own property of `obj`.
        const recvRefTok = (instr && instr.object != null)
          ? resolveOwnKeyRefToken(ctx, state, instr.object, false)
          : null;
        const isOwnKeyVariant = (kv) => !!(obj && obj.objId &&
          !D.cellMeta(cell, 'hasDeletedProp') && kv && kv.ownKeyOf && (
            (!cell.isSummary && kv.ownKeyOf.has(obj.objId)) ||
            (recvRefTok && kv.ownKeyOf.has(recvRefTok))
          ));
        const isForInKeyVariant = (kv) => !!(obj && obj.objId &&
          !D.cellMeta(cell, 'hasDeletedProp') && kv && kv.forInOf && (
            (!cell.isSummary && kv.forInOf.has(obj.objId)) ||
            (recvRefTok && kv.forInOf.has(recvRefTok))
          ));
        const keyVariantsForProto = (key && key.kind !== D.V.BOTTOM)
          ? D.disjunctVariants(key).filter((kv) => !isOwnKeyVariant(kv))
          : [];
        const keyIsOwnOfObj = !!(key && key.kind !== D.V.BOTTOM && keyVariantsForProto.length === 0);
        const nonOwnKeyCouldBeSpecial = (propName, guardFact, skipForIn) =>
          keyVariantsForProto.some((kv) => !(skipForIn && isForInKeyVariant(kv)) && keyCouldBeSpecial(kv, propName, guardFact));
        if (!keyIsOwnOfObj) {
          const protos = D.cellProtos(cell);
          if ((isArrayCell || cell.kind === 'Object' || cell.kind === 'object') && !cell.nullProto) {
            const defProto = isArrayCell ? 'builtin:Array.prototype' : 'builtin:Object.prototype';
            const defProtoType = isArrayCell ? 'Array' : 'Object';
            const defCtorType = isArrayCell ? 'GlobalArrayCtor' : 'GlobalObjectCtor';
            const defProtoCell = state.heap ? D.overlayGet(state.heap, defProto) : null;
            const protoEnumHas = (pName) => !!(defProtoCell && defProtoCell.fields &&
              hasOwn(defProtoCell.fields, pName) && !(defProtoCell.nonEnum && defProtoCell.nonEnum.has(pName)));
            const keyIsPrim = !!(key && key.kind !== D.V.BOTTOM &&
              D.disjunctVariants(key).every((kv) => {
                if (!kv || kv.kind === D.V.BOTTOM) return true;
                if (kv.kind === D.V.CONCRETE) {
                  return kv.value === null || (typeof kv.value !== 'object' && typeof kv.value !== 'function');
                }
                if (kv.kind === D.V.ONE_OF) {
                  return Array.isArray(kv.values) &&
                    kv.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'));
                }
                if (kv.kind === D.V.INTERVAL || kv.kind === D.V.STR_PATTERN) return true;
                if (kv.kind === D.V.OPAQUE && (kv.typeName === 'String' || kv.typeName === 'string' ||
                    kv.typeName === 'Number' || kv.typeName === 'number' ||
                    kv.typeName === 'Boolean' || kv.typeName === 'boolean' ||
                    kv.typeName === 'Symbol' || kv.typeName === 'symbol' ||
                    kv.typeName === 'BigInt' || kv.typeName === 'bigint')) return true;
                return false;
              }));
            const keyMatchesOnlyCoerced = (propName, guardFact, skipForIn) => {
              const strExcl = '!str:' + propName;
              let matched = false;
              for (let ki = 0; ki < keyVariantsForProto.length; ki++) {
                const kv = keyVariantsForProto[ki];
                if ((skipForIn && isForInKeyVariant(kv)) || !keyCouldBeSpecial(kv, propName, guardFact)) continue;
                matched = true;
                const exclDirect = !!(
                  (kv.sanitizedFor && kv.sanitizedFor.has(strExcl)) ||
                  kv.kind === D.V.OBJECT ||
                  (kv.kind === D.V.OPAQUE && kv.typeName && kv.typeName !== 'String' && kv.typeName !== 'string')
                );
                if (!exclDirect) return false;
              }
              return matched;
            };
            const tagImplicit = (v, ipk, coercedOnly) => {
              const withPath = D.withProtoPath(v, [coercedOnly ? ipk + ':coerced' : ipk]);
              return keyIsPrim ? Object.freeze(Object.assign({}, withPath, { implicitProtoKey: ipk })) : withPath;
            };
            if (!(cell.fields && hasOwn(cell.fields, '__proto__')) &&
                nonOwnKeyCouldBeSpecial('__proto__', '!__proto__', !protoEnumHas('__proto__'))) {
              const protoCoerced = keyMatchesOnlyCoerced('__proto__', '!__proto__', !protoEnumHas('__proto__'));
              if (protos.length > 0) {
                for (let pi = 0; pi < protos.length; pi++) {
                  if (protos[pi] !== null) {
                    collected.push(tagImplicit(D.objectRef(protos[pi], protoRefTypeName(state, protos[pi]), loc), '__proto__', protoCoerced));
                  }
                }
                if (cell.protoUnknown) collected.push(tagImplicit(D.objectRef(defProto, defProtoType, loc), '__proto__', protoCoerced));
              } else {
                collected.push(tagImplicit(D.objectRef(defProto, defProtoType, loc), '__proto__', protoCoerced));
              }
              if (cell.protoUnknown) {
                // §10.1.1: an opaque [[Prototype]] (closure / `Object` / opaque
                // value from setPrototypeOf) is returned by the `__proto__` getter.
                const cpoP = D.cellMeta(cell, 'protoOpaque');
                collected.push(tagImplicit((cpoP && cpoP.kind !== D.V.BOTTOM) ? cpoP : D.opaque([], null, loc), '__proto__', protoCoerced));
              }
            }
            if (!(cell.fields && hasOwn(cell.fields, 'constructor')) &&
                nonOwnKeyCouldBeSpecial('constructor', '!constructor', !protoEnumHas('constructor')) &&
                (protos.length === 0 || cell.protoUnknown || protos.indexOf(defProto) !== -1)) {
              const ctorCoerced = keyMatchesOnlyCoerced('constructor', '!constructor', !protoEnumHas('constructor'));
              collected.push(tagImplicit(D.opaque([], defCtorType, loc), 'constructor', ctorCoerced));
            }
          }
          // ECMA-262 §10.1.8 (OrdinaryGet): dynamic `obj[key]` walks the full
          // [[Prototype]] chain (custom prototypes from `Object.create(p)` /
          // class inheritance as well as polluted `Object.prototype` /
          // `Array.prototype` cells).
          if (state.heap && (protos.length > 0 || !cell.nullProto || cell.protoUnknown)) {
            const pQueue = [];
            const pVisited = new Set([obj.objId]);
            const enqueueProto = (pid) => {
              if (pid && !pVisited.has(pid)) {
                pVisited.add(pid);
                pQueue.push(pid);
              }
            };
            for (let pi = 0; pi < protos.length; pi++) enqueueProto(protos[pi]);
            if (isArrayCell && !cell.nullProto) enqueueProto('builtin:Array.prototype');
            if (!cell.nullProto && (protos.length === 0 || cell.protoUnknown)) {
              enqueueProto('builtin:Object.prototype');
            }
            const keyIsForInOfObj = keyVariantsForProto.length > 0 &&
              keyVariantsForProto.every(isForInKeyVariant);
            let anyProtoUnknownUnbounded = false;
            let protoOpaqueAcc = null;
            const noteProtoUnknownCell = (uc) => {
              if (!uc || !uc.protoUnknown) return;
              const po = D.cellMeta(uc, 'protoOpaque');
              if (po && po.kind !== D.V.BOTTOM) {
                protoOpaqueAcc = protoOpaqueAcc ? D.join(protoOpaqueAcc, po, ctx.typeDB) : po;
              } else {
                anyProtoUnknownUnbounded = true;
              }
            };
            noteProtoUnknownCell(cell);
            const objDedup = ctx && ctx._idxProtoDedup && ctx._idxProtoDedup.heap === state.heap &&
              ctx._idxProtoDedup.key === key ? ctx._idxProtoDedup.objSeen : null;
            for (let qi = 0; qi < pQueue.length; qi++) {
              const pid = pQueue[qi];
              const pc = D.overlayGet(state.heap, pid);
              if (!pc) continue;
              const isBuiltinPid = typeof pid === 'string' && pid.startsWith('builtin:');
              if (pc.protoUnknown) noteProtoUnknownCell(pc);
              const hasPcGetters = !!(pc.getters && Object.keys(pc.getters).length > 0);
              const dk = (objDedup && !hasPcGetters) ? ((keyIsForInOfObj ? 'E:' : 'A:') + pid) : null;
              if (objDedup && dk && objDedup.has(dk)) {
                if (objDedup.get(dk)) protoDedupHit = true;
                const nextProtos = D.cellProtos(pc);
                for (let npi = 0; npi < nextProtos.length; npi++) enqueueProto(nextProtos[npi]);
                if (!pc.nullProto && nextProtos.length === 0 && pid !== 'builtin:Object.prototype') {
                  enqueueProto('builtin:Object.prototype');
                }
                continue;
              }
              const beforeLen = collected.length;
              if (pc.fields) {
                for (const pk in pc.fields) {
                  if (keyIsForInOfObj && pc.nonEnum && pc.nonEnum.has(pk)) continue;
                  if (readKeyPat && !strPatternMatches(readKeyPat, pk)) continue;
                  if (!numericKeyCouldMatchProp(key, pk)) continue;
                  if (!cwKeyCouldMatchProp(key, pk)) continue;
                  let fv = pc.fields[pk];
                  if (fv && fv.kind !== D.V.BOTTOM) {
                    if (isBuiltinPid) fv = tagProtoPollutionRead(ctx, fv, pid, pk, loc);
                    collected.push(fv);
                  }
                }
              }
              if (hasPcGetters) {
                for (const pk in pc.getters) {
                  if (keyIsForInOfObj && pc.nonEnum && pc.nonEnum.has(pk)) continue;
                  if (readKeyPat && !strPatternMatches(readKeyPat, pk)) continue;
                  if (!numericKeyCouldMatchProp(key, pk)) continue;
                  if (!cwKeyCouldMatchProp(key, pk)) continue;
                  if (cell.fields && hasOwn(cell.fields, pk) &&
                      !(cell.maybeAbsentFields && cell.maybeAbsentFields.has(pk))) {
                    continue;
                  }
                  const gVal = pc.getters[pk];
                  const gVars = gVal ? D.disjunctVariants(gVal) : [];
                  let invokedAny = false;
                  let hasNonClosure = false;
                  for (let gi = 0; gi < gVars.length; gi++) {
                    const gv = gVars[gi];
                    if (!gv || gv.kind === D.V.BOTTOM) continue;
                    if (gv.kind === D.V.CLOSURE || gv.kind === D.V.BOUND_METHOD || gv.boundCall) {
                      invokedAny = true;
                      const savedGetterThrew = ctx._instrThrew;
                      ctx._instrThrew = false;
                      const gr = await invokeAccessor(ctx, state, gv, obj, [], loc);
                      const gDefThrow = !!(ctx._instrThrew || (gr.state && D.isDefiniteThrow(gr.state)));
                      ctx._instrThrew = savedGetterThrew;
                      if (gr.state && gr.state !== state) {
                        if (gDefThrow) {
                          const pt = gr.state.throws && gr.state.throws.pending;
                          let nonDef = D.setMayThrow(D.clearThrows(gr.state), true);
                          if (pt && pt.kind !== D.V.BOTTOM) nonDef = D.addPendingThrown(nonDef, pt, ctx.typeDB);
                          state = D.joinStates(state, nonDef, ctx.typeDB);
                        } else {
                          state = D.joinStates(state, gr.state, ctx.typeDB);
                        }
                      }
                      if (gr.value && gr.value.kind !== D.V.BOTTOM) {
                        const retV = isBuiltinPid ? tagProtoPollutionRead(ctx, gr.value, pid, pk, loc) : gr.value;
                        collected.push(retV);
                      }
                    } else if (!(gv.kind === D.V.CONCRETE && gv.value === undefined)) {
                      hasNonClosure = true;
                    }
                  }
                  if (!invokedAny || hasNonClosure) {
                    collected.push(D.opaque([], null, loc));
                  }
                }
              }
              const pOpaqueSrc = D.cellMeta(pc, 'opaqueSource');
              if (pOpaqueSrc && pOpaqueSrc.kind !== D.V.BOTTOM) {
                collected.push(isBuiltinPid ? tagProtoPollutionRead(ctx, pOpaqueSrc, pid, null, loc) : pOpaqueSrc);
              }
              const pAny = D.cellMeta(pc, 'any');
              if (pAny && pAny.kind !== D.V.BOTTOM) {
                collected.push(isBuiltinPid ? tagProtoPollutionRead(ctx, pAny, pid, null, loc) : pAny);
              }
              const pCw = D.cellMeta(pc, 'computedWrite');
              if (pCw && pCw.kind !== D.V.BOTTOM) {
                collected.push(isBuiltinPid ? tagProtoPollutionRead(ctx, pCw, pid, null, loc) : pCw);
              }
              if (objDedup && dk) objDedup.set(dk, collected.length > beforeLen);
              const nextProtos = D.cellProtos(pc);
              for (let npi = 0; npi < nextProtos.length; npi++) enqueueProto(nextProtos[npi]);
              if (!pc.nullProto && nextProtos.length === 0 && pid !== 'builtin:Object.prototype') {
                enqueueProto('builtin:Object.prototype');
              }
            }
            if (anyProtoUnknownUnbounded) {
              collected.push(D.opaque([], null, loc));
            } else if (protoOpaqueAcc) {
              const keyMayBeSym = indexKeyCouldBeSymbol(ctx, state, key);
              const isCleanBpForJsonProto = (pid) => {
                const pc = state.heap ? D.overlayGet(state.heap, pid) : null;
                if (!pc) return true;
                if (D.cellMeta(pc, 'any') || D.cellMeta(pc, 'widened') ||
                    D.cellMeta(pc, 'computedWrite') || D.cellMeta(pc, 'opaqueSource') ||
                    D.cellMeta(pc, 'hasAccessor')) return false;
                if (pc.getters && Object.keys(pc.getters).length > 0) return false;
                if (pc.fields && Object.keys(pc.fields).length > 0) return false;
                if (pc.deleted && pc.deleted.size > 0) return false;
                if (pc.protoUnknown || pc.protos) return false;
                if (pc.proto !== undefined && pc.proto !== null && pc.proto !== 'builtin:Object.prototype') return false;
                return true;
              };
              if (!keyMayBeSym && !(ctx && (ctx._opaqueMetaMutated || ctx._opaqueJsonPropMutated)) &&
                  valueStaysInJsonClosure(state, protoOpaqueAcc, false) &&
                  isCleanBpForJsonProto('builtin:Object.prototype') &&
                  isCleanBpForJsonProto('builtin:Array.prototype')) {
                // ECMA-262 §10.1.8.1 + §25.5.1 + Annex B §B.2.2.1.2: a prototype
                // assigned from pure JSON values can only be a plain JSON Object
                // or JSON Array (primitives are ignored by `__proto__` setter).
                // Keep own JSON values (`jsonDecoded`) separate from inherited
                // `Function` methods and built-in constructors so downstream
                // `Object.prototype.toString` / `typeof` checks remain precise.
                collected.push(Object.freeze(Object.assign({}, D.opaque([], null, loc, protoOpaqueAcc.labels), { jsonDecoded: true })));
                if (!isDefinitelyNumberVal(key)) {
                  collected.push(Object.freeze(Object.assign({}, D.opaque([], 'Function', loc), { jsonOrProto: true })));
                }
                if ((!readKeyPat || strPatternMatches(readKeyPat, 'length')) && numericKeyCouldMatchProp(key, 'length')) {
                  collected.push(D.interval(0, 0xFFFFFFFF, loc, undefined, true));
                }
                if (keyCouldBeSpecial(key, 'constructor', '!constructor') &&
                    (!readKeyPat || strPatternMatches(readKeyPat, 'constructor')) &&
                    numericKeyCouldMatchProp(key, 'constructor')) {
                  const cObj = builtinCtorValue(ctx, 'Object', loc);
                  const cArr = builtinCtorValue(ctx, 'Array', loc);
                  const cTag = [keyMatchesSpecialOnlyCoerced(key, 'constructor', '!constructor', obj) ? 'constructor:coerced' : 'constructor'];
                  if (cObj) collected.push(D.withProtoPath(cObj, cTag));
                  if (cArr) collected.push(D.withProtoPath(cArr, cTag));
                }
                if (keyCouldBeSpecial(key, '__proto__', '!__proto__') &&
                    (!readKeyPat || strPatternMatches(readKeyPat, '__proto__')) &&
                    numericKeyCouldMatchProp(key, '__proto__')) {
                  const pTag = [keyMatchesSpecialOnlyCoerced(key, '__proto__', '!__proto__', obj) ? '__proto__:coerced' : '__proto__'];
                  collected.push(D.withProtoPath(D.objectRef('builtin:Object.prototype', 'Object', loc), pTag));
                  collected.push(D.withProtoPath(D.objectRef('builtin:Array.prototype', 'Array', loc), pTag));
                }
              } else {
                collected.push(protoOpaqueReadValue(ctx, state, protoOpaqueAcc, loc, keyMayBeSym));
              }
            }
          }
        }
        const metaOpaqueSrc = D.cellMeta(cell, 'opaqueSource');
        if (metaOpaqueSrc) collected.push(metaOpaqueSrc);
        const metaAny = D.cellMeta(cell, 'any');
        if (metaAny) collected.push(metaAny);
        const metaComputed = D.cellMeta(cell, 'computedWrite');
        if (metaComputed) collected.push(metaComputed);
        if (D.cellMeta(cell, 'urlParamsBacked')) {
          collected.push(D.opaque(obj.assumptionIds || [], 'String', loc, ['url']));
        }
        if (collected.length > 0) {
          if (isArrayCell || cell.kind === 'Object' || cell.kind === 'object') {
            collected.push(D.concrete(undefined, undefined, loc));
          }
          const bulk = ctx && ctx._idxProtoDedup && ctx._idxProtoDedup.key === key &&
            ctx._idxProtoDedup.impreciseBuf ? ctx._idxProtoDedup : null;
          if (bulk) {
            for (let ci = 0; ci < collected.length; ci++) {
              const cv = collected[ci];
              if (cv && cv.kind !== D.V.BOTTOM && !bulk.impreciseSeen.has(cv)) {
                bulk.impreciseSeen.add(cv);
                bulk.impreciseBuf.push(cv);
              }
            }
            return D.setReg(state, instr.dest, D.bottom());
          }
          const joined = D.joinMany(collected, ctx.typeDB);
          const a = ctx.assumptions.raise(
            REASONS.UNIMPLEMENTED,
            'imprecise-index: computed index read with opaque key, joining every field as a sound over-approximation',
            loc
          );
          const withIds = D.withAssumptionIds(joined, [a.id]);
          return D.setReg(state, instr.dest, withIds);
        }
        if ((cell.kind === 'String' || cell.kind === 'Number' || cell.kind === 'Boolean') &&
            !builtinProtoHasOpaqueMeta(state, cell.kind)) {
          const boxPrim = primIndexLookup(ctx, state, obj, cell.kind, key, loc);
          if (boxPrim) return D.setReg(state, instr.dest, boxPrim);
        }
        if (protoDedupHit) {
          return D.setReg(state, instr.dest,
            (isArrayCell || cell.kind === 'Object' || cell.kind === 'object')
              ? D.concrete(undefined, undefined, loc) : D.bottom());
        }
        // Empty array / plain object cell with no matching own or inherited
        // properties after walking the prototype chain yields `undefined`.
        if ((isArrayCell || ((cell.kind === 'Object' || cell.kind === 'object') && !cell.protoUnknown)) &&
            !(obj.labels && obj.labels.size > 0)) {
          return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
        }
      }
    }

    if (obj && obj.kind === D.V.OPAQUE) {
      const elemType = (obj.innerType && dbType(ctx.typeDB, obj.innerType))
        ? obj.innerType
        : iteratedElementType(ctx, obj.typeName);
      const forInKeySan = (obj.typeName === 'Array' && obj.innerType === 'String' &&
        obj.sanitizedFor && obj.sanitizedFor.size > 0) ? obj.sanitizedFor : null;
      const forInKeyOwners = (obj.typeName === 'Array' && obj.innerType === 'String' &&
        obj.forInOf && obj.forInOf.size > 0) ? obj.forInOf : null;
      const forInKeySourceSym = (obj.typeName === 'Array' && obj.innerType === 'String' &&
        typeof obj._keySourceSym === 'string' && obj._keySourceSym.length > 0)
        ? obj._keySourceSym : null;
      const attachForInKeySan = (v) => {
        if (!forInKeySan && !forInKeyOwners && !forInKeySourceSym) return v;
        const ex = {};
        if (forInKeySan) ex.sanitizedFor = forInKeySan;
        if (forInKeyOwners) ex.forInOf = forInKeyOwners;
        if (forInKeySourceSym) ex._keySourceSym = forInKeySourceSym;
        return Object.freeze(Object.assign({}, v, ex));
      };
      // Symbol-keyed read on an Opaque receiver (`o[Symbol.toStringTag]`,
      // `o[Symbol.iterator]`): route through propLookupForVariant's symbol
      // namespace identically to OBJECT/CLOSURE/CONCRETE receivers.
      if (key && key.kind === D.V.OPAQUE && key.typeName === 'Symbol') {
        const v = propLookupForVariant(ctx, state, obj, {
          object: instr.object,
          propName: key.symbolName || 'any',
          propKind: 'symbol',
          dest: instr.dest,
        }, loc);
        return D.setReg(state, instr.dest, v);
      }
      // Concrete key on an Opaque receiver: numeric indexing on a typed
      // iterable (`NodeList[0]`, `HTMLCollection[0]`, `FileList[0]`)
      // yields `iteratesType`; named property access (`document["cookie"]`,
      // `window["eval"]`, `el.dataset["token"]`) routes through
      // propLookupForVariant identically to dotted access.
      const forInKeyProvesOwnOnJson = (keyStr) => {
        if (!obj.jsonDecoded || obj.domCell ||
            (ctx && (ctx._opaqueMetaMutated || ctx._opaqueJsonPropMutated))) return false;
        if (obj.typeName && obj.typeName !== 'Object' && obj.typeName !== 'Array') return false;
        const candProtos = obj.typeName === 'Array'
          ? ['builtin:Array.prototype', 'builtin:Object.prototype']
          : (obj.notArray ? ['builtin:Object.prototype'] : ['builtin:Object.prototype', 'builtin:Array.prototype']);
        if (!obj.typeName && !obj.objectOrNull) {
          candProtos.push('builtin:String.prototype', 'builtin:Number.prototype', 'builtin:Boolean.prototype');
        }
        for (let pi = 0; pi < candProtos.length; pi++) {
          const pid = candProtos[pi];
          const pc = state.heap ? D.overlayGet(state.heap, pid) : null;
          if (!pc) continue;
          if (D.cellMeta(pc, 'widened') || D.cellMeta(pc, 'opaqueSource') ||
              D.cellMeta(pc, 'hasAccessor') || D.cellMeta(pc, 'any') ||
              D.cellMeta(pc, 'hasDeletedProp')) {
            return false;
          }
          if (pc.protoUnknown || pc.protos) return false;
          if (pid === 'builtin:Object.prototype') {
            if (pc.proto !== undefined && pc.proto !== null) return false;
          } else if (pc.proto !== undefined && pc.proto !== null && pc.proto !== 'builtin:Object.prototype') {
            return false;
          }
          if (pc.fields && hasOwn(pc.fields, keyStr) && !(pc.nonEnum && pc.nonEnum.has(keyStr))) return false;
          if (pc.getters && hasOwn(pc.getters, keyStr) && !(pc.nonEnum && pc.nonEnum.has(keyStr))) return false;
          const cw = D.cellMeta(pc, 'computedWrite');
          if (cw && cw.kind !== D.V.BOTTOM) {
            const skipProtoCw = keyStr === '__proto__' && !D.cellMeta(pc, 'definedOwnProto');
            if (!skipProtoCw && cwKeyCouldMatchProp(D.cellMeta(pc, 'computedWriteKey'), keyStr)) {
              return false;
            }
          }
        }
        return true;
      };
      if (exactKStr !== null) {
        const keyStr = exactKStr;
        if (elemType && /^\d+$/.test(keyStr)) {
          return D.setReg(state, instr.dest,
            attachForInKeySan(D.opaque(obj.assumptionIds, elemType, loc, obj.labels)));
        }
        const recvRefTok = (obj.jsonDecoded && instr && instr.object != null)
          ? resolveOwnKeyRefToken(ctx, state, instr.object, false)
          : null;
        let isOwnKey = !!(recvRefTok && key && key.kind !== D.V.BOTTOM &&
          D.disjunctVariants(key).every(kv => kv && kv.ownKeyOf && kv.ownKeyOf.has(recvRefTok)));
        if (!isOwnKey && recvRefTok && key && key.kind !== D.V.BOTTOM &&
            D.disjunctVariants(key).every(kv => kv && kv.forInOf && kv.forInOf.has(recvRefTok)) &&
            forInKeyProvesOwnOnJson(keyStr)) {
          isOwnKey = true;
        }
        if (!isOwnKey && obj.jsonDecoded && obj.typeName === 'Array' && !obj.domCell &&
            !(ctx && (ctx._opaqueMetaMutated || ctx._opaqueArraySparseMutated)) &&
            /^(?:0|[1-9]\d*)$/.test(keyStr) && Number(keyStr) < 4294967295 &&
            instr && instr.object != null && key && key.kind !== D.V.BOTTOM) {
          const sTok = resolveSummaryArrRegToken(ctx, instr.object);
          if (sTok && D.disjunctVariants(key).every(kv => kv && kv.inBoundsOf && inBoundsSetMatchesToken(ctx, kv.inBoundsOf, sTok))) {
            isOwnKey = true;
          }
        }
        const v = propLookupForVariant(ctx, state, obj, {
          object: instr.object, propName: keyStr, dest: instr.dest, isOwnKey,
        }, loc);
        return D.setReg(state, instr.dest, v);
      }
      if (key && key.kind === D.V.ONE_OF && Array.isArray(key.values) && key.values.length > 0) {
        const recvRefTokOneOf = (obj.jsonDecoded && instr && instr.object != null)
          ? resolveOwnKeyRefToken(ctx, state, instr.object, false)
          : null;
        const oneOfOwnKey = !!(recvRefTokOneOf && key.ownKeyOf && key.ownKeyOf.has(recvRefTokOneOf));
        const oneOfForIn = !oneOfOwnKey && !!(recvRefTokOneOf && key.forInOf && key.forInOf.has(recvRefTokOneOf));
        const sTokOneOf = (obj.jsonDecoded && obj.typeName === 'Array' && !obj.domCell &&
            !(ctx && (ctx._opaqueMetaMutated || ctx._opaqueArraySparseMutated)) &&
            instr && instr.object != null)
          ? resolveSummaryArrRegToken(ctx, instr.object)
          : null;
        const oneOfInBounds = !!(sTokOneOf && key.inBoundsOf && inBoundsSetMatchesToken(ctx, key.inBoundsOf, sTokOneOf));
        const collected = [];
        for (const kv of key.values) {
          const keyStr = String(kv);
          const isOwnOneOf = oneOfOwnKey ||
            (oneOfForIn && forInKeyProvesOwnOnJson(keyStr)) ||
            !!(oneOfInBounds && /^(?:0|[1-9]\d*)$/.test(keyStr) && Number(keyStr) < 4294967295);
          const v = (elemType && /^\d+$/.test(keyStr))
            ? attachForInKeySan(D.opaque(obj.assumptionIds, elemType, loc, obj.labels))
            : propLookupForVariant(ctx, state, obj, {
                object: instr.object, propName: keyStr, dest: instr.dest, isOwnKey: isOwnOneOf,
              }, loc);
          if (v && v.kind !== D.V.BOTTOM) collected.push(v);
        }
        if (collected.length > 0) return D.setReg(state, instr.dest, D.joinMany(collected, ctx.typeDB));
      }
      // Pair-iterable Web APIs (`for (const [k, v] of params/fd/headers)`):
      // synthesize a 2-element `[key, val]` array carrying the collection's
      // source labels so array destructuring receives tainted keys & values.
      if (obj.typeName === 'URLSearchParams' || obj.typeName === 'FormData' || obj.typeName === 'Headers') {
        const srcLabel = obj.typeName === 'URLSearchParams' ? 'url'
          : (obj.typeName === 'FormData' ? 'postMessage' : 'network');
        const pairLabels = mergeLabelSets(obj.labels, D.freezeSet([srcLabel]));
        const chainIds = obj.assumptionIds ? obj.assumptionIds.slice() : [];
        if (obj.typeName === 'URLSearchParams') {
          const a = ctx.assumptions.raise(
            sourceLabelToReason('url'),
            'iterating URLSearchParams yields attacker-controlled query entries',
            loc,
            { chain: chainIds.length > 0 ? chainIds : undefined }
          );
          chainIds.push(a.id);
          recordSourceDelivery(ctx, 'url', 'location-search', a.id);
        }
        const kVal = D.opaque(chainIds, 'String', loc, pairLabels);
        const vVal = D.opaque(chainIds, 'String', loc, pairLabels);
        const pair = allocArrayFromValues(ctx, state, instr, 'pe', [kVal, vVal], 2, loc);
        return D.setReg(pair.state, instr.dest, pair.ref);
      }
      if (obj.typeName && PRIMITIVE_OPAQUE_TYPES.has(obj.typeName) &&
          !builtinProtoHasUnknown(state, obj.typeName)) {
        const primRes = primIndexLookup(ctx, state, obj, obj.typeName, key, loc, true);
        if (primRes) return D.setReg(state, instr.dest, primRes);
      }
      // ECMA-262 §20.1.2: standard built-in constructors (`Object`, `Array`,
      // `Function`, `String`, `Number`, `Boolean`, `Date`) have no built-in
      // numeric own or inherited properties; numeric indexing (`Object[i]`)
      // yields `undefined` joined with any user-written numeric/computed writes.
      if (obj.typeName && KNOWN_BUILTIN_CTOR_PROPS[obj.typeName] &&
          obj.typeName !== 'GlobalRegExpCtor' &&
          !(obj.labels && obj.labels.size > 0) &&
          isDefinitelyNumberVal(key) &&
          !builtinProtoHasUnknown(state, 'Function')) {
        const tdCtor = dbType(ctx.typeDB, obj.typeName);
        const gc = (state.heap && tdCtor && typeof tdCtor.builtinName === 'string')
          ? D.overlayGet(state.heap, 'dom:global:' + tdCtor.builtinName) : null;
        const gcBad = !!(gc && (D.cellMeta(gc, 'hasAccessor') || D.cellMeta(gc, 'any') ||
          D.cellMeta(gc, 'widened') || D.cellMeta(gc, 'opaqueSource') ||
          (gc.getters && Object.keys(gc.getters).length > 0)));
        if (!gcBad) {
          const out = [D.concrete(undefined, undefined, loc)];
          if (gc && gc.fields) {
            for (const pk in gc.fields) {
              if (!numericKeyCouldMatchProp(key, pk)) continue;
              const fv = gc.fields[pk];
              if (fv && fv.kind !== D.V.BOTTOM) out.push(fv);
            }
          }
          if (gc) {
            const gCw = D.cellMeta(gc, 'computedWrite');
            if (gCw && gCw.kind !== D.V.BOTTOM) {
              const gCwKey = D.cellMeta(gc, 'computedWriteKey');
              if (cwKeyCouldMatchProp(gCwKey, '0')) out.push(gCw);
            }
          }
          const untrackedVal = readOpaqueWriteSummary(ctx, state, 'dom:__untracked_writes__', obj.typeName, key, null);
          if (untrackedVal && untrackedVal.kind !== D.V.BOTTOM) out.push(untrackedVal);
          if (state.heap) {
            pushProtoChainIndexMatches(ctx, state, ctorGlobalProtoStart(gc, out, loc), key, null, out, loc);
          }
          return D.setReg(state, instr.dest, D.joinMany(out, ctx.typeDB));
        }
      }
      // Opaque receiver with non-concrete key: preserve its label set,
      // mint JSON array element `[0]` when iterating a JSON-decoded array
      // (`for (const x of JSON.parse(h))`), and consult `iteratesType`
      // for typed iterables (NodeList, HTMLCollection, FileList).
      if (obj.jsonDecoded && obj.formula && obj.formula.symName &&
          obj.labels && obj.labels.size > 0) {
        const recvRefTok = (instr && instr.object != null)
          ? resolveOwnKeyRefToken(ctx, state, instr.object, false)
          : null;
        let isOwnKey = !!(recvRefTok && key && key.kind !== D.V.BOTTOM &&
          D.disjunctVariants(key).every(kv => kv && kv.ownKeyOf && kv.ownKeyOf.has(recvRefTok)));
        if (!isOwnKey && obj.typeName === 'Array' && !obj.domCell &&
            !(ctx && (ctx._opaqueMetaMutated || ctx._opaqueArraySparseMutated)) &&
            instr && instr.object != null && key && key.kind !== D.V.BOTTOM) {
          const sTok = resolveSummaryArrRegToken(ctx, instr.object);
          if (sTok && D.disjunctVariants(key).every(kv => kv && kv.inBoundsOf && inBoundsSetMatchesToken(ctx, kv.inBoundsOf, sTok))) {
            isOwnKey = true;
          }
        }
        const elem = propLookupForVariant(ctx, state, obj, {
          object: instr.object, propName: '0', dest: instr.dest, isOwnKey,
        }, loc);
        return D.setReg(state, instr.dest, elem);
      }
      if (obj.elemTypes && obj.typeName === 'Array' && !elemType &&
          !(ctx && ctx._opaqueMetaMutated) && key && key.kind !== D.V.BOTTOM &&
          (key.kind === D.V.INTERVAL || (key.kind === D.V.OPAQUE && key.typeName === 'Number'))) {
        const parts = obj.elemTypes.split('|');
        const nextJdE = nextJsonDepthForRead(ctx, state, obj, false);
        const outVars = [];
        for (let pi = 0; pi < parts.length; pi++) {
          let v = D.opaque(obj.assumptionIds, parts[pi], loc, obj.labels);
          if (obj.jsonDecoded && !(ctx && ctx._opaqueJsonPropMutated)) {
            v = Object.freeze(Object.assign({}, v, nextJdE !== null ? { jsonDecoded: true, jsonDepth: nextJdE } : { jsonDecoded: true }));
          } else if ((obj.jsonDecoded || obj.jsonOrProto) && !(ctx && ctx._opaqueJsonOrProtoMutated)) {
            v = Object.freeze(Object.assign({}, v, { jsonOrProto: true }));
          }
          outVars.push(v);
        }
        return D.setReg(state, instr.dest, outVars.length === 1 ? outVars[0] : D.disjunct(outVars, loc));
      }
      let fallbackVal = attachForInKeySan(D.opaque(obj.assumptionIds, elemType, loc, obj.labels));
      if (!elemType && !fallbackVal._keySourceSym) {
        const srcSym = (typeof obj._keySourceSym === 'string' && obj._keySourceSym.length > 0)
          ? obj._keySourceSym
          : (obj.formula && obj.formula.symName ? obj.formula.symName : null);
        if (srcSym) fallbackVal = Object.freeze(Object.assign({}, fallbackVal, { _keySourceSym: srcSym }));
      }
      if ((obj.jsonDecoded || obj.jsonOrProto) && !elemType) {
        const recvRefTok = (instr && instr.object != null)
          ? resolveOwnKeyRefToken(ctx, state, instr.object, false)
          : null;
        let keyIsStrictOwnJson = !!(recvRefTok && key && key.kind !== D.V.BOTTOM &&
          D.disjunctVariants(key).every(kv => kv && kv.ownKeyOf && kv.ownKeyOf.has(recvRefTok)));
        if (!keyIsStrictOwnJson && obj.jsonDecoded && obj.typeName === 'Array' && !obj.domCell &&
            !(ctx && (ctx._opaqueMetaMutated || ctx._opaqueArraySparseMutated)) &&
            instr && instr.object != null && key && key.kind !== D.V.BOTTOM) {
          const sTokIdx = resolveSummaryArrRegToken(ctx, instr.object);
          if (sTokIdx && D.disjunctVariants(key).every(kv => kv && kv.inBoundsOf && inBoundsSetMatchesToken(ctx, kv.inBoundsOf, sTokIdx))) {
            keyIsStrictOwnJson = true;
          }
        }
        const candTypesJ = obj.typeName === 'Array'
          ? ['Array']
          : ((obj.typeName === 'Object' || obj.objectOrNull)
            ? (obj.notArray ? ['Object'] : ['Object', 'Array'])
            : (obj.notArray ? ['String', 'Object', 'Number', 'Boolean'] : ['String', 'Array', 'Object', 'Number', 'Boolean']));
        const protoCellEmpty = (pid) => {
          const pc = state.heap ? D.overlayGet(state.heap, pid) : null;
          if (!pc) return true;
          if (D.cellMeta(pc, 'any') || D.cellMeta(pc, 'widened') ||
              D.cellMeta(pc, 'computedWrite') || D.cellMeta(pc, 'opaqueSource') ||
              D.cellMeta(pc, 'hasAccessor')) return false;
          if ((pc.getters && Object.keys(pc.getters).length > 0) ||
              (pc.symbolGetters && Object.keys(pc.symbolGetters).length > 0)) return false;
          if (pc.fields && Object.keys(pc.fields).length > 0) return false;
          if (pc.protoUnknown || pc.protos) return false;
          if (pid === 'builtin:Object.prototype') {
            if (pc.proto !== undefined && pc.proto !== null) return false;
          } else if (pc.proto !== undefined && pc.proto !== null && pc.proto !== 'builtin:Object.prototype') {
            return false;
          }
          return true;
        };
        let allCandProtosEmpty = protoCellEmpty('builtin:Object.prototype');
        for (let ci = 0; allCandProtosEmpty && ci < candTypesJ.length; ci++) {
          if (candTypesJ[ci] !== 'Object' && !protoCellEmpty(builtinProtoId(candTypesJ[ci]))) {
            allCandProtosEmpty = false;
          }
        }
        const keyIsForInRaw = !!(obj.jsonDecoded && !(ctx && ctx._opaqueMetaMutated) && recvRefTok && key && key.kind !== D.V.BOTTOM &&
          D.disjunctVariants(key).every(kv => kv && kv.forInOf && kv.forInOf.has(recvRefTok)));
        const keyIsNumRaw = !!(obj.jsonDecoded && !(ctx && ctx._opaqueMetaMutated) &&
          key && key.kind !== D.V.BOTTOM && (
          key.kind === D.V.INTERVAL ||
          (key.kind === D.V.OPAQUE && key.typeName === 'Number')
        ));
        const keyIsForInJsonClean = keyIsForInRaw && allCandProtosEmpty;
        const keyIsNumJsonClean = keyIsNumRaw && allCandProtosEmpty;
        const keyOwnOrNumShape = !!(obj.jsonDecoded && !(ctx && ctx._opaqueMetaMutated) &&
          key && key.kind !== D.V.BOTTOM && (
          keyIsStrictOwnJson ||
          keyIsForInJsonClean ||
          keyIsNumJsonClean
        ));
        const keyIsOwnOrNum = keyOwnOrNumShape && !(ctx && ctx._opaqueJsonPropMutated);
        if (keyIsOwnOrNum) {
          const nextJdK = nextJsonDepthForRead(ctx, state, obj, keyIsStrictOwnJson || keyIsForInJsonClean || keyIsNumJsonClean);
          fallbackVal = Object.freeze(Object.assign({}, fallbackVal, nextJdK !== null ? { jsonDecoded: true, jsonDepth: nextJdK } : { jsonDecoded: true }));
        } else if ((keyOwnOrNumShape || (keyIsForInRaw &&
            protoCellStaysInJsonClosure(state, 'builtin:Object.prototype', true, false) &&
            protoCellStaysInJsonClosure(state, 'builtin:Array.prototype', true, false))) &&
            !(ctx && ctx._opaqueJsonOrProtoMutated)) {
          fallbackVal = Object.freeze(Object.assign({}, fallbackVal, { jsonOrProto: true }));
        } else {
          // ECMA-262 §25.5.1 + §10.1.8: for a clean JSON-decoded receiver with
          // a non-Symbol key and prototype cells without opaque/accessor/custom
          // chain mutations, every possible read result is either an own JSON
          // value (`jsonDecoded` with strict +1 `jsonDepth`), `undefined`, an
          // inherited prototype method (`Function`), `length` (`Number`), a
          // candidate built-in constructor (`constructor`), a candidate built-in
          // prototype (`__proto__`), OR an ordinary data write inherited from a
          // candidate built-in prototype cell (`fields`/`any`/`computedWrite`,
          // tagged with prototype-pollution provenance). Keeping own JSON values
          // separate from inherited prototype writes preserves `jsonDecoded` and
          // `jsonDepth` even after `Object.prototype` receives ordinary writes.
          const isNonSymPrimTypeName = (tn) =>
            tn === 'String' || tn === 'string' ||
            tn === 'Number' || tn === 'number' ||
            tn === 'Boolean' || tn === 'boolean' ||
            tn === 'BigInt' || tn === 'bigint';
          const keyNoSym = !!(key && key.kind !== D.V.BOTTOM && !key.freshExpando &&
            D.disjunctVariants(key).every((kv) => {
              if (!kv || kv.kind === D.V.BOTTOM) return true;
              if (kv.kind === D.V.CONCRETE) return typeof kv.value !== 'symbol';
              if (kv.kind === D.V.ONE_OF) return Array.isArray(kv.values) && kv.values.every(x => typeof x !== 'symbol');
              if (kv.kind === D.V.INTERVAL || kv.kind === D.V.STR_PATTERN) return true;
              if (kv.kind === D.V.OPAQUE) {
                if (kv.jsonDecoded || (kv.jsonOrProto && !(ctx && ctx._opaqueJsonOrProtoMutated))) return true;
                if (kv.typeNames && kv.typeNames.size > 0) {
                  for (const tn of kv.typeNames) if (!isNonSymPrimTypeName(tn)) return false;
                  return true;
                }
                return isNonSymPrimTypeName(kv.typeName);
              }
              return false;
            }));
          if (obj.jsonDecoded && !(ctx && (ctx._opaqueMetaMutated || ctx._opaqueJsonPropMutated)) &&
              (!obj.typeName || obj.typeName === 'Object' || obj.typeName === 'Array') &&
              keyNoSym && !obj.domCell) {
            const candTypes = candTypesJ;
            const protoSafeForSeparated = (pid) => {
              const pc = state.heap ? D.overlayGet(state.heap, pid) : null;
              if (!pc) return true;
              if (D.cellMeta(pc, 'widened') || D.cellMeta(pc, 'opaqueSource') ||
                  D.cellMeta(pc, 'hasAccessor')) return false;
              if ((pc.getters && Object.keys(pc.getters).length > 0) ||
                  (pc.symbolGetters && Object.keys(pc.symbolGetters).length > 0)) return false;
              if (pc.protoUnknown || pc.protos) return false;
              if (pid === 'builtin:Object.prototype') {
                if (pc.proto !== undefined && pc.proto !== null) return false;
              } else if (pc.proto !== undefined && pc.proto !== null && pc.proto !== 'builtin:Object.prototype') {
                return false;
              }
              return true;
            };
            let allProtosSafe = protoSafeForSeparated('builtin:Object.prototype');
            for (let ci = 0; allProtosSafe && ci < candTypes.length; ci++) {
              if (candTypes[ci] !== 'Object' && !protoSafeForSeparated(builtinProtoId(candTypes[ci]))) {
                allProtosSafe = false;
              }
            }
            if (allProtosSafe) {
              const readPatJ = strPatternOfKey(key);
              const nextJdClean = nextJsonDepthForRead(ctx, state, obj, true);
              const outJ = [
                Object.freeze(Object.assign({}, fallbackVal, nextJdClean !== null ? { jsonDecoded: true, jsonDepth: nextJdClean } : { jsonDecoded: true })),
              ];
              if (!keyIsForInRaw) {
                outJ.push(D.concrete(undefined, undefined, loc));
                if (!isDefinitelyNumberVal(key)) {
                  outJ.push(Object.freeze(Object.assign({}, D.opaque(obj.assumptionIds || [], 'Function', loc), { jsonOrProto: true })));
                }
                if ((!readPatJ || strPatternMatches(readPatJ, 'length')) &&
                    numericKeyCouldMatchProp(key, 'length') &&
                    (!obj.notArray || !obj.typeName)) {
                  outJ.push(D.interval(0, Infinity, loc, undefined, true));
                }
                const keyIsPrimJ = D.disjunctVariants(key).every((kv) => {
                  if (!kv || kv.kind === D.V.BOTTOM) return true;
                  if (kv.kind === D.V.CONCRETE) return kv.value === null || (typeof kv.value !== 'object' && typeof kv.value !== 'function');
                  if (kv.kind === D.V.ONE_OF) return Array.isArray(kv.values) && kv.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'));
                  if (kv.kind === D.V.INTERVAL || kv.kind === D.V.STR_PATTERN) return true;
                  if (kv.kind === D.V.OPAQUE) {
                    if (kv.typeNames && kv.typeNames.size > 0) {
                      for (const tn of kv.typeNames) if (!isNonSymPrimTypeName(tn)) return false;
                      return true;
                    }
                    return isNonSymPrimTypeName(kv.typeName);
                  }
                  return false;
                });
                if (keyCouldBeSpecial(key, 'constructor', '!constructor') &&
                    (!readPatJ || strPatternMatches(readPatJ, 'constructor')) &&
                    numericKeyCouldMatchProp(key, 'constructor')) {
                  const cCoerced = keyMatchesSpecialOnlyCoerced(key, 'constructor', '!constructor', obj);
                  const cTag = [cCoerced ? 'constructor:coerced' : 'constructor'];
                  for (let ci = 0; ci < candTypes.length; ci++) {
                    const cv = builtinCtorValue(ctx, candTypes[ci], loc);
                    if (cv) {
                      const tagged = D.withProtoPath(cv, cTag);
                      outJ.push(keyIsPrimJ ? Object.freeze(Object.assign({}, tagged, { implicitProtoKey: 'constructor' })) : tagged);
                    }
                  }
                }
                if (keyCouldBeSpecial(key, '__proto__', '!__proto__') &&
                    (!readPatJ || strPatternMatches(readPatJ, '__proto__')) &&
                    numericKeyCouldMatchProp(key, '__proto__')) {
                  const pCoerced = keyMatchesSpecialOnlyCoerced(key, '__proto__', '!__proto__', obj);
                  const pTag = [pCoerced ? '__proto__:coerced' : '__proto__'];
                  for (let ci = 0; ci < candTypes.length; ci++) {
                    const pr = D.withProtoPath(D.objectRef(builtinProtoId(candTypes[ci]), candTypes[ci], loc), pTag);
                    outJ.push(keyIsPrimJ ? Object.freeze(Object.assign({}, pr, { implicitProtoKey: '__proto__' })) : pr);
                  }
                }
              }
              const collectProtoCellJ = (pid, enumOnly) => {
                const pc = state.heap ? D.overlayGet(state.heap, pid) : null;
                if (!pc) return;
                if (pc.fields) {
                  for (const pk in pc.fields) {
                    if (enumOnly && pc.nonEnum && pc.nonEnum.has(pk)) continue;
                    if (readPatJ && !strPatternMatches(readPatJ, pk)) continue;
                    if (!numericKeyCouldMatchProp(key, pk)) continue;
                    if (pk === '__proto__' && !keyCouldBeSpecial(key, '__proto__', '!__proto__')) continue;
                    if (pk === 'constructor' && !keyCouldBeSpecial(key, 'constructor', '!constructor')) continue;
                    if (pk === 'prototype' && !keyCouldBeSpecial(key, 'prototype', '!prototype')) continue;
                    const fv = pc.fields[pk];
                    if (fv && fv.kind !== D.V.BOTTOM) {
                      outJ.push(tagProtoPollutionRead(ctx, fv, pid, pk, loc));
                    }
                  }
                }
                const anyV = D.cellMeta(pc, 'any');
                if (anyV && anyV.kind !== D.V.BOTTOM) {
                  outJ.push(tagProtoPollutionRead(ctx, anyV, pid, '*', loc));
                }
                const cw = D.cellMeta(pc, 'computedWrite');
                if (cw && cw.kind !== D.V.BOTTOM) {
                  const cwKey = D.cellMeta(pc, 'computedWriteKey');
                  const cwPat = cwKey ? strPatternOfKey(cwKey) : null;
                  if (!keyDisjointFromPattern(key, readPatJ, cwPat)) {
                    outJ.push(tagProtoPollutionRead(ctx, cw, pid, '*', loc));
                  }
                }
              };
              collectProtoCellJ('builtin:Object.prototype', keyIsForInRaw);
              for (let ci = 0; ci < candTypes.length; ci++) {
                if (candTypes[ci] !== 'Object') {
                  collectProtoCellJ(builtinProtoId(candTypes[ci]), keyIsForInRaw);
                }
              }
              const untrackedJ = readOpaqueWriteSummary(ctx, state, 'dom:__untracked_writes__', obj.typeName, key, readPatJ);
              if (untrackedJ && untrackedJ.kind !== D.V.BOTTOM) outJ.push(untrackedJ);
              return D.setReg(state, instr.dest, flushDirectIndexOut(ctx, key, outJ));
            }
          }
          if (!(ctx && ctx._opaqueJsonOrProtoMutated) &&
              (!obj.typeName || obj.typeName === 'Object' || obj.typeName === 'Array' || obj.typeName === 'Function') &&
              key && key.kind !== D.V.BOTTOM &&
              !D.disjunctVariants(key).some(kv => kv && kv.kind === D.V.OPAQUE && kv.typeName === 'Symbol') &&
              protoCellStaysInJsonClosure(state, 'builtin:Object.prototype', false, true) &&
              protoCellStaysInJsonClosure(state, 'builtin:Array.prototype', false, true) &&
              protoCellStaysInJsonClosure(state, 'builtin:Function.prototype', false, true) &&
              (obj.typeName ? true : (
                protoCellStaysInJsonClosure(state, 'builtin:String.prototype', false, true) &&
                protoCellStaysInJsonClosure(state, 'builtin:Number.prototype', false, true) &&
                protoCellStaysInJsonClosure(state, 'builtin:Boolean.prototype', false, true)))) {
            fallbackVal = Object.freeze(Object.assign({}, fallbackVal, { jsonOrProto: true }));
          }
        }
      }
      // ECMA-262 §20.1.2 / §23.1.2 / §20.2.2: closed standard built-in
      // constructors (`Object`, `Array`, `Function`, `String`, `Number`,
      // `Boolean`) have own static methods (`Function`), `name` (`string`),
      // `length` (`number`), `prototype` (`builtin:<Inst>.prototype`),
      // `Number` numeric constants, inherited `Function.prototype` /
      // `Object.prototype` members, and any user writes on `dom:global:<Name>`
      // or the prototype chain — never an untyped arbitrary object.
      const CLOSED_CTOR_META = {
        GlobalObjectCtor:   { name: 'Object',   inst: 'Object',   numConsts: false },
        GlobalArrayCtor:    { name: 'Array',    inst: 'Array',    numConsts: false },
        GlobalFunctionCtor: { name: 'Function', inst: 'Function', numConsts: false },
        GlobalStringCtor:   { name: 'String',   inst: 'String',   numConsts: false },
        GlobalNumber:       { name: 'Number',   inst: 'Number',   numConsts: true  },
        GlobalBoolean:      { name: 'Boolean',  inst: 'Boolean',  numConsts: false },
      };
      if (obj.typeName && hasOwn(CLOSED_CTOR_META, obj.typeName) && !elemType) {
        const cm = CLOSED_CTOR_META[obj.typeName];
        const gc = state.heap ? D.overlayGet(state.heap, 'dom:global:' + cm.name) : null;
        const fpc = state.heap ? D.overlayGet(state.heap, 'builtin:Function.prototype') : null;
        const opc = state.heap ? D.overlayGet(state.heap, 'builtin:Object.prototype') : null;
        const cellHasOpaqueAccess = (c) => !!(c && (
          D.cellMeta(c, 'hasAccessor') || D.cellMeta(c, 'opaqueSource') ||
          (c.getters && Object.keys(c.getters).length > 0) ||
          (c.symbolGetters && Object.keys(c.symbolGetters).length > 0)
        ));
        if (!cellHasOpaqueAccess(gc) && !cellHasOpaqueAccess(fpc) && !cellHasOpaqueAccess(opc)) {
          const readPatC = strPatternOfKey(key);
          const keyCouldBeSym = indexKeyCouldBeSymbol(ctx, state, key);
          const ctorRecvRefTok = (instr && instr.object != null)
            ? resolveOwnKeyRefToken(ctx, state, instr.object, false)
            : null;
          const ctorKeyVars = (key && key.kind !== D.V.BOTTOM) ? D.disjunctVariants(key) : [];
          const ctorHasDeleted = !!((gc && D.cellMeta(gc, 'hasDeletedProp')) ||
            (fpc && D.cellMeta(fpc, 'hasDeletedProp')) ||
            (opc && D.cellMeta(opc, 'hasDeletedProp')));
          const ctorIsOwnKey = !ctorHasDeleted && !(ctx && ctx._opaqueMetaMutated) &&
            !!ctorRecvRefTok && ctorKeyVars.length > 0 &&
            ctorKeyVars.every((kv) => !!(kv && kv.ownKeyOf && kv.ownKeyOf.has(ctorRecvRefTok)));
          const ctorIsEnumKey = !ctorHasDeleted && !(ctx && ctx._opaqueMetaMutated) &&
            !!ctorRecvRefTok && ctorKeyVars.length > 0 &&
            ctorKeyVars.every((kv) => !!(kv && kv.forInOf && kv.forInOf.has(ctorRecvRefTok)));
          const ctorCellHasDynOrFields = (c) => !!(c && (
            D.cellMeta(c, 'computedWrite') || D.cellMeta(c, 'any') || D.cellMeta(c, 'widened') ||
            c.protoUnknown || (c.fields && Object.keys(c.fields).length > 0)
          ));
          const skipNonEnumBuiltins = ctorIsEnumKey &&
            !ctorCellHasDynOrFields(gc) && !ctorCellHasDynOrFields(fpc) && !ctorCellHasDynOrFields(opc);
          const out = [D.concrete(undefined, undefined, loc)];
          if (!skipNonEnumBuiltins) {
            out.push(Object.freeze(Object.assign({}, D.opaque(obj.assumptionIds || [], 'Function', loc), { jsonOrProto: true })));
            if (cm.inst === 'Array' && keyCouldBeSym) {
              out.push(D.opaque(obj.assumptionIds || [], 'GlobalArrayCtor', loc));
            }
            if ((!readPatC || strPatternMatches(readPatC, 'name')) && numericKeyCouldMatchProp(key, 'name')) {
              out.push(D.concrete(cm.name, 'string', loc));
            }
            if (cm.numConsts) {
              out.push(D.opaque(obj.assumptionIds || [], 'Number', loc));
            } else if ((!readPatC || strPatternMatches(readPatC, 'length')) && numericKeyCouldMatchProp(key, 'length')) {
              out.push(D.concrete(1, 'number', loc));
            }
          }
          const keyIsPrimCtor = !!(key && key.kind !== D.V.BOTTOM &&
            D.disjunctVariants(key).every((kv) => {
              if (!kv || kv.kind === D.V.BOTTOM) return true;
              if (kv.kind === D.V.CONCRETE) {
                return kv.value === null || (typeof kv.value !== 'object' && typeof kv.value !== 'function');
              }
              if (kv.kind === D.V.ONE_OF) {
                return Array.isArray(kv.values) &&
                  kv.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'));
              }
              if (kv.kind === D.V.INTERVAL || kv.kind === D.V.STR_PATTERN) return true;
              if (kv.kind === D.V.OPAQUE && (kv.typeName === 'String' || kv.typeName === 'string' ||
                  kv.typeName === 'Number' || kv.typeName === 'number' ||
                  kv.typeName === 'Boolean' || kv.typeName === 'boolean' ||
                  kv.typeName === 'Symbol' || kv.typeName === 'symbol' ||
                  kv.typeName === 'BigInt' || kv.typeName === 'bigint')) return true;
              return false;
            }));
          const keyMatchesOnlyCoercedCtor = (propName, guardFact) => {
            if (!key || key.kind === D.V.BOTTOM) return false;
            const strExcl = '!str:' + propName;
            const kvs = D.disjunctVariants(key);
            let matched = false;
            for (let ki = 0; ki < kvs.length; ki++) {
              const kv = kvs[ki];
              if (!keyCouldBeSpecial(kv, propName, guardFact)) continue;
              matched = true;
              const exclDirect = !!(
                (kv.sanitizedFor && kv.sanitizedFor.has(strExcl)) ||
                kv.kind === D.V.OBJECT ||
                (kv.kind === D.V.OPAQUE && kv.typeName && kv.typeName !== 'String' && kv.typeName !== 'string')
              );
              if (!exclDirect) return false;
            }
            return matched;
          };
          // ECMA-262 §§20.1.2.15, 20.2.2, 23.1.2.5, 22.1.2, 21.1.2, 20.3.2:
          // `prototype` on standard built-in constructors is non-enumerable
          // and non-configurable, so enumerable key iteration (`Object.keys` /
          // `for..in` on the constructor) can never produce `'prototype'`.
          if (!ctorIsEnumKey && keyCouldBeSpecial(key, 'prototype', '!prototype') &&
              (!readPatC || strPatternMatches(readPatC, 'prototype'))) {
            const objCtorCoerced = !!(obj._protoPath && obj._protoPath.length > 0 &&
              obj._protoPath.every(p => typeof p === 'string' && p.endsWith(':coerced')));
            const propCoerced = objCtorCoerced || keyMatchesOnlyCoercedCtor('prototype', '!prototype');
            const protoPathTag = [propCoerced ? 'constructor.prototype:coerced' : 'constructor.prototype'];
            const protoRef = D.withProtoPath(D.objectRef(builtinProtoId(cm.inst), cm.inst, loc), protoPathTag);
            out.push(keyIsPrimCtor
              ? Object.freeze(Object.assign({}, protoRef, { implicitProtoKey: 'prototype' }))
              : protoRef);
          }
          const cellHasEnumProtoKey = (c) => !!(c && (
            c.protoUnknown || D.cellMeta(c, 'computedWrite') || D.cellMeta(c, 'any') ||
            (c.fields && hasOwn(c.fields, '__proto__') && !(c.nonEnum && c.nonEnum.has('__proto__')))
          ));
          const skipInheritedProtoCtor = ctorIsOwnKey ||
            (ctorIsEnumKey && !cellHasEnumProtoKey(gc) && !cellHasEnumProtoKey(fpc) && !cellHasEnumProtoKey(opc));
          if (!skipInheritedProtoCtor && keyCouldBeSpecial(key, '__proto__', '!__proto__') &&
              (!readPatC || strPatternMatches(readPatC, '__proto__'))) {
            const protoCoerced = keyMatchesOnlyCoercedCtor('__proto__', '!__proto__');
            // Annex B `__proto__` getter = [[GetPrototypeOf]] of the constructor.
            const gcProtos = ctorGlobalProtoStart(gc, out, loc);
            for (let gpi = 0; gpi < gcProtos.length; gpi++) {
              const gp = gcProtos[gpi];
              if (gp === null) { out.push(D.concrete(null, 'null', loc)); continue; }
              if (typeof gp !== 'string') continue;
              const fnProtoRef = D.withProtoPath(D.objectRef(gp, protoRefTypeName(state, gp), loc), [protoCoerced ? '__proto__:coerced' : '__proto__']);
              out.push(keyIsPrimCtor
                ? Object.freeze(Object.assign({}, fnProtoRef, { implicitProtoKey: '__proto__' }))
                : fnProtoRef);
            }
          }
          const collectCellMatches = (c, protoIdForTag) => {
            if (!c) return;
            if (c.fields) {
              for (const pk in c.fields) {
                if (readPatC && !strPatternMatches(readPatC, pk)) continue;
                if (!numericKeyCouldMatchProp(key, pk)) continue;
                const fv = c.fields[pk];
                if (fv && fv.kind !== D.V.BOTTOM) {
                  out.push(protoIdForTag ? tagProtoPollutionRead(ctx, fv, protoIdForTag, pk, loc) : fv);
                }
              }
            }
            const anyV = D.cellMeta(c, 'any');
            if (anyV && anyV.kind !== D.V.BOTTOM) {
              out.push(protoIdForTag ? tagProtoPollutionRead(ctx, anyV, protoIdForTag, '*', loc) : anyV);
            }
            const cw = D.cellMeta(c, 'computedWrite');
            if (cw && cw.kind !== D.V.BOTTOM) {
              const cwKey = D.cellMeta(c, 'computedWriteKey');
              const cwPat = cwKey ? strPatternOfKey(cwKey) : null;
              if (!keyDisjointFromPattern(key, readPatC, cwPat)) {
                out.push(protoIdForTag ? tagProtoPollutionRead(ctx, cw, protoIdForTag, '*', loc) : cw);
              }
            }
            if (keyCouldBeSym) {
              if (c.symbols) {
                for (const sk in c.symbols) {
                  const sv = c.symbols[sk];
                  if (sv && sv.kind !== D.V.BOTTOM) out.push(sv);
                }
              }
              const anySym = D.cellMeta(c, 'anySymbol');
              if (anySym && anySym.kind !== D.V.BOTTOM) out.push(anySym);
            }
          };
          collectCellMatches(gc, null);
          const ctorChain = ctorIsOwnKey
            ? { ids: [], unknown: false, unbounded: false, opaques: [] }
            : dynamicProtoChainIds(ctx, state, ctorGlobalProtoStart(gc, out, loc, ctx, state, keyCouldBeSym));
          const cDedup = ctx && ctx._idxProtoDedup && ctx._idxProtoDedup.heap === state.heap &&
            ctx._idxProtoDedup.key === key ? ctx._idxProtoDedup.seen : null;
          for (let ci = 0; ci < ctorChain.ids.length; ci++) {
            const cid = ctorChain.ids[ci];
            if (cDedup) {
              const dkS = 'C:S:' + cid;
              const dk = keyCouldBeSym ? dkS : ('C:N:' + cid);
              if (cDedup.has(dkS) || (!keyCouldBeSym && cDedup.has(dk))) continue;
              cDedup.add(dk);
            }
            const cc = D.overlayGet(state.heap, cid);
            if (cc && cc.getters && Object.keys(cc.getters).length > 0) out.push(D.opaque([], null, loc));
            collectCellMatches(cc, cid);
          }
          if (ctorChain.unknown) {
            if (ctorChain.unbounded || ctorChain.opaques.length === 0) out.push(D.opaque([], null, loc));
            for (let oi = 0; oi < ctorChain.opaques.length; oi++) {
              out.push(protoOpaqueReadValue(ctx, state, ctorChain.opaques[oi], loc, keyCouldBeSym));
            }
          }
          const untrackedCtor = readOpaqueWriteSummary(ctx, state, 'dom:__untracked_writes__', obj.typeName, key, readPatC);
          if (untrackedCtor && untrackedCtor.kind !== D.V.BOTTOM) out.push(untrackedCtor);
          return D.setReg(state, instr.dest, flushDirectIndexOut(ctx, key, out));
        }
      }
      // ECMA-262 §10.3 / §20.2.4: built-in non-constructor methods (`O:Function:JP`
      // from prototype/static lookups such as `Object.keys`, `Object.prototype.toString`,
      // `Function.prototype.call`) have only own `length` (Number) and `name` (String),
      // `[[Prototype]] === Function.prototype`, plus any user writes recorded on
      // `Function.prototype`, `Object.prototype`, or `dom:__untracked_writes__['Function']`.
      if (obj.jsonOrProto && obj.typeName === 'Function' && !obj.domCell &&
          !(obj.typeNames && obj.typeNames.size > 1) &&
          !(ctx && ctx._opaqueMetaMutated) && !elemType) {
        const fpc = state.heap ? D.overlayGet(state.heap, 'builtin:Function.prototype') : null;
        const opc = state.heap ? D.overlayGet(state.heap, 'builtin:Object.prototype') : null;
        const cellHasOpaqueAccessFn = (c) => !!(c && (
          D.cellMeta(c, 'hasAccessor') || D.cellMeta(c, 'opaqueSource') ||
          (c.getters && Object.keys(c.getters).length > 0) ||
          (c.symbolGetters && Object.keys(c.symbolGetters).length > 0)
        ));
        if (!cellHasOpaqueAccessFn(fpc) && !cellHasOpaqueAccessFn(opc)) {
          const readPatF = strPatternOfKey(key);
          const keyCouldBeSymF = indexKeyCouldBeSymbol(ctx, state, key);
          const fnL = obj.labels;
          const outF = [
            D.concrete(undefined, undefined, loc, fnL),
            Object.freeze(Object.assign({}, D.opaque(obj.assumptionIds || [], 'Function', loc, fnL), { jsonOrProto: true })),
          ];
          if ((!readPatF || strPatternMatches(readPatF, 'name')) && numericKeyCouldMatchProp(key, 'name')) {
            outF.push(D.opaque(obj.assumptionIds || [], 'String', loc, fnL));
          }
          if ((!readPatF || strPatternMatches(readPatF, 'length')) && numericKeyCouldMatchProp(key, 'length')) {
            outF.push(D.interval(0, Infinity, loc, fnL, true));
          }
          const keyIsPrimFn = !!(key && key.kind !== D.V.BOTTOM &&
            D.disjunctVariants(key).every((kv) => {
              if (!kv || kv.kind === D.V.BOTTOM) return true;
              if (kv.kind === D.V.CONCRETE) {
                return kv.value === null || (typeof kv.value !== 'object' && typeof kv.value !== 'function');
              }
              if (kv.kind === D.V.ONE_OF) {
                return Array.isArray(kv.values) &&
                  kv.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'));
              }
              if (kv.kind === D.V.INTERVAL || kv.kind === D.V.STR_PATTERN) return true;
              if (kv.kind === D.V.OPAQUE && (kv.typeName === 'String' || kv.typeName === 'string' ||
                  kv.typeName === 'Number' || kv.typeName === 'number' ||
                  kv.typeName === 'Boolean' || kv.typeName === 'boolean' ||
                  kv.typeName === 'Symbol' || kv.typeName === 'symbol' ||
                  kv.typeName === 'BigInt' || kv.typeName === 'bigint')) return true;
              return false;
            }));
          if (keyCouldBeSpecial(key, 'constructor', '!constructor') &&
              (!readPatF || strPatternMatches(readPatF, 'constructor')) &&
              numericKeyCouldMatchProp(key, 'constructor')) {
            const cRef = D.withProtoPath(D.opaque(obj.assumptionIds || [], 'GlobalFunctionCtor', loc, fnL), ['constructor']);
            outF.push(keyIsPrimFn ? Object.freeze(Object.assign({}, cRef, { implicitProtoKey: 'constructor' })) : cRef);
          }
          if (keyCouldBeSpecial(key, '__proto__', '!__proto__') &&
              (!readPatF || strPatternMatches(readPatF, '__proto__')) &&
              numericKeyCouldMatchProp(key, '__proto__')) {
            const pRef = D.withProtoPath(D.objectRef('builtin:Function.prototype', 'Function', loc, fnL), ['__proto__']);
            outF.push(keyIsPrimFn ? Object.freeze(Object.assign({}, pRef, { implicitProtoKey: '__proto__' })) : pRef);
          }
          const collectFnProtoCell = (c, protoIdForTag) => {
            if (!c) return;
            if (c.fields) {
              for (const pk in c.fields) {
                if (readPatF && !strPatternMatches(readPatF, pk)) continue;
                if (!numericKeyCouldMatchProp(key, pk)) continue;
                const fv = c.fields[pk];
                if (fv && fv.kind !== D.V.BOTTOM) {
                  outF.push(protoIdForTag ? tagProtoPollutionRead(ctx, fv, protoIdForTag, pk, loc) : fv);
                }
              }
            }
            const anyV = D.cellMeta(c, 'any');
            if (anyV && anyV.kind !== D.V.BOTTOM) {
              outF.push(protoIdForTag ? tagProtoPollutionRead(ctx, anyV, protoIdForTag, '*', loc) : anyV);
            }
            const cw = D.cellMeta(c, 'computedWrite');
            if (cw && cw.kind !== D.V.BOTTOM) {
              const cwKey = D.cellMeta(c, 'computedWriteKey');
              const cwPat = cwKey ? strPatternOfKey(cwKey) : null;
              if (!keyDisjointFromPattern(key, readPatF, cwPat)) {
                outF.push(protoIdForTag ? tagProtoPollutionRead(ctx, cw, protoIdForTag, '*', loc) : cw);
              }
            }
            if (keyCouldBeSymF) {
              if (c.symbols) {
                for (const sk in c.symbols) {
                  const sv = c.symbols[sk];
                  if (sv && sv.kind !== D.V.BOTTOM) outF.push(sv);
                }
              }
              const anySym = D.cellMeta(c, 'anySymbol');
              if (anySym && anySym.kind !== D.V.BOTTOM) outF.push(anySym);
            }
          };
          const fnChain = dynamicProtoChainIds(ctx, state, ['builtin:Function.prototype']);
          for (let ci = 0; ci < fnChain.ids.length; ci++) {
            const cid = fnChain.ids[ci];
            const cc = D.overlayGet(state.heap, cid);
            if (cc && cc.getters && Object.keys(cc.getters).length > 0) outF.push(D.opaque([], null, loc));
            collectFnProtoCell(cc, cid);
          }
          if (fnChain.unknown) {
            if (fnChain.unbounded || fnChain.opaques.length === 0) outF.push(D.opaque([], null, loc));
            for (let oi = 0; oi < fnChain.opaques.length; oi++) {
              outF.push(protoOpaqueReadValue(ctx, state, fnChain.opaques[oi], loc, keyCouldBeSymF));
            }
          }
          const untrackedFn = readOpaqueWriteSummary(ctx, state, 'dom:__untracked_writes__', 'Function', key, readPatF);
          if (untrackedFn && untrackedFn.kind !== D.V.BOTTOM) outF.push(untrackedFn);
          return D.setReg(state, instr.dest, flushDirectIndexOut(ctx, key, outF));
        }
      }
      // Fallback for GlobalObjectCtor when a prototype/global has accessors or `any`.
      // Never tag with `implicitProtoKey: 'prototype'` here: a user-defined getter
      // on `Object` / `Function.prototype` / `Object.prototype` may return
      // `Object.prototype` for non-`'prototype'` keys as well.
      if (obj.typeName === 'GlobalObjectCtor' && keyCouldBeSpecial(key, 'prototype', '!prototype')) {
        const protoPathTag = ['constructor.prototype'];
        const protoRef = D.withProtoPath(D.objectRef('builtin:Object.prototype', 'Object', loc), protoPathTag);
        fallbackVal = D.join(fallbackVal, protoRef, ctx.typeDB);
      }
      // ECMA-262 §10.1.8.1: invoke matching user-defined own getters on
      // built-in constructor global cells (`dom:global:Object`, etc.) so
      // stateful getters returning `Object.prototype` or mutating closures are
      // soundly observed even when `key` excludes `'prototype'`.
      if (obj.typeName && hasOwn(CLOSED_CTOR_META, obj.typeName) && !elemType && state.heap) {
        const gcFallback = D.overlayGet(state.heap, 'dom:global:' + CLOSED_CTOR_META[obj.typeName].name);
        if (gcFallback && gcFallback.getters) {
          const readPatG = strPatternOfKey(key);
          let gAccState = state;
          let ranGetter = false;
          for (const gk in gcFallback.getters) {
            if (!hasOwn(gcFallback.getters, gk)) continue;
            if (readPatG && !strPatternMatches(readPatG, gk)) continue;
            if (!numericKeyCouldMatchProp(key, gk)) continue;
            if (!cwKeyCouldMatchProp(key, gk)) continue;
            const gVal = gcFallback.getters[gk];
            if (!gVal || gVal.kind === D.V.BOTTOM) continue;
            const gVars = D.disjunctVariants(gVal);
            for (let gi = 0; gi < gVars.length; gi++) {
              const gv = gVars[gi];
              if (!gv || (gv.kind !== D.V.CLOSURE && !gv.boundCall)) continue;
              const r = await invokeAccessor(ctx, state, gv, obj, [], loc);
              ranGetter = true;
              if (r && r.state) gAccState = D.joinStates(gAccState, r.state, ctx.typeDB);
              if (r && r.value && r.value.kind !== D.V.BOTTOM) {
                fallbackVal = D.join(fallbackVal, r.value, ctx.typeDB);
              }
            }
          }
          if (ranGetter) state = gAccState;
        }
      }
      const isFreshKey = !!(key && key.freshExpando && !elemType && !(obj.labels && obj.labels.size > 0));
      const readPat = strPatternOfKey(key);
      const untrackedVal = !elemType
        ? readOpaqueWriteSummary(ctx, state, 'dom:__untracked_writes__', obj.typeName, key, readPat)
        : null;
      if (obj.domCell && !elemType) {
        const dcell = D.overlayGet(state.heap, obj.domCell);
        if (dcell && key && key.singletonKeyId &&
            !(ctx._multiSingletonKeyIds && ctx._multiSingletonKeyIds.has(key.singletonKeyId))) {
          const skVal = D.cellMeta(dcell, 'sk:' + key.singletonKeyId);
          if (skVal && skVal.kind !== D.V.BOTTOM) {
            return D.setReg(state, instr.dest, untrackedVal ? D.join(skVal, untrackedVal, ctx.typeDB) : skVal);
          }
        }
        const metaComputed = dcell ? D.cellMeta(dcell, 'computedWrite') : null;
        let matchedWrite = untrackedVal;
        if (metaComputed && metaComputed.kind !== D.V.BOTTOM) {
          const cwKey = D.cellMeta(dcell, 'computedWriteKey');
          const cwPat = cwKey ? strPatternOfKey(cwKey) : null;
          if (!keyDisjointFromPattern(key, readPat, cwPat)) {
            matchedWrite = matchedWrite ? D.join(matchedWrite, metaComputed, ctx.typeDB) : metaComputed;
          }
        }
        if (isFreshKey) {
          if (dcell && dcell.fields) {
            for (const fk in dcell.fields) {
              if (readPat && !strPatternMatches(readPat, fk)) continue;
              const fv = dcell.fields[fk];
              if (fv && fv.kind !== D.V.BOTTOM) {
                matchedWrite = matchedWrite ? D.join(matchedWrite, fv) : fv;
              }
            }
          }
          const outV = matchedWrite
            ? D.join(matchedWrite, D.concrete(undefined, undefined, loc))
            : D.concrete(undefined, undefined, loc);
          return D.setReg(state, instr.dest, outV);
        }
        if (matchedWrite) {
          return D.setReg(state, instr.dest, D.join(matchedWrite, fallbackVal));
        }
      }
      if (isFreshKey) {
        const outV = untrackedVal
          ? D.join(untrackedVal, D.concrete(undefined, undefined, loc))
          : D.concrete(undefined, undefined, loc);
        return D.setReg(state, instr.dest, outV);
      }
      if (untrackedVal) {
        return D.setReg(state, instr.dest, D.join(untrackedVal, fallbackVal));
      }
      return D.setReg(state, instr.dest, fallbackVal);
    }

    // ECMA-262 §10.2 / §10.1.8: dynamic index lookup on a function object
    // (`fn[k]`) reads matching own properties on `fnCell` (plus `prototype` /
    // `name` / `length`) and walks its `[[Prototype]]` chain (custom or
    // default %Function.prototype% -> %Object.prototype%).
    if (obj && (obj.kind === D.V.CLOSURE || obj.boundCall) && obj.fnCell) {
      const fnCell = D.overlayGet(state.heap, obj.fnCell);
      const readPatFn = strPatternOfKey(key);
      const keyCouldBeSymFn = !!(key && key.kind !== D.V.BOTTOM &&
        D.disjunctVariants(key).some(kv => kv && (kv.kind === D.V.TOP ||
          (kv.kind === D.V.OPAQUE && (!kv.typeName || kv.typeName === 'Symbol')))));
      const outFn = [D.concrete(undefined, undefined, loc)];
      if (fnCell) {
        if (fnCell.fields) {
          for (const fk in fnCell.fields) {
            if (readPatFn && !strPatternMatches(readPatFn, fk)) continue;
            if (!numericKeyCouldMatchProp(key, fk)) continue;
            if (!cwKeyCouldMatchProp(key, fk)) continue;
            const fv = fnCell.fields[fk];
            if (fv && fv.kind !== D.V.BOTTOM) outFn.push(fv);
          }
        }
        if (fnCell.getters) {
          for (const fk in fnCell.getters) {
            if (readPatFn && !strPatternMatches(readPatFn, fk)) continue;
            if (!numericKeyCouldMatchProp(key, fk)) continue;
            outFn.push(D.opaque([], null, loc));
          }
        }
        const fCw = D.cellMeta(fnCell, 'computedWrite');
        if (fCw && fCw.kind !== D.V.BOTTOM) {
          const fCwKey = D.cellMeta(fnCell, 'computedWriteKey');
          const fCwPat = fCwKey ? strPatternOfKey(fCwKey) : null;
          if (!keyDisjointFromPattern(key, readPatFn, fCwPat)) outFn.push(fCw);
        }
        const fAny = D.cellMeta(fnCell, 'any');
        if (fAny && fAny.kind !== D.V.BOTTOM) outFn.push(fAny);
        const fSrc = D.cellMeta(fnCell, 'opaqueSource');
        if (fSrc && fSrc.kind !== D.V.BOTTOM) outFn.push(fSrc);
        if (keyCouldBeSymFn && fnCell.symbols) {
          for (const sk in fnCell.symbols) {
            const sv = fnCell.symbols[sk];
            if (sv && sv.kind !== D.V.BOTTOM) outFn.push(sv);
          }
        }
      }
      if ((!readPatFn || strPatternMatches(readPatFn, 'prototype')) &&
          numericKeyCouldMatchProp(key, 'prototype') && cwKeyCouldMatchProp(key, 'prototype')) {
        outFn.push(D.objectRef(obj.fnCell + ':proto', 'Object', loc));
      }
      if ((!readPatFn || strPatternMatches(readPatFn, 'name')) &&
          numericKeyCouldMatchProp(key, 'name') && cwKeyCouldMatchProp(key, 'name')) {
        outFn.push(D.opaque([], 'String', loc));
      }
      if ((!readPatFn || strPatternMatches(readPatFn, 'length')) &&
          numericKeyCouldMatchProp(key, 'length') && cwKeyCouldMatchProp(key, 'length')) {
        outFn.push(D.opaque([], 'Number', loc));
      }
      const fnProtos = fnCell ? D.cellProtos(fnCell) : [];
      const hasCustomFnProto = !!(fnCell && (fnCell.nullProto || fnCell.protoUnknown || fnProtos.length > 0));
      if (hasCustomFnProto) {
        if (fnProtos.length > 0) {
          pushProtoChainIndexMatches(ctx, state, fnProtos, key, readPatFn, outFn, loc);
        }
        if (fnCell.protoUnknown) {
          const fpo = D.cellMeta(fnCell, 'protoOpaque');
          outFn.push((fpo && fpo.kind !== D.V.BOTTOM)
            ? protoOpaqueReadValue(ctx, state, fpo, loc, keyCouldBeSymFn)
            : D.opaque([], null, loc));
        }
        if (keyCouldBeSpecial(key, '__proto__', '!__proto__') && !fnCell.nullProto) {
          const pv = lookupFnCellCustomProto(ctx, state, fnCell, '__proto__', 'fields', loc);
          if (pv && pv.kind !== D.V.BOTTOM) outFn.push(pv);
        }
      } else {
        const defFnP = closureDefaultProtoId(ctx, obj);
        pushProtoChainIndexMatches(ctx, state, [defFnP], key, readPatFn, outFn, loc);
        outFn.push(defFnP === 'builtin:Function.prototype'
          ? Object.freeze(Object.assign({}, D.opaque([], 'Function', loc), { jsonOrProto: true }))
          : D.opaque([], 'Function', loc));
        if (keyCouldBeSpecial(key, '__proto__', '!__proto__')) {
          const fnProtoTag = [keyMatchesSpecialOnlyCoerced(key, '__proto__', '!__proto__', obj) ? '__proto__:coerced' : '__proto__'];
          outFn.push(D.withProtoPath(D.objectRef(defFnP, defFnP === 'builtin:Function.prototype' ? 'Function' : 'Object', loc), fnProtoTag));
        }
      }
      return D.setReg(state, instr.dest, D.joinMany(outFn, ctx.typeDB));
    }

    if (obj && obj.kind === D.V.BOUND_METHOD) {
      if (exactKStr !== null) {
        const v = propLookupForVariant(ctx, state, obj, {
          object: instr.object, propName: exactKStr, dest: instr.dest,
        }, loc);
        return D.setReg(state, instr.dest, v);
      }
      if (!builtinProtoHasOpaqueMeta(state, 'Function')) {
        const bmRes = boundMethodIndexLookup(ctx, state, key, loc);
        if (bmRes) return D.setReg(state, instr.dest, bmRes);
      }
    }

    // ECMA-262 §6.1: dynamic index access on primitive scalars
    // (`boolean`, `number`, `bigint`, `string`, `Interval`, `StrPattern`) resolves
    // strictly against string character indices + `<Prim>.prototype` -> `Object.prototype`.
    if (obj && (obj.kind === D.V.INTERVAL || obj.kind === D.V.STR_PATTERN ||
        (obj.kind === D.V.CONCRETE && (typeof obj.value === 'boolean' || typeof obj.value === 'number' || typeof obj.value === 'bigint' || typeof obj.value === 'string')))) {
      const pType = obj.kind === D.V.INTERVAL ? 'Number'
        : (obj.kind === D.V.STR_PATTERN ? 'String'
          : (typeof obj.value === 'boolean' ? 'Boolean'
            : (typeof obj.value === 'number' ? 'Number'
              : (typeof obj.value === 'bigint' ? 'BigInt' : 'String'))));
      if (!builtinProtoHasOpaqueMeta(state, pType)) {
        const primRes = primIndexLookup(ctx, state, obj, pType, key, loc, true);
        if (primRes) return D.setReg(state, instr.dest, primRes);
      }
    }
    if (obj && obj.kind === D.V.ONE_OF && Array.isArray(obj.values) && obj.values.length > 0) {
      const parts = [];
      let sawNullish = false;
      let allHandled = true;
      for (let i = 0; i < obj.values.length; i++) {
        const val = obj.values[i];
        if (val === null || val === undefined) { sawNullish = true; continue; }
        const pType = primitiveWrapperType(val);
        if (!pType || builtinProtoHasOpaqueMeta(state, pType)) { allHandled = false; break; }
        let cv = D.concrete(val, typeof val, loc, obj.labels);
        if (obj.assumptionIds && obj.assumptionIds.length > 0) cv = D.withAssumptionIds(cv, obj.assumptionIds);
        const primRes = primIndexLookup(ctx, state, cv, pType, key, loc);
        if (!primRes) { allHandled = false; break; }
        if (primRes.kind !== D.V.BOTTOM) parts.push(primRes);
      }
      if (allHandled) {
        if (sawNullish) {
          if (parts.length === 0) {
            return D.setReg(markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc), instr.dest, D.bottom());
          }
          state = markMayThrow(state);
        }
        return D.setReg(state, instr.dest, parts.length > 0 ? D.joinMany(parts, ctx.typeDB) : D.bottom());
      }
    }

    // Computed index whose target object or key couldn't be
    // narrowed to a concrete value. Preserve any labels on the
    // receiver so taint is never silently dropped.
    const a = ctx.assumptions.raise(
      REASONS.UNIMPLEMENTED,
      'computed index access with unresolved target or key — may-be lattice did not narrow the dispatch',
      loc
    );
    const chainIds = [a.id];
    if (obj && obj.assumptionIds) {
      for (const id of obj.assumptionIds) chainIds.push(id);
    }
    return D.setReg(state, instr.dest,
      D.opaque(chainIds, null, loc, obj && obj.labels));
  }

  function boundMethodIndexLookup(ctx, state, key, loc) {
    const readPat = strPatternOfKey(key);
    const out = [D.concrete(undefined, undefined, loc)];
    const canMatchProp = (propName, guardFact) => {
      if (!key || key.kind === D.V.BOTTOM) return false;
      if (readPat && !strPatternMatches(readPat, propName)) return false;
      if (!numericKeyCouldMatchProp(key, propName)) return false;
      if (!cwKeyCouldMatchProp(key, propName)) return false;
      if (guardFact && D.disjunctVariants(key).every(kv => kv && kv.sanitizedFor && (kv.sanitizedFor.has(guardFact) || kv.sanitizedFor.has('num')))) {
        return false;
      }
      return true;
    };
    if (canMatchProp('__proto__', '!__proto__')) {
      const bmProtoTag = [keyMatchesSpecialOnlyCoerced(key, '__proto__', '!__proto__', null) ? '__proto__:coerced' : '__proto__'];
      out.push(D.withProtoPath(D.objectRef('builtin:Function.prototype', 'Function', loc), bmProtoTag));
    }
    if (canMatchProp('constructor', '!constructor')) {
      const ctorVal = builtinCtorValue(ctx, 'Function', loc);
      if (ctorVal) {
        const bmCtorTag = [keyMatchesSpecialOnlyCoerced(key, 'constructor', '!constructor', null) ? 'constructor:coerced' : 'constructor'];
        out.push(D.withProtoPath(ctorVal, bmCtorTag));
      }
    }
    if (canMatchProp('name', null)) out.push(D.opaque([], 'String', loc));
    if (canMatchProp('length', null)) out.push(D.interval(0, Infinity, loc, undefined, true));
    if (!isDefinitelyNumberVal(key)) {
      let anyMethod = false;
      for (let i = 0; i < FN_PROTO_KEYS.length; i++) {
        const p = FN_PROTO_KEYS[i];
        if (p === '__proto__' || p === 'constructor' || p === 'name' || p === 'length' ||
            p === 'prototype' || p === 'arguments' || p === 'caller') continue;
        if (!readPat || strPatternMatches(readPat, p)) { anyMethod = true; break; }
      }
      if (anyMethod) out.push(D.boundMethod('Function', null, loc));
    }
    if (state.heap) {
      // ECMA-262 §10.1.8.1: inherited members come from the *current*
      // [[Prototype]] chain of the intrinsic (see dynamicProtoChainIds).
      pushProtoChainIndexMatches(ctx, state, ['builtin:Function.prototype'], key, readPat, out, loc);
    }
    return flushDirectIndexOut(ctx, key, out);
  }

  function primIndexLookup(ctx, state, obj, primType, key, loc, allowBulk) {
    const knownProps = KNOWN_PRIM_PROTO_PROPS[primType];
    if (!knownProps) return null;
    const numOnly = isDefinitelyNumberVal(key);
    if (primType === 'String' && numOnly) {
      let ch = D.opaque(obj.assumptionIds || [], 'String', loc, obj.labels);
      if (obj.labels && obj.labels.size > 0) {
        const subF = TF.propagate('substring', TF.factsOfValue(obj));
        if (subF) ch = D.withSanitizedFor(ch, subF);
      }
      ch = Object.freeze(Object.assign({}, ch, {
        strPattern: Object.freeze({ prefix: '', suffix: '', exactLength: 1 }),
      }));
      return ch;
    }
    const readPat = strPatternOfKey(key);
    const out = [D.concrete(undefined, undefined, loc)];
    const canMatchProp = (propName, guardFact) => {
      if (!key || key.kind === D.V.BOTTOM) return false;
      if (readPat && !strPatternMatches(readPat, propName)) return false;
      if (!numericKeyCouldMatchProp(key, propName)) return false;
      if (!cwKeyCouldMatchProp(key, propName)) return false;
      if (guardFact && D.disjunctVariants(key).every(kv => kv && kv.sanitizedFor && (kv.sanitizedFor.has(guardFact) || kv.sanitizedFor.has('num')))) {
        return false;
      }
      return true;
    };
    if (primType === 'String') {
      const patAllowsDigits = !readPat ||
        ((!readPat.prefix || /^\d+$/.test(readPat.prefix)) &&
         (!readPat.suffix || /^\d+$/.test(readPat.suffix)));
      if (patAllowsDigits) {
        let ch = D.opaque(obj.assumptionIds || [], 'String', loc, obj.labels);
        if (obj.labels && obj.labels.size > 0) {
          const subF = TF.propagate('substring', TF.factsOfValue(obj));
          if (subF) ch = D.withSanitizedFor(ch, subF);
        }
        ch = Object.freeze(Object.assign({}, ch, {
          strPattern: Object.freeze({ prefix: '', suffix: '', exactLength: 1 }),
        }));
        out.push(ch);
      }
      if (canMatchProp('length', null)) {
        out.push(obj.kind === D.V.CONCRETE && typeof obj.value === 'string'
          ? D.concrete(obj.value.length, 'number', loc)
          : D.interval(0, Infinity, loc, undefined, true));
      }
    }
    if (canMatchProp('__proto__', '!__proto__')) {
      const primProtoTag = [keyMatchesSpecialOnlyCoerced(key, '__proto__', '!__proto__', obj) ? '__proto__:coerced' : '__proto__'];
      out.push(D.withProtoPath(D.objectRef('builtin:' + primType + '.prototype', primType, loc), primProtoTag));
    }
    if (canMatchProp('constructor', '!constructor')) {
      const ctorVal = builtinCtorValue(ctx, primType, loc);
      if (ctorVal) {
        const primCtorTag = [keyMatchesSpecialOnlyCoerced(key, 'constructor', '!constructor', obj) ? 'constructor:coerced' : 'constructor'];
        out.push(D.withProtoPath(ctorVal, primCtorTag));
      }
    }
    if (primType === 'Symbol' && canMatchProp('description', null)) {
      out.push(D.opaque(obj.assumptionIds || [], 'String', loc, obj.labels));
    }
    if (!numOnly) {
      let anyMethod = false;
      for (const p of knownProps) {
        if (p === '__proto__' || p === 'constructor' || p === 'description' || (primType === 'String' && p === 'length')) continue;
        if (!readPat || strPatternMatches(readPat, p)) { anyMethod = true; break; }
      }
      if (anyMethod) out.push(D.boundMethod('Function', null, loc));
    }
    if (state.heap) {
      // ECMA-262 §10.1.8.1: inherited members come from the *current*
      // [[Prototype]] chain of the intrinsic (see dynamicProtoChainIds).
      pushProtoChainIndexMatches(ctx, state, ['builtin:' + primType + '.prototype'], key, readPat, out, loc);
    }
    return allowBulk ? flushDirectIndexOut(ctx, key, out) : D.joinMany(out, ctx.typeDB);
  }


  // Shared property-write engine used by both `applySetProp` and
  // `applySetIndex` (when the index key is concrete or OneOf).
  // --- Sinks take strings ------------------------------------------------------
  //
  // A DOM sink stringifies what it is given: `el.innerHTML = obj` runs
  // `obj.toString()`, `el.innerHTML = [a, b]` joins the array,
  // `a.href = new URL(u)` uses its `href`. The value that reaches the
  // sink — and that sink classification must look at — is the result of
  // that conversion (ECMA-262 ToString → ToPrimitive, hint "string"),
  // user `toString` / `valueOf` / `Symbol.toPrimitive` included.
  async function coerceForStringSink(ctx, state, val, loc) {
    if (!val || !D.disjunctVariants(val).some(v => v && v.kind === D.V.OBJECT && v.objId)) {
      return { state, value: val };
    }
    const r = await coerceObjectToPrimitive(ctx, state, implicitCallInstr(ctx, 'tostr'), val, 'string', loc);
    return { state: r.state, value: (r.value && r.value.kind !== D.V.BOTTOM) ? r.value : val };
  }

  // Arguments of a call that the callee's TypeDB descriptor marks as
  // sinks, converted as the callee will convert them.
  async function coerceSinkArgs(ctx, state, instr, callee, thisValue, args, loc) {
    if (!ctx.typeDB || !args || args.length === 0) return { state, args };
    if (!args.some(a => a && D.disjunctVariants(a).some(v => v && v.kind === D.V.OBJECT && v.objId))) {
      return { state, args };
    }
    let out = null;
    for (const tv of (thisValue ? D.disjunctVariants(thisValue) : [null])) {
      const resolved = resolveCallDescriptor(ctx.typeDB, instr, callee, tv, false);
      const desc = resolved && resolved.desc;
      if (!desc || (desc.effect && desc.effect.kind === 'code-eval' && desc.effect.form === 'eval')) continue;
      // `setAttribute(name, value)`-style writers stringify the value too
      // (whether it is a sink depends on the attribute name).
      const stateValueArg = desc.domStateWrite ? desc.domStateWrite.valueArg : -1;
      for (let i = 0; i < args.length; i++) {
        const ad = (Array.isArray(desc.args) && desc.args[i]) ? desc.args[i] : (desc.restSink || null);
        if (i !== stateValueArg && (!ad || !ad.sink)) continue;
        const r = await coerceForStringSink(ctx, state, (out || args)[i], loc);
        state = r.state;
        if (r.value !== (out || args)[i]) {
          if (!out) out = args.slice();
          out[i] = r.value;
        }
      }
    }
    return { state, args: out || args };
  }

  const DIRECT_MAP_BY_PROP_KIND = Object.freeze({
    proto: 'protoFields',
    protoGetter: 'protoGetters',
    protoSetter: 'protoSetters',
    protoPrivate: 'protoPrivates',
    protoPrivateGetter: 'protoPrivateGetters',
    protoPrivateSetter: 'protoPrivateSetters',
    protoSymbol: 'protoSymbols',
    protoSymbolGetter: 'protoSymbolGetters',
    protoSymbolSetter: 'protoSymbolSetters',
    getter: 'getters',
    setter: 'setters',
    privateGetter: 'privateGetters',
    privateSetter: 'privateSetters',
    symbolGetter: 'symbolGetters',
    symbolSetter: 'symbolSetters',
  });

  // Per ECMA-262 §10.1.9.2 (`OrdinarySetWithOwnDescriptor`), when a property
  // write on `target` with a distinct `receiver` (such as `Reflect.set(t, k, v, r)`
  // inside a Proxy `set` trap, or a Proxy without a `set` trap delegating to its
  // target) finds no setter, step 2.e invokes `Receiver.[[DefineOwnProperty]]`
  // rather than `Receiver.[[Set]]` so Proxy `set` traps are never re-entered.
  async function defineOwnDataPropOnReceiver(ctx, state, receiver, propName, val, loc, forceWeak, isSymbol) {
    const rvs = D.disjunctVariants(unwrapPromiseValue(receiver));
    const baseWeak = Boolean(forceWeak) || rvs.length > 1;
    let cur = state;
    for (let ri = 0; ri < rvs.length; ri++) {
      const rv = rvs[ri];
      if (!rv) continue;
      if (rv.kind === D.V.OBJECT && rv.objId) {
        const rc = D.overlayGet(cur.heap, rv.objId);
        if (rc && rc.kind === 'Proxy') {
          const chain = resolveProxyChain(cur, rv, 'defineProperty');
          if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
            return markDefiniteThrow(ctx, cur, D.opaque([], 'TypeError', loc), loc);
          }
          if (chain.revoked) cur = markMayThrow(cur);
          const multi = baseWeak || (chain.traps.length + chain.targets.length > 1);
          if (chain.traps.length > 0) {
            const descId = siteObjId(
              ctx, cur,
              { _id: 'pdef:' + (loc && loc.pos != null ? loc.pos : 0) + ':' + propName },
              'pdef'
            );
            const df = Object.create(null);
            df.value = val;
            df.writable = D.concrete(true, 'boolean', loc);
            df.enumerable = D.concrete(true, 'boolean', loc);
            df.configurable = D.concrete(true, 'boolean', loc);
            cur = writeHeapCell(cur, descId, Object.freeze({
              kind: 'object', fields: Object.freeze(df), typeName: null, origin: loc,
            }));
            const descRef = D.objectRef(descId, null, loc);
            const keyArg = isSymbol
              ? Object.freeze(Object.assign({}, D.opaque([], 'Symbol', loc), { symbolName: propName }))
              : D.concrete(propName, 'string', loc);
            for (const tr of chain.traps) {
              const r = await invokeCalleeValue(
                ctx, cur, { _id: 'proxy_defineProperty' }, tr.trap, tr.handler,
                [tr.target, keyArg, descRef], loc
              );
              cur = r.state;
            }
          }
          for (const tgt of chain.targets) {
            cur = await writePropCore(ctx, cur, tgt, propName, val, loc, multi, isSymbol ? 'symbol' : undefined, undefined, true);
          }
          continue;
        }
        cur = await writePropCore(ctx, cur, rv, propName, val, loc, baseWeak, isSymbol ? 'symbol' : undefined, undefined, true);
      } else if (((rv.kind === D.V.CLOSURE || rv.boundCall) && rv.fnCell) ||
                 (rv.kind === D.V.OPAQUE && rv.domCell)) {
        cur = await writePropCore(ctx, cur, rv, propName, val, loc, baseWeak, isSymbol ? 'symbol' : undefined, undefined, true);
      }
    }
    return cur;
  }

  async function writePropCore(ctx, state, obj, propName, val, loc, forceWeak, propKind, receiverVal, defineOwnOnly, isSelfTagRestore) {
    markEscapedArgsValue(ctx, val);
    obj = unwrapPromiseValue(obj);
    const effReceiver = receiverVal !== undefined ? unwrapPromiseValue(receiverVal) : null;
    const rawVariants = D.disjunctVariants(obj);
    const nonNullishVariants = (obj && obj.kind === D.V.DISJUNCT)
      ? rawVariants.filter(v => !(v && v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined)))
      : rawVariants;
    if (nonNullishVariants.length !== rawVariants.length) state = markMayThrow(state);
    const variants = nonNullishVariants.length > 0 ? nonNullishVariants : rawVariants;
    const useWeak = !!forceWeak || variants.length > 1;

    // 1. Disjoint engine metadata write (class `ctor`, `parent`, etc.):
    if (propKind === 'meta') {
      let newState = state;
      for (const variant of variants) {
        if (!variant || variant.kind !== D.V.OBJECT || !variant.objId) continue;
        const cell = D.overlayGet(newState.heap, variant.objId);
        const oldVal = D.cellMeta(cell, propName);
        const writeVal = (useWeak && oldVal !== undefined) ? D.join(oldVal, val) : val;
        newState = writeHeapMeta(newState, variant.objId, propName, writeVal);
        if (propName === 'parent' && cell && cell.kind === 'Class' && writeVal) {
          const protoSet = new Set();
          for (const pv of D.disjunctVariants(writeVal)) {
            if (pv && pv.kind === D.V.OBJECT && pv.objId) protoSet.add(pv.objId);
            else if (pv && pv.kind === D.V.CONCRETE && pv.value === null) protoSet.add(null);
          }
          const clsNow = D.overlayGet(newState.heap, variant.objId);
          if (clsNow && protoSet.size > 0) {
            const nextCls = Object.assign({}, clsNow);
            D.applyProtoSet(nextCls, protoSet, false);
            newState = replaceHeapCell(newState, variant.objId, Object.freeze(nextCls), useWeak);
          }
        }
      }
      return newState;
    }

    // 2. Direct compartment install (class prototype members, accessors, static/instance definitions):
    if (propKind && hasOwn(DIRECT_MAP_BY_PROP_KIND, propKind)) {
      const targetMap = DIRECT_MAP_BY_PROP_KIND[propKind];
      if (targetMap.endsWith('Getters') || targetMap.endsWith('Setters') ||
          targetMap === 'getters' || targetMap === 'setters') {
        noteAccessorClosures(ctx, val);
      }
      let newState = state;
      for (const variant of variants) {
        const objId = (variant && variant.kind === D.V.OBJECT && variant.objId)
          ? variant.objId
          : ((variant && (variant.kind === D.V.CLOSURE || variant.boundCall) && variant.fnCell) ? variant.fnCell : null);
        if (!objId) continue;
        if (typeof objId === 'string' && objId.startsWith('builtin:')) ctx._builtinProtoTouched = true;
        const cell = D.overlayGet(newState.heap, objId);
        const oldVal = D.cellMapGet(cell, targetMap, propName);
        const writeVal = (useWeak && oldVal !== undefined) ? D.join(oldVal, val) : val;
        newState = writeHeapMap(newState, objId, targetMap, propName, writeVal);
        if (!useWeak && (propKind === 'getter' || propKind === 'setter')) {
          const nowCell = D.overlayGet(newState.heap, objId);
          if (nowCell && nowCell.fields && hasOwn(nowCell.fields, propName)) {
            newState = replaceHeapCell(newState, objId, D.cellDeleteMap(nowCell, 'fields', propName), false);
          }
        } else if (!useWeak && (propKind === 'symbolGetter' || propKind === 'symbolSetter')) {
          const nowCell = D.overlayGet(newState.heap, objId);
          if (nowCell && nowCell.symbols && hasOwn(nowCell.symbols, propName)) {
            newState = replaceHeapCell(newState, objId, D.cellDeleteMap(nowCell, 'symbols', propName), false);
          }
        }
      }
      return newState;
    }

    // 3. Private field / accessor write (`obj.#x = val`):
    if (propKind === 'private') {
      const handledBySetter = new Set();
      for (const variant of variants) {
        const setters = accessorClosures(state, variant, 'set', propName, 'private');
        if (setters.length === 0) continue;
        handledBySetter.add(variant);
        for (const setter of setters) {
          const r = await invokeAccessor(ctx, state, setter, variant, [val], loc);
          state = r.state;
        }
      }
      let newState = state;
      for (const variant of variants) {
        if (handledBySetter.has(variant)) continue;
        if (variant && variant.kind === D.V.OBJECT && variant.objId) {
          const cell = D.overlayGet(newState.heap, variant.objId);
          const oldVal = D.cellMapGet(cell, 'privates', propName);
          const writeVal = (useWeak && oldVal !== undefined) ? D.join(oldVal, val) : val;
          newState = writeHeapMap(newState, variant.objId, 'privates', propName, writeVal);
        }
      }
      return newState;
    }

    // 4. Symbol-keyed property write (`obj[sym] = val`):
    if (propKind === 'symbol') {
      const handledBySetter = new Set();
      if (!defineOwnOnly) {
        for (const variant of variants) {
          const setters = accessorClosures(state, variant, 'set', propName, 'symbol');
          if (setters.length === 0) continue;
          handledBySetter.add(variant);
          for (const setter of setters) {
            const r = await invokeAccessor(ctx, state, setter, effReceiver || variant, [val], loc);
            state = r.state;
          }
        }
      }
      let newState = state;
      for (const variant of variants) {
        if (handledBySetter.has(variant)) continue;
        if (variant && variant.kind === D.V.OBJECT && variant.objId) {
          const cell = D.overlayGet(newState.heap, variant.objId);
          if (!defineOwnOnly && cell && cell.kind === 'Proxy') {
            const chain = resolveProxyChain(newState, variant, 'set');
            if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
              return markDefiniteThrow(ctx, newState, D.opaque([], 'TypeError', loc), loc);
            }
            if (chain.revoked) newState = markMayThrow(newState);
            const multi = useWeak || (chain.traps.length + chain.targets.length > 1);
            for (const tr of chain.traps) {
              const trapKey = Object.freeze(Object.assign({}, D.opaque([], 'Symbol', loc), { symbolName: propName }));
              const r = await invokeCalleeValue(
                ctx, newState, { _id: 'proxy_set' }, tr.trap, tr.handler,
                [tr.target, trapKey, val, effReceiver || tr.proxy], loc
              );
              newState = r.state;
            }
            for (const tgt of chain.targets) {
              newState = await writePropCore(ctx, newState, tgt, propName, val, loc, multi, 'symbol', effReceiver || variant);
            }
            continue;
          }
          if (!defineOwnOnly && effReceiver && effReceiver !== variant) {
            newState = await defineOwnDataPropOnReceiver(ctx, newState, effReceiver, propName, val, loc, useWeak, true);
            continue;
          }
          if (cell) {
            const isExistingOwn = !!(cell.symbols && hasOwn(cell.symbols, propName));
            if (cell.frozen || (cell.nonExtensible && !isExistingOwn)) {
              newState = markMayThrow(newState);
              continue;
            }
          }
          if (typeof variant.objId === 'string' && variant.objId.startsWith('builtin:') && ctx) {
            ctx._builtinProtoTouched = true;
          }
          const oldVal = D.cellMapGet(cell, 'symbols', propName);
          const writeVal = (useWeak && oldVal !== undefined) ? D.join(oldVal, val) : val;
          newState = writeHeapMap(newState, variant.objId, 'symbols', propName, writeVal);
        } else if (variant && (variant.kind === D.V.CLOSURE || variant.boundCall) && variant.fnCell) {
          const cell = D.overlayGet(newState.heap, variant.fnCell);
          const oldVal = D.cellMapGet(cell, 'symbols', propName);
          const writeVal = (useWeak && oldVal !== undefined) ? D.join(oldVal, val) : val;
          newState = writeHeapMap(newState, variant.fnCell, 'symbols', propName, writeVal);
        } else if (variant && variant.kind === D.V.BOUND_METHOD) {
          if (ctx) ctx._builtinProtoTouched = true;
          const bKey = boundMethodCellKey(variant);
          const cell = D.overlayGet(newState.heap, bKey);
          if (propName === 'any') {
            const prevAny = cell ? D.cellMeta(cell, 'anySymbol') : null;
            newState = writeHeapMeta(newState, bKey, 'anySymbol', prevAny ? D.join(prevAny, val) : val);
          } else {
            const oldVal = D.cellMapGet(cell, 'symbols', propName);
            const writeVal = (useWeak && oldVal !== undefined) ? D.join(oldVal, val) : val;
            newState = writeHeapMap(newState, bKey, 'symbols', propName, writeVal);
          }
        } else if (variant && variant.kind === D.V.OPAQUE && ctx) {
          let globalBuiltinCell = null;
          if (variant.typeName && variant.typeName.startsWith('Global')) {
            ctx._builtinProtoTouched = true;
            const tdG = dbType(ctx.typeDB, variant.typeName);
            if (tdG && typeof tdG.builtinName === 'string') {
              globalBuiltinCell = 'dom:global:' + tdG.builtinName;
            }
          }
          const writeSymCell = variant.domCell || globalBuiltinCell;
          if (writeSymCell) {
            const cell = D.overlayGet(newState.heap, writeSymCell);
            if (propName === 'any') {
              const prevAny = cell ? D.cellMeta(cell, 'anySymbol') : null;
              newState = writeHeapMeta(newState, writeSymCell, 'anySymbol', prevAny ? D.join(prevAny, val) : val);
            } else {
              const oldVal = D.cellMapGet(cell, 'symbols', propName);
              const writeVal = (useWeak && oldVal !== undefined) ? D.join(oldVal, val) : val;
              newState = writeHeapMap(newState, writeSymCell, 'symbols', propName, writeVal);
            }
          }
          const mayBeJsonTarget = !variant.domCell &&
            (variant.jsonDecoded || variant.jsonOrProto || !variant.typeName ||
             variant.typeName === 'Object' || variant.typeName === 'Array' || variant.typeName === 'Function');
          const isNoopToStringTag = propName === 'toStringTag' &&
            (isSelfTagRestore || (val && val.kind === D.V.CONCRETE && val.value === undefined));
          if (mayBeJsonTarget && !isNoopToStringTag) {
            ctx._opaqueMetaMutated = true;
            if (propName === 'any' || propName === 'toStringTag') {
              ctx._opaqueToStringTagMutated = true;
            }
          }
        }
      }
      return newState;
    }

    // 5. Ordinary string property write:
    // A host object's sink property receives the string form of the value.
    if (typeof propName === 'string' && ctx.typeDB && TDB.propIsEverASink(ctx.typeDB, propName) &&
        variants.some(v => v && v.kind === D.V.OPAQUE && v.typeName)) {
      const coerced = await coerceForStringSink(ctx, state, val, loc);
      state = coerced.state;
      val = coerced.value;
    }

    // Setter path: `o.v = x` where `v` is an accessor runs the
    // setter body with `x` bound to its parameter, so a sink
    // inside the setter fires and any `this.…` the setter writes
    // lands in the heap. Track which variants ran a setter so we
    // do NOT fall through to `writeHeapField` and shadow the setter
    // with a fake data property on subsequent writes.
    const handledBySetter = new Set();
    if (!defineOwnOnly) {
      for (const variant of variants) {
        const setters = accessorClosures(state, variant, 'set', propName, 'field');
        if (setters.length === 0) continue;
        if (!setters.mayMiss) handledBySetter.add(variant);
        for (const setter of setters) {
          const r = await invokeAccessor(ctx, state, setter, effReceiver || variant, [val], loc);
          state = r.state;
        }
      }
    }
    // D11.1 completeness gate: any syntactic innerHTML /
    // outerHTML / insertAdjacentHTML write the walker actually
    // executed — regardless of whether the receiver resolved
    // to a DOM type — lands in `ctx.walkedHtmlSites`.
    if (ctx.walkedHtmlSites &&
        (propName === 'innerHTML' ||
         propName === 'outerHTML')) {
      ctx.walkedHtmlSites.push({
        kind:    propName,
        pos:     loc.pos,
        endPos:  loc.endPos,
        file:    loc.file,
      });
    }
    // Sink classification & trace observations: iterate over every
    // receiver variant so a Disjunct of element types fires once
    // per variant that has a sink descriptor for this property name.
    let registeredOnHandler = false;
    for (const variant of variants) {
      maybeEmitSinkFlowForWrite(ctx, variant, propName, val, loc);
      maybeRecordInnerHtmlAssignment(ctx, variant, propName, val, loc);
      recordDomMutationForWrite(ctx, variant, propName, val, loc);
      recordStringLiteralSetProp(ctx, variant, propName, val, loc);
      if (variant) {
        if (variant.typeNames && variant.typeNames.size > 0) {
          for (const tn of D.allTypeNames(variant)) {
            if (variant.kind === D.V.OPAQUE || isDomMutationType(ctx, tn)) {
              if (await maybeRegisterOnEventHandler(ctx, state, tn, propName, val, loc, variant)) {
                registeredOnHandler = true;
              }
            }
          }
        } else if (variant.kind === D.V.OPAQUE ||
            (variant.typeName && isDomMutationType(ctx, variant.typeName))) {
          if (await maybeRegisterOnEventHandler(ctx, state, variant.typeName, propName, val, loc, variant)) {
            registeredOnHandler = true;
          }
        }
      }
    }
    // Tainted DOM state is also pooled, for reads that reach it by
    // another route (see "DOM state reached by another route").
    for (const variant of variants) {
      if (isDomStateHolder(ctx, variant)) {
        state = domPoolWrite(ctx, state, domPoolKindOfProp(variant, propName, false), val);
      }
    }
    // Heap write: fan out over object-ref / domCell variants.
    // Single variant uses strong update; multi-variant Disjuncts
    // (or OneOf index keys) use weak update (`D.join(old, val)`)
    // so writing `"safe"` through an aliased pointer never wipes
    // existing taint on the other aliases.
    const inheritsObjectPrototype = (heap, startCell) => {
      if (!startCell) return true;
      if (startCell.nullProto) return false;
      if (startCell.fields && hasOwn(startCell.fields, '__proto__')) return false;
      const seen = new Set();
      const stack = [startCell];
      while (stack.length > 0) {
        const cur = stack.pop();
        if (!cur) return true;
        if (cur.protoUnknown) return true;
        const ps = D.cellProtos(cur);
        if (ps.length === 0) {
          if (!cur.nullProto) return true;
          continue;
        }
        for (let pi = 0; pi < ps.length; pi++) {
          const pid = ps[pi];
          if (pid === null) continue;
          if (pid === 'builtin:Object.prototype') return true;
          if (seen.has(pid)) continue;
          seen.add(pid);
          const pc = D.overlayGet(heap, pid);
          if (!pc) return true;
          stack.push(pc);
        }
      }
      return false;
    };

    let newState = state;
    for (const variant of variants) {
      if (handledBySetter.has(variant)) continue;
      if (variant && variant.kind === D.V.OBJECT) {
        const cell = typeof propName === 'string'
          ? D.overlayGetField(newState.heap, variant.objId, propName)
          : D.overlayGet(newState.heap, variant.objId);
        if (cell && typeof propName === 'string' &&
            (cell.kind === 'Array' || variant.typeName === 'Array') &&
            /^\d+$/.test(propName)) {
          D.overlayGetField(newState.heap, variant.objId, 'length');
        }
        if (!defineOwnOnly && cell && cell.kind === 'Proxy') {
          const chain = resolveProxyChain(newState, variant, 'set');
          if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
            return markDefiniteThrow(ctx, newState, D.opaque([], 'TypeError', loc), loc);
          }
          if (chain.revoked) newState = markMayThrow(newState);
          const multi = useWeak || (chain.traps.length + chain.targets.length > 1);
          for (const tr of chain.traps) {
            const r = await invokeCalleeValue(
              ctx, newState, { _id: 'proxy_set' }, tr.trap, tr.handler,
              [tr.target, D.concrete(propName, 'string', loc), val, effReceiver || tr.proxy], loc
            );
            newState = r.state;
          }
          if (propName === '__proto__' && chain.traps.length === 0) {
            const protoChain = resolveProxyChain(newState, variant, 'setPrototypeOf');
            if (protoChain.revoked && protoChain.traps.length === 0 && protoChain.targets.length === 0) {
              return markDefiniteThrow(ctx, newState, D.opaque([], 'TypeError', loc), loc);
            }
            if (protoChain.revoked) newState = markMayThrow(newState);
            const pMulti = useWeak || (protoChain.traps.length + protoChain.targets.length > 1);
            for (const tr of protoChain.traps) {
              const r = await invokeCalleeValue(
                ctx, newState, { _id: 'proxy_set_proto' }, tr.trap, tr.handler,
                [tr.target, val], loc
              );
              newState = r.state;
            }
            for (const tgt of protoChain.targets) {
              newState = await writePropCore(ctx, newState, tgt, propName, val, loc, pMulti, undefined, effReceiver || undefined);
            }
            continue;
          }
          for (const tgt of chain.targets) {
            newState = await writePropCore(ctx, newState, tgt, propName, val, loc, multi, undefined, effReceiver || variant);
          }
          continue;
        }
        // Per ECMA-262 §10.1.9.2, when `Reflect.set(target, k, v, receiver)` finds
        // no setter on `target`, the own data property write lands on `receiver`
        // via `Receiver.[[DefineOwnProperty]]` (not `Receiver.[[Set]]`).
        if (!defineOwnOnly && effReceiver && effReceiver !== variant) {
          newState = await defineOwnDataPropOnReceiver(ctx, newState, effReceiver, propName, val, loc, useWeak, false);
          continue;
        }
        // `o.__proto__ = p` invokes `Object.prototype.__proto__` setter when `o`
        // inherits from `Object.prototype` (updating `[[Prototype]]` for Object/null
        // values and ignoring primitives), while creating a regular own data
        // property on `Object.create(null)` or when shadowed by an own `__proto__`.
        if (!defineOwnOnly && propName === '__proto__' && inheritsObjectPrototype(newState.heap, cell)) {
          if (cell && (cell.frozen || cell.nonExtensible)) {
            newState = markMayThrow(newState);
            continue;
          }
          const pvRaw = unwrapPromiseValue(val);
          const protoSet = new Set();
          let protoUnknown = false;
          let protoUnbounded = false;
          let protoOpaque = null;
          let protoMayHaveAccessors = false;
          let mayBePrimOrNull = false;
          let hasCyclicProto = false;
          // ECMA-262 §10.1.2.1 step 8: OrdinarySetPrototypeOf rejects any `V`
          // whose prototype chain already contains `O` (including `V === O`).
          const isDefiniteProtoCycle = (candId, targetOid) => {
            if (candId === targetOid) return true;
            let curId = candId;
            const seen = new Set();
            for (let depth = 0; depth < 16 && curId && !seen.has(curId); depth++) {
              seen.add(curId);
              if (curId === 'builtin:Object.prototype') return false;
              const cc = D.overlayGet(newState.heap, curId);
              if (!cc) {
                const defP = intrinsicDefaultParentId(ctx.typeDB, curId);
                if (defP === undefined || defP === null) return false;
                if (defP === targetOid) return true;
                curId = defP;
                continue;
              }
              if (cc.protoUnknown || cc.kind === 'Proxy') return false;
              const cps = D.cellProtos(cc);
              if (cps.length === 0) {
                if (cc.nullProto) return false;
                const defP = intrinsicDefaultParentId(ctx.typeDB, curId) ||
                  (cc.kind === 'Array' ? 'builtin:Array.prototype' : 'builtin:Object.prototype');
                if (defP === targetOid) return true;
                curId = defP;
              } else if (cps.length === 1) {
                if (cps[0] === null) return false;
                if (cps[0] === targetOid) return true;
                curId = cps[0];
              } else {
                return false;
              }
            }
            return false;
          };
          for (const pv of D.disjunctVariants(pvRaw)) {
            if (!pv || pv.kind === D.V.BOTTOM) continue;
            if (pv.kind === D.V.CONCRETE && pv.value === null) {
              protoSet.add(null);
              mayBePrimOrNull = true;
            } else if (pv.kind === D.V.OBJECT && pv.objId) {
              if (isDefiniteProtoCycle(pv.objId, variant.objId)) {
                hasCyclicProto = true;
              } else {
                protoSet.add(pv.objId);
              }
            } else if (pv.kind === D.V.CLOSURE || pv.kind === D.V.BOUND_METHOD) {
              protoUnknown = true;
              if (!protoUnbounded) protoOpaque = protoOpaque ? D.join(protoOpaque, pv, ctx.typeDB) : pv;
              protoMayHaveAccessors = true;
            } else if (pv.kind === D.V.TOP || pv.kind === D.V.OPAQUE) {
              mayBePrimOrNull = true;
              if (pv.kind === D.V.OPAQUE && pv.typeName && [...D.allTypeNames(pv)].every(tn => PRIMITIVE_OPAQUE_TYPES.has(tn))) {
                continue;
              }
              protoUnknown = true;
              if (pv.kind === D.V.TOP) protoUnbounded = true;
              else if (!protoUnbounded) protoOpaque = protoOpaque ? D.join(protoOpaque, pv, ctx.typeDB) : pv;
              if (!(pv.kind === D.V.OPAQUE &&
                  (pv.jsonDecoded || pv.typeName === 'Date' || pv.typeName === 'RegExp'))) {
                protoMayHaveAccessors = true;
              }
            } else {
              // Primitive concrete / ONE_OF / INTERVAL / STR_PATTERN — §B.2.2.1.2 step 3 ignores primitives.
              mayBePrimOrNull = true;
            }
          }
          if (variant.objId === 'builtin:Object.prototype') {
            // §10.4.7 %Object.prototype% is an immutable prototype exotic object:
            // [[SetPrototypeOf]] fails (setter throws TypeError) for every non-null object.
            if (protoSet.size > 0 || protoUnknown || hasCyclicProto) {
              if (!useWeak && variants.length === 1 && !mayBePrimOrNull) {
                return markDefiniteThrow(ctx, newState, D.opaque([], 'TypeError', loc), loc);
              }
              if (!(protoSet.size === 1 && protoSet.has(null) && !protoUnknown && !hasCyclicProto)) newState = markMayThrow(newState);
            }
            continue;
          }
          if (hasCyclicProto) {
            if (!useWeak && variants.length === 1 && !mayBePrimOrNull && protoSet.size === 0 && !protoUnknown) {
              return markDefiniteThrow(ctx, newState, D.opaque([], 'TypeError', loc), loc);
            }
            newState = markMayThrow(newState);
          }
          // ECMA-262 §10.1.2.1 step 2: if `SameValue(V, current)` is true for
          // every non-throwing candidate, [[SetPrototypeOf]] is a pure no-op
          // (no heap write, no lazy builtin prototype materialisation).
          if (!protoUnknown && protoSet.size === 1) {
            const onlyP = protoSet.values().next().value;
            let curSingleP;
            if (!cell) {
              curSingleP = intrinsicDefaultParentId(ctx.typeDB, variant.objId);
            } else if (!cell.protoUnknown) {
              const cps = D.cellProtos(cell);
              if (cps.length === 1) curSingleP = cps[0];
              else if (cps.length === 0) {
                if (cell.nullProto) curSingleP = null;
                else {
                  curSingleP = intrinsicDefaultParentId(ctx.typeDB, variant.objId);
                  if (curSingleP === undefined) curSingleP = classProtoParentId(newState, variant.objId);
                  if (curSingleP === undefined) {
                    curSingleP = (cell.kind === 'Array' || variant.typeName === 'Array')
                      ? 'builtin:Array.prototype' : 'builtin:Object.prototype';
                  }
                }
              }
            }
            if (curSingleP !== undefined && curSingleP === onlyP) {
              continue;
            }
          }
          // Lazily-materialised intrinsic / class prototype cells still take the mutation.
          let protoBaseCell = cell;
          if (!protoBaseCell && (protoSet.size > 0 || protoUnknown)) {
            protoBaseCell = materializeProtoTargetCell(ctx, newState, variant.objId, loc);
            // A weak update joins with the spec-default [[Prototype]].
            if (protoBaseCell && useWeak) newState = replaceHeapCell(newState, variant.objId, protoBaseCell, false);
          }
          if (protoBaseCell && (protoSet.size > 0 || protoUnknown)) {
            if (typeof variant.objId === 'string' && variant.objId.startsWith('builtin:')) ctx._builtinProtoTouched = true;
            const nextObj = Object.assign({}, protoBaseCell);
            D.applyProtoSet(nextObj, protoSet, protoUnknown, protoMayHaveAccessors);
            if (protoUnknown && !protoUnbounded && protoOpaque && protoOpaque.kind !== D.V.BOTTOM) {
              const nm = Object.assign(Object.create(null), nextObj.meta || null);
              nm.protoOpaque = protoOpaque;
              nextObj.meta = Object.freeze(nm);
            } else if (nextObj.meta && hasOwn(nextObj.meta, 'protoOpaque')) {
              const nm = Object.assign(Object.create(null), nextObj.meta);
              delete nm.protoOpaque;
              if (Object.keys(nm).length > 0) nextObj.meta = Object.freeze(nm);
              else delete nextObj.meta;
            }
            newState = replaceHeapCell(newState, variant.objId, Object.freeze(nextObj), useWeak);
          }
          continue;
        }
        // Honour Object.freeze / writable:false / Object.preventExtensions on own writes.
        if (typeof variant.objId === 'string' && variant.objId.startsWith('builtin:')) {
          ctx._builtinProtoTouched = true;
        }
        if (cell) {
          const isExistingOwn = !!(cell.fields && hasOwn(cell.fields, propName));
          if (!defineOwnOnly && isIntrinsicGetterOnlyProp(cell, propName)) {
            // ECMA-262 §23-24: `%TypedArray%.prototype.{length,byteLength,byteOffset,buffer}`,
            // `ArrayBuffer.prototype.byteLength`, `DataView.prototype.*`, and `Map`/`Set.prototype.size`
            // are getter-only accessors (`set: undefined`): `[[Set]]` throws TypeError in strict
            // mode and silently no-ops in sloppy mode.
            newState = markMayThrow(newState);
            continue;
          }
          if (cell.frozen ||
              (cell.nonWritable && cell.nonWritable.has(propName)) ||
              (cell.nonExtensible && !isExistingOwn)) {
            newState = markMayThrow(newState);
            continue;
          }
        }
        let effVal = (cell && cell.kind === 'TypedArray' && /^\d+$/.test(propName))
          ? coerceTypedArrayWriteVal(cell, val, loc)
          : val;
        const isArrLengthWrite = propName === 'length' &&
          ((cell && (cell.kind === 'Array' || variant.typeName === 'Array')) ||
            variant.objId === 'builtin:Array.prototype');
        if (isArrLengthWrite && val && val.kind !== D.V.BOTTOM) {
          // ECMA-262 §10.4.2.4 ArraySetLength: newLen = ToUint32(val),
          // numberLen = ToNumber(val); if !SameValueZero(newLen, numberLen)
          // throw RangeError (or TypeError for Symbol/BigInt).
          const lv = unwrapPromiseValue(val);
          const lVars = D.disjunctVariants(lv);
          const validParts = [];
          let mayRangeErr = false;
          let mayTypeErr = false;
          const wrapMeta = (out, src) => {
            let r = out;
            if (src.assumptionIds && src.assumptionIds.length > 0) r = D.withAssumptionIds(r, src.assumptionIds);
            if (src._via && src._via.length > 0) r = D.withVia(r, src._via);
            return r;
          };
          for (let li = 0; li < lVars.length; li++) {
            const x = lVars[li];
            if (!x || x.kind === D.V.BOTTOM) continue;
            if (x.kind === D.V.CONCRETE && (x.value === null || typeof x.value !== 'object')) {
              if (typeof x.value === 'symbol' || typeof x.value === 'bigint') {
                mayTypeErr = true;
              } else {
                const num = Number(x.value);
                const u32 = num >>> 0;
                if (Number.isFinite(num) && num === u32) {
                  validParts.push(wrapMeta(D.concrete(u32, 'number', loc, x.labels), x));
                } else {
                  mayRangeErr = true;
                }
              }
            } else if (x.kind === D.V.ONE_OF && Array.isArray(x.values) &&
                x.values.every(ov => ov === null || typeof ov !== 'object')) {
              const okNums = [];
              for (let oi = 0; oi < x.values.length; oi++) {
                const ov = x.values[oi];
                if (typeof ov === 'symbol' || typeof ov === 'bigint') {
                  mayTypeErr = true;
                } else {
                  const num = Number(ov);
                  const u32 = num >>> 0;
                  if (Number.isFinite(num) && num === u32) {
                    if (okNums.indexOf(u32) === -1) okNums.push(u32);
                  } else {
                    mayRangeErr = true;
                  }
                }
              }
              if (okNums.length === 1) validParts.push(wrapMeta(D.concrete(okNums[0], 'number', loc, x.labels), x));
              else if (okNums.length > 1) validParts.push(wrapMeta(D.oneOf(okNums, 'number', loc, x.labels), x));
            } else if (x.kind === D.V.INTERVAL) {
              if (x.hi < 0 || x.lo > 4294967295) {
                mayRangeErr = true;
              } else {
                const lo = Math.max(0, Math.ceil(x.lo));
                const hi = Math.min(4294967295, Math.floor(x.hi));
                if (x.lo < 0 || x.hi > 4294967295 || !x.isInt) mayRangeErr = true;
                if (lo <= hi) {
                  const iv = (lo === hi)
                    ? D.concrete(lo, 'number', loc, x.labels)
                    : D.interval(lo, hi, loc, x.labels, true);
                  validParts.push(wrapMeta(iv, x));
                } else {
                  mayRangeErr = true;
                }
              }
            } else if (x.kind === D.V.OPAQUE && !(x.typeNames && x.typeNames.size > 1) &&
                (x.typeName === 'Symbol' || x.typeName === 'BigInt')) {
              mayTypeErr = true;
            } else if (x.kind === D.V.OPAQUE && !(x.typeNames && x.typeNames.size > 1) &&
                x.typeName === 'Boolean') {
              validParts.push(wrapMeta(D.oneOf([0, 1], 'number', loc, x.labels), x));
            } else {
              mayRangeErr = true;
              validParts.push(wrapMeta(D.interval(0, 4294967295, loc, x.labels, true), x));
            }
          }
          if (validParts.length === 0) {
            const errType = (mayTypeErr && !mayRangeErr) ? 'TypeError' : 'RangeError';
            if (!useWeak && variants.length === 1) {
              return markDefiniteThrow(ctx, newState, D.opaque([], errType, loc), loc);
            }
            newState = markMayThrow(newState);
            continue;
          }
          if (mayRangeErr || mayTypeErr) newState = markMayThrow(newState);
          effVal = validParts.length === 1 ? validParts[0] : D.joinMany(validParts, ctx ? ctx.typeDB : null);
        }
        const oldVal = (cell && cell.fields) ? cell.fields[propName] : undefined;
        const writeVal = (useWeak && oldVal !== undefined) ? D.join(oldVal, effVal) : effVal;
        if (defineOwnOnly && cell && ((cell.getters && hasOwn(cell.getters, propName)) ||
            (cell.setters && hasOwn(cell.setters, propName)))) {
          let cleaned = cell;
          if (cleaned.getters && hasOwn(cleaned.getters, propName)) {
            cleaned = D.cellDeleteMap(cleaned, 'getters', propName);
          }
          if (cleaned.setters && hasOwn(cleaned.setters, propName)) {
            cleaned = D.cellDeleteMap(cleaned, 'setters', propName);
          }
          newState = replaceHeapCell(newState, variant.objId, cleaned, useWeak);
        }
        if (typeof variant.objId === 'string' && variant.objId.startsWith('builtin:')) {
          recordProtoPollutionWrite(ctx, variant.objId, variant, propName, null, effVal, loc);
        }
        newState = writeHeapField(newState, variant.objId, propName, writeVal);
        // Propagate numeric index writes on a TypedArray into its backing
        // ArrayBuffer cell (`meta.any` + `meta.writer`) so aliased views and
        // `TextDecoder.decode(buf)` observe the written bytes.
        if (cell && cell.kind === 'TypedArray' && /^\d+$/.test(propName) &&
            cell.fields && cell.fields.buffer && cell.fields.buffer.kind === D.V.OBJECT && cell.fields.buffer.objId) {
          const bc = D.overlayGet(newState.heap, cell.fields.buffer.objId);
          if (bc && bc.kind === 'ArrayBuffer') {
            const bPrevAny = D.cellMeta(bc, 'any');
            const bNextAny = bPrevAny ? D.join(bPrevAny, effVal) : effVal;
            const wVal = D.concrete(variant.objId, 'string', loc);
            const bPrevW = D.cellMeta(bc, 'writer');
            const bNextW = bPrevW ? D.join(bPrevW, wVal) : wVal;
            newState = replaceHeapCell(newState, cell.fields.buffer.objId, D.cellPatchMaps(bc, {
              meta: { any: bNextAny, writer: bNextW },
            }), true);
          }
        }
        // Maintain `.length` (and invalidate any cached split-source metadata)
        // when writing an integer index or `length` to an Array cell.
        if (cell && (cell.kind === 'Array' || variant.typeName === 'Array')) {
          if (D.cellMeta(cell, 'splitSource') || D.cellMeta(cell, 'splitSep')) {
            const curCell = D.overlayGet(newState.heap, variant.objId);
            if (curCell) {
              newState = replaceHeapCell(newState, variant.objId, D.cellDeleteMeta(curCell, 'splitSource', 'splitSep'), false);
            }
          }
          // `arr.length = n` truncates: elements at index >= n cease to
          // exist. Unknown `n` (or a weak update) makes every affected
          // element "maybe gone" rather than leaving it definitely there.
          if (propName === 'length') {
            const curCell = D.overlayGet(newState.heap, variant.objId);
            const nv = unwrapPromiseValue(effVal);
            const exactN = (nv && nv.kind === D.V.CONCRETE && typeof nv.value === 'number' &&
              Number.isInteger(nv.value) && nv.value >= 0) ? nv.value : null;
            const oldLenV = cell.fields && cell.fields.length;
            const oldExactLen = (oldLenV && oldLenV.kind === D.V.CONCRETE && typeof oldLenV.value === 'number' &&
              Number.isInteger(oldLenV.value) && oldLenV.value >= 0) ? oldLenV.value : null;
            let nextArrCell = curCell;
            if (nextArrCell && nextArrCell.fields) {
              let nf = null;
              for (const k in nextArrCell.fields) {
                const n = Number(k);
                if (!Number.isInteger(n) || n < 0 || String(n) !== k) continue;
                if (exactN !== null && n < exactN) continue;
                if (!nf) nf = Object.assign(Object.create(null), nextArrCell.fields);
                if (exactN !== null && !useWeak) delete nf[k];
                else nf[k] = D.join(nextArrCell.fields[k], D.concrete(undefined, undefined, loc));
              }
              if (nf) {
                nextArrCell = Object.freeze(Object.assign({}, nextArrCell, {
                  fields: Object.freeze(nf),
                }));
              }
            }
            if (nextArrCell) {
              if (exactN === null || oldExactLen === null || exactN < oldExactLen) {
                nextArrCell = D.cellWithMeta(nextArrCell, 'lengthShrunk', D.concrete(true, 'boolean', loc));
                noteArrayLengthShrunk(ctx);
              }
              if (exactN === null || oldExactLen === null || exactN > oldExactLen) {
                nextArrCell = D.cellWithMeta(nextArrCell, 'hasHoles', D.concrete(true, 'boolean', loc));
              }
              if (nextArrCell !== curCell) {
                newState = replaceHeapCell(newState, variant.objId, nextArrCell, false);
              }
            }
          }
          const idx = Number(propName);
          if (Number.isInteger(idx) && idx >= 0 && String(idx) === propName) {
            const oldLen = cell.fields && cell.fields.length;
            const denseAtIdx = idx === 0 || !!(oldLen && (
              (oldLen.kind === D.V.CONCRETE && typeof oldLen.value === 'number' && idx <= oldLen.value) ||
              (oldLen.kind === D.V.INTERVAL && typeof oldLen.lo === 'number' && idx <= oldLen.lo)
            ));
            if (!denseAtIdx) {
              const curCell = D.overlayGet(newState.heap, variant.objId);
              if (curCell && !D.cellMeta(curCell, 'hasHoles')) {
                newState = replaceHeapCell(newState, variant.objId, D.cellWithMeta(curCell, 'hasHoles', D.concrete(true, 'boolean', loc)), false);
              }
            }
            if (oldLen && oldLen.kind === D.V.CONCRETE && typeof oldLen.value === 'number' &&
                idx + 1 > oldLen.value) {
              const nextLen = D.concrete(idx + 1, 'number', loc);
              newState = writeHeapField(newState, variant.objId, 'length',
                useWeak ? D.join(oldLen, nextLen) : nextLen);
            }
          }
        }
        // Maintain URL component consistency and mark `meta.urlMutated` on writes
        // to `.href` or any URL component so downstream reads (`u.pathname`, etc.)
        // observe mutations and `refineUrlObjectSafeProtocol` does not back-propagate
        // a post-mutation protocol check onto the pre-mutation constructor input.
        if (cell && (cell.kind === 'URL' || variant.typeName === 'URL') &&
            propName !== 'searchParams') {
          const curUrlCell = D.overlayGet(newState.heap, variant.objId);
          if (curUrlCell && curUrlCell.fields) {
            const nf = Object.assign(Object.create(null), curUrlCell.fields);
            const vLabels = (val && val.labels) || D.EMPTY_LABELS;
            const vIds = (val && val.assumptionIds) ? val.assumptionIds.slice() : [];
            if (propName === 'href') {
              const URL_COMPONENTS = [
                'origin', 'protocol', 'host', 'hostname', 'pathname',
                'search', 'hash', 'port', 'username', 'password',
              ];
              if (val && val.kind === D.V.CONCRETE && typeof val.value === 'string' &&
                  typeof URL === 'function' && typeof URL.canParse === 'function' && URL.canParse(val.value)) {
                const pu = new URL(val.value);
                for (let ui = 0; ui < URL_COMPONENTS.length; ui++) {
                  const ck = URL_COMPONENTS[ui];
                  let cv = D.concrete(pu[ck], 'string', loc, vLabels);
                  if (vIds.length > 0) cv = D.withAssumptionIds(cv, vIds);
                  nf[ck] = (useWeak && nf[ck] !== undefined) ? D.join(nf[ck], cv) : cv;
                }
              } else {
                const vf = val ? formulaForValue(ctx, val, loc) : null;
                for (let ui = 0; ui < URL_COMPONENTS.length; ui++) {
                  const ck = URL_COMPONENTS[ui];
                  let comp = D.opaque(vIds, 'String', loc, vLabels);
                  if (vf && vf.stringResult) {
                    if (ck === 'protocol') comp = D.withFormula(comp, SMT.mkApp('js.urlProtocol', [vf], { stringResult: true }));
                    else if (ck === 'origin') comp = D.withFormula(comp, SMT.mkApp('js.urlOrigin', [vf], { stringResult: true }));
                    else if (ck === 'hostname') comp = D.withFormula(comp, SMT.mkApp('js.urlHostname', [vf], { stringResult: true }));
                    else if (ck === 'host') comp = D.withFormula(comp, SMT.mkApp('js.urlHost', [vf], { stringResult: true }));
                  }
                  nf[ck] = (useWeak && nf[ck] !== undefined) ? D.join(nf[ck], comp) : comp;
                }
              }
              if (nf.searchParams && nf.searchParams.kind === D.V.OBJECT && nf.searchParams.objId) {
                newState = writeHeapMeta(newState, nf.searchParams.objId, 'tainted', D.concrete(true, 'boolean', loc));
                newState = writeHeapField(newState, nf.searchParams.objId, 'size', D.interval(0, Infinity, loc, undefined, true));
                if (vLabels.size > 0) {
                  let spRef = D.withLabels(nf.searchParams, mergeLabelSets(nf.searchParams.labels, vLabels));
                  if (vIds.length > 0) spRef = D.withAssumptionIds(spRef, vIds);
                  nf.searchParams = spRef;
                }
              }
            } else {
              const prevHref = nf.href || D.opaque([], 'String', loc);
              const mergedLabels = mergeLabelSets(prevHref.labels, vLabels);
              const mergedIds = (prevHref.assumptionIds || []).concat(vIds);
              const SAFE_URL_SETTERS = new Set(['pathname', 'search', 'hash', 'username', 'password']);
              if (!useWeak && SAFE_URL_SETTERS.has(propName) &&
                  prevHref.kind === D.V.CONCRETE && typeof prevHref.value === 'string' &&
                  val && val.kind === D.V.CONCRETE &&
                  (typeof val.value === 'string' || typeof val.value === 'number' || typeof val.value === 'boolean') &&
                  typeof URL === 'function' && typeof URL.canParse === 'function' && URL.canParse(prevHref.value)) {
                const URL_COMPONENTS = [
                  'href', 'origin', 'protocol', 'host', 'hostname', 'pathname',
                  'search', 'hash', 'port', 'username', 'password',
                ];
                const pu = new URL(prevHref.value);
                pu[propName] = String(val.value);
                for (let ui = 0; ui < URL_COMPONENTS.length; ui++) {
                  const ck = URL_COMPONENTS[ui];
                  let cv = D.concrete(pu[ck], 'string', loc, mergedLabels);
                  if (mergedIds.length > 0) cv = D.withAssumptionIds(cv, mergedIds);
                  nf[ck] = cv;
                }
              } else {
                let nextHref = D.opaque(mergedIds, 'String', loc, mergedLabels);
                const SAFE_URL_PROTOCOLS = new Set(['http:', 'https:', 'ws:', 'wss:', 'ftp:']);
                const origVal = nf.origin;
                const protoVal = nf.protocol;
                const prevFacts = TF.factsOfValue(prevHref);
                const origConcreteSafe = !!(origVal && origVal.kind === D.V.CONCRETE &&
                  typeof origVal.value === 'string' && (!origVal.labels || origVal.labels.size === 0) &&
                  TF.urlRun('0', origVal.value + '/') === 'O');
                const protoConcreteSafe = !!(protoVal && protoVal.kind === D.V.CONCRETE &&
                  typeof protoVal.value === 'string' && SAFE_URL_PROTOCOLS.has(protoVal.value.toLowerCase()));
                if (propName === 'pathname' || propName === 'search' || propName === 'hash') {
                  if (origConcreteSafe) {
                    if (mergedLabels.size > 0) {
                      nextHref = D.withSanitizedFor(nextHref, TF.factsFromUrlPrefixStates(new Set(['O']), true));
                    }
                    nextHref = Object.freeze(Object.assign({}, nextHref, {
                      strPattern: Object.freeze({ prefix: origVal.value + '/', suffix: '' }),
                    }));
                  } else if (mergedLabels.size > 0) {
                    if (prevFacts && prevFacts.has(TF.U_PREFIX + 'O')) {
                      nextHref = D.withSanitizedFor(nextHref, TF.factsFromUrlPrefixStates(new Set(['O']), prevFacts.has(TF.U_ASCII)));
                    } else if (prevFacts && prevFacts.has(TF.U_PREFIX + 'S')) {
                      nextHref = D.withSanitizedFor(nextHref, TF.factsFromUrlPrefixStates(new Set(['S']), prevFacts.has(TF.U_ASCII)));
                    } else if (protoConcreteSafe) {
                      const st = (origVal && (!origVal.labels || origVal.labels.size === 0)) ? 'O' : 'S';
                      nextHref = D.withSanitizedFor(nextHref, TF.factsFromUrlPrefixStates(new Set([st]), true));
                    }
                  }
                } else if (propName === 'host' || propName === 'hostname' || propName === 'port' ||
                           propName === 'username' || propName === 'password') {
                  if (mergedLabels.size > 0 && (protoConcreteSafe ||
                      (prevFacts && (prevFacts.has(TF.U_PREFIX + 'O') || prevFacts.has(TF.U_PREFIX + 'S'))))) {
                    nextHref = D.withSanitizedFor(nextHref, TF.factsFromUrlPrefixStates(new Set(['S']), true));
                  }
                }
                nf.href = nextHref;
                if (propName === 'protocol' || propName === 'host' || propName === 'hostname' || propName === 'port') {
                  nf.origin = D.opaque(mergedIds, 'String', loc, mergedLabels);
                  if (propName === 'host') {
                    nf.hostname = D.opaque(mergedIds, 'String', loc, mergedLabels);
                    nf.port = D.opaque(mergedIds, 'String', loc, mergedLabels);
                  } else if (propName === 'hostname' || propName === 'port') {
                    nf.host = D.opaque(mergedIds, 'String', loc, mergedLabels);
                  }
                }
              }
              if (propName === 'search' && nf.searchParams &&
                  nf.searchParams.kind === D.V.OBJECT && nf.searchParams.objId) {
                newState = writeHeapMeta(newState, nf.searchParams.objId, 'tainted', D.concrete(true, 'boolean', loc));
                newState = writeHeapField(newState, nf.searchParams.objId, 'size', D.interval(0, Infinity, loc, undefined, true));
                if (vLabels.size > 0) {
                  let spRef = D.withLabels(nf.searchParams, mergeLabelSets(nf.searchParams.labels, vLabels));
                  if (vIds.length > 0) spRef = D.withAssumptionIds(spRef, vIds);
                  nf.searchParams = spRef;
                }
              }
            }
            newState = replaceHeapCell(newState, variant.objId, D.cellPatchMaps(curUrlCell, {
              fields: nf,
              meta: { urlMutated: D.concrete(true, 'boolean', loc) },
            }), useWeak);
          }
        }
      } else if (variant && (variant.kind === D.V.CLOSURE || variant.boundCall) && variant.fnCell) {
        const cell = D.overlayGet(newState.heap, variant.fnCell);
        if (!defineOwnOnly && propName === '__proto__' && inheritsObjectPrototype(newState.heap, cell)) {
          if (cell && (cell.frozen || cell.nonExtensible)) {
            newState = markMayThrow(newState);
            continue;
          }
          const pvRaw = unwrapPromiseValue(val);
          const protoSet = new Set();
          let protoUnknown = false;
          let protoUnbounded = false;
          let protoOpaque = null;
          let protoMayHaveAccessors = false;
          for (const pv of D.disjunctVariants(pvRaw)) {
            if (pv && pv.kind === D.V.CONCRETE && pv.value === null) {
              protoSet.add(null);
            } else if (pv && pv.kind === D.V.OBJECT && pv.objId) {
              protoSet.add(pv.objId);
            } else if (pv && (pv.kind === D.V.TOP || pv.kind === D.V.OPAQUE || pv.kind === D.V.CLOSURE || pv.kind === D.V.BOUND_METHOD)) {
              if (pv.kind === D.V.OPAQUE && pv.typeName && [...D.allTypeNames(pv)].every(tn => PRIMITIVE_OPAQUE_TYPES.has(tn))) {
                continue;
              }
              protoUnknown = true;
              if (pv.kind === D.V.TOP) protoUnbounded = true;
              else if (!protoUnbounded) protoOpaque = protoOpaque ? D.join(protoOpaque, pv, ctx.typeDB) : pv;
              if (!(pv.kind === D.V.OPAQUE &&
                  (pv.jsonDecoded || pv.typeName === 'Date' || pv.typeName === 'RegExp'))) {
                protoMayHaveAccessors = true;
              }
            }
          }
          if (protoSet.size > 0 || protoUnknown) {
            let fnBaseCell = cell;
            if (!fnBaseCell) {
              fnBaseCell = Object.freeze({
                kind: 'object',
                fields: Object.freeze(Object.create(null)),
                typeName: 'Function',
                origin: loc,
                proto: closureDefaultProtoId(ctx, variant),
              });
              if (useWeak) newState = replaceHeapCell(newState, variant.fnCell, fnBaseCell, false);
            }
            const nextObj = Object.assign({}, fnBaseCell);
            D.applyProtoSet(nextObj, protoSet, protoUnknown, protoMayHaveAccessors);
            if (protoUnknown && !protoUnbounded && protoOpaque && protoOpaque.kind !== D.V.BOTTOM) {
              const nm = Object.assign(Object.create(null), nextObj.meta || null);
              nm.protoOpaque = protoOpaque;
              nextObj.meta = Object.freeze(nm);
            } else if (nextObj.meta && hasOwn(nextObj.meta, 'protoOpaque')) {
              const nm = Object.assign(Object.create(null), nextObj.meta);
              delete nm.protoOpaque;
              if (Object.keys(nm).length > 0) nextObj.meta = Object.freeze(nm);
              else delete nextObj.meta;
            }
            newState = replaceHeapCell(newState, variant.fnCell, Object.freeze(nextObj), useWeak);
          }
          continue;
        }
        if (cell) {
          const isExistingOwn = !!(cell.fields && hasOwn(cell.fields, propName));
          if (cell.frozen ||
              (cell.nonWritable && cell.nonWritable.has(propName)) ||
              (cell.nonExtensible && !isExistingOwn)) {
            newState = markMayThrow(newState);
            continue;
          }
        }
        const oldVal = (cell && cell.fields) ? cell.fields[propName] : undefined;
        const writeVal = (useWeak && oldVal !== undefined) ? D.join(oldVal, val) : val;
        newState = writeHeapField(newState, variant.fnCell, propName, writeVal);
      } else if (variant && variant.kind === D.V.BOUND_METHOD) {
        if (ctx) ctx._builtinProtoTouched = true;
        const bKey = boundMethodCellKey(variant);
        const cell = D.overlayGet(newState.heap, bKey);
        const oldVal = (cell && cell.fields) ? cell.fields[propName] : undefined;
        const writeVal = (useWeak && oldVal !== undefined) ? D.join(oldVal, val) : val;
        newState = writeHeapField(newState, bKey, propName, writeVal);
        if (propKind !== 'symbol') {
          newState = recordOpaqueWriteSummary(ctx, newState, 'dom:__untracked_writes__', 'Function',
            D.concrete(propName, 'string', loc), val, loc);
        }
      } else if (variant && variant.kind === D.V.OPAQUE) {
        if (!variant.domCell && variant.typeName && PRIMITIVE_OPAQUE_TYPES.has(variant.typeName) &&
            !builtinProtoHasUnknown(newState, variant.typeName)) {
          newState = markMayThrow(newState);
          continue;
        }
        let globalBuiltinCell = null;
        if (ctx && variant.typeName && variant.typeName.startsWith('Global')) {
          ctx._builtinProtoTouched = true;
          const tdG = dbType(ctx.typeDB, variant.typeName);
          if (tdG && typeof tdG.builtinName === 'string') {
            globalBuiltinCell = 'dom:global:' + tdG.builtinName;
          }
        }
        if (ctx && !variant.domCell &&
            (variant.jsonDecoded || variant.jsonOrProto || !variant.typeName ||
             variant.typeName === 'Object' || variant.typeName === 'Array' || variant.typeName === 'Function')) {
          const mayBeArrTarget = !variant.notArray && (!variant.typeName || variant.typeName === 'Array');
          const arrProtoChanged = propName === '__proto__' && propKind !== 'symbol' && mayBeArrTarget &&
            !D.disjunctVariants(val).every(vv =>
              !vv || vv.kind === D.V.BOTTOM ||
              (vv.kind === D.V.CONCRETE && (vv.value === null || (typeof vv.value !== 'object' && typeof vv.value !== 'function'))) ||
              (vv.kind === D.V.OBJECT && vv.objId === 'builtin:Array.prototype'));
          const isSymWrite = propKind === 'symbol' &&
            !(propName === 'toStringTag' && val && val.kind === D.V.CONCRETE && val.value === undefined);
          const isToStringTagSymWrite = isSymWrite && (propName === 'any' || propName === 'toStringTag');
          const protoCustomWrite = propName === '__proto__' && propKind !== 'symbol' &&
            valueCanIntroduceCustomProto(newState, val);
          if (protoCustomWrite || isSymWrite) {
            if (!ctx._opaqueMetaMutated && ctx.profiler) {
              profilerRecordPrecisionEvent(ctx.profiler, 'opaqueMetaMutated', loc, variant, propName, propKind === 'symbol' ? 'symbol-write' : 'proto-write');
            }
            ctx._opaqueMetaMutated = true;
          }
          if (isToStringTagSymWrite || protoCustomWrite) {
            if (!ctx._opaqueToStringTagMutated && ctx.profiler) {
              profilerRecordPrecisionEvent(ctx.profiler, 'opaqueToStringTagMutated', loc, variant, propName, propKind === 'symbol' ? 'symbol-write' : 'proto-write');
            }
            ctx._opaqueToStringTagMutated = true;
          }
          const isArrIdxProp = /^(?:0|[1-9]\d*)$/.test(propName) && Number(propName) < 4294967295;
          if (mayBeArrTarget && propKind !== 'symbol' &&
              (arrProtoChanged || (propName !== '__proto__' && !isArrIdxProp))) {
            if (!ctx._opaqueArrayNonIdxMutated && ctx.profiler) {
              profilerRecordPrecisionEvent(ctx.profiler, 'opaqueArrayNonIdxMutated', loc, variant, propName, 'set-prop');
            }
            ctx._opaqueArrayNonIdxMutated = true;
          }
          const mayBeSparseArrTarget = !variant.notArray && (!variant.typeName || variant.typeName === 'Object' || variant.typeName === 'Array');
          if (mayBeSparseArrTarget && propKind !== 'symbol' && (propName === 'length' || isArrIdxProp)) {
            ctx._opaqueArraySparseMutated = true;
          }
          if (propKind !== 'symbol') {
            noteOpaquePropWrite(ctx, newState, val, loc, variant, propName);
          }
        }
        const writeDomCell = variant.domCell || globalBuiltinCell;
        if (!writeDomCell && variant.typeName === 'Function' && propKind !== 'symbol') {
          newState = recordOpaqueWriteSummary(ctx, newState, 'dom:__untracked_writes__', 'Function',
            D.concrete(propName, 'string', loc), val, loc);
        }
        if (writeDomCell) {
          const cell = D.overlayGet(newState.heap, writeDomCell);
          const oldVal = (cell && cell.fields) ? cell.fields[propName] : undefined;
          const writeVal = (useWeak && oldVal !== undefined) ? D.join(oldVal, val) : val;
          newState = writeHeapField(newState, writeDomCell, propName, writeVal);
          if (cell && cell.meta && val && val.kind !== D.V.BOTTOM) {
            for (const mk in cell.meta) {
              if (!mk.startsWith('sk:')) continue;
              const pat = ctx._singletonKeyPatterns ? ctx._singletonKeyPatterns.get(mk.slice(3)) : null;
              if (!pat || strPatternMatches(pat, propName)) {
                newState = writeHeapMeta(newState, writeDomCell, mk, D.join(cell.meta[mk], val));
              }
            }
          }
          if (variant.typeName === 'DOMStringMap') {
            newState = domCellSyncDatasetWrite(newState, writeDomCell, propName, val, useWeak, ctx.typeDB);
          }
          // HTML5 text-node serialization (`el.textContent = s; return el.innerHTML`):
          // escapes `&`, `<`, `>` ONLY on normal elements — does NOT escape `"` or `'`,
          // and does NOT escape AT ALL on raw-text / script-data elements (`style`,
          // `script`, `xmp`, `iframe`, `noembed`, `noframes`, `plaintext`, `noscript`).
          if ((propName === 'textContent' || propName === 'innerText') && val && val.kind !== D.V.BOTTOM) {
            let isRawTextElem = !!(
              (variant.typeName && RAW_TEXT_DOM_TYPES.has(variant.typeName)) ||
              (typeof variant.domCell === 'string' && variant.domCell.startsWith('cel:raw:'))
            );
            if (!isRawTextElem && typeof variant.domCell === 'string') {
              const selIdx = variant.domCell.lastIndexOf('sel:');
              if (selIdx !== -1) {
                const selTag = variant.domCell.slice(selIdx + 4).trim().toLowerCase();
                if (RAW_TEXT_TAG_NAMES.has(selTag)) isRawTextElem = true;
              }
            }
            let htmlEscVal = null;
            if (isRawTextElem) {
              htmlEscVal = val;
            } else {
              const vLabels = val.labels || D.EMPTY_LABELS;
              const vChain = val.assumptionIds ? val.assumptionIds.slice() : [];
              if (val.kind === D.V.CONCRETE && typeof val.value === 'string') {
                const escStr = val.value.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
                htmlEscVal = D.concrete(escStr, 'string', loc, vLabels);
                if (vChain.length > 0) htmlEscVal = D.withAssumptionIds(htmlEscVal, vChain);
              } else {
                htmlEscVal = D.opaque(vChain, 'String', loc, vLabels);
                const vf = formulaForValue(ctx, val, loc);
                if (vf && vf.expr && vf.stringResult) {
                  let ef = SMT.mkReplaceAll(vf, SMT.mkConst('&'), SMT.mkConst('&amp;'));
                  if (ef && !ef.incompatible) ef = SMT.mkReplaceAll(ef, SMT.mkConst('<'), SMT.mkConst('&lt;'));
                  if (ef && !ef.incompatible) ef = SMT.mkReplaceAll(ef, SMT.mkConst('>'), SMT.mkConst('&gt;'));
                  if (ef && !ef.incompatible) htmlEscVal = D.withFormula(htmlEscVal, ef);
                }
              }
              if (vLabels.size > 0) {
                htmlEscVal = D.withSanitizedFor(htmlEscVal, TF.textSerializationFacts(TF.factsOfValue(val)));
              }
            }
            const oldIh = (cell && cell.fields) ? cell.fields.innerHTML : undefined;
            const nextIh = (useWeak && oldIh !== undefined) ? D.join(oldIh, htmlEscVal) : htmlEscVal;
            newState = writeHeapField(newState, variant.domCell, 'innerHTML', nextIh);
          }
        } else if (!registeredOnHandler) {
          const he = ctx.assumptions.raise(
            REASONS.HEAP_ESCAPE,
            'property write on opaque object — mutation not tracked',
            loc,
            { affects: propName, chain: variant.assumptionIds }
          );
          // Tainted data stored on an object of unknown origin (not a
          // platform type the TypeDB describes) has left the analysed code.
          if (!variant.typeName || !dbType(ctx.typeDB, variant.typeName)) {
            recordTaintEscape(ctx, newState, loc, {
              value: val, role: 'property', argIndex: null,
              callee: (variant.globalName || '<expr>') + '.' + propName,
              reason: REASONS.HEAP_ESCAPE, assumptionId: he.id,
            });
          }
        }
      }
    }
    return newState;
  }

  async function applySetProp(ctx, state, instr) {
    const loc = instrLoc(ctx, instr);
    const obj = D.getReg(state, instr.object);
    const val = D.getReg(state, instr.value);
    const nullThrow = receiverNullishThrowKind(obj);
    if (nullThrow === 'definite') {
      return markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
    }
    if (nullThrow === 'may') state = markMayThrow(state);
    if (!instr.propKind) {
      for (const ov of D.disjunctVariants(obj)) globalVarAliasGap(ctx, ov, instr.propName, loc, true);
    }
    return await writePropCore(ctx, state, obj, instr.propName, val, loc, false, instr.propKind, undefined, !!instr.isDefineField);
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


  function keyDisjointFromPattern(key, readPat, cwPat) {
    if (!cwPat) return false;
    if (readPat && !strPatternsCouldOverlap(cwPat, readPat)) return true;
    // A purely numeric key (`Interval`, `Opaque('Number')`, numeric `OneOf` or
    // `Concrete(number)`) stringifies only to characters in `[0-9.+-eEInfinityNaN]`,
    // so it can never match a write pattern whose fixed prefix/suffix contains
    // a non-numeric character (such as a jQuery expando `"jQuery..."`).
    if (key && (key.kind === D.V.INTERVAL ||
        (key.kind === D.V.OPAQUE && key.typeName === 'Number') ||
        (key.kind === D.V.CONCRETE && typeof key.value === 'number') ||
        (key.kind === D.V.ONE_OF && key.typeName === 'number'))) {
      if ((cwPat.prefix && /[^0-9.+\-eEInfinityNaN]/.test(cwPat.prefix)) ||
          (cwPat.suffix && /[^0-9.+\-eEInfinityNaN]/.test(cwPat.suffix))) {
        return true;
      }
    }
    return false;
  }

  function readOpaqueWriteSummary(ctx, state, summaryCellId, objTypeName, key, readPat) {
    if (!state.heap) return null;
    const scell = D.overlayGet(state.heap, summaryCellId);
    if (!scell || !scell.fields) return null;
    let acc = null;
    for (const ut in scell.fields) {
      if (ut === '*' || !objTypeName || ut === objTypeName ||
          D.typeChainIncludes(ctx.typeDB, objTypeName, ut) ||
          D.typeChainIncludes(ctx.typeDB, ut, objTypeName)) {
        const cwKey = D.cellMeta(scell, 'key:' + ut);
        const cwPat = cwKey ? strPatternOfKey(cwKey) : null;
        if (keyDisjointFromPattern(key, readPat, cwPat)) continue;
        const uv = scell.fields[ut];
        if (uv && uv.kind !== D.V.BOTTOM) {
          acc = acc ? D.join(acc, uv, ctx.typeDB) : uv;
        }
      }
    }
    return acc;
  }

  function recordOpaqueWriteSummary(ctx, state, summaryCellId, writeTypeKey, key, val, loc) {
    const scell = D.overlayGet(state.heap, summaryCellId);
    const prevUv = scell && scell.fields ? scell.fields[writeTypeKey] : null;
    const nextUv = prevUv ? D.join(prevUv, val, ctx.typeDB) : val;
    markEscapedObjIds(ctx, val);
    let cur = writeHeapField(state, summaryCellId, writeTypeKey, nextUv);
    const keyMetaVal = D.coercePropertyKeyForMeta(key, loc, ctx ? ctx.typeDB : null);
    const prevKey = scell ? D.cellMeta(scell, 'key:' + writeTypeKey) : null;
    const nextKey = prevUv
      ? (prevKey ? D.join(prevKey, keyMetaVal, ctx ? ctx.typeDB : null) : D.opaque([], 'String', loc))
      : keyMetaVal;
    cur = writeHeapMeta(cur, summaryCellId, 'key:' + writeTypeKey, nextKey);
    return cur;
  }

  // True iff `val` could introduce a non-plain-JSON `[[Prototype]]` when assigned
  // to `__proto__` (ECMA-262 Annex B §B.2.2.1.2 ignores primitives, and `null`,
  // plain `{}`/`[]` inheriting standard prototypes, or `jsonDecoded` objects
  // can never introduce custom constructor prototypes like Date/RegExp/Buffer).
  function valueCanIntroduceCustomProto(state, val, _seenOids, forToStringTag) {
    if (!val || val.kind === D.V.BOTTOM) return false;
    const seen = _seenOids || new Set();
    const vs = D.disjunctVariants(val);
    for (let i = 0; i < vs.length; i++) {
      const v = vs[i];
      if (!v || v.kind === D.V.BOTTOM) continue;
      if (v.kind === D.V.CONCRETE) {
        if (v.value !== null && (typeof v.value === 'object' || typeof v.value === 'function')) return true;
        continue;
      }
      if (v.kind === D.V.ONE_OF) {
        if (Array.isArray(v.values) && v.values.some(x => x !== null && (typeof x === 'object' || typeof x === 'function'))) return true;
        continue;
      }
      if (v.kind === D.V.INTERVAL || v.kind === D.V.STR_PATTERN) continue;
      if (v.kind === D.V.OPAQUE) {
        if (v.jsonDecoded || v.jsonOrProto) continue;
        const tns = (v.typeName || (v.typeNames && v.typeNames.size > 0)) ? D.allTypeNames(v) : null;
        if (tns && tns.size > 0) {
          let allSafe = true;
          for (const tn of tns) {
            if (tn === 'String' || tn === 'Number' || tn === 'Boolean' ||
                tn === 'Symbol' || tn === 'BigInt' || tn === 'Function' ||
                tn === 'GlobalObjectCtor' || tn === 'GlobalArrayCtor' ||
                tn === 'GlobalFunctionCtor' || tn === 'GlobalStringCtor' ||
                tn === 'GlobalNumber' || tn === 'GlobalBoolean') continue;
            allSafe = false;
            break;
          }
          if (allSafe) continue;
        }
        return true;
      }
      if (v.kind === D.V.BOUND_METHOD || v.boundCall) continue;
      if (v.kind === D.V.OBJECT && v.objId) {
        if (v.objId === 'builtin:Object.prototype' || v.objId === 'builtin:Array.prototype' ||
            v.objId === 'builtin:Function.prototype' || v.objId === 'builtin:String.prototype' ||
            v.objId === 'builtin:Number.prototype' || v.objId === 'builtin:Boolean.prototype') continue;
        if (seen.has(v.objId)) continue;
        seen.add(v.objId);
        const c = state && state.heap ? D.overlayGet(state.heap, v.objId) : null;
        if (c && (c.kind === 'Object' || c.kind === 'object' || c.kind === 'Array' ||
            c.kind === 'String' || c.kind === 'Number' || c.kind === 'Boolean') &&
            !c.classChain) {
          const cMetaClean = forToStringTag
            ? (!D.cellMeta(c, 'anySymbol') &&
               !(c.symbols && (hasOwn(c.symbols, 'toStringTag') || hasOwn(c.symbols, 'any'))) &&
               !(c.symbolGetters && (hasOwn(c.symbolGetters, 'toStringTag') || hasOwn(c.symbolGetters, 'any'))))
            : (!(c.getters && Object.keys(c.getters).length > 0) &&
               !(c.setters && Object.keys(c.setters).length > 0) &&
               !(c.symbolGetters && Object.keys(c.symbolGetters).length > 0) &&
               !(c.symbolSetters && Object.keys(c.symbolSetters).length > 0) &&
               !(c.symbols && Object.keys(c.symbols).length > 0) && !D.cellMeta(c, 'anySymbol'));
          if (cMetaClean) {
            const po = D.cellMeta(c, 'protoOpaque');
            const protoOpaqueOk = c.protoUnknown
              ? !!(po && po.kind !== D.V.BOTTOM && !valueCanIntroduceCustomProto(state, po, seen, forToStringTag))
              : !(po && po.kind !== D.V.BOTTOM && valueCanIntroduceCustomProto(state, po, seen, forToStringTag));
            if (protoOpaqueOk) {
              const ps = D.cellProtos(c);
              let allProtosSafe = true;
              for (let pi = 0; pi < ps.length; pi++) {
                const p = ps[pi];
                if (p === null || p === 'builtin:Object.prototype' || p === 'builtin:Array.prototype' ||
                    p === 'builtin:Function.prototype' || p === 'builtin:String.prototype' ||
                    p === 'builtin:Number.prototype' || p === 'builtin:Boolean.prototype') continue;
                if (typeof p !== 'string' || valueCanIntroduceCustomProto(state, D.objectRef(p, null, null), seen, forToStringTag)) {
                  allProtosSafe = false;
                  break;
                }
              }
              if (allProtosSafe) continue;
            }
          }
        }
        return true;
      }
      return true;
    }
    return false;
  }

  function valueStaysInJsonClosure(state, val, allowProtoFn, _seenOids) {
    if (!val || val.kind === D.V.BOTTOM) return true;
    const seen = _seenOids || new Set();
    const vs = D.disjunctVariants(val);
    for (let i = 0; i < vs.length; i++) {
      const vv = vs[i];
      if (!vv || vv.kind === D.V.BOTTOM) continue;
      if (vv.kind === D.V.CONCRETE) {
        if (vv.value !== null && (typeof vv.value === 'object' || typeof vv.value === 'function' ||
            typeof vv.value === 'symbol' || typeof vv.value === 'bigint')) return false;
        continue;
      }
      if (vv.kind === D.V.ONE_OF) {
        if (!Array.isArray(vv.values) || !vv.values.every(x =>
            x === null || (typeof x !== 'object' && typeof x !== 'function' &&
            typeof x !== 'symbol' && typeof x !== 'bigint'))) return false;
        continue;
      }
      if (vv.kind === D.V.INTERVAL || vv.kind === D.V.STR_PATTERN) continue;
      if (allowProtoFn && (vv.kind === D.V.BOUND_METHOD || vv.boundCall)) continue;
      if (vv.kind === D.V.OPAQUE) {
        if (vv.jsonDecoded) continue;
        if (allowProtoFn && vv.jsonOrProto) continue;
        const tns = (vv.typeName || (vv.typeNames && vv.typeNames.size > 0)) ? D.allTypeNames(vv) : null;
        if (tns && tns.size > 0) {
          let allOk = true;
          for (const tn of tns) {
            if (tn === 'String' || tn === 'Number' || tn === 'Boolean') continue;
            if (allowProtoFn && (tn === 'Function' ||
                tn === 'GlobalObjectCtor' || tn === 'GlobalArrayCtor' ||
                tn === 'GlobalFunctionCtor' || tn === 'GlobalStringCtor' ||
                tn === 'GlobalNumber' || tn === 'GlobalBoolean')) continue;
            allOk = false;
            break;
          }
          if (allOk) continue;
        }
        return false;
      }
      if (vv.kind === D.V.OBJECT && vv.objId) {
        if (vv.objId === 'builtin:Object.prototype' || vv.objId === 'builtin:Array.prototype' ||
            vv.objId === 'builtin:Function.prototype' || vv.objId === 'builtin:String.prototype' ||
            vv.objId === 'builtin:Number.prototype' || vv.objId === 'builtin:Boolean.prototype') {
          if (allowProtoFn) continue;
          return false;
        }
        if (typeof vv.objId === 'string' && vv.objId.startsWith('builtin:')) return false;
        if (seen.has(vv.objId)) continue;
        seen.add(vv.objId);
        const vc = state && state.heap ? D.overlayGet(state.heap, vv.objId) : null;
        if (!vc || vc.isDomCell) return false;
        const okKind = vc.kind === 'Object' || vc.kind === 'object' || vc.kind === 'Array' ||
          (allowProtoFn && (vc.kind === 'String' || vc.kind === 'Number' || vc.kind === 'Boolean'));
        if (!okKind) return false;
        if (vc.classChain) return false;
        if (!allowProtoFn && (vc.frozen || vc.sealed || vc.nonExtensible || vc.nonWritable ||
            (vc.nonWritableFields && vc.nonWritableFields.size > 0) ||
            (vc.meta && vc.meta.hasNonWritable))) return false;
        const po = D.cellMeta(vc, 'protoOpaque');
        if (vc.protoUnknown) {
          if (!po || po.kind === D.V.BOTTOM || !valueStaysInJsonClosure(state, po, allowProtoFn, seen)) return false;
        } else if (po && po.kind !== D.V.BOTTOM && !valueStaysInJsonClosure(state, po, allowProtoFn, seen)) {
          return false;
        }
        const okTypeName = !vc.typeName || vc.typeName === 'Object' || vc.typeName === 'object' || vc.typeName === 'Array' ||
          (allowProtoFn && (vc.typeName === 'String' || vc.typeName === 'Number' || vc.typeName === 'Boolean'));
        if (!okTypeName) return false;
        if (vc.getters && Object.keys(vc.getters).length > 0) return false;
        if (vc.setters && Object.keys(vc.setters).length > 0) return false;
        if (vc.symbolGetters && Object.keys(vc.symbolGetters).length > 0) return false;
        if (vc.symbolSetters && Object.keys(vc.symbolSetters).length > 0) return false;
        if (D.cellMeta(vc, 'anySymbol')) return false;
        if (vc.symbols) {
          const sks = Object.keys(vc.symbols);
          if (sks.length > 0) {
            if (!allowProtoFn) return false;
            for (let si = 0; si < sks.length; si++) {
              const sk = sks[si];
              if (sk !== 'iterator' && sk !== 'unscopables' && sk !== 'hasInstance' && sk !== 'species') return false;
              if (!valueStaysInJsonClosure(state, vc.symbols[sk], true, seen)) return false;
            }
          }
        }
        const ps = D.cellProtoIds(vc);
        for (let pi = 0; pi < ps.length; pi++) {
          const p = ps[pi];
          if (p === null || p === 'builtin:Object.prototype' || p === 'builtin:Array.prototype') continue;
          if (allowProtoFn && (p === 'builtin:Function.prototype' || p === 'builtin:String.prototype' ||
              p === 'builtin:Number.prototype' || p === 'builtin:Boolean.prototype')) continue;
          if (typeof p !== 'string' || !valueStaysInJsonClosure(state, D.objectRef(p, null, null), allowProtoFn, seen)) {
            return false;
          }
        }
        if (D.cellMeta(vc, 'any') && !valueStaysInJsonClosure(state, D.cellMeta(vc, 'any'), allowProtoFn, seen)) return false;
        if (D.cellMeta(vc, 'computedWrite') && !valueStaysInJsonClosure(state, D.cellMeta(vc, 'computedWrite'), allowProtoFn, seen)) return false;
        if (vc.fields) {
          for (const fk in vc.fields) {
            if (!valueStaysInJsonClosure(state, vc.fields[fk], allowProtoFn, seen)) return false;
          }
        }
        continue;
      }
      return false;
    }
    return true;
  }

  function cellHasCustomProtoForMeta(state, vc, forToStringTag) {
    const po = D.cellMeta(vc, 'protoOpaque');
    if (vc.protoUnknown) {
      if (!po || po.kind === D.V.BOTTOM) {
        if (vc.protoMayHaveAccessors !== false) return true;
      } else if (valueCanIntroduceCustomProto(state, po, null, forToStringTag)) {
        return true;
      }
    } else if (po && po.kind !== D.V.BOTTOM && valueCanIntroduceCustomProto(state, po, null, forToStringTag)) {
      return true;
    }
    const ps = D.cellProtoIds(vc);
    for (let pi = 0; pi < ps.length; pi++) {
      const p = ps[pi];
      if (p === null || p === 'builtin:Object.prototype' || p === 'builtin:Array.prototype' ||
          p === 'builtin:Function.prototype' || p === 'builtin:String.prototype' ||
          p === 'builtin:Number.prototype' || p === 'builtin:Boolean.prototype') continue;
      if (typeof p !== 'string' || valueCanIntroduceCustomProto(state, D.objectRef(p, null, null), null, forToStringTag)) return true;
    }
    return false;
  }

  function cellViolatesOpaqueMeta(state, vc) {
    if (!vc) return false;
    if (vc.kind === 'Proxy' || vc.classChain) return true;
    if (vc.getters && Object.keys(vc.getters).length > 0) return true;
    if (vc.setters && Object.keys(vc.setters).length > 0) return true;
    if (vc.symbolGetters && Object.keys(vc.symbolGetters).length > 0) return true;
    if (vc.symbolSetters && Object.keys(vc.symbolSetters).length > 0) return true;
    if ((vc.symbols && Object.keys(vc.symbols).length > 0) || D.cellMeta(vc, 'anySymbol')) return true;
    if (vc.frozen || vc.sealed || vc.nonExtensible || vc.nonWritable ||
        (vc.nonWritableFields && vc.nonWritableFields.size > 0) ||
        (vc.meta && vc.meta.hasNonWritable)) return true;
    return cellHasCustomProtoForMeta(state, vc, false);
  }

  // ECMA-262 §20.1.3.6: Object.prototype.toString / direct @@toStringTag reads
  // depend only on Proxy/exotic internal slots, own/inherited @@toStringTag
  // (or an unknown symbol), and custom [[Prototype]]s — NOT on unrelated
  // concrete symbols (e.g. @@hasInstance, @@iterator) or string getters/frozen flags.
  function cellViolatesToStringTag(state, vc) {
    if (!vc) return false;
    if (vc.kind === 'Proxy' || vc.classChain) return true;
    if (vc.kind && vc.kind !== 'Object' && vc.kind !== 'object' && vc.kind !== 'Array' &&
        vc.kind !== 'Function' && vc.kind !== 'String' && vc.kind !== 'Number' && vc.kind !== 'Boolean') {
      return true;
    }
    if (D.cellMeta(vc, 'anySymbol')) return true;
    if (vc.symbols && (hasOwn(vc.symbols, 'toStringTag') || hasOwn(vc.symbols, 'any'))) return true;
    if (vc.symbolGetters && (hasOwn(vc.symbolGetters, 'toStringTag') || hasOwn(vc.symbolGetters, 'any'))) return true;
    return cellHasCustomProtoForMeta(state, vc, true);
  }

  function registerJsonEscapedObjs(ctx, state, seen, pure) {
    if (!ctx || !seen || seen.size === 0) return;
    const idSet = pure ? ctx._jsonEscapedObjIds : ctx._jsonOrProtoEscapedObjIds;
    const lastMap = pure ? ctx._jsonEscapedLastCell : ctx._jsonOrProtoEscapedLastCell;
    if (!idSet || !lastMap) return;
    for (const oid of seen) {
      if (typeof oid !== 'string' || oid.startsWith('builtin:')) continue;
      idSet.add(oid);
      if (state && state.heap) {
        const c = D.overlayGet(state.heap, oid);
        if (c) lastMap.set(oid, c);
      }
    }
  }

  function verifyJsonEscapedHeapCells(ctx, state, loc) {
    if (!ctx || !state || !state.heap) return;
    const pureSet = ctx._jsonEscapedObjIds;
    const protoSet = ctx._jsonOrProtoEscapedObjIds;
    const checkPure = !!(pureSet && pureSet.size > 0 && (!ctx._opaqueJsonPropMutated || !ctx._opaqueMetaMutated || !ctx._opaqueToStringTagMutated));
    const checkProto = !!(protoSet && protoSet.size > 0 && (!ctx._opaqueJsonOrProtoMutated || !ctx._opaqueMetaMutated || !ctx._opaqueToStringTagMutated));
    if (!checkPure && !checkProto) return;
    if (checkPure) {
      const lastMap = ctx._jsonEscapedLastCell;
      for (const oid of Array.from(pureSet)) {
        const cur = D.overlayGet(state.heap, oid);
        if (!cur || (lastMap && lastMap.get(oid) === cur)) continue;
        if (!ctx._opaqueMetaMutated && cellViolatesOpaqueMeta(state, cur)) {
          ctx._opaqueMetaMutated = true;
          if (ctx.profiler) profilerRecordPrecisionEvent(ctx.profiler, 'opaqueMetaMutated', loc, oid, null, 'json-escaped-cell');
        }
        if (!ctx._opaqueToStringTagMutated && cellViolatesToStringTag(state, cur)) {
          ctx._opaqueToStringTagMutated = true;
          if (ctx.profiler) profilerRecordPrecisionEvent(ctx.profiler, 'opaqueToStringTagMutated', loc, oid, null, 'json-escaped-cell');
        }
        if (!ctx._opaqueJsonPropMutated) {
          const newlySeen = new Set();
          if (valueStaysInJsonClosure(state, D.objectRef(oid, null, null), false, newlySeen)) {
            registerJsonEscapedObjs(ctx, state, newlySeen, true);
          } else {
            ctx._opaqueJsonPropMutated = true;
            if (ctx.profiler) profilerRecordPrecisionEvent(ctx.profiler, 'opaqueJsonPropMutated', loc, oid, null, 'json-escaped-cell');
          }
        }
        if (lastMap) lastMap.set(oid, cur);
      }
    }
    if (checkProto) {
      const lastMap = ctx._jsonOrProtoEscapedLastCell;
      for (const oid of Array.from(protoSet)) {
        const cur = D.overlayGet(state.heap, oid);
        if (!cur || (lastMap && lastMap.get(oid) === cur)) continue;
        if (!ctx._opaqueMetaMutated && cellViolatesOpaqueMeta(state, cur)) {
          ctx._opaqueMetaMutated = true;
          if (ctx.profiler) profilerRecordPrecisionEvent(ctx.profiler, 'opaqueMetaMutated', loc, oid, null, 'json-or-proto-escaped-cell');
        }
        if (!ctx._opaqueToStringTagMutated && cellViolatesToStringTag(state, cur)) {
          ctx._opaqueToStringTagMutated = true;
          if (ctx.profiler) profilerRecordPrecisionEvent(ctx.profiler, 'opaqueToStringTagMutated', loc, oid, null, 'json-or-proto-escaped-cell');
        }
        if (!ctx._opaqueJsonOrProtoMutated) {
          const newlySeen = new Set();
          if (valueStaysInJsonClosure(state, D.objectRef(oid, null, null), true, newlySeen)) {
            registerJsonEscapedObjs(ctx, state, newlySeen, false);
          } else {
            ctx._opaqueJsonOrProtoMutated = true;
            if (ctx.profiler) profilerRecordPrecisionEvent(ctx.profiler, 'opaqueJsonOrProtoMutated', loc, oid, null, 'json-or-proto-escaped-cell');
          }
        }
        if (lastMap) lastMap.set(oid, cur);
      }
    }
  }

  const _protoJsonClosureCache = new WeakMap();
  function protoCellStaysInJsonClosure(state, pid, enumOnly, allowProtoFn) {
    const h = state && state.heap;
    if (!h) return true;
    const useTrieKey = !!(h._trie && !h._mutable && (!h.own || h.own.size === 0));
    const cacheRoot = useTrieKey ? h._trie : h;
    const ver = useTrieKey ? 0 : (h._ver || 0);
    const ck = pid + '|' + (enumOnly ? '1' : '0') + '|' + (allowProtoFn ? '1' : '0');
    let entry = _protoJsonClosureCache.get(cacheRoot);
    if (entry && entry.ver === ver) {
      const hit = entry.map.get(ck);
      if (hit !== undefined) {
        if (h._readLog) {
          const ids = hit.readIds;
          for (let i = 0; i < ids.length; i++) D.overlayMarkFullRead(h, ids[i]);
        }
        return hit.ok;
      }
    } else {
      entry = { ver, map: new Map() };
      _protoJsonClosureCache.set(cacheRoot, entry);
    }
    const seen = new Set([pid]);
    const pc = D.overlayGet(h, pid);
    let ok = true;
    if (pc) {
      if (pc.getters && Object.keys(pc.getters).length > 0) {
        ok = false;
      } else if (D.cellMeta(pc, 'any') && !valueStaysInJsonClosure(state, D.cellMeta(pc, 'any'), allowProtoFn, seen)) {
        ok = false;
      } else if (D.cellMeta(pc, 'computedWrite') && !valueStaysInJsonClosure(state, D.cellMeta(pc, 'computedWrite'), allowProtoFn, seen)) {
        ok = false;
      } else if (pc.fields) {
        for (const fk in pc.fields) {
          if (enumOnly && pc.nonEnum && pc.nonEnum.has(fk)) continue;
          if (!valueStaysInJsonClosure(state, pc.fields[fk], allowProtoFn, seen)) {
            ok = false;
            break;
          }
        }
      }
    }
    entry.map.set(ck, { ok, readIds: Array.from(seen) });
    return ok;
  }

  function valCouldBeJsonObj(v) {
    if (!v || v.kind === D.V.BOTTOM) return false;
    const vars = D.disjunctVariants(v);
    for (let i = 0; i < vars.length; i++) {
      const vv = vars[i];
      if (!vv || vv.kind === D.V.BOTTOM) continue;
      if (vv.kind === D.V.TOP) return true;
      if (vv.kind !== D.V.OPAQUE) continue;
      const isNonJsonObjType = (tn) => !!(tn && (
        tn === 'String' || tn === 'string' ||
        tn === 'Number' || tn === 'number' ||
        tn === 'Boolean' || tn === 'boolean' ||
        tn === 'Symbol' || tn === 'symbol' ||
        tn === 'BigInt' || tn === 'bigint' ||
        tn === 'undefined' || tn === 'null' ||
        tn === 'Function' || tn === 'RegExp' || tn === 'Date' ||
        tn === 'Map' || tn === 'Set' || tn === 'WeakMap' || tn === 'WeakSet' ||
        tn === 'Error' || tn === 'Promise' ||
        (tn.startsWith('Global') && tn.endsWith('Ctor'))
      ));
      if (vv.typeNames && vv.typeNames.size > 0) {
        let allNonObj = true;
        for (const tn of vv.typeNames) {
          if (!isNonJsonObjType(tn)) { allNonObj = false; break; }
        }
        if (allNonObj) continue;
      } else if (isNonJsonObjType(vv.typeName)) {
        continue;
      }
      return true;
    }
    return false;
  }

  function protoCellHasNoJsonObj(state, pid) {
    const pc = state && state.heap ? D.overlayGet(state.heap, pid) : null;
    if (!pc) return true;
    if (D.cellMeta(pc, 'any') || D.cellMeta(pc, 'widened') ||
        D.cellMeta(pc, 'opaqueSource') || D.cellMeta(pc, 'hasAccessor')) {
      return false;
    }
    if (pc.getters && Object.keys(pc.getters).length > 0) return false;
    if (pc.protoUnknown || pc.protos) return false;
    if (pc.proto !== undefined && pc.proto !== null && pc.proto !== 'builtin:Object.prototype') return false;
    const cw = D.cellMeta(pc, 'computedWrite');
    if (cw && valCouldBeJsonObj(cw)) return false;
    if (pc.fields) {
      for (const fk in pc.fields) {
        if (valCouldBeJsonObj(pc.fields[fk])) return false;
      }
    }
    return true;
  }

  function nextJsonDepthForRead(ctx, state, obj, isStrictOwn) {
    const jd = obj && obj.jsonDecoded ? obj.jsonDepth : null;
    if (!jd || typeof jd.lo !== 'number' || typeof jd.hi !== 'number') return null;
    if (ctx && (ctx._opaqueMetaMutated || ctx._opaqueJsonPropMutated || ctx._opaqueJsonTreeMutated)) return null;
    const maxD = D.JSON_DEPTH_MAX;
    const nextLo = jd.lo >= maxD ? maxD : jd.lo + 1;
    const nextHi = (jd.hi === Infinity || jd.hi >= maxD - 1) ? Infinity : jd.hi + 1;
    if (isStrictOwn) return D.mkJsonDepth(nextLo, nextHi);
    if (!protoCellHasNoJsonObj(state, 'builtin:Object.prototype')) return null;
    if (!obj.notArray && !protoCellHasNoJsonObj(state, 'builtin:Array.prototype')) return null;
    return D.mkJsonDepth(nextLo, nextHi);
  }

  function noteOpaquePropWrite(ctx, state, val, loc, targetVal, keyVal) {
    if (!ctx || !val || val.kind === D.V.BOTTOM) return;
    // ECMA-262 §25.5.1: JSON.parse only creates ordinary Objects / Arrays, so
    // a definitely-callable opaque target (an inherited prototype method) is
    // never a JSON-decoded object; it only affects the `jsonOrProto` closure.
    const tgtMayBeJson = !(targetVal && targetVal.kind === D.V.OPAQUE &&
      targetVal.typeName === 'Function' && !targetVal.jsonDecoded &&
      !(targetVal.typeNames && targetVal.typeNames.size > 1));
    if (tgtMayBeJson && !ctx._opaqueJsonTreeMutated && valCouldBeJsonObj(val)) {
      ctx._opaqueJsonTreeMutated = true;
    }
    if (ctx._opaqueJsonPropMutated && ctx._opaqueJsonOrProtoMutated) return;
    if (tgtMayBeJson && !ctx._opaqueJsonPropMutated) {
      const seenPure = new Set();
      if (valueStaysInJsonClosure(state, val, false, seenPure)) {
        registerJsonEscapedObjs(ctx, state, seenPure, true);
      } else {
        ctx._opaqueJsonPropMutated = true;
        if (ctx.profiler) profilerRecordPrecisionEvent(ctx.profiler, 'opaqueJsonPropMutated', loc, targetVal, keyVal, val);
      }
    }
    if (!ctx._opaqueJsonOrProtoMutated) {
      const seenProto = new Set();
      if (valueStaysInJsonClosure(state, val, true, seenProto)) {
        registerJsonEscapedObjs(ctx, state, seenProto, false);
      } else {
        ctx._opaqueJsonOrProtoMutated = true;
        if (ctx.profiler) profilerRecordPrecisionEvent(ctx.profiler, 'opaqueJsonOrProtoMutated', loc, targetVal, keyVal, val);
      }
    }
  }

  // Record a dynamic-key write onto an `OPAQUE` (DOM/host) target so expando
  // singleton keys (`sk:*`), `computedWrite` / `computedWriteKey`, and untracked
  // alias tracking stay sound across `o[k] = v`, `Object.defineProperty`,
  // `Reflect.set`, and `Object.assign`.
  function recordDynamicOpaqueWrite(ctx, state, variant, key, val, loc, isSingleDomTarget, defineOwnOnly) {
    if (!variant || (variant.kind !== D.V.OPAQUE && variant.kind !== D.V.BOUND_METHOD) || !val || val.kind === D.V.BOTTOM) return state;
    if (variant.kind === D.V.BOUND_METHOD) {
      if (ctx) {
        if (!ctx._builtinProtoTouched && ctx.profiler) {
          profilerRecordPrecisionEvent(ctx.profiler, 'builtinProtoTouched', loc, variant, key, 'bound-method-write');
        }
        ctx._builtinProtoTouched = true;
      }
      const bKey = boundMethodCellKey(variant);
      let cur = state;
      const dcell = D.overlayGet(cur.heap, bKey);
      const prevCw = dcell ? D.cellMeta(dcell, 'computedWrite') : null;
      const keyMetaVal = D.coercePropertyKeyForMeta(key, loc, ctx ? ctx.typeDB : null);
      const prevCwKey = dcell ? D.cellMeta(dcell, 'computedWriteKey') : null;
      const nextCwKey = prevCw
        ? (prevCwKey ? D.join(prevCwKey, keyMetaVal, ctx ? ctx.typeDB : null) : D.opaque([], 'String', loc))
        : keyMetaVal;
      cur = writeHeapMeta(cur, bKey, 'computedWriteKey', nextCwKey);
      cur = writeHeapMeta(cur, bKey, 'computedWrite', prevCw ? D.join(prevCw, val) : val);
      cur = recordOpaqueWriteSummary(ctx, cur, 'dom:__untracked_writes__', 'Function', key, val, loc);
      return cur;
    }
    let globalBuiltinCell = null;
    if (ctx && variant.typeName && variant.typeName.startsWith('Global')) {
      if (!ctx._builtinProtoTouched && ctx.profiler) {
        profilerRecordPrecisionEvent(ctx.profiler, 'builtinProtoTouched', loc, variant, key, 'global-ctor-write');
      }
      ctx._builtinProtoTouched = true;
      const tdG = dbType(ctx.typeDB, variant.typeName);
      if (tdG && typeof tdG.builtinName === 'string') {
        globalBuiltinCell = 'dom:global:' + tdG.builtinName;
      }
    }
    if (ctx && !variant.domCell &&
        (variant.jsonDecoded || variant.jsonOrProto || !variant.typeName ||
         variant.typeName === 'Object' || variant.typeName === 'Array' || variant.typeName === 'Function')) {
      const mayBeArrTarget = !variant.notArray && (!variant.typeName || variant.typeName === 'Array');
      const isCanonArrIdxKey = (kVal) => {
        if (!kVal || kVal.kind === D.V.BOTTOM) return false;
        return D.disjunctVariants(kVal).every((kv) => {
          if (!kv || kv.kind === D.V.BOTTOM) return true;
          if (kv.kind === D.V.CONCRETE) {
            const s = typeof kv.value === 'number' ? String(kv.value) : (typeof kv.value === 'string' ? kv.value : null);
            return !!(s && /^(?:0|[1-9]\d*)$/.test(s) && Number(s) < 4294967295);
          }
          if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values) && kv.values.length > 0) {
            return kv.values.every((x) => {
              const s = typeof x === 'number' ? String(x) : (typeof x === 'string' ? x : null);
              return !!(s && /^(?:0|[1-9]\d*)$/.test(s) && Number(s) < 4294967295);
            });
          }
          if (kv.kind === D.V.INTERVAL) {
            return !!(kv.isInt && typeof kv.lo === 'number' && kv.lo >= 0 &&
              typeof kv.hi === 'number' && kv.hi <= 4294967294);
          }
          return false;
        });
      };
      const arrProtoChanged = !defineOwnOnly && mayBeArrTarget &&
        (!key || keyCouldBeSpecial(key, '__proto__', '!__proto__')) &&
        !D.disjunctVariants(val).every(vv =>
          !vv || vv.kind === D.V.BOTTOM ||
          (vv.kind === D.V.CONCRETE && (vv.value === null || (typeof vv.value !== 'object' && typeof vv.value !== 'function'))) ||
          (vv.kind === D.V.OBJECT && vv.objId === 'builtin:Array.prototype'));
      const isSymDynWrite = !!(key && D.disjunctVariants(key).some(kv =>
        kv && (kv.kind === D.V.TOP ||
          (kv.kind === D.V.OPAQUE && kv.typeName === 'Symbol' &&
           !(kv.symbolName === 'toStringTag' && val && val.kind === D.V.CONCRETE && val.value === undefined)))));
      const isToStringTagDynWrite = !!(key && D.disjunctVariants(key).some(kv =>
        kv && (kv.kind === D.V.TOP ||
          (kv.kind === D.V.OPAQUE && kv.typeName === 'Symbol' &&
           (!kv.symbolName || kv.symbolName === 'any' || kv.symbolName === 'toStringTag') &&
           !(kv.symbolName === 'toStringTag' && val && val.kind === D.V.CONCRETE && val.value === undefined)))));
      const isProtoDynWrite = !defineOwnOnly && (!key || keyCouldBeSpecial(key, '__proto__', '!__proto__'));
      const protoCustomDynWrite = isProtoDynWrite && valueCanIntroduceCustomProto(state, val);
      const protoCustomTagDynWrite = isProtoDynWrite && valueCanIntroduceCustomProto(state, val, null, true);
      if (protoCustomDynWrite || isSymDynWrite) {
        if (!ctx._opaqueMetaMutated && ctx.profiler) {
          profilerRecordPrecisionEvent(ctx.profiler, 'opaqueMetaMutated', loc, variant, key, 'dyn-write');
        }
        ctx._opaqueMetaMutated = true;
      }
      if (isToStringTagDynWrite || protoCustomTagDynWrite) {
        if (!ctx._opaqueToStringTagMutated && ctx.profiler) {
          profilerRecordPrecisionEvent(ctx.profiler, 'opaqueToStringTagMutated', loc, variant, key, 'dyn-write');
        }
        ctx._opaqueToStringTagMutated = true;
      }
      if (mayBeArrTarget && (arrProtoChanged || !isCanonArrIdxKey(key))) {
        if (!ctx._opaqueArrayNonIdxMutated && ctx.profiler) {
          profilerRecordPrecisionEvent(ctx.profiler, 'opaqueArrayNonIdxMutated', loc, variant, key, 'dyn-write');
        }
        ctx._opaqueArrayNonIdxMutated = true;
      }
      const mayBeSparseArrTarget = !variant.notArray && (!variant.typeName || variant.typeName === 'Object' || variant.typeName === 'Array');
      if (mayBeSparseArrTarget) {
        const keyCouldBeLenOrIdx = !key || D.disjunctVariants(key).some((kv) => {
          if (!kv || kv.kind === D.V.BOTTOM) return false;
          if (kv.kind === D.V.CONCRETE) {
            if (typeof kv.value === 'symbol') return false;
            if (kv.value !== null && (typeof kv.value === 'object' || typeof kv.value === 'function')) return true;
            const s = String(kv.value);
            return s === 'length' || (/^(?:0|[1-9]\d*)$/.test(s) && Number(s) < 4294967295);
          }
          if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values) && kv.values.length > 0) {
            return kv.values.some((x) => {
              if (typeof x === 'symbol') return false;
              if (x !== null && (typeof x === 'object' || typeof x === 'function')) return true;
              const s = String(x);
              return s === 'length' || (/^(?:0|[1-9]\d*)$/.test(s) && Number(s) < 4294967295);
            });
          }
          if (kv.kind === D.V.INTERVAL) {
            return !(Number.isFinite(kv.hi) && kv.hi < 0) && !(Number.isFinite(kv.lo) && kv.lo >= 4294967295);
          }
          if (kv.kind === D.V.OPAQUE && (kv.typeName === 'Boolean' || kv.typeName === 'Symbol')) return false;
          return true;
        });
        if (keyCouldBeLenOrIdx) ctx._opaqueArraySparseMutated = true;
      }
      noteOpaquePropWrite(ctx, state, val, loc, variant, key);
    }
    let cur = state;
    const writeDomCell = variant.domCell || globalBuiltinCell;
    if (writeDomCell) {
      const writeSkId = (key && key.singletonKeyId &&
        !(ctx && ctx._multiSingletonKeyIds && ctx._multiSingletonKeyIds.has(key.singletonKeyId)))
        ? key.singletonKeyId : null;
      const domWritePat = strPatternOfKey(key);
      const dcell = D.overlayGet(cur.heap, writeDomCell);
      const prevCw = dcell ? D.cellMeta(dcell, 'computedWrite') : null;
      const keyMetaVal = D.coercePropertyKeyForMeta(key, loc, ctx ? ctx.typeDB : null);
      const prevCwKey = dcell ? D.cellMeta(dcell, 'computedWriteKey') : null;
      const nextCwKey = prevCw
        ? (prevCwKey ? D.join(prevCwKey, keyMetaVal, ctx ? ctx.typeDB : null) : D.opaque([], 'String', loc))
        : keyMetaVal;
      cur = writeHeapMeta(cur, writeDomCell, 'computedWriteKey', nextCwKey);
      cur = writeHeapMeta(cur, writeDomCell, 'computedWrite', prevCw ? D.join(prevCw, val) : val);
      if (dcell && dcell.meta) {
        for (const mk in dcell.meta) {
          if (!mk.startsWith('sk:')) continue;
          const existingSid = mk.slice(3);
          if (writeSkId && isSingleDomTarget && existingSid === writeSkId) continue;
          const existingPat = ctx && ctx._singletonKeyPatterns ? ctx._singletonKeyPatterns.get(existingSid) : null;
          if (strPatternsCouldOverlap(existingPat, domWritePat)) {
            cur = writeHeapMeta(cur, writeDomCell, mk, D.join(dcell.meta[mk], val));
          }
        }
      }
      if (writeSkId && isSingleDomTarget) {
        cur = writeHeapMeta(cur, writeDomCell, 'sk:' + writeSkId, val);
      }
    } else if (ctx) {
      cur = recordOpaqueWriteSummary(ctx, cur, 'dom:__untracked_writes__', variant.typeName || '*', key, val, loc);
    }
    return cur;
  }

  // ECMA-262 §B.2.2.1.2 / §10.1.2: a dynamic write `o[k] = v` that may hit
  // `k === "__proto__"` on an ordinary object inheriting the Annex B
  // `Object.prototype.__proto__` setter (no own `__proto__`, not null-proto,
  // not %Object.prototype% itself — an immutable-prototype exotic object) may
  // replace `o.[[Prototype]]` with any object/null variant of `v`; opaque or
  // function variants make it unknown (`protoOpaque` bounds it when known).
  // Primitives are ignored by the setter. The update is weak (the key may
  // differ), so the spec-default [[Prototype]] is kept alongside.
  function applyDynamicProtoSetter(ctx, cur, variant, cell, key, val, loc, cellIdOverride) {
    const targetId = cellIdOverride || variant.objId;
    if (targetId === 'builtin:Object.prototype' || cell.nullProto ||
        (cell.fields && hasOwn(cell.fields, '__proto__')) ||
        !keyCouldBeSpecial(key, '__proto__', '!__proto__')) {
      return cur;
    }
    const addedProtos = [];
    let addUnknown = false;
    let addOpaque = null;
    let addMayHaveAccessors = false;
    let hasSelfCycle = false;
    for (const pv of D.disjunctVariants(unwrapPromiseValue(val))) {
      if (!pv) continue;
      if (pv.kind === D.V.CONCRETE && pv.value === null) {
        addedProtos.push(null);
      } else if (pv.kind === D.V.OBJECT && pv.objId) {
        if (pv.objId === targetId) hasSelfCycle = true;
        else addedProtos.push(pv.objId);
      } else if (pv.kind === D.V.TOP || pv.kind === D.V.OPAQUE || pv.kind === D.V.CLOSURE || pv.kind === D.V.BOUND_METHOD) {
        if (pv.kind === D.V.OPAQUE && (pv.typeName || (pv.typeNames && pv.typeNames.size > 0)) &&
            [...D.allTypeNames(pv)].every(tn => PRIMITIVE_OPAQUE_TYPES.has(tn))) continue;
        addUnknown = true;
        if (pv.kind !== D.V.TOP) addOpaque = addOpaque ? D.join(addOpaque, pv, ctx.typeDB) : pv;
        if (!(pv.kind === D.V.OPAQUE && (pv.jsonDecoded || pv.typeName === 'Date' || pv.typeName === 'RegExp'))) {
          addMayHaveAccessors = true;
        }
      }
    }
    if (hasSelfCycle) cur = markMayThrow(cur);
    if (addedProtos.length === 0 && !addUnknown) return cur;
    const curCell = D.overlayGet(cur.heap, targetId);
    if (!curCell || curCell.frozen || curCell.nonExtensible || curCell.kind === 'Proxy') return cur;
    const protoSet = new Set(D.cellProtos(curCell));
    const hadExplicit = protoSet.size > 0 || !!curCell.protoUnknown;
    if (!hadExplicit) {
      let dp = cellIdOverride ? closureDefaultProtoId(ctx, variant) : intrinsicDefaultParentId(ctx.typeDB, targetId);
      if (dp === undefined) dp = classProtoParentId(cur, targetId);
      if (dp === undefined) {
        dp = (curCell.kind === 'Array' || variant.typeName === 'Array') ? 'builtin:Array.prototype' : 'builtin:Object.prototype';
      }
      protoSet.add(dp);
    }
    const sizeBefore = protoSet.size;
    for (let pi = 0; pi < addedProtos.length; pi++) protoSet.add(addedProtos[pi]);
    const unknownBefore = !!curCell.protoUnknown;
    const prevPoBefore = unknownBefore ? D.cellMeta(curCell, 'protoOpaque') : null;
    const opaqueAlreadyCovered = !addUnknown || (unknownBefore && (
      !prevPoBefore ||
      (addOpaque && D.leq(addOpaque, prevPoBefore, ctx.typeDB))
    ));
    if (protoSet.size === sizeBefore && !addUnknown) return cur;
    if (protoSet.size === sizeBefore && hadExplicit && opaqueAlreadyCovered) return cur;
    const nextObj = Object.assign({}, curCell);
    const nextUnknown = unknownBefore || addUnknown;
    const nextMayAcc = (unknownBefore && curCell.protoMayHaveAccessors !== false) || (addUnknown && addMayHaveAccessors);
    D.applyProtoSet(nextObj, protoSet, nextUnknown, nextMayAcc ? undefined : false);
    if (addUnknown) {
      const prevPo = D.cellMeta(curCell, 'protoOpaque');
      const unbounded = !addOpaque || (unknownBefore && !prevPo);
      const nm = Object.assign(Object.create(null), nextObj.meta || null);
      if (unbounded) delete nm.protoOpaque;
      else nm.protoOpaque = prevPo ? D.join(prevPo, addOpaque, ctx.typeDB) : addOpaque;
      if (Object.keys(nm).length > 0) nextObj.meta = Object.freeze(nm);
      else delete nextObj.meta;
    }
    return replaceHeapCell(cur, targetId, Object.freeze(nextObj), false);
  }

  async function applySetIndex(ctx, state, instr) {
    const loc = instrLoc(ctx, instr);
    const obj = unwrapPromiseValue(D.getReg(state, instr.object));
    let key = D.getReg(state, instr.key);
    const val = D.getReg(state, instr.value);
    if (key && key.kind === D.V.OBJECT && key.objId) {
      const kr = await coerceObjectToPrimitive(ctx, state, instr, key, 'string', loc);
      state = kr.state;
      if (kr.value && kr.value !== key) key = kr.value;
    }
    // Snapshot pre-write dynIdx entry BEFORE heap mutations run: within a
    // block `state` is transient (`!state._frozen`), so `writeHeapField`/
    // `writeHeapMeta` invalidate `state.dynIdx` in-place during the loop below.
    const preORef = resolveDynRef(ctx, state, instr.object);
    const preKRef = resolveDynRef(ctx, state, instr.key);
    const preDynKey = (state.dynIdx && preORef && preKRef) ? (preORef.key + '\0' + preKRef.key) : null;
    const prevDynEntry = preDynKey ? state.dynIdx[preDynKey] : null;
    if (prevDynEntry && preDynKey && ctx && ctx._entryDynIdxKeys && ctx._entryDynIdxKeys.has(preDynKey)) {
      ctx._entryDynIdxHit = true;
    }
    const nullThrow = receiverNullishThrowKind(obj);
    if (nullThrow === 'definite') {
      return markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
    }
    if (nullThrow === 'may') state = markMayThrow(state);
    markEscapedArgsValue(ctx, val);
    const defineOwnOnly = !!instr.isDefineField;
    if (instr.isProtoMethod || instr.accessorKind) {
      const isSymKey = !!(key && key.kind === D.V.OPAQUE && key.typeName === 'Symbol');
      const rawKeys = isSymKey
        ? [key.symbolName || 'any']
        : extractStringCandidates(key);
      if (rawKeys.length > 0) {
        const weak = rawKeys.length > 1 || (isSymKey && !key.symbolName);
        let propKind;
        if (instr.isProtoMethod) {
          if (isSymKey) {
            propKind = instr.accessorKind === 'get' ? 'protoSymbolGetter'
              : (instr.accessorKind === 'set' ? 'protoSymbolSetter' : 'protoSymbol');
          } else {
            propKind = instr.accessorKind === 'get' ? 'protoGetter'
              : (instr.accessorKind === 'set' ? 'protoSetter' : 'proto');
          }
        } else if (isSymKey) {
          propKind = instr.accessorKind === 'get' ? 'symbolGetter'
            : (instr.accessorKind === 'set' ? 'symbolSetter' : 'symbol');
        } else {
          propKind = instr.accessorKind === 'get' ? 'getter'
            : (instr.accessorKind === 'set' ? 'setter' : undefined);
        }
        for (let ki = 0; ki < rawKeys.length; ki++) {
          state = await writePropCore(ctx, state, obj, rawKeys[ki], val, loc, weak, propKind);
        }
        return state;
      }
    }
    const exactKStr = exactStrKey(key);
    if (exactKStr !== null) {
      return await writePropCore(ctx, state, obj, exactKStr, val, loc, false, undefined, undefined, defineOwnOnly);
    }
    if (key && key.kind === D.V.ONE_OF && Array.isArray(key.values) && key.values.length > 0) {
      // Fast batch write when receiver is a single plain heap object or closure
      // without setters/Proxy/freeze (avoids O(|fields| * |keys|) repeated cell copies).
      const variants = D.disjunctVariants(obj);
      if (!defineOwnOnly && variants.length === 1 && variants[0]) {
        const v0 = variants[0];
        const cellId = (v0.kind === D.V.OBJECT && v0.objId)
          ? v0.objId
          : (((v0.kind === D.V.CLOSURE || v0.boundCall) && v0.fnCell) ? v0.fnCell : null);
        if (cellId && !String(cellId).startsWith('builtin:')) {
          const cell = D.overlayGet(state.heap, cellId);
          if (!cell || (cell.kind !== 'Proxy' && cell.kind !== 'Array' && cell.kind !== 'URL' &&
              cell.kind !== 'TypedArray' && cell.kind !== 'ArrayBuffer' && cell.kind !== 'DataView' &&
              cell.kind !== 'Map' && cell.kind !== 'Set' &&
              !cell.frozen && !cell.nonExtensible && !cell.nonWritable)) {
            let hasSetter = false;
            for (let ki = 0; ki < key.values.length; ki++) {
              const ksCheck = String(key.values[ki]);
              if (ksCheck === '__proto__' || (cell && cell.setters && hasOwn(cell.setters, ksCheck))) {
                hasSetter = true; break;
              }
            }
            if (!hasSetter) {
              const oldFields = (cell && cell.fields) || Object.create(null);
              const nf = Object.create(null);
              let lastPrev = undefined;
              let lastJoined = undefined;
              for (let ki = 0; ki < key.values.length; ki++) {
                const ks = String(key.values[ki]);
                const prev = hasOwn(nf, ks) ? nf[ks] : oldFields[ks];
                if (prev === undefined || prev === val) {
                  nf[ks] = val;
                } else if (prev === lastPrev) {
                  nf[ks] = lastJoined;
                } else {
                  lastPrev = prev;
                  lastJoined = D.join(prev, val);
                  nf[ks] = lastJoined;
                }
              }
              const baseCell = cell || Object.freeze({
                kind: 'object',
                fields: Object.freeze(Object.create(null)),
                typeName: null,
                origin: null,
              });
              return replaceHeapCell(state, cellId, D.cellPatchMaps(baseCell, { fields: nf }), false);
            }
          }
        }
      }
      let cur = state;
      for (const kv of key.values) {
        cur = await writePropCore(ctx, cur, obj, String(kv), val, loc, true, undefined, undefined, defineOwnOnly);
      }
      return cur;
    }
    // Symbol property writes (`obj[Symbol.iterator] = fn`, `obj[Symbol.toStringTag] = "Tag"`):
    // per ECMA-262, Symbol keys occupy a disjoint key space and can NEVER
    // overwrite string or array-index properties on `obj`.
    if (key && key.kind === D.V.OPAQUE && key.typeName === 'Symbol') {
      let isSelfTagRestore = false;
      if (key.symbolName === 'toStringTag' && instr && instr.object != null && instr.value != null &&
          ctx && ctx.module && ctx._currentFnId) {
        const protoHasTag = (pid) => {
          const pc = state && state.heap ? D.overlayGet(state.heap, pid) : null;
          return !!(pc && ((pc.symbols && hasOwn(pc.symbols, 'toStringTag')) || D.cellMeta(pc, 'anySymbol')));
        };
        if (!protoHasTag('builtin:Object.prototype') && !protoHasTag('builtin:Array.prototype')) {
          const curFn = getFunctionById(ctx.module, ctx._currentFnId);
          if (curFn && curFn.cfg && curFn.cfg.blocks) {
            const findDef = (reg) => {
              let curR = reg;
              const seenR = new Set();
              while (curR != null && !seenR.has(curR)) {
                seenR.add(curR);
                let found = null;
                for (const [, blk] of curFn.cfg.blocks) {
                  if (!blk || !blk.instructions) continue;
                  for (let ii = 0; ii < blk.instructions.length; ii++) {
                    if (blk.instructions[ii] && blk.instructions[ii].dest === curR) {
                      found = blk.instructions[ii];
                      break;
                    }
                  }
                  if (found) break;
                }
                if (!found) return { reg: curR, def: null };
                if (found.op === OP.COPY && found.src != null) { curR = found.src; continue; }
                return { reg: curR, def: found };
              }
              return { reg: curR, def: null };
            };
            const valInfo = findDef(instr.value);
            if (valInfo.def && valInfo.def.op === OP.GET_INDEX && valInfo.def.object != null && valInfo.def.key != null) {
              const targetObjReg = findDef(instr.object).reg;
              const readObjReg = findDef(valInfo.def.object).reg;
              const readKeyVal = D.getReg(state, valInfo.def.key);
              if (targetObjReg === readObjReg &&
                  readKeyVal && readKeyVal.kind === D.V.OPAQUE &&
                  readKeyVal.typeName === 'Symbol' && readKeyVal.symbolName === 'toStringTag') {
                isSelfTagRestore = true;
              }
            }
          }
        }
      }
      return await writePropCore(ctx, state, obj, key.symbolName || 'any', val, loc, !key.symbolName, 'symbol', undefined, defineOwnOnly, isSelfTagRestore);
    }
    if (key && key.kind === D.V.DISJUNCT && Array.isArray(key.variants)) {
      const symVars = [];
      const nonSymVars = [];
      for (let ki = 0; ki < key.variants.length; ki++) {
        const kv = key.variants[ki];
        if (!kv || kv.kind === D.V.BOTTOM) continue;
        if (kv.kind === D.V.OPAQUE && kv.typeName === 'Symbol') symVars.push(kv);
        else nonSymVars.push(kv);
      }
      if (symVars.length > 0) {
        const symWeak = nonSymVars.length > 0 || symVars.length > 1;
        for (let si = 0; si < symVars.length; si++) {
          const sv = symVars[si];
          state = await writePropCore(ctx, state, obj, sv.symbolName || 'any', val, loc, symWeak || !sv.symbolName, 'symbol', undefined, defineOwnOnly);
        }
        if (nonSymVars.length === 0) return state;
        const restKey = nonSymVars.length === 1 ? nonSymVars[0] : D.disjunct(nonSymVars, key.provenance);
        const restExact = exactStrKey(restKey);
        if (restExact !== null) {
          return await writePropCore(ctx, state, obj, restExact, val, loc, true, undefined, undefined, defineOwnOnly);
        }
        if (restKey && restKey.kind === D.V.ONE_OF && Array.isArray(restKey.values) && restKey.values.length > 0) {
          let curD = state;
          for (const kv of restKey.values) {
            curD = await writePropCore(ctx, curD, obj, String(kv), val, loc, true, undefined, undefined, defineOwnOnly);
          }
          return curD;
        }
        key = restKey;
      }
    }

    // Unresolved / interval / opaque key: raise assumption and
    // conservatively perform a weak write onto reachable heap
    // cells so taint written via `arr[idx] = h` is never dropped.
    ctx.assumptions.raise(
      REASONS.UNIMPLEMENTED,
      'computed index write with unresolved target or key — may-be lattice did not narrow the dispatch',
      loc
    );
    const keyIsNumeric = !!(key && (key.kind === D.V.INTERVAL ||
      (key.kind === D.V.OPAQUE && key.typeName === 'Number')));
    let cur = state;
    if (!keyIsNumeric && indexKeyCouldBeSymbol(ctx, cur, key)) {
      cur = await writePropCore(ctx, cur, obj, 'any', val, loc, true, 'symbol', undefined, defineOwnOnly);
    }
    const objVariants = D.disjunctVariants(obj);
    const isSingleDomTarget = objVariants.length === 1;
    let cachedKeyMetaVal = null;
    const getKeyMetaVal = () => cachedKeyMetaVal || (cachedKeyMetaVal = D.coercePropertyKeyForMeta(key, loc, ctx ? ctx.typeDB : null));
    for (const variant of objVariants) {
      if (!variant) continue;
      if (variant.kind === D.V.BOUND_METHOD) {
        cur = recordDynamicOpaqueWrite(ctx, cur, variant, key, val, loc, isSingleDomTarget);
        continue;
      }
      if (variant.kind === D.V.OPAQUE) {
        if (!variant.domCell && variant.typeName && PRIMITIVE_OPAQUE_TYPES.has(variant.typeName) &&
            !builtinProtoHasUnknown(cur, variant.typeName)) {
          cur = markMayThrow(cur);
          continue;
        }
        if (!keyIsNumeric && variant.typeName) {
          maybeEmitDynamicDomWriteSink(ctx, variant, val, loc, '<dynamic>');
        }
        cur = recordDynamicOpaqueWrite(ctx, cur, variant, key, val, loc, isSingleDomTarget);
        continue;
      }
      const isFnDynTarget = (variant.kind === D.V.CLOSURE || !!variant.boundCall) && !!variant.fnCell;
      if (variant.kind !== D.V.OBJECT && !isFnDynTarget) continue;
      const targetId = isFnDynTarget ? variant.fnCell : variant.objId;
      let cell = D.overlayGet(cur.heap, targetId);
      if (isFnDynTarget && !cell) {
        cell = Object.freeze({
          kind: 'object',
          fields: Object.freeze(Object.create(null)),
          typeName: 'Function',
          origin: loc,
        });
        cur = writeHeapCell(cur, targetId, cell);
      } else if (typeof targetId === 'string' && targetId.startsWith('builtin:')) {
        ctx._builtinProtoTouched = true;
        if (!cell) {
          cell = Object.freeze({
            kind: 'Object',
            fields: Object.freeze(Object.create(null)),
            typeName: 'Object',
            origin: null,
          });
          cur = writeHeapCell(cur, targetId, cell);
        }
      }
      if (!cell || !cell.fields) continue;
      if (cell.frozen) {
        cur = markMayThrow(cur);
        continue;
      }
      if (typeof targetId === 'string' && targetId.startsWith('builtin:') && !cell.nonExtensible) {
        recordProtoPollutionWrite(ctx, targetId, variant, null, key, val, loc);
      }
      const isArr = !isFnDynTarget && (cell.kind === 'Array' || variant.typeName === 'Array');
      const isTypedArr = !isFnDynTarget && cell.kind === 'TypedArray';
      let wroteAny = false;
      if (isArr && (D.cellMeta(cell, 'splitSource') || D.cellMeta(cell, 'splitSep'))) {
        const curCell = D.overlayGet(cur.heap, targetId);
        if (curCell) {
          cell = D.cellDeleteMeta(curCell, 'splitSource', 'splitSep');
          cur = replaceHeapCell(cur, targetId, cell, false);
        }
      }
      const propagateTypedArrayBufAny = (st, c, cId, elemVal) => {
        if (!c || c.kind !== 'TypedArray' || !c.fields || !c.fields.buffer ||
            c.fields.buffer.kind !== D.V.OBJECT || !c.fields.buffer.objId) {
          return st;
        }
        const bc = D.overlayGet(st.heap, c.fields.buffer.objId);
        if (!bc || bc.kind !== 'ArrayBuffer') return st;
        const bPrevAny = D.cellMeta(bc, 'any');
        const bNextAny = bPrevAny ? D.join(bPrevAny, elemVal) : elemVal;
        const wVal = D.concrete(cId, 'string', loc);
        const bPrevW = D.cellMeta(bc, 'writer');
        const bNextW = bPrevW ? D.join(bPrevW, wVal) : wVal;
        return replaceHeapCell(st, c.fields.buffer.objId, D.cellPatchMaps(bc, {
          meta: { any: bNextAny, writer: bNextW },
        }), true);
      };
      const keyProvenInBounds = isArr && isKeyInBoundsForDenseArray(ctx, cell, targetId, instr.object, key);
      if (key && key.kind === D.V.INTERVAL) {
        const ivWriteVal = isTypedArr ? coerceTypedArrayWriteVal(cell, val, loc) : val;
        let nf = null;
        let lastPrev = undefined;
        let lastJoined = undefined;
        for (const k in cell.fields) {
          const n = Number(k);
          if (!Number.isFinite(n) || !Number.isInteger(n) || String(n) !== k) continue;
          if (n < key.lo || n > key.hi) continue;
          if (cell.nonWritable && cell.nonWritable.has(k)) { cur = markMayThrow(cur); continue; }
          const prev = cell.fields[k];
          let nextV;
          if (prev === ivWriteVal) nextV = prev;
          else if (prev === lastPrev) nextV = lastJoined;
          else { lastPrev = prev; lastJoined = D.join(prev, ivWriteVal); nextV = lastJoined; }
          if (nextV !== prev) {
            if (!nf) nf = Object.create(null);
            nf[k] = nextV;
          }
          wroteAny = true;
        }
        if (nf) {
          cell = D.cellPatchMaps(cell, { fields: nf });
          cur = replaceHeapCell(cur, targetId, cell, false);
        }
        if (cell.nonExtensible) {
          cur = markMayThrow(cur);
        } else {
          if (!wroteAny) {
            const slot = Number.isFinite(key.lo) && key.lo >= 0 ? String(Math.floor(key.lo)) : '0';
            const prev = cell.fields[slot];
            cur = writeHeapField(cur, targetId, slot, prev ? D.join(prev, ivWriteVal) : ivWriteVal);
          }
          if (isTypedArr) {
            const prevTaAny = D.cellMeta(cell, 'any');
            cur = writeHeapMeta(cur, targetId, 'any', prevTaAny ? D.join(prevTaAny, ivWriteVal) : ivWriteVal);
            cur = propagateTypedArrayBufAny(cur, cell, targetId, ivWriteVal);
          }
          if (isArr && !keyProvenInBounds) {
            const curCellH = D.overlayGet(cur.heap, targetId);
            if (curCellH && !D.cellMeta(curCellH, 'hasHoles')) {
              cur = replaceHeapCell(cur, targetId, D.cellWithMeta(curCellH, 'hasHoles', D.concrete(true, 'boolean', loc)), false);
            }
          }
        }
      } else {
        const writeKeyPat = strPatternOfKey(key);
        const taElemVal = isTypedArr ? coerceTypedArrayWriteVal(cell, val, loc) : null;
        let nf = null;
        let lastPrev = undefined;
        let lastWriteV = undefined;
        let lastJoined = undefined;
        for (const k in cell.fields) {
          if (isArr && k === 'length') continue;
          if (writeKeyPat && !strPatternMatches(writeKeyPat, k)) continue;
          if (!cwKeyCouldMatchProp(key, k)) continue;
          if (!defineOwnOnly && isIntrinsicGetterOnlyProp(cell, k)) { cur = markMayThrow(cur); continue; }
          if (cell.nonWritable && cell.nonWritable.has(k)) { cur = markMayThrow(cur); continue; }
          const fWriteVal = (isTypedArr && /^\d+$/.test(k)) ? taElemVal : val;
          const prev = cell.fields[k];
          let nextV;
          if (prev === fWriteVal) nextV = prev;
          else if (prev === lastPrev && fWriteVal === lastWriteV) nextV = lastJoined;
          else {
            lastPrev = prev;
            lastWriteV = fWriteVal;
            lastJoined = D.join(prev, fWriteVal);
            nextV = lastJoined;
          }
          if (nextV !== prev) {
            if (!nf) nf = Object.create(null);
            nf[k] = nextV;
          }
          wroteAny = true;
        }
        if (nf) {
          cell = D.cellPatchMaps(cell, { fields: nf });
          cur = replaceHeapCell(cur, targetId, cell, false);
        }
        if (cell.nonExtensible) {
          cur = markMayThrow(cur);
        } else if (isArr) {
          if (!wroteAny) cur = writeHeapField(cur, targetId, '0', val);
          const prevAny = D.cellMeta(cell, 'any');
          cur = writeHeapMeta(cur, targetId, 'any', prevAny ? D.join(prevAny, val) : val);
          const keyMayBeNonIdx = !key || !D.disjunctVariants(key).every(kv => {
            if (!kv || kv.kind === D.V.BOTTOM) return true;
            if (kv.kind === D.V.INTERVAL) return true;
            if (kv.kind === D.V.CONCRETE) {
              return typeof kv.value === 'number' ||
                (typeof kv.value === 'string' && /^(?:0|[1-9]\d*)$/.test(kv.value) && Number(kv.value) < 4294967295);
            }
            if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values)) {
              return kv.values.every(x => typeof x === 'number' ||
                (typeof x === 'string' && /^(?:0|[1-9]\d*)$/.test(x) && Number(x) < 4294967295));
            }
            if (kv.kind === D.V.OPAQUE && kv.typeName === 'Number') return true;
            return false;
          });
          if (keyMayBeNonIdx) {
            const curArrCell = D.overlayGet(cur.heap, targetId) || cell;
            const prevCw = D.cellMeta(curArrCell, 'computedWrite');
            const keyMetaVal = getKeyMetaVal();
            const prevCwKey = D.cellMeta(curArrCell, 'computedWriteKey');
            const nextCwKey = prevCw
              ? (prevCwKey ? D.join(prevCwKey, keyMetaVal, ctx ? ctx.typeDB : null) : D.opaque([], 'String', loc))
              : keyMetaVal;
            let cwCell = D.cellWithMeta(curArrCell, 'computedWrite', prevCw ? D.join(prevCw, val) : val);
            cwCell = D.cellWithMeta(cwCell, 'computedWriteKey', nextCwKey);
            cur = replaceHeapCell(cur, targetId, cwCell, false);
          }
          if (!keyProvenInBounds) {
            cur = writeHeapMeta(cur, targetId, 'hasHoles', D.concrete(true, 'boolean', loc));
          }
          const curLen = cell.fields.length;
          const minLen = (curLen && curLen.kind === D.V.CONCRETE && typeof curLen.value === 'number' && curLen.value >= 0)
            ? curLen.value
            : ((curLen && curLen.kind === D.V.INTERVAL && Number.isFinite(curLen.lo) && curLen.lo >= 0) ? curLen.lo : 0);
          cur = writeHeapField(cur, targetId, 'length', D.interval(minLen, Infinity, loc, undefined, true));
          if (!defineOwnOnly && keyMayBeNonIdx) cur = applyDynamicProtoSetter(ctx, cur, variant, cell, key, val, loc);
        } else {
          let taKeyMayBeNonIdx = true;
          if (isTypedArr) {
            const prevTaAny = D.cellMeta(cell, 'any');
            cur = writeHeapMeta(cur, targetId, 'any', prevTaAny ? D.join(prevTaAny, taElemVal) : taElemVal);
            cur = propagateTypedArrayBufAny(cur, cell, targetId, taElemVal);
            taKeyMayBeNonIdx = !key || !D.disjunctVariants(key).every(kv => {
              if (!kv || kv.kind === D.V.BOTTOM) return true;
              if (kv.kind === D.V.INTERVAL) return true;
              if (kv.kind === D.V.CONCRETE) {
                return typeof kv.value === 'number' ||
                  (typeof kv.value === 'string' && /^(?:0|[1-9]\d*)$/.test(kv.value) && Number(kv.value) < 4294967295);
              }
              if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values)) {
                return kv.values.every(x => typeof x === 'number' ||
                  (typeof x === 'string' && /^(?:0|[1-9]\d*)$/.test(x) && Number(x) < 4294967295));
              }
              if (kv.kind === D.V.OPAQUE && kv.typeName === 'Number') return true;
              return false;
            });
          }
          if (!isTypedArr || taKeyMayBeNonIdx) {
            const curObjCell = D.overlayGet(cur.heap, targetId) || cell;
            const prevCw = D.cellMeta(curObjCell, 'computedWrite');
            const keyMetaVal = getKeyMetaVal();
            const prevCwKey = D.cellMeta(curObjCell, 'computedWriteKey');
            const nextCwKey = prevCw
              ? (prevCwKey ? D.join(prevCwKey, keyMetaVal, ctx ? ctx.typeDB : null) : D.opaque([], 'String', loc))
              : keyMetaVal;
            let cwCell = D.cellWithMeta(curObjCell, 'computedWrite', prevCw ? D.join(prevCw, val) : val);
            cwCell = D.cellWithMeta(cwCell, 'computedWriteKey', nextCwKey);
            cur = replaceHeapCell(cur, targetId, cwCell, false);
            const prevOmit = D.cellMeta(cell, 'restOmit');
            if (prevOmit && prevOmit.kind === D.V.CONCRETE && typeof prevOmit.value === 'string') {
              const parts = prevOmit.value.split('\0').filter(Boolean);
              const kept = parts.filter(ok => !cwKeyCouldMatchProp(keyMetaVal, ok));
              if (kept.length !== parts.length) {
                const curCellO = D.overlayGet(cur.heap, targetId);
                if (curCellO) {
                  const patchedO = kept.length > 0
                    ? D.cellWithMeta(curCellO, 'restOmit', D.concrete('\0' + kept.join('\0') + '\0', 'string', loc))
                    : D.cellDeleteMeta(curCellO, 'restOmit');
                  cur = replaceHeapCell(cur, targetId, patchedO, false);
                }
              }
            }
            if (defineOwnOnly && keyCouldBeSpecial(key, '__proto__', '!__proto__')) {
              cur = writeHeapMeta(cur, targetId, 'definedOwnProto', D.concrete(true, 'boolean', loc));
            } else if (!defineOwnOnly) {
              cur = applyDynamicProtoSetter(ctx, cur, variant, cell, key, val, loc, isFnDynTarget ? targetId : null);
            }
          }
        }
      }
    }
    if (!defineOwnOnly) {
      const oRef = resolveDynRef(ctx, cur, instr.object);
      const kRef = resolveDynRef(ctx, cur, instr.key);
      const meta = D.dynIdxKeyAndMeta(
        ctx, cur, obj, key,
        oRef, kRef,
        true, val, prevDynEntry ? prevDynEntry.val : null,
        false, prevDynEntry ? prevDynEntry.coveredObjIds : null
      );
      if (meta) {
        cur = D.setDynIdx(cur, meta.dynKey, {
          val: meta.storeVal || val,
          objIds: meta.objIds,
          coveredObjIds: meta.coveredObjIds,
          partial: meta.partial,
          regs: meta.regs,
          cells: meta.cells,
        });
        if (ctx) ctx._preservedOpaqueDynKey = meta.dynKey;
      }
    }
    return cur;
  }

  async function applySetGlobal(ctx, state, instr) {
    const loc = instrLoc(ctx, instr);
    const val = D.getReg(state, instr.value);
    const db = ctx.typeDB;
    if (db) {
      const sinkInfo = TDB.classifySinkByTypeViaDB(db, 'Window', instr.name);
      if (sinkInfo && val && val.labels && val.labels.size > 0) {
        emitTaintFlow(ctx, sinkInfo, loc, val, 'Window');
      }
      recordStringLiteralSetProp(ctx, { typeName: 'Window' }, instr.name, val, loc);
    }
    await maybeRegisterOnEventHandler(ctx, state, 'Window', instr.name, val, loc);
    markEscapedObjIds(ctx, val);
    state = markMayThrow(state);
    state = writeHeapField(state, 'dom:global:window', instr.name, val);
    return state;
  }

  return {
    PROMISE_METHODS,
    knownBuiltinCtorProps: (typeName) => KNOWN_BUILTIN_CTOR_PROPS[typeName] || null,
    getFnProtoKeys: () => FN_PROTO_KEYS,
    boundMethodCellKey,
    strPatternOfKey,
    strPatternMatches,
    strPatternsCouldOverlap,
    deletePropFromObjectCell,
    deletePropWithProxy,
    applyDeleteProp,
    applyDeleteIndex,
    applyGetProp,
    lookupInProtoChain,
    propLookupForVariant,
    primitiveWrapperType,
    primitiveTypeOfValue,
    concreteRegExpProp,
    builtinCtorValue,
    functionMemberFallback,
    builtinProtoId,
    builtinProtoChain,
    builtinInstanceTypeOfCtor,
    lookupUserBuiltinProto,
    recordProtoPollutionWrite,
    unknownBuiltinMember,
    highestNumericKey,
    applyGetIndex,
    indexLookupForVariant,
    resolveDynRef,
    resolveOwnKeyRefToken,
    resolveSummaryArrRegToken,
    canonicalSregRoot,
    coerceForStringSink,
    coerceSinkArgs,
    writePropCore,
    recordDynamicOpaqueWrite,
    applySetProp,
    globalVarAliasGap,
    applySetIndex,
    applySetGlobal,
    valueStaysInJsonClosure,
    protoCellStaysInJsonClosure,
    cellHasCustomProtoForMeta,
    noteOpaquePropWrite,
    verifyJsonEscapedHeapCells,
  };
}

module.exports = { createProps };
