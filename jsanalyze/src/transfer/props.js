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
const { noteAccessorClosures } = require('./effects.js');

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
  GlobalNumberCtor: new Set([
    ...FN_PROTO_KEYS,
    'EPSILON', 'MAX_SAFE_INTEGER', 'MAX_VALUE', 'MIN_SAFE_INTEGER', 'MIN_VALUE',
    'NaN', 'NEGATIVE_INFINITY', 'POSITIVE_INFINITY',
    'isFinite', 'isInteger', 'isNaN', 'isSafeInteger', 'parseFloat', 'parseInt',
  ]),
  GlobalBooleanCtor: new Set([...FN_PROTO_KEYS]),
  GlobalFunctionCtor: new Set([...FN_PROTO_KEYS]),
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
  GlobalBigIntCtor: new Set([...FN_PROTO_KEYS, 'asIntN', 'asUintN']),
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
  GlobalUint8ArrayCtor: TYPED_ARRAY_CTOR_KEYS,
  GlobalInt8ArrayCtor: TYPED_ARRAY_CTOR_KEYS,
  GlobalUint8ClampedArrayCtor: TYPED_ARRAY_CTOR_KEYS,
  GlobalInt16ArrayCtor: TYPED_ARRAY_CTOR_KEYS,
  GlobalUint16ArrayCtor: TYPED_ARRAY_CTOR_KEYS,
  GlobalInt32ArrayCtor: TYPED_ARRAY_CTOR_KEYS,
  GlobalUint32ArrayCtor: TYPED_ARRAY_CTOR_KEYS,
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
      if (kv.sanitizedFor && kv.sanitizedFor.has('!' + propName)) continue;
      return true;
    }
    if (kv.kind === D.V.OPAQUE) {
      const pat = strPatternOfKey(kv);
      if (pat && !strPatternMatches(pat, propName)) continue;
      if (kv.typeName === 'Number' || kv.typeName === 'number') {
        if (!isNumProp) continue;
      } else if (kv.typeName === 'Boolean' || kv.typeName === 'boolean') {
        if (propName !== 'true' && propName !== 'false') continue;
      } else if (kv.typeName === 'Symbol' || kv.typeName === 'symbol') {
        continue;
      }
      if (kv.sanitizedFor && kv.sanitizedFor.has('!' + propName)) continue;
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
    classProtoParentId, invokeAccessor, implicitCallInstr, iteratedElementType, iteratedElementTypeForValue,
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
    getFunctionById,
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
            const cell = D.overlayGet(state.heap, cv.objId);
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

  function resolveOwnKeyRefToken(ctx, state, reg, allocate) {
    const ref = resolveDynRef(ctx, state, reg);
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

  function deletePropFromObjectCellResult(state, objVal, propName, weak, loc, propKind) {
    if (!objVal || objVal.kind !== D.V.OBJECT || objVal.objId == null) {
      return { state, result: D.opaque([], 'Boolean', loc), failed: false };
    }
    const cell = D.overlayGet(state.heap, objVal.objId);
    if (!cell) return { state, result: D.opaque([], 'Boolean', loc), failed: false };
    const isSym = propKind === 'symbol';
    const dataMap = isSym ? 'symbols' : 'fields';
    const getMap = isSym ? 'symbolGetters' : 'getters';
    const setMap = isSym ? 'symbolSetters' : 'setters';
    const hasData = !!(cell[dataMap] && hasOwn(cell[dataMap], propName));
    const hasGet = !!(cell[getMap] && hasOwn(cell[getMap], propName));
    const hasSet = !!(cell[setMap] && hasOwn(cell[setMap], propName));
    const isNonConfig = !!(cell.frozen || cell.sealed ||
      (!isSym && cell.nonConfig && cell.nonConfig.has(propName)) ||
      (!isSym && cell.kind === 'Array' && propName === 'length'));
    if (isNonConfig) {
      if (hasData || hasGet || hasSet) {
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
      if (omitted !== cell) {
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
          }
        } else if (!isSymKey && v && v.kind === D.V.OPAQUE && v.domCell) {
          nextState = domCellDeleteSingletonKeys(ctx, nextState, v.domCell, strPatternOfKey(key));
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
      let dynHit = (oRef && hasOwn(state.dynIdx, oRef.key + '\0lit:' + instr.propName))
        ? state.dynIdx[oRef.key + '\0lit:' + instr.propName]
        : null;
      if (!dynHit && ctx && ctx.module && ctx._currentFnId != null) {
        const curFn = getFunctionById(ctx.module, ctx._currentFnId);
        const defs = curFn && curFn._defs;
        const objDef = defs ? defs.get(instr.object) : null;
        if (objDef && objDef.op === OP.GET_PROP && objDef.propKind == null &&
            typeof objDef.propName === 'string' && objDef.object != null) {
          const baseRef = resolveDynRefWithDefs(state, defs, objDef.object);
          const pk = baseRef ? ('p:' + baseRef.key + '.' + objDef.propName + '\0lit:' + instr.propName) : null;
          if (pk && hasOwn(state.dynIdx, pk)) dynHit = state.dynIdx[pk];
        }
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
        const vc = D.overlayGet(state.heap, v.objId);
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
                if (v && v.kind !== D.V.BOTTOM) joined = joined ? D.join(joined, v) : v;
              }
              if (tGetters.mayMiss) {
                const v = propLookupForVariant(ctx, newState, tv, instr, loc);
                if (v && v.kind !== D.V.BOTTOM) joined = joined ? D.join(joined, v) : v;
              }
            } else {
              const v = propLookupForVariant(ctx, newState, tv, instr, loc);
              if (v && v.kind !== D.V.BOTTOM) joined = joined ? D.join(joined, v) : v;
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
              joined = joined ? D.join(joined, v) : v;
            }
          }
          if (getters.mayMiss) {
            const v = propLookupForVariant(ctx, newState, variant, instr, loc);
            if (v && v.kind !== D.V.BOTTOM) {
              joined = joined ? D.join(joined, v) : v;
            }
          }
        } else {
          const v = propLookupForVariant(ctx, newState, variant, instr, loc);
          if (v && v.kind !== D.V.BOTTOM) {
            joined = joined ? D.join(joined, v) : v;
          }
        }
      }
      return D.setReg(newState, instr.dest, joined || D.bottom());
    }
    if (obj && obj.kind === D.V.DISJUNCT && variants.length !== rawVariants.length) {
      let joined = null;
      for (const variant of variants) {
        const v = propLookupForVariant(ctx, state, variant, instr, loc);
        if (v && v.kind !== D.V.BOTTOM) joined = joined ? D.join(joined, v) : v;
      }
      return D.setReg(state, instr.dest, joined || D.bottom());
    }
    const result = D.disjunctMap(obj, (variant) =>
      propLookupForVariant(ctx, state, variant, instr, loc));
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
      return { found: false, endsAtNull: false };
    }
    const targetMap = mapName || 'fields';
    const db = ctx ? ctx.typeDB : null;
    const visited = new Set();
    const work = [];
    let allEndAtNull = true;
    let foundVal = null;
    let anyFound = false;
    let anyMissed = false;
    for (let i = 0; i < startProtos.length; i++) {
      const p = startProtos[i];
      if (p === null) {
        anyMissed = true;
      } else if (typeof p === 'string') {
        work.push(p);
      } else {
        allEndAtNull = false;
        anyMissed = true;
      }
    }
    const bodyMap = targetMap === 'symbols' ? 'protoSymbols' : 'protoFields';
    while (work.length > 0) {
      const curId = work.pop();
      if (visited.has(curId)) continue;
      visited.add(curId);
      const c = D.overlayGet(state.heap, curId);
      if (c) {
        const isBuiltinProto = typeof curId === 'string' && curId.startsWith('builtin:');
        const hit = D.cellMapGet(c, targetMap, propName);
        if (hit !== undefined) {
          const taggedHit = isBuiltinProto ? tagProtoPollutionRead(ctx, hit, curId, propName, loc) : hit;
          foundVal = foundVal ? D.join(foundVal, taggedHit, db) : taggedHit;
          anyFound = true;
          continue;
        }
        if (targetMap === 'fields' && typeof propName === 'string' && propName.length > 0) {
          const cw = D.cellMeta(c, 'computedWrite');
          if (cw && cw.kind !== D.V.BOTTOM) {
            const builtinOwner = isBuiltinProto ? curId.slice(8, curId.indexOf('.')) : null;
            const skipBuiltinMember = isBuiltinProto && (
              propName === 'constructor' || propName === '__proto__' ||
              (builtinOwner && db && TDB.lookupMethod(db, builtinOwner, propName))
            );
            const cwKey = D.cellMeta(c, 'computedWriteKey');
            if (!skipBuiltinMember && cwKeyCouldMatchProp(cwKey, propName)) {
              const taggedCw = isBuiltinProto ? tagProtoPollutionRead(ctx, cw, curId, propName, loc) : cw;
              foundVal = foundVal ? D.join(foundVal, taggedCw, db) : taggedCw;
              anyFound = true;
              anyMissed = true;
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
            if (c.protoUnknown) { allEndAtNull = false; anyMissed = true; }
            for (let i = 0; i < nextProtos.length; i++) {
              const np = nextProtos[i];
              if (np === null) anyMissed = true;
              else if (typeof np === 'string' && !visited.has(np)) work.push(np);
            }
          } else {
            const pp = classProtoParentId(state, curId);
            if (typeof pp === 'string') {
              if (!visited.has(pp)) work.push(pp);
            } else if (pp === null) {
              anyMissed = true;
            } else {
              allEndAtNull = false;
              anyMissed = true;
            }
          }
          continue;
        }
      }
      if (!c) {
        allEndAtNull = false;
        anyMissed = true;
        continue;
      }
      if (curId === 'builtin:Object.prototype') {
        allEndAtNull = false;
        anyMissed = true;
        continue;
      }
      const nextProtos = D.cellProtos(c);
      if (nextProtos.length === 0 || c.protoUnknown) {
        allEndAtNull = false;
        anyMissed = true;
      }
      for (let i = 0; i < nextProtos.length; i++) {
        const np = nextProtos[i];
        if (np === null) {
          anyMissed = true;
        } else if (typeof np === 'string' && !visited.has(np)) {
          work.push(np);
        }
      }
    }
    if (anyFound) {
      const val = anyMissed && foundVal
        ? D.join(foundVal, D.concrete(undefined, undefined, loc), db)
        : foundVal;
      return { found: true, value: val, endsAtNull: allEndAtNull };
    }
    return { found: false, endsAtNull: allEndAtNull };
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
        if (cell && !endsAtNullProto && symProtos.length > 0) {
          const protoHit = lookupInProtoChain(state, symProtos, instr.propName, 'symbols', ctx, loc);
          if (protoHit.found) return protoHit.value;
          if (protoHit.endsAtNull && !cell.protoUnknown && obj.objId !== 'builtin:Object.prototype') endsAtNullProto = true;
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
          if (userDef !== undefined) return userDef;
        }
        if (instr.propName === 'iterator' && !endsAtNullProto && cell &&
            (cell.kind === 'Array' || cell.kind === 'Arguments' || cell.kind === 'TypedArray' ||
             cell.kind === 'Map' || cell.kind === 'Set' || cell.kind === 'Generator' ||
             cell.kind === 'Iterator' || cell.kind === 'URLSearchParams' ||
             cell.kind === 'Headers' || cell.kind === 'FormData' || builtinType === 'Array')) {
          return D.boundMethod(builtinType === 'Object' ? 'Array' : builtinType, DEFAULT_ITERATOR_METHOD,
            loc, obj.labels, obj.assumptionIds);
        }
        return D.concrete(undefined, undefined, loc);
      }
      if (obj.kind === D.V.CLOSURE && obj.fnCell) {
        const fnHeapCell = D.overlayGet(state.heap, obj.fnCell);
        const ownSym = D.cellMapGet(fnHeapCell, 'symbols', instr.propName);
        if (ownSym !== undefined) return ownSym;
        const userFn = lookupUserBuiltinProto(ctx, state, 'Function', instr.propName, 'symbols', loc);
        if (userFn !== undefined) return userFn;
        return D.concrete(undefined, undefined, loc);
      }
      if (obj.kind === D.V.OPAQUE) {
        if (obj.boundCall && obj.fnCell) {
          const fnHeapCell = D.overlayGet(state.heap, obj.fnCell);
          const ownSym = D.cellMapGet(fnHeapCell, 'symbols', instr.propName);
          if (ownSym !== undefined) return ownSym;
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
      const cell = D.overlayGet(state.heap, obj.objId);
      if (instr.propName === '__proto__' && (!cell || !hasOwn(cell.fields, '__proto__'))) {
        if (obj.objId === 'builtin:Object.prototype') {
          return D.concrete(null, 'null', loc);
        }
        const protos = cell ? D.cellProtos(cell) : [];
        if (protos.length > 0) {
          let pAcc = null;
          for (let pi = 0; pi < protos.length; pi++) {
            const pVal = protos[pi] === null
              ? D.concrete(null, 'null', loc)
              : D.withProtoPath(D.objectRef(protos[pi], protoRefTypeName(state, protos[pi]), loc), ['__proto__']);
            pAcc = pAcc ? D.join(pAcc, pVal, ctx.typeDB) : pVal;
          }
          if (cell.protoUnknown) {
            const defP = D.withProtoPath(D.objectRef('builtin:Object.prototype', 'Object', loc), ['__proto__']);
            pAcc = pAcc ? D.join(pAcc, defP, ctx.typeDB) : defP;
          }
          return pAcc;
        }
        if (obj.objId === 'builtin:AsyncFunction.prototype' ||
            obj.objId === 'builtin:GeneratorFunction.prototype' ||
            obj.objId === 'builtin:AsyncGeneratorFunction.prototype') {
          return D.withProtoPath(D.objectRef('builtin:Function.prototype', 'Function', loc), ['__proto__']);
        }
        if (obj.objId === 'builtin:Generator.prototype') {
          return D.withProtoPath(D.objectRef('builtin:Iterator.prototype', 'Object', loc), ['__proto__']);
        }
        if (obj.objId === 'builtin:AsyncGenerator.prototype') {
          return D.withProtoPath(D.objectRef('builtin:AsyncIterator.prototype', 'Object', loc), ['__proto__']);
        }
        if (cell || (typeof obj.objId === 'string' && obj.objId.startsWith('builtin:'))) {
          return D.withProtoPath(D.objectRef('builtin:Object.prototype', 'Object', loc), ['__proto__']);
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
      const lookupAfterOwn = (skipOwnNumericSummary) => {
        // `C.prototype` of a class, and class-body members read through it.
        if (cell && cell.kind === 'Class' && instr.propName === 'prototype') {
          return D.objectRef(obj.objId + CLASS_PROTO_SUFFIX, 'Object', loc);
        }
        const viaClassBody = classBodyMember(state, obj.objId, instr.propName, 'protoFields');
        if (viaClassBody !== undefined) return viaClassBody;
        // Walk live `cell.proto` / `cell.protos` prototype DAG (`Object.create(p)`,
        // `new UserCtor()`, `Object.setPrototypeOf(o, p)`) before built-in prototype methods.
        // `builtin:Object.prototype` has `proto: null` (top of the prototype chain),
        // yet its own built-in `Object.prototype.*` methods still resolve via TypeDB.
        let endsAtNullProto = !!(cell && cell.nullProto && !cell.protoUnknown && obj.objId !== 'builtin:Object.prototype');
        const fieldProtos = cell ? D.cellProtos(cell) : [];
        if (cell && !endsAtNullProto && fieldProtos.length > 0) {
          const protoHit = lookupInProtoChain(state, fieldProtos, instr.propName, 'fields', ctx, loc);
          if (protoHit.found) return protoHit.value;
          if (protoHit.endsAtNull && !cell.protoUnknown && obj.objId !== 'builtin:Object.prototype') endsAtNullProto = true;
        }
        // The built-in type whose prototype this object inherits from.
        const db = ctx.typeDB;
        const isClassCell = !!(cell && cell.kind === 'Class');
        const builtinType = isClassCell ? 'Function'
          : ((cell && cell.builtinBase) ? cell.builtinBase
            : (((cell && cell.kind === 'Array') || obj.typeName === 'Array') ? 'Array'
              : ((obj.typeName && dbType(db, obj.typeName)) ? obj.typeName
                : ((cell && cell.kind && cell.kind !== 'object' && dbType(db, cell.kind)) ? cell.kind : 'Object'))));
        if (!endsAtNullProto) {
          const userDef = lookupUserBuiltinProto(ctx, state, builtinType, instr.propName, undefined, loc);
          if (userDef !== undefined) return userDef;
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
        const anyVal = D.cellMeta(cell, 'any');
        if (!propAbsentOwn && cell && (cell.kind === 'Array' || cell.kind === 'Arguments' || cell.kind === 'TypedArray') &&
            /^\d+$/.test(instr.propName) &&
            (!skipOwnNumericSummary || !!D.cellMeta(cell, 'widened'))) {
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
            const definitelyInBounds = !!(lenV && (
              (lenV.kind === D.V.CONCRETE && typeof lenV.value === 'number' && numIdx < lenV.value) ||
              (lenV.kind === D.V.INTERVAL && typeof lenV.lo === 'number' && numIdx < lenV.lo)
            ));
            return definitelyInBounds ? taAny : D.join(taAny, D.concrete(undefined, undefined, loc));
          }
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
            if (v && v.kind !== D.V.BOTTOM) opJoined = opJoined ? D.join(opJoined, v) : v;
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
          if (builtinType !== 'Object' && builtinType !== 'Array' && builtinType !== obj.typeName) {
            const bdesc = TDB.lookupProp(db, builtinType, instr.propName);
            if (bdesc) {
              return D.opaque(obj.assumptionIds || [], bdesc.readType || null, loc, obj.labels);
            }
            if (TDB.lookupMethod(db, builtinType, instr.propName)) {
              return D.boundMethod(builtinType, instr.propName, loc, obj.labels, obj.assumptionIds);
            }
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
            let cwOut = D.join(computedW, D.concrete(undefined, undefined, loc));
            if (obj.labels && obj.labels.size > 0) {
              cwOut = D.join(cwOut, D.opaque(obj.assumptionIds || [], null, loc, obj.labels));
            }
            return cwOut;
          }
        }
        if (obj.labels && obj.labels.size > 0) {
          return D.opaque(obj.assumptionIds || [], null, loc, obj.labels);
        }
        if (endsAtNullProto) return D.concrete(undefined, undefined, loc);
        if (instr.propName === 'constructor') {
          // Instance of a user class: the class object itself.
          if (cell && Array.isArray(cell.classChain) && cell.classChain.length > 0) {
            const clsId = cell.classChain[cell.classChain.length - 1];
            const clsCell = D.overlayGet(state.heap, clsId);
            return D.objectRef(clsId, 'class:' + ((clsCell && clsCell.typeName) || 'anon'), loc);
          }
          // Instance of a user constructor function (`cell.proto` / `cell.protos`
          // holds its prototype object): not tracked back to the closure.
          const userMade = !!(cell && D.cellProtoIds(cell).some(p => !p.startsWith('builtin:')));
          const ctorVal = userMade ? null : builtinCtorValue(ctx, builtinType, loc);
          if (ctorVal) return D.withProtoPath(ctorVal, ['constructor']);
          return unknownBuiltinMember(obj, builtinType, instr.propName, loc);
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
            if (any) return D.join(any, D.concrete(undefined, undefined, loc));
          }
          return D.concrete(undefined, undefined, loc);
        }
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
        const outVars = [];
        for (let pi = 0; pi < parts.length; pi++) {
          let v = D.opaque(chainIds, parts[pi], loc, obj.labels);
          if (obj.jsonDecoded && !(ctx && ctx._opaqueMetaMutated)) {
            v = Object.freeze(Object.assign({}, v, { jsonDecoded: true }));
          }
          if (sym && parts[pi] === 'String') v = D.withFormula(v, sym);
          outVars.push(v);
        }
        return outVars.length === 1 ? outVars[0] : D.disjunct(outVars, loc);
      };
      const opaqueOwnFallback = () => {
        const chainIds = obj.assumptionIds ? obj.assumptionIds.slice() : [];
        const isArrNumProp = obj.typeName === 'Array' && /^\d+$/.test(instr.propName);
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
          if (obj.jsonDecoded && !(ctx && ctx._opaqueMetaMutated) &&
              (instr.isOwnKey || !KNOWN_JSON_PROTO_PROPS.has(instr.propName))) {
            v = Object.freeze(Object.assign({}, v, { jsonDecoded: true }));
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
        let out = D.opaque(chainIds, null, loc, obj.labels);
        if (obj.jsonDecoded && !(ctx && ctx._opaqueMetaMutated) &&
            (instr.isOwnKey || !KNOWN_JSON_PROTO_PROPS.has(instr.propName))) {
          out = Object.freeze(Object.assign({}, out, { jsonDecoded: true }));
        } else if ((obj.jsonDecoded || obj.jsonOrProto) && !(ctx && ctx._opaqueMetaMutated) &&
            instr.propKind !== 'symbol' &&
            (obj.typeName === 'Object' || obj.typeName === 'Array' || obj.typeName === 'Function')) {
          out = Object.freeze(Object.assign({}, out, { jsonOrProto: true }));
        }
        return out;
      };
      if (db && obj.typeName) {
        if (instr.propName === 'prototype') {
          // `X.prototype` of a built-in constructor is a real heap object
          // analysed code can extend (`String.prototype.fmt = …`).
          const instType = builtinInstanceTypeOfCtor(db, obj);
          if (instType) {
            const viaCtor = !!((obj._protoPath && obj._protoPath.indexOf('constructor') !== -1) ||
              obj.implicitProtoKey === 'constructor');
            const ref = D.objectRef(builtinProtoId(instType), instType, loc);
            return D.withProtoPath(ref, [viaCtor ? 'constructor.prototype' : (instType + '.prototype')]);
          }
        }
        // ECMA-262 §10.1.8.1 (OrdinaryGet): own properties always take
        // precedence over [[Prototype]]. Proven own keys (`Object.keys(o)`)
        // never consult built-in prototypes; Opaque receivers that may hold
        // arbitrary own properties (JSON.parse results, generic Objects,
        // indexed Strings/Arrays, or tainted non-primitive objects) must join
        // their own-property fallback with any inherited prototype value.
        const userDef = instr.isOwnKey
          ? undefined
          : lookupUserBuiltinProto(ctx, state, obj.typeName, instr.propName, undefined, loc);
        if (userDef !== undefined) {
          const isStrIdx = obj.typeName === 'String' && /^\d+$/.test(instr.propName);
          const isJsonArrNonIdx = !!(obj.typeName === 'Array' && obj.jsonDecoded &&
            !(ctx && ctx._opaqueMetaMutated) && !/^\d+$/.test(instr.propName));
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
            (KNOWN_PRIM_PROTO_PROPS[obj.typeName] || obj.typeName === 'Function') &&
            !builtinProtoHasUnknown(state, obj.typeName)) {
          const ctorVal = builtinCtorValue(ctx, obj.typeName, loc);
          if (ctorVal) return ctorVal;
        }
        // ECMA-262 §25.5.1 + §23.1.3.1: JSON.parse arrays only create integer-index
        // own properties (`0`, `1`, ...) + `length`, never an own `constructor`, and
        // `Array.prototype.constructor` shadows `Object.prototype.constructor`.
        if (instr.propName === 'constructor' &&
            obj.typeName === 'Array' && obj.jsonDecoded && !(ctx && ctx._opaqueMetaMutated)) {
          const ac = state && state.heap ? D.overlayGet(state.heap, 'builtin:Array.prototype') : null;
          const arrProtoUnknown = !!(ac && (D.cellMeta(ac, 'any') || D.cellMeta(ac, 'widened') ||
            D.cellMeta(ac, 'computedWrite') || D.cellMeta(ac, 'opaqueSource') ||
            (ac.deleted && ac.deleted.has('constructor'))));
          if (!arrProtoUnknown) {
            const ctorVal = builtinCtorValue(ctx, 'Array', loc);
            if (ctorVal) return ctorVal;
          }
        }
        const knownOpaquePrim = KNOWN_PRIM_PROTO_PROPS[obj.typeName] ||
          (CLOSED_ERROR_OPAQUE_TYPES.has(obj.typeName) ? KNOWN_ERROR_PROTO_SET : null);
        if (knownOpaquePrim && !knownOpaquePrim.has(instr.propName) &&
            !builtinProtoHasUnknown(state, obj.typeName) &&
            !(CLOSED_ERROR_OPAQUE_TYPES.has(obj.typeName) && builtinProtoHasUnknown(state, 'Error'))) {
          const isStrIdx = obj.typeName === 'String' && /^\d+$/.test(instr.propName);
          if (!isStrIdx) {
            return D.concrete(undefined, undefined, loc);
          }
        }
        const knownCtorProps = KNOWN_BUILTIN_CTOR_PROPS[obj.typeName];
        if (knownCtorProps && !knownCtorProps.has(instr.propName) &&
            !builtinProtoHasUnknown(state, 'Function')) {
          const tdCtor = dbType(db, obj.typeName);
          const globalCellKey = (tdCtor && typeof tdCtor.builtinName === 'string')
            ? ('dom:global:' + tdCtor.builtinName) : null;
          const globalCellVal = globalCellKey ? domCellRead(state, globalCellKey, instr.propName) : null;
          if (globalCellVal) return globalCellVal;
          const gc = globalCellKey && state.heap ? D.overlayGet(state.heap, globalCellKey) : null;
          const gcUnknown = !!(gc && (D.cellMeta(gc, 'any') || D.cellMeta(gc, 'widened') ||
            D.cellMeta(gc, 'computedWrite') || D.cellMeta(gc, 'opaqueSource')));
          if (!gcUnknown) {
            return D.concrete(undefined, undefined, loc);
          }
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
      if (knownSet && !knownSet.has(instr.propName) && !builtinProtoHasUnknown(state, primType)) {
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
      if (instr.propName === '__proto__') {
        const fn = obj.functionId && ctx && ctx.module ? getFunctionById(ctx.module, obj.functionId) : null;
        if (fn && fn.isAsync && fn.isGenerator) return D.withProtoPath(D.objectRef('builtin:AsyncGeneratorFunction.prototype', 'Object', loc), ['__proto__']);
        if (fn && fn.isGenerator) return D.withProtoPath(D.objectRef('builtin:GeneratorFunction.prototype', 'Object', loc), ['__proto__']);
        if (fn && fn.isAsync) return D.withProtoPath(D.objectRef('builtin:AsyncFunction.prototype', 'Object', loc), ['__proto__']);
        return D.withProtoPath(D.objectRef('builtin:Function.prototype', 'Function', loc), ['__proto__']);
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
      const userFn = lookupUserBuiltinProto(ctx, state, 'Function', instr.propName, undefined, loc);
      if (userFn !== undefined) return userFn;
      const db = ctx.typeDB;
      if (db && TDB.lookupMethod(db, 'Function', instr.propName)) {
        return D.boundMethod('Function', instr.propName, loc);
      }
      return functionMemberFallback(ctx, obj, instr.propName, loc);
    }
    // Mixed OneOf / Top: opaque result.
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

  // The constructor global of a built-in instance type (`"".constructor`
  // is `String`), resolved through the TypeDB roots.
  function builtinCtorValue(ctx, instanceType, loc) {
    const db = ctx.typeDB;
    const rootType = dbRoot(db, instanceType);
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
      const ctorVal = builtinCtorValue(ctx, 'Function', loc);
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

  // `X.prototype` for a TypeDB constructor / interface global: the
  // instance type is what `new X()` returns, else the declared
  // `builtinName`.
  function builtinInstanceTypeOfCtor(db, ctorVal) {
    if (!db || !ctorVal || !ctorVal.typeName) return null;
    const td = dbType(db, ctorVal.typeName);
    if (!td) return null;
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
    const out = [];
    const seen = new Set();
    const pushPath = (arr) => {
      const k = arr.join('.');
      if (!seen.has(k)) { seen.add(k); out.push(Object.freeze(arr)); }
    };
    const pps = targetVariant && Array.isArray(targetVariant._protoPath) ? targetVariant._protoPath : null;
    if (pps && pps.length > 0) {
      for (let i = 0; i < pps.length; i++) {
        const tag = pps[i];
        if (tag === '__proto__') pushPath(['__proto__']);
        else if (tag === 'constructor.prototype') pushPath(['constructor', 'prototype']);
        else if (tag) pushPath([tag]);
      }
    }
    if (out.length === 0 && targetVariant && targetVariant.implicitProtoKey) {
      if (targetVariant.implicitProtoKey === '__proto__') pushPath(['__proto__']);
      else if (targetVariant.implicitProtoKey === 'prototype') pushPath(['constructor', 'prototype']);
    }
    if (out.length === 0) {
      const fallbackName = (typeof targetObjId === 'string' && targetObjId.startsWith('builtin:'))
        ? targetObjId.slice('builtin:'.length)
        : 'Object.prototype';
      pushPath([fallbackName]);
    }
    return out;
  }

  // Record provenance whenever a tainted write mutates a built-in prototype
  // cell (`builtin:Object.prototype`, `builtin:Array.prototype`, …).
  // Zero overhead when built-in prototypes are untouched.
  function recordProtoPollutionWrite(ctx, targetObjId, targetVariant, propName, keyVal, val, loc) {
    if (!ctx || typeof targetObjId !== 'string' || !targetObjId.startsWith('builtin:')) return;
    if (!val || !val.labels || val.labels.size === 0) return;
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
    const valLabels = Array.from(val.labels);
    const locKey = loc ? (loc.file + ':' + loc.pos) : '';
    for (let ki = 0; ki < keyPaths.length; ki++) {
      const kp = keyPaths[ki];
      const dupKey = targetName + '|' + (writeProp || '') + '|' + kp.join('.') + '|' + locKey + '|' + (writeKeySymbol || '');
      let existing = null;
      for (let i = 0; i < list.length; i++) {
        if (list[i]._key === dupKey) { existing = list[i]; break; }
      }
      if (existing) {
        for (let li = 0; li < valLabels.length; li++) existing.valLabels.add(valLabels[li]);
      } else {
        list.push({
          _key: dupKey,
          target: targetName,
          keyPath: kp,
          writeProp,
          writeKeySymbol,
          writeLoc: loc || null,
          valLabels: new Set(valLabels),
        });
      }
    }
  }

  // Tag a tainted value inherited from a polluted built-in prototype cell with
  // structured `prototype-pollution` `ViaStep` records.
  function tagProtoPollutionRead(ctx, val, protoObjId, propName, loc) {
    if (!ctx || !ctx._protoWrites || !val || !val.labels || val.labels.size === 0) return val;
    if (typeof protoObjId !== 'string' || !protoObjId.startsWith('builtin:')) return val;
    const writes = ctx._protoWrites.get(protoObjId);
    if (!writes || writes.length === 0) return val;
    const readProp = (typeof propName === 'string' && propName.length > 0) ? propName : null;
    const steps = [];
    for (let i = 0; i < writes.length; i++) {
      const w = writes[i];
      if (w.writeProp !== null && readProp !== null && w.writeProp !== readProp) continue;
      let labelMatch = false;
      for (const l of val.labels) {
        if (w.valLabels.has(l)) { labelMatch = true; break; }
      }
      if (!labelMatch) continue;
      steps.push(Object.freeze({
        kind: 'prototype-pollution',
        target: w.target,
        property: readProp || w.writeProp || null,
        keyPath: w.keyPath,
        writeLoc: w.writeLoc || null,
        readLoc: loc || null,
        writeKeySymbol: w.writeKeySymbol || null,
      }));
    }
    if (steps.length === 0) return val;
    return D.withVia(val, steps);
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
      if (targetMap === 'fields' && cell && typeof propName === 'string' && propName.length > 0 &&
          !hasSpecMember && propName !== 'constructor' && propName !== '__proto__') {
        const cw = D.cellMeta(cell, 'computedWrite');
        if (cw && cw.kind !== D.V.BOTTOM) {
          const cwKey = D.cellMeta(cell, 'computedWriteKey');
          if (cwKeyCouldMatchProp(cwKey, propName)) {
            const taggedCw = tagProtoPollutionRead(ctx, cw, protoId, propName, loc);
            return D.join(taggedCw, D.concrete(undefined, undefined, null), db);
          }
        }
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
  async function applyGetIndex(ctx, state, instr) {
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
    if (!instr.superProp && state.dynIdx) {
      const oRef = resolveDynRef(ctx, state, instr.object);
      const kRef = resolveDynRef(ctx, state, instr.key);
      if (oRef && kRef) {
        const dk = oRef.key + '\0' + kRef.key;
        if (hasOwn(state.dynIdx, dk)) {
          dynEntry = state.dynIdx[dk];
          if (!dynEntry.partial) {
            return D.setReg(state, instr.dest, dynEntry.val);
          }
        }
      }
    }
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
      let newState = state;
      const dynCovId = (v) => {
        if (!v) return null;
        if (v.kind === D.V.OBJECT && v.objId) return v.objId;
        if (v.kind === D.V.OPAQUE && v.typeName === 'GlobalObjectCtor') return 'ctor:GlobalObjectCtor';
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
      for (const variant of iterVariants) {
        const covId = dynEntry && dynEntry.coveredObjIds ? dynCovId(variant) : null;
        if (covId && dynEntry.coveredObjIds.indexOf(covId) !== -1) {
          if (!usedDynCovered) {
            usedDynCovered = true;
            if (dynEntry.val && dynEntry.val.kind !== D.V.BOTTOM) {
              collected.push(dynEntry.val);
            }
          }
          continue;
        }
        newState = await indexLookupForVariant(ctx, newState, variant, instr, loc, key);
        const v = D.getReg(newState, instr.dest);
        if (v && v.kind !== D.V.BOTTOM) {
          collected.push(v);
        }
      }
      return D.setReg(newState, instr.dest, collected.length > 0 ? D.joinMany(collected, ctx.typeDB) : D.bottom());
    }
    const singleCovId = dynEntry && dynEntry.coveredObjIds
      ? ((obj && obj.kind === D.V.OBJECT && obj.objId) ? obj.objId
        : (obj && obj.kind === D.V.OPAQUE && obj.typeName === 'GlobalObjectCtor' ? 'ctor:GlobalObjectCtor' : null))
      : null;
    if (singleCovId && dynEntry.coveredObjIds.indexOf(singleCovId) !== -1) {
      return D.setReg(state, instr.dest, dynEntry.val);
    }
    return await indexLookupForVariant(ctx, state, obj, instr, loc, key);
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

    const exactKStr = exactStrKey(key);
    // Case 1: concrete heap object, concrete scalar key (or well-known Symbol key
    // or exact-length strPattern Opaque key).
    // Honour getters before falling back to direct field/symbol lookup.
    if (obj && obj.kind === D.V.OBJECT && key &&
        (exactKStr !== null || (key.kind === D.V.OPAQUE && key.typeName === 'Symbol'))) {
      const isSymKey = key.kind === D.V.OPAQUE && key.typeName === 'Symbol';
      const keyStr = isSymKey ? (key.symbolName || 'any') : exactKStr;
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
          const protoIds = ['builtin:String.prototype', 'builtin:Object.prototype'];
          for (let pi = 0; pi < protoIds.length && !canMatch; pi++) {
            const pc = D.overlayGet(state.heap, protoIds[pi]);
            if (!pc) continue;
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
      const cell = D.overlayGet(state.heap, obj.objId);
      if (cell && cell.fields) {
        const lookup = (keyStr) => propLookupForVariant(ctx, state, obj, {
          object: instr.object, propName: keyStr, dest: instr.dest,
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
          const rangeSpansMissing =
            maxFieldKey === null ||
            key.lo < 0 ||
            key.hi > maxFieldKey ||
            (Number.isFinite(key.lo) && Number.isFinite(key.hi) &&
              (Math.floor(key.hi) - Math.ceil(key.lo) + 1) > inRangeCount);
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
        const isArrayCell = cell.kind === 'Array' || cell.kind === 'Arguments' || obj.typeName === 'Array';
        const readKeyPat = strPatternOfKey(key);
        const collected = [];
        for (const k in cell.fields) {
          if (isArrayCell && k === 'length') continue;
          if (readKeyPat && !strPatternMatches(readKeyPat, k)) continue;
          if (!numericKeyCouldMatchProp(key, k)) continue;
          const fv = cell.fields[k];
          if (!fv) continue;
          collected.push(fv);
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
            const tagImplicit = (v, ipk) => {
              const withPath = D.withProtoPath(v, [ipk]);
              return keyIsPrim ? Object.freeze(Object.assign({}, withPath, { implicitProtoKey: ipk })) : withPath;
            };
            if (!(cell.fields && hasOwn(cell.fields, '__proto__')) &&
                nonOwnKeyCouldBeSpecial('__proto__', '!__proto__', !protoEnumHas('__proto__'))) {
              if (protos.length > 0) {
                for (let pi = 0; pi < protos.length; pi++) {
                  if (protos[pi] !== null) {
                    collected.push(tagImplicit(D.objectRef(protos[pi], protoRefTypeName(state, protos[pi]), loc), '__proto__'));
                  }
                }
                if (cell.protoUnknown) collected.push(tagImplicit(D.objectRef(defProto, defProtoType, loc), '__proto__'));
              } else {
                collected.push(tagImplicit(D.objectRef(defProto, defProtoType, loc), '__proto__'));
              }
            }
            if (!(cell.fields && hasOwn(cell.fields, 'constructor')) &&
                nonOwnKeyCouldBeSpecial('constructor', '!constructor', !protoEnumHas('constructor')) &&
                (protos.length === 0 || cell.protoUnknown || protos.indexOf(defProto) !== -1)) {
              collected.push(tagImplicit(D.opaque([], defCtorType, loc), 'constructor'));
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
            let anyProtoUnknown = !!cell.protoUnknown;
            for (let qi = 0; qi < pQueue.length; qi++) {
              const pid = pQueue[qi];
              const pc = D.overlayGet(state.heap, pid);
              if (!pc) continue;
              const isBuiltinPid = typeof pid === 'string' && pid.startsWith('builtin:');
              if (pc.protoUnknown) anyProtoUnknown = true;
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
              if (pc.getters) {
                for (const pk in pc.getters) {
                  if (keyIsForInOfObj && pc.nonEnum && pc.nonEnum.has(pk)) continue;
                  if (readKeyPat && !strPatternMatches(readKeyPat, pk)) continue;
                  if (!numericKeyCouldMatchProp(key, pk)) continue;
                  if (!cwKeyCouldMatchProp(key, pk)) continue;
                  collected.push(D.opaque([], null, loc));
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
              const nextProtos = D.cellProtos(pc);
              for (let npi = 0; npi < nextProtos.length; npi++) enqueueProto(nextProtos[npi]);
              if (!pc.nullProto && nextProtos.length === 0 && pid !== 'builtin:Object.prototype') {
                enqueueProto('builtin:Object.prototype');
              }
            }
            if (anyProtoUnknown) collected.push(D.opaque([], null, loc));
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
          const joined = D.joinMany(collected, ctx.typeDB);
          const a = ctx.assumptions.raise(
            REASONS.UNIMPLEMENTED,
            'imprecise-index: computed index read with opaque key, joining every field as a sound over-approximation',
            loc
          );
          const withIds = D.withAssumptionIds(joined, [a.id]);
          return D.setReg(state, instr.dest, withIds);
        }
        // Empty array / plain object cell with no data fields and no custom
        // prototype: reading an arbitrary index yields `undefined` (matching
        // the non-empty case above where known fields union with `undefined`).
        if ((isArrayCell || ((cell.kind === 'Object' || cell.kind === 'object') && !cell.proto && !cell.protos)) &&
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
      // Concrete key on an Opaque receiver: numeric indexing on a typed
      // iterable (`NodeList[0]`, `HTMLCollection[0]`, `FileList[0]`)
      // yields `iteratesType`; named property access (`document["cookie"]`,
      // `window["eval"]`, `el.dataset["token"]`) routes through
      // propLookupForVariant identically to dotted access.
      if (exactKStr !== null) {
        const keyStr = exactKStr;
        if (elemType && /^\d+$/.test(keyStr)) {
          return D.setReg(state, instr.dest,
            attachForInKeySan(D.opaque(obj.assumptionIds, elemType, loc, obj.labels)));
        }
        const recvRefTok = (obj.jsonDecoded && instr && instr.object != null)
          ? resolveOwnKeyRefToken(ctx, state, instr.object, false)
          : null;
        const isOwnKey = !!(recvRefTok && key && key.kind !== D.V.BOTTOM &&
          D.disjunctVariants(key).every(kv => kv && kv.ownKeyOf && kv.ownKeyOf.has(recvRefTok)));
        const v = propLookupForVariant(ctx, state, obj, {
          object: instr.object, propName: keyStr, dest: instr.dest, isOwnKey,
        }, loc);
        return D.setReg(state, instr.dest, v);
      }
      if (key && key.kind === D.V.ONE_OF && Array.isArray(key.values) && key.values.length > 0) {
        const collected = [];
        for (const kv of key.values) {
          const keyStr = String(kv);
          const v = (elemType && /^\d+$/.test(keyStr))
            ? attachForInKeySan(D.opaque(obj.assumptionIds, elemType, loc, obj.labels))
            : propLookupForVariant(ctx, state, obj, {
                object: instr.object, propName: keyStr, dest: instr.dest,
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
        const primRes = primIndexLookup(ctx, state, obj, obj.typeName, key, loc);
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
            const protoIds = ['builtin:Function.prototype', 'builtin:Object.prototype'];
            for (let pi = 0; pi < protoIds.length; pi++) {
              const pc = D.overlayGet(state.heap, protoIds[pi]);
              if (!pc || !pc.fields) continue;
              for (const pk in pc.fields) {
                if (!numericKeyCouldMatchProp(key, pk)) continue;
                const fv = pc.fields[pk];
                if (fv && fv.kind !== D.V.BOTTOM) out.push(fv);
              }
            }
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
        const isOwnKey = !!(recvRefTok && key && key.kind !== D.V.BOTTOM &&
          D.disjunctVariants(key).every(kv => kv && kv.ownKeyOf && kv.ownKeyOf.has(recvRefTok)));
        const elem = propLookupForVariant(ctx, state, obj, {
          object: instr.object, propName: '0', dest: instr.dest, isOwnKey,
        }, loc);
        return D.setReg(state, instr.dest, elem);
      }
      if (obj.elemTypes && obj.typeName === 'Array' && !elemType &&
          !(ctx && ctx._opaqueMetaMutated) && key && key.kind !== D.V.BOTTOM &&
          (key.kind === D.V.INTERVAL || (key.kind === D.V.OPAQUE && key.typeName === 'Number'))) {
        const parts = obj.elemTypes.split('|');
        const outVars = [];
        for (let pi = 0; pi < parts.length; pi++) {
          let v = D.opaque(obj.assumptionIds, parts[pi], loc, obj.labels);
          if (obj.jsonDecoded) v = Object.freeze(Object.assign({}, v, { jsonDecoded: true }));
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
      if ((obj.jsonDecoded || obj.jsonOrProto) && !(ctx && ctx._opaqueMetaMutated) && !elemType) {
        const recvRefTok = (instr && instr.object != null)
          ? resolveOwnKeyRefToken(ctx, state, instr.object, false)
          : null;
        const valIsJsonOrPrim = (v, allowFn) => {
          if (!v || v.kind === D.V.BOTTOM) return true;
          return D.disjunctVariants(v).every(vv => {
            if (!vv || vv.kind === D.V.BOTTOM) return true;
            if (vv.kind === D.V.CONCRETE) return vv.value === null || (typeof vv.value !== 'object' && typeof vv.value !== 'function');
            if (vv.kind === D.V.INTERVAL || vv.kind === D.V.STR_PATTERN) return true;
            if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values)) {
              return vv.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'));
            }
            if (allowFn && (vv.kind === D.V.CLOSURE || vv.kind === D.V.BOUND_METHOD || vv.boundCall)) return true;
            if (vv.kind === D.V.OPAQUE && (
                vv.jsonDecoded || (allowFn && vv.jsonOrProto) ||
                vv.typeName === 'String' || vv.typeName === 'Number' || vv.typeName === 'Boolean' ||
                (allowFn && (vv.typeName === 'Function' || vv.typeName === 'GlobalObjectCtor' || vv.typeName === 'GlobalArrayCtor')))) {
              return true;
            }
            if (allowFn && vv.kind === D.V.OBJECT && (vv.objId === 'builtin:Object.prototype' || vv.objId === 'builtin:Array.prototype')) {
              return true;
            }
            return false;
          });
        };
        const protoOnlyJson = (pid, enumOnly, allowFn) => {
          const pc = state && state.heap ? D.overlayGet(state.heap, pid) : null;
          if (!pc) return true;
          if (pc.getters && Object.keys(pc.getters).length > 0) return false;
          if (D.cellMeta(pc, 'any') && !valIsJsonOrPrim(D.cellMeta(pc, 'any'), allowFn)) return false;
          if (D.cellMeta(pc, 'computedWrite') && !valIsJsonOrPrim(D.cellMeta(pc, 'computedWrite'), allowFn)) return false;
          if (pc.fields) {
            for (const fk in pc.fields) {
              if (enumOnly && pc.nonEnum && pc.nonEnum.has(fk)) continue;
              if (!valIsJsonOrPrim(pc.fields[fk], allowFn)) return false;
            }
          }
          return true;
        };
        const keyIsForInJson = !!(obj.jsonDecoded && recvRefTok && key && key.kind !== D.V.BOTTOM &&
          D.disjunctVariants(key).every(kv => kv && kv.forInOf && kv.forInOf.has(recvRefTok)) &&
          protoOnlyJson('builtin:Object.prototype', true, false) && protoOnlyJson('builtin:Array.prototype', true, false));
        const keyIsOwnOrNum = !!(obj.jsonDecoded && key && key.kind !== D.V.BOTTOM && (
          key.kind === D.V.INTERVAL ||
          (key.kind === D.V.OPAQUE && key.typeName === 'Number') ||
          keyIsForInJson ||
          (recvRefTok && D.disjunctVariants(key).every(kv => kv && kv.ownKeyOf && kv.ownKeyOf.has(recvRefTok)))
        ));
        if (keyIsOwnOrNum) {
          fallbackVal = Object.freeze(Object.assign({}, fallbackVal, { jsonDecoded: true }));
        } else if ((obj.typeName === 'Object' || obj.typeName === 'Array' || obj.typeName === 'Function') &&
            key && key.kind !== D.V.BOTTOM &&
            !D.disjunctVariants(key).some(kv => kv && kv.kind === D.V.OPAQUE && kv.typeName === 'Symbol') &&
            protoOnlyJson('builtin:Object.prototype', false, true) &&
            protoOnlyJson('builtin:Array.prototype', false, true) &&
            protoOnlyJson('builtin:Function.prototype', false, true)) {
          fallbackVal = Object.freeze(Object.assign({}, fallbackVal, { jsonOrProto: true }));
        }
      }
      // ECMA-262 §20.1.2.15: dynamically indexing `%Object%` (`obj.constructor[key]`)
      // with an unguarded attacker-controlled key that can equal `'prototype'`
      // resolves `Object.prototype`.
      if (obj.typeName === 'GlobalObjectCtor' && keyCouldBeSpecial(key, 'prototype', '!prototype')) {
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
        const protoPathTag = (obj._protoPath && obj._protoPath.indexOf('constructor') !== -1) || obj.implicitProtoKey === 'constructor'
          ? ['constructor.prototype']
          : ['constructor.prototype'];
        const protoRef = D.withProtoPath(D.objectRef('builtin:Object.prototype', 'Object', loc), protoPathTag);
        fallbackVal = D.join(
          fallbackVal,
          keyIsPrimCtor ? Object.freeze(Object.assign({}, protoRef, { implicitProtoKey: 'prototype' })) : protoRef,
          ctx.typeDB
        );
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

    if (obj && obj.kind === D.V.BOUND_METHOD) {
      if (exactKStr !== null) {
        const v = propLookupForVariant(ctx, state, obj, {
          object: instr.object, propName: exactKStr, dest: instr.dest,
        }, loc);
        return D.setReg(state, instr.dest, v);
      }
      if (!builtinProtoHasUnknown(state, 'Function')) {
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
      if (!builtinProtoHasUnknown(state, pType)) {
        const primRes = primIndexLookup(ctx, state, obj, pType, key, loc);
        if (primRes) return D.setReg(state, instr.dest, primRes);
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
      out.push(D.objectRef('builtin:Function.prototype', 'Function', loc));
    }
    if (canMatchProp('constructor', '!constructor')) {
      const ctorVal = builtinCtorValue(ctx, 'Function', loc);
      if (ctorVal) out.push(ctorVal);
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
      const protoIds = ['builtin:Function.prototype', 'builtin:Object.prototype'];
      for (let pi = 0; pi < protoIds.length; pi++) {
        const pc = D.overlayGet(state.heap, protoIds[pi]);
        if (!pc) continue;
        if (pc.fields) {
          for (const pk in pc.fields) {
            if (readPat && !strPatternMatches(readPat, pk)) continue;
            if (!numericKeyCouldMatchProp(key, pk)) continue;
            const fv = pc.fields[pk];
            if (fv && fv.kind !== D.V.BOTTOM) out.push(fv);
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
    }
    return D.joinMany(out, ctx.typeDB);
  }

  function primIndexLookup(ctx, state, obj, primType, key, loc) {
    const knownProps = KNOWN_PRIM_PROTO_PROPS[primType];
    if (!knownProps) return null;
    const numOnly = isDefinitelyNumberVal(key);
    if (primType === 'String' && numOnly) {
      let ch = D.opaque(obj.assumptionIds || [], 'String', loc, obj.labels);
      if (obj.labels && obj.labels.size > 0) {
        const subF = TF.propagate('substring', TF.factsOfValue(obj));
        if (subF) ch = D.withSanitizedFor(ch, subF);
      }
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
        out.push(ch);
      }
      if (canMatchProp('length', null)) {
        out.push(obj.kind === D.V.CONCRETE && typeof obj.value === 'string'
          ? D.concrete(obj.value.length, 'number', loc)
          : D.interval(0, Infinity, loc, undefined, true));
      }
    }
    if (canMatchProp('__proto__', '!__proto__')) {
      out.push(D.objectRef('builtin:' + primType + '.prototype', primType, loc));
    }
    if (canMatchProp('constructor', '!constructor')) {
      const ctorVal = builtinCtorValue(ctx, primType, loc);
      if (ctorVal) out.push(ctorVal);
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
      const protoIds = ['builtin:' + primType + '.prototype', 'builtin:Object.prototype'];
      for (let pi = 0; pi < protoIds.length; pi++) {
        const pc = D.overlayGet(state.heap, protoIds[pi]);
        if (!pc) continue;
        if (pc.fields) {
          for (const pk in pc.fields) {
            if (readPat && !strPatternMatches(readPat, pk)) continue;
            if (!numericKeyCouldMatchProp(key, pk)) continue;
            const fv = pc.fields[pk];
            if (fv && fv.kind !== D.V.BOTTOM) out.push(fv);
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
    }
    return D.joinMany(out, ctx.typeDB);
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

  async function writePropCore(ctx, state, obj, propName, val, loc, forceWeak, propKind, receiverVal, defineOwnOnly) {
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
        } else if (variant && variant.kind === D.V.OPAQUE && ctx) {
          if (variant.typeName && variant.typeName.startsWith('Global')) {
            ctx._builtinProtoTouched = true;
          }
          const mayBeJsonTarget = !variant.domCell &&
            (variant.jsonDecoded || !variant.typeName || variant.typeName === 'Object' || variant.typeName === 'Array');
          if (mayBeJsonTarget && (propName === 'any' || (propName === 'toStringTag' && valueMayBeString(val)))) {
            ctx._opaqueMetaMutated = true;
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
        const cell = D.overlayGet(newState.heap, variant.objId);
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
          let protoMayHaveAccessors = false;
          for (const pv of D.disjunctVariants(pvRaw)) {
            if (pv && pv.kind === D.V.CONCRETE && pv.value === null) {
              protoSet.add(null);
            } else if (pv && pv.kind === D.V.OBJECT && pv.objId) {
              protoSet.add(pv.objId);
            } else if (pv && (pv.kind === D.V.TOP || pv.kind === D.V.OPAQUE)) {
              if (pv.kind === D.V.OPAQUE && pv.typeName && PRIMITIVE_OPAQUE_TYPES.has(pv.typeName)) {
                continue;
              }
              protoUnknown = true;
              if (!(pv.kind === D.V.OPAQUE &&
                  (pv.jsonDecoded || pv.typeName === 'Date' || pv.typeName === 'RegExp'))) {
                protoMayHaveAccessors = true;
              }
            }
          }
          if (cell && (protoSet.size > 0 || protoUnknown)) {
            const nextObj = Object.assign({}, cell);
            D.applyProtoSet(nextObj, protoSet, protoUnknown, protoMayHaveAccessors);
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
          if (cell.frozen ||
              (cell.nonWritable && cell.nonWritable.has(propName)) ||
              (cell.nonExtensible && !isExistingOwn)) {
            newState = markMayThrow(newState);
            continue;
          }
        }
        const oldVal = (cell && cell.fields) ? cell.fields[propName] : undefined;
        const writeVal = (useWeak && oldVal !== undefined) ? D.join(oldVal, val) : val;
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
          recordProtoPollutionWrite(ctx, variant.objId, variant, propName, null, val, loc);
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
            const bNextAny = bPrevAny ? D.join(bPrevAny, val) : val;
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
            const nv = unwrapPromiseValue(val);
            const exactN = (nv && nv.kind === D.V.CONCRETE && typeof nv.value === 'number' &&
              Number.isInteger(nv.value) && nv.value >= 0) ? nv.value : null;
            if (curCell && curCell.fields) {
              let nf = null;
              for (const k in curCell.fields) {
                const n = Number(k);
                if (!Number.isInteger(n) || n < 0 || String(n) !== k) continue;
                if (exactN !== null && n < exactN) continue;
                if (!nf) nf = Object.assign(Object.create(null), curCell.fields);
                if (exactN !== null && !useWeak) delete nf[k];
                else nf[k] = D.join(curCell.fields[k], D.concrete(undefined, undefined, loc));
              }
              if (nf) {
                newState = replaceHeapCell(newState, variant.objId, Object.freeze(Object.assign({}, curCell, {
                  fields: Object.freeze(nf),
                })), false);
              }
            }
          }
          const idx = Number(propName);
          if (Number.isInteger(idx) && idx >= 0 && String(idx) === propName) {
            const oldLen = cell.fields && cell.fields.length;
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
            (variant.jsonDecoded || !variant.typeName || variant.typeName === 'Object' || variant.typeName === 'Array') && (
            (propName === '__proto__' && propKind !== 'symbol' &&
              valueCanIntroduceCustomProto(newState, val)) ||
            (propKind === 'symbol' && (propName === 'any' || (propName === 'toStringTag' && valueMayBeString(val)))))) {
          ctx._opaqueMetaMutated = true;
        }
        const writeDomCell = variant.domCell || globalBuiltinCell;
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
    const keyMetaVal = (key && key.kind !== D.V.BOTTOM) ? key : D.opaque([], 'String', loc);
    const prevKey = scell ? D.cellMeta(scell, 'key:' + writeTypeKey) : null;
    const nextKey = prevUv
      ? (prevKey ? D.join(prevKey, keyMetaVal) : D.opaque([], 'String', loc))
      : keyMetaVal;
    cur = writeHeapMeta(cur, summaryCellId, 'key:' + writeTypeKey, nextKey);
    return cur;
  }

  // ECMA-262 §20.1.3.6 step 16: Object.prototype.toString only honors
  // `@@toStringTag` when `Type(tag) is String` (e.g. `t[Symbol.toStringTag] = void 0`
  // cannot install a custom tag).
  function valueMayBeString(val) {
    if (!val || val.kind === D.V.BOTTOM) return false;
    const vs = D.disjunctVariants(val);
    for (let i = 0; i < vs.length; i++) {
      const v = vs[i];
      if (!v || v.kind === D.V.BOTTOM) continue;
      if (v.kind === D.V.TOP || v.kind === D.V.STR_PATTERN) return true;
      if (v.kind === D.V.CONCRETE) {
        if (typeof v.value === 'string') return true;
        continue;
      }
      if (v.kind === D.V.ONE_OF) {
        if (Array.isArray(v.values) && v.values.some(x => typeof x === 'string')) return true;
        continue;
      }
      if (v.kind === D.V.OPAQUE) {
        if (!v.typeName || v.typeName === 'String') return true;
        continue;
      }
    }
    return false;
  }

  // True iff `val` could introduce a non-plain-JSON `[[Prototype]]` when assigned
  // to `__proto__` (ECMA-262 Annex B §B.2.2.1.2 ignores primitives, and `null`,
  // plain `{}`/`[]` inheriting standard prototypes, or `jsonDecoded` objects
  // can never introduce custom constructor prototypes like Date/RegExp/Buffer).
  function valueCanIntroduceCustomProto(state, val) {
    if (!val || val.kind === D.V.BOTTOM) return false;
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
        if (v.jsonDecoded) continue;
        if (v.typeName === 'String' || v.typeName === 'Number' || v.typeName === 'Boolean' ||
            v.typeName === 'Symbol' || v.typeName === 'BigInt') continue;
        return true;
      }
      if (v.kind === D.V.OBJECT && v.objId) {
        if (v.objId === 'builtin:Object.prototype' || v.objId === 'builtin:Array.prototype') continue;
        const c = state && state.heap ? D.overlayGet(state.heap, v.objId) : null;
        if (c && (c.kind === 'Object' || c.kind === 'object' || c.kind === 'Array') &&
            !c.protoUnknown && !c.classChain) {
          const ps = D.cellProtos(c);
          if (ps.every(p => p === null || p === 'builtin:Object.prototype' || p === 'builtin:Array.prototype')) {
            continue;
          }
        }
        return true;
      }
      return true;
    }
    return false;
  }

  // Record a dynamic-key write onto an `OPAQUE` (DOM/host) target so expando
  // singleton keys (`sk:*`), `computedWrite` / `computedWriteKey`, and untracked
  // alias tracking stay sound across `o[k] = v`, `Object.defineProperty`,
  // `Reflect.set`, and `Object.assign`.
  function recordDynamicOpaqueWrite(ctx, state, variant, key, val, loc, isSingleDomTarget) {
    if (!variant || (variant.kind !== D.V.OPAQUE && variant.kind !== D.V.BOUND_METHOD) || !val || val.kind === D.V.BOTTOM) return state;
    if (variant.kind === D.V.BOUND_METHOD) {
      if (ctx) ctx._builtinProtoTouched = true;
      const bKey = boundMethodCellKey(variant);
      let cur = state;
      const dcell = D.overlayGet(cur.heap, bKey);
      const prevCw = dcell ? D.cellMeta(dcell, 'computedWrite') : null;
      cur = writeHeapMeta(cur, bKey, 'computedWrite', prevCw ? D.join(prevCw, val) : val);
      const keyMetaVal = (key && key.kind !== D.V.BOTTOM) ? key : D.opaque([], 'String', loc);
      const prevCwKey = dcell ? D.cellMeta(dcell, 'computedWriteKey') : null;
      const nextCwKey = prevCw
        ? (prevCwKey ? D.join(prevCwKey, keyMetaVal) : D.opaque([], 'String', loc))
        : keyMetaVal;
      cur = writeHeapMeta(cur, bKey, 'computedWriteKey', nextCwKey);
      return cur;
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
        (variant.jsonDecoded || !variant.typeName || variant.typeName === 'Object' || variant.typeName === 'Array') &&
        (((!key || keyCouldBeSpecial(key, '__proto__', '!__proto__')) &&
          valueCanIntroduceCustomProto(state, val)) ||
         (key && D.disjunctVariants(key).some(kv =>
           kv && kv.kind === D.V.OPAQUE && kv.typeName === 'Symbol' &&
           (!kv.symbolName || kv.symbolName === 'any' ||
            (kv.symbolName === 'toStringTag' && valueMayBeString(val))))))) {
      ctx._opaqueMetaMutated = true;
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
      cur = writeHeapMeta(cur, writeDomCell, 'computedWrite', prevCw ? D.join(prevCw, val) : val);
      const keyMetaVal = (key && key.kind !== D.V.BOTTOM) ? key : D.opaque([], 'String', loc);
      const prevCwKey = dcell ? D.cellMeta(dcell, 'computedWriteKey') : null;
      const nextCwKey = prevCw
        ? (prevCwKey ? D.join(prevCwKey, keyMetaVal) : D.opaque([], 'String', loc))
        : keyMetaVal;
      cur = writeHeapMeta(cur, writeDomCell, 'computedWriteKey', nextCwKey);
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
    const prevDynEntry = (state.dynIdx && preORef && preKRef)
      ? state.dynIdx[preORef.key + '\0' + preKRef.key]
      : null;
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
        if (cellId) {
          const cell = D.overlayGet(state.heap, cellId);
          if (!cell || (cell.kind !== 'Proxy' && cell.kind !== 'Array' && cell.kind !== 'URL' &&
              !cell.frozen && !cell.nonExtensible && !cell.nonWritable)) {
            let hasSetter = false;
            if (cell && cell.setters) {
              for (let ki = 0; ki < key.values.length; ki++) {
                if (hasOwn(cell.setters, String(key.values[ki]))) {
                  hasSetter = true; break;
                }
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
      return await writePropCore(ctx, state, obj, key.symbolName || 'any', val, loc, !key.symbolName, 'symbol', undefined, defineOwnOnly);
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
    const objVariants = D.disjunctVariants(obj);
    const isSingleDomTarget = objVariants.length === 1;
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
      if (variant.kind !== D.V.OBJECT) continue;
      let cell = D.overlayGet(cur.heap, variant.objId);
      if (typeof variant.objId === 'string' && variant.objId.startsWith('builtin:')) {
        ctx._builtinProtoTouched = true;
        if (!cell) {
          cell = Object.freeze({
            kind: 'Object',
            fields: Object.freeze(Object.create(null)),
            typeName: 'Object',
            origin: null,
          });
          cur = writeHeapCell(cur, variant.objId, cell);
        }
      }
      if (!cell || !cell.fields) continue;
      if (cell.frozen) {
        cur = markMayThrow(cur);
        continue;
      }
      if (typeof variant.objId === 'string' && variant.objId.startsWith('builtin:') && !cell.nonExtensible) {
        recordProtoPollutionWrite(ctx, variant.objId, variant, null, key, val, loc);
      }
      const isArr = cell.kind === 'Array' || variant.typeName === 'Array';
      let wroteAny = false;
      if (isArr && (D.cellMeta(cell, 'splitSource') || D.cellMeta(cell, 'splitSep'))) {
        const curCell = D.overlayGet(cur.heap, variant.objId);
        if (curCell) {
          cur = replaceHeapCell(cur, variant.objId, D.cellDeleteMeta(curCell, 'splitSource', 'splitSep'), false);
        }
      }
      if (key && key.kind === D.V.INTERVAL) {
        for (const k in cell.fields) {
          const n = Number(k);
          if (!Number.isFinite(n) || !Number.isInteger(n) || String(n) !== k) continue;
          if (n < key.lo || n > key.hi) continue;
          if (cell.nonWritable && cell.nonWritable.has(k)) { cur = markMayThrow(cur); continue; }
          cur = writeHeapField(cur, variant.objId, k, D.join(cell.fields[k], val));
          wroteAny = true;
        }
        if (cell.nonExtensible) {
          cur = markMayThrow(cur);
        } else if (!wroteAny) {
          const slot = Number.isFinite(key.lo) && key.lo >= 0 ? String(Math.floor(key.lo)) : '0';
          const prev = cell.fields[slot];
          cur = writeHeapField(cur, variant.objId, slot, prev ? D.join(prev, val) : val);
        }
      } else {
        const writeKeyPat = strPatternOfKey(key);
        for (const k in cell.fields) {
          if (isArr && k === 'length') continue;
          if (writeKeyPat && !strPatternMatches(writeKeyPat, k)) continue;
          if (!cwKeyCouldMatchProp(key, k)) continue;
          if (cell.nonWritable && cell.nonWritable.has(k)) { cur = markMayThrow(cur); continue; }
          cur = writeHeapField(cur, variant.objId, k, D.join(cell.fields[k], val));
          wroteAny = true;
        }
        if (cell.nonExtensible) {
          cur = markMayThrow(cur);
        } else if (isArr) {
          if (!wroteAny) cur = writeHeapField(cur, variant.objId, '0', val);
          const prevAny = D.cellMeta(cell, 'any');
          cur = writeHeapMeta(cur, variant.objId, 'any', prevAny ? D.join(prevAny, val) : val);
          const curLen = cell.fields.length;
          const minLen = (curLen && curLen.kind === D.V.CONCRETE && typeof curLen.value === 'number' && curLen.value >= 0)
            ? curLen.value
            : ((curLen && curLen.kind === D.V.INTERVAL && Number.isFinite(curLen.lo) && curLen.lo >= 0) ? curLen.lo : 0);
          cur = writeHeapField(cur, variant.objId, 'length', D.interval(minLen, Infinity, loc, undefined, true));
        } else {
          const prevCw = D.cellMeta(cell, 'computedWrite');
          cur = writeHeapMeta(cur, variant.objId, 'computedWrite', prevCw ? D.join(prevCw, val) : val);
          const keyMetaVal = (key && key.kind !== D.V.BOTTOM) ? key : D.opaque([], 'String', loc);
          const prevCwKey = D.cellMeta(cell, 'computedWriteKey');
          const nextCwKey = prevCw
            ? (prevCwKey ? D.join(prevCwKey, keyMetaVal) : D.opaque([], 'String', loc))
            : keyMetaVal;
          cur = writeHeapMeta(cur, variant.objId, 'computedWriteKey', nextCwKey);
          const prevOmit = D.cellMeta(cell, 'restOmit');
          if (prevOmit && prevOmit.kind === D.V.CONCRETE && typeof prevOmit.value === 'string') {
            const parts = prevOmit.value.split('\0').filter(Boolean);
            const kept = parts.filter(ok => !cwKeyCouldMatchProp(keyMetaVal, ok));
            if (kept.length !== parts.length) {
              const curCellO = D.overlayGet(cur.heap, variant.objId);
              if (curCellO) {
                const patchedO = kept.length > 0
                  ? D.cellWithMeta(curCellO, 'restOmit', D.concrete('\0' + kept.join('\0') + '\0', 'string', loc))
                  : D.cellDeleteMeta(curCellO, 'restOmit');
                cur = replaceHeapCell(cur, variant.objId, patchedO, false);
              }
            }
          }
          if (defineOwnOnly && keyCouldBeSpecial(key, '__proto__', '!__proto__')) {
            cur = writeHeapMeta(cur, variant.objId, 'definedOwnProto', D.concrete(true, 'boolean', loc));
          } else if (!defineOwnOnly && variant.objId !== 'builtin:Object.prototype' &&
              !cell.nullProto && !(cell.fields && hasOwn(cell.fields, '__proto__')) &&
              keyCouldBeSpecial(key, '__proto__', '!__proto__')) {
            // ECMA-262 §B.2.2.1.2: when a dynamic write `o[k] = v` may hit
            // `k === "__proto__"` on an object inheriting `Object.prototype`,
            // any object/null variant in `v` can become `o`'s `[[Prototype]]`.
            const pvRaw = unwrapPromiseValue(val);
            const addedProtos = [];
            for (const pv of D.disjunctVariants(pvRaw)) {
              if (pv && pv.kind === D.V.CONCRETE && pv.value === null) {
                addedProtos.push(null);
              } else if (pv && pv.kind === D.V.OBJECT && pv.objId && pv.objId !== variant.objId) {
                addedProtos.push(pv.objId);
              }
            }
            if (addedProtos.length > 0) {
              const curCell = D.overlayGet(cur.heap, variant.objId);
              if (curCell && !curCell.frozen && !curCell.nonExtensible) {
                const protoSet = new Set(D.cellProtos(curCell));
                const hadExplicit = protoSet.size > 0;
                if (!hadExplicit && !curCell.nullProto) protoSet.add('builtin:Object.prototype');
                const sizeBefore = protoSet.size;
                for (let pi = 0; pi < addedProtos.length; pi++) protoSet.add(addedProtos[pi]);
                if (protoSet.size > sizeBefore || (!hadExplicit && protoSet.size > 0 && !(protoSet.size === 1 && protoSet.has('builtin:Object.prototype')))) {
                  const nextObj = Object.assign({}, curCell);
                  D.applyProtoSet(nextObj, protoSet, !!curCell.protoUnknown, curCell.protoMayHaveAccessors);
                  cur = replaceHeapCell(cur, variant.objId, Object.freeze(nextObj), true);
                }
              }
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
    coerceForStringSink,
    coerceSinkArgs,
    writePropCore,
    recordDynamicOpaqueWrite,
    applySetProp,
    globalVarAliasGap,
    applySetIndex,
    applySetGlobal,
  };
}

module.exports = { createProps };
