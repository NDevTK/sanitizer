// transfer/primitives.js — bottom-layer transfer helpers and constants
//
// Pure / context-only primitives shared across transfer submodules
// (TypeDB lookups, label sets, Promise unwrapping, heap taint collection,
// class prototype / accessor lookup, environment/allocation site IDs,
// throw markers, and escape tracking). Depends ONLY on `ir.js`,
// `domain.js`, and `transfer/operators.js` — zero dependency on
// `transfer.js`, `worklist.js`, or any higher transfer submodule.

'use strict';

const { OP } = require('../ir.js');
const D = require('../domain.js');
const { isStringLikeValue } = require('./operators.js');

const ERROR_CTORS = new Set([
  'Error', 'TypeError', 'RangeError', 'SyntaxError',
  'ReferenceError', 'URIError', 'EvalError', 'AggregateError',
]);

// A class's methods live on the class cell (`protoFields` / `protoGetters` /
// `protoSetters` / `protoSymbols` / `protoPrivates`, copied onto each
// instance at construction). `C.prototype` is a separate heap object,
// `<classObjId>:proto`, that holds whatever code adds to the prototype
// afterwards — `C.prototype.m = f`, `Object.defineProperty(C.prototype, …)`
// — and is consulted by every instance of `C` and of its subclasses.
const CLASS_PROTO_SUFFIX = ':proto';

// Method name under which `x[Symbol.iterator]` of a built-in iterable
// is dispatched to the built-in models. Not a valid identifier, so it
// cannot collide with a real method.
const DEFAULT_ITERATOR_METHOD = '@@iterator';

// HTML5 §13.3 raw-text / script-data elements whose `innerHTML` serializer
// emits text children literally without escaping `&`, `<`, or `>`.
const RAW_TEXT_DOM_TYPES = new Set([
  'HTMLStyleElement', 'HTMLScriptElement', 'HTMLIFrameElement',
]);
const RAW_TEXT_TAG_NAMES = new Set([
  'style', 'script', 'xmp', 'iframe', 'noembed', 'noframes', 'plaintext', 'noscript',
]);

const NON_NULL_PRIM_TYPES = new Set([
  'Math', 'JSON', 'Reflect', 'String', 'Number', 'Boolean', 'BigInt', 'Symbol',
]);

// --- Prototype-safe TypeDB helpers --------------------------------------

function hasOwn(obj, key) {
  return obj != null && Object.prototype.hasOwnProperty.call(obj, key);
}

function dbRoot(db, name) {
  return (db && db.roots && typeof name === 'string' && hasOwn(db.roots, name))
    ? db.roots[name]
    : null;
}

function dbType(db, name) {
  return (db && db.types && typeof name === 'string' && hasOwn(db.types, name))
    ? db.types[name]
    : null;
}

function dbEvent(db, name) {
  return (db && db.eventMap && typeof name === 'string' && hasOwn(db.eventMap, name))
    ? db.eventMap[name]
    : null;
}

function mergeLabelSets(a, b) {
  const la = a || D.EMPTY_LABELS;
  const lb = b || D.EMPTY_LABELS;
  if (la.size === 0) return lb;
  if (lb.size === 0) return la;
  if (la === lb) return la;
  const out = new Set(la);
  for (const x of lb) out.add(x);
  return D.freezeSet(out);
}

// --- Promise unwrapping -------------------------------------------------

// Iteratively unwrap `async` function Promise wrappers when code
// accesses properties or invokes an awaited value (since `await`
// passes through at the AST level). Preserves Promise wrappers
// when calling Promise methods (`then`, `catch`, `finally`).
function unwrapPromiseVariant(v) {
  let cur = v;
  const seen = new Set();
  while (cur && !seen.has(cur)) {
    // A promise can carry a value known at creation (`resolutionValue`)
    // and one delivered through its resolver functions (`_promiseBox`,
    // see "Promise boxes" in interproc.js); what it resolves to is their join.
    const boxed = cur._promiseBox ? cur._promiseBox.value : null;
    if (cur.resolutionValue || boxed) {
      seen.add(cur);
      cur = (cur.resolutionValue && boxed)
        ? D.join(cur.resolutionValue, boxed)
        : (cur.resolutionValue || boxed);
      continue;
    }
    if (cur.kind === D.V.OPAQUE && cur.typeName === 'Promise' && cur.innerType) {
      let unwrapped = D.opaque(
        cur.assumptionIds || [], cur.innerType,
        cur.provenance && cur.provenance[0], cur.labels
      );
      if (cur.formula) unwrapped = D.withFormula(unwrapped, cur.formula);
      if (cur.sanitizedFor && cur.labels && cur.labels.size > 0) {
        unwrapped = D.withSanitizedFor(unwrapped, cur.sanitizedFor);
      }
      if (cur.jsonDecoded) {
        unwrapped = Object.freeze(Object.assign({}, unwrapped, { jsonDecoded: true }));
      }
      return unwrapped;
    }
    break;
  }
  return cur;
}

function unwrapPromiseValue(val) {
  if (!val || val.kind === D.V.BOTTOM) return val;
  if (val.kind === D.V.DISJUNCT) {
    let changed = false;
    const out = val.variants.map(v => {
      const u = unwrapPromiseVariant(v);
      if (u !== v) changed = true;
      return u;
    });
    return changed ? D.disjunct(out, val.provenance) : val;
  }
  return unwrapPromiseVariant(val);
}

// --- Reachable heap taint -----------------------------------------------

// Collect taint labels and assumption chains reachable from a
// list of Values through heap objects and DOM cells (cycle-safe).
function collectReachableHeapTaint(state, values) {
  let labels = D.EMPTY_LABELS;
  const chainSet = new Set();
  const chainIds = [];
  const visitedCells = new Set();
  const work = [];
  for (const v of values) {
    if (v) work.push(v);
  }
  while (work.length > 0) {
    const cur = work.pop();
    if (!cur || cur.kind === D.V.BOTTOM) continue;
    if (cur.kind === D.V.DISJUNCT) {
      for (const variant of cur.variants) work.push(variant);
      continue;
    }
    if (cur.labels && cur.labels.size > 0) {
      labels = mergeLabelSets(labels, cur.labels);
    }
    if (cur.assumptionIds) {
      for (const id of cur.assumptionIds) {
        if (!chainSet.has(id)) { chainSet.add(id); chainIds.push(id); }
      }
    }
    if (cur.resolutionValue) {
      work.push(cur.resolutionValue);
    }
    if (cur.kind === D.V.OBJECT && cur.objId && !visitedCells.has(cur.objId)) {
      visitedCells.add(cur.objId);
      const cell = D.overlayGet(state.heap, cur.objId);
      if (cell) {
        D.forEachCellValue(cell, (fv, mapName, k) => {
          if (mapName === 'fields' && k === 'length' && cell.kind === 'Array') return;
          if (fv) work.push(fv);
        });
      }
    } else if (cur.kind === D.V.OPAQUE && cur.domCell && !visitedCells.has(cur.domCell)) {
      visitedCells.add(cur.domCell);
      const cell = D.overlayGet(state.heap, cur.domCell);
      if (cell) {
        D.forEachCellValue(cell, (fv) => {
          if (fv) work.push(fv);
        });
      }
    }
  }
  return { labels, chainIds };
}

// --- Interprocedural hook -----------------------------------------------

// Interprocedural function analysis callback injected onto `ctx` by the
// worklist / pipeline scheduler, breaking the `transfer.js` <-> `worklist.js`
// dependency cycle cleanly.
function getAnalyseFunction(ctx) {
  if (ctx && typeof ctx.analyseFunction === 'function') {
    return ctx.analyseFunction;
  }
  throw new Error('jsanalyze: analysis context is missing `analyseFunction`');
}

const _moduleFnIndex = new WeakMap();

// O(1) lookup of an IR Function by id within a Module (lazily indexed once per
// module via a WeakMap, avoiding repeated linear scans of `module.functions`).
function getFunctionById(mod, fnId) {
  if (!mod || !fnId) return null;
  let idx = _moduleFnIndex.get(mod);
  if (!idx) {
    idx = new Map();
    const fns = mod.functions;
    if (Array.isArray(fns)) {
      for (let i = 0; i < fns.length; i++) {
        const f = fns[i];
        if (f && f.id) idx.set(f.id, f);
      }
    }
    if (mod.top && mod.top.id) idx.set(mod.top.id, mod.top);
    _moduleFnIndex.set(mod, idx);
  }
  let fn = idx.get(fnId);
  if (!fn && Array.isArray(mod.functions) && idx.size < mod.functions.length) {
    for (let i = 0; i < mod.functions.length; i++) {
      const f = mod.functions[i];
      if (f && f.id) idx.set(f.id, f);
    }
    fn = idx.get(fnId);
  }
  return fn || null;
}

// --- Class prototype & accessor lookup ----------------------------------

// The materialised prototype cells of an instance's classes, most
// derived first. Empty for anything that is not a class instance.
function classPrototypeCells(state, instCell) {
  const out = [];
  if (!instCell || !Array.isArray(instCell.classChain)) return out;
  for (let i = instCell.classChain.length - 1; i >= 0; i--) {
    const pc = D.overlayGet(state.heap, instCell.classChain[i] + CLASS_PROTO_SUFFIX);
    if (pc) out.push(pc);
  }
  return out;
}

// A member declared in the class body, read through `C.prototype`.
function classBodyMember(state, protoObjId, prop, mapName) {
  if (typeof protoObjId !== 'string' || !protoObjId.endsWith(CLASS_PROTO_SUFFIX)) return undefined;
  const targetMap = mapName || 'protoFields';
  let cls = D.overlayGet(state.heap, protoObjId.slice(0, -CLASS_PROTO_SUFFIX.length));
  const seen = new Set();
  while (cls && cls.kind === 'Class' && !seen.has(cls)) {
    seen.add(cls);
    const v = D.cellMapGet(cls, targetMap, prop);
    if (v !== undefined) return v;
    const parent = D.cellMeta(cls, 'parent');
    cls = (parent && parent.kind === D.V.OBJECT && parent.objId)
      ? D.overlayGet(state.heap, parent.objId)
      : null;
  }
  return undefined;
}

// Resolve the [[Prototype]] object ID of a class prototype (`O:cls:...:proto`):
// returns `undefined` if `protoObjId` does not correspond to a live Class cell,
// `null` for `class C extends null`, or the parent prototype ID string
// (`parentCls + ':proto'`, `parentCtor.prototype`, `'builtin:<Base>.prototype'`,
// or `'builtin:Object.prototype'`).
function classProtoParentId(state, protoObjId) {
  if (typeof protoObjId !== 'string' || !protoObjId.endsWith(CLASS_PROTO_SUFFIX)) return undefined;
  const clsId = protoObjId.slice(0, -CLASS_PROTO_SUFFIX.length);
  const cls = D.overlayGet(state.heap, clsId);
  if (!cls || cls.kind !== 'Class') return undefined;
  const parent = D.cellMeta(cls, 'parent');
  if (parent && parent.kind === D.V.OBJECT && parent.objId) {
    const pc = D.overlayGet(state.heap, parent.objId);
    if (pc && pc.kind === 'Class') return parent.objId + CLASS_PROTO_SUFFIX;
    if (pc && pc.fields && pc.fields.prototype &&
        pc.fields.prototype.kind === D.V.OBJECT && pc.fields.prototype.objId) {
      return pc.fields.prototype.objId;
    }
    return parent.objId + CLASS_PROTO_SUFFIX;
  }
  if (parent && parent.kind === D.V.CLOSURE && parent.fnCell) {
    const fc = D.overlayGet(state.heap, parent.fnCell);
    if (fc && fc.fields && fc.fields.prototype &&
        fc.fields.prototype.kind === D.V.OBJECT && fc.fields.prototype.objId) {
      return fc.fields.prototype.objId;
    }
    return parent.fnCell + CLASS_PROTO_SUFFIX;
  }
  if (parent && parent.kind === D.V.CONCRETE && parent.value === null) {
    return null;
  }
  if (cls.builtinBase) return 'builtin:' + cls.builtinBase + '.prototype';
  return 'builtin:Object.prototype';
}

// ECMA-262 §10.4.7 / §20.1.3: spec default [[Prototype]] of intrinsic
// `builtin:<X>.prototype` — its TypeDB `extends` parent's prototype, else
// %Object.prototype%; %Object.prototype% (an immutable-prototype exotic object)
// has null. Returns `undefined` for non-intrinsic object IDs.
function intrinsicDefaultParentId(db, protoId) {
  if (protoId === 'builtin:Object.prototype') return null;
  if (typeof protoId !== 'string' || !protoId.startsWith('builtin:') || !protoId.endsWith('.prototype')) return undefined;
  const td = dbType(db, protoId.slice(8, -10));
  return (td && typeof td.extends === 'string' && td.extends && td.extends !== protoId.slice(8, -10))
    ? 'builtin:' + td.extends + '.prototype'
    : 'builtin:Object.prototype';
}

const TYPED_ARRAY_CTOR_TYPES = new Set([
  'GlobalInt8ArrayCtor', 'GlobalUint8ArrayCtor', 'GlobalUint8ClampedArrayCtor',
  'GlobalInt16ArrayCtor', 'GlobalUint16ArrayCtor',
  'GlobalInt32ArrayCtor', 'GlobalUint32ArrayCtor',
  'GlobalFloat16ArrayCtor', 'GlobalFloat32ArrayCtor', 'GlobalFloat64ArrayCtor',
  'GlobalBigInt64ArrayCtor', 'GlobalBigUint64ArrayCtor',
]);

const NATIVE_ERROR_CTOR_TYPES = new Set([
  'GlobalTypeErrorCtor', 'GlobalRangeErrorCtor', 'GlobalSyntaxErrorCtor',
  'GlobalReferenceErrorCtor', 'GlobalURIErrorCtor', 'GlobalEvalErrorCtor',
  'GlobalAggregateErrorCtor',
]);

const FUNCTION_SUBCLASS_CTOR_TYPES = new Set([
  'GlobalAsyncFunctionCtor', 'GlobalGeneratorFunctionCtor', 'GlobalAsyncGeneratorFunctionCtor',
]);

const NAMESPACE_GLOBAL_TYPES = new Set([
  'GlobalMath', 'GlobalJSON', 'GlobalReflect', 'GlobalAtomics', 'GlobalIntl',
  'GlobalCSS', 'GlobalWebAssembly', 'Console',
]);

// ECMA-262 §23.2.5 / §20.5.6.2 / §27.3.2 / §27.4.2 / §27.7.2:
// Default [[Prototype]] of standard built-in constructors and namespaces.
function builtinCtorDefaultParent(db, typeName) {
  if (typeof typeName !== 'string' || !typeName) return null;
  if (TYPED_ARRAY_CTOR_TYPES.has(typeName)) return { kind: 'opaque', typeName: 'GlobalTypedArrayCtor' };
  if (NATIVE_ERROR_CTOR_TYPES.has(typeName)) return { kind: 'opaque', typeName: 'GlobalErrorCtor' };
  if (FUNCTION_SUBCLASS_CTOR_TYPES.has(typeName)) return { kind: 'opaque', typeName: 'GlobalFunctionCtor' };
  if (typeName === 'Function') return { kind: 'proto', objId: 'builtin:Function.prototype', typeName: 'Function' };
  if (NAMESPACE_GLOBAL_TYPES.has(typeName)) return { kind: 'proto', objId: 'builtin:Object.prototype', typeName: 'Object' };
  const td = dbType(db, typeName);
  if (td && (td.call || td.construct || td.prototypeName)) {
    return { kind: 'proto', objId: 'builtin:Function.prototype', typeName: 'Function' };
  }
  if (typeName.startsWith('Global') && typeName.endsWith('Ctor')) {
    return { kind: 'proto', objId: 'builtin:Function.prototype', typeName: 'Function' };
  }
  return null;
}

// Heap cell for a not-yet-materialised intrinsic (`builtin:<X>.prototype`) or
// class prototype (`<cls>:proto`) whose [[Prototype]] analysed code is about
// to replace (§10.1.2 OrdinarySetPrototypeOf), carrying its spec-default
// [[Prototype]] explicitly so a weak (may) update joins old and new parents.
// Null for other object IDs.
function materializeProtoTargetCell(ctx, state, objId, loc) {
  if (typeof objId !== 'string' || !(objId.startsWith('builtin:') || objId.endsWith(CLASS_PROTO_SUFFIX))) return null;
  const base = { kind: 'object', fields: Object.freeze(Object.create(null)), typeName: null, origin: loc };
  let dp = intrinsicDefaultParentId(ctx ? ctx.typeDB : null, objId);
  if (dp === undefined) dp = classProtoParentId(state, objId);
  if (dp !== undefined) D.applyProtoSet(base, new Set([dp]), false);
  return Object.freeze(base);
}

// Find all accessor closures for `prop` on a receiver (supporting
// multi-variant Disjunct accessors). An own data property of the
// same name wins: a class that assigns `this.v = …` in its
// constructor has shadowed the prototype accessor, which is what
// JS does too.
//
// `kind` is `'get'` or `'set'`. `namespace` is `'field'` (default),
// `'symbol'`, or `'private'`.
//
// The accessor may live on the object itself or anywhere up its
// prototype chain (`Object.defineProperty(Ctor.prototype, 'v',
// { get })`, the shape every compiled class has): the first object
// along the chain that defines `prop` — as data or as an accessor —
// decides.
function accessorClosures(state, obj, kind, prop, namespace) {
  if (!obj || !prop) return [];
  const isFnRoot = (obj.kind === D.V.CLOSURE || !!obj.boundCall) && !!obj.fnCell;
  const rootId = obj.kind === D.V.OBJECT ? obj.objId : (isFnRoot ? obj.fnCell : null);
  if (!rootId) return [];
  const closuresOf = (fn) => {
    if (!fn) return [];
    if (fn.kind === D.V.CLOSURE && fn.functionId) return [fn];
    if (fn.kind === D.V.DISJUNCT) {
      const out = [];
      for (const v of fn.variants) {
        if (v && v.kind === D.V.CLOSURE && v.functionId) out.push(v);
      }
      return out;
    }
    return [];
  };
  const isPlainFieldProp = namespace !== 'private' && namespace !== 'symbol' && typeof prop === 'string';
  const readCellForNs = (cid) => isPlainFieldProp
    ? D.overlayGetField(state.heap, cid, prop)
    : (namespace === 'symbol' ? D.overlayGetStruct(state.heap, cid) : D.overlayGet(state.heap, cid));
  const ownCell = readCellForNs(rootId);
  if (!ownCell && !isFnRoot) return [];
  if (namespace === 'private') {
    if (!ownCell) return [];
    const accMap = kind === 'set' ? 'privateSetters' : 'privateGetters';
    const v = D.cellMapGet(ownCell, accMap, prop);
    return v !== undefined ? closuresOf(v) : [];
  }
  const dataMap = namespace === 'symbol' ? 'symbols' : 'fields';
  const accMap = namespace === 'symbol'
    ? (kind === 'set' ? 'symbolSetters' : 'symbolGetters')
    : (kind === 'set' ? 'setters' : 'getters');
  const bodyDataMap = namespace === 'symbol' ? 'protoSymbols' : 'protoFields';
  const bodyAccMap = namespace === 'symbol'
    ? (kind === 'set' ? 'protoSymbolSetters' : 'protoSymbolGetters')
    : (kind === 'set' ? 'protoSetters' : 'protoGetters');
  const seen = new Set();
  const work = [rootId];
  const foundClosures = [];
  const seenFnIds = new Set();
  let exactHit = false;
  let anyMissBranch = false;
  const implicitBuiltinProtoOf = (id, c) => {
    if (id === 'builtin:Object.prototype') return null;
    if (id === rootId && isFnRoot) return 'builtin:Function.prototype';
    if (typeof id === 'string' && id.startsWith('builtin:') && id.endsWith('.prototype')) {
      return 'builtin:Object.prototype';
    }
    if (c) {
      if (c.kind === 'Array') return 'builtin:Array.prototype';
      if (c.kind === 'RegExp') return 'builtin:RegExp.prototype';
      if (c.kind === 'Map') return 'builtin:Map.prototype';
      if (c.kind === 'Set') return 'builtin:Set.prototype';
      if (c.kind === 'Promise') return 'builtin:Promise.prototype';
      if (c.kind === 'Error') return 'builtin:Error.prototype';
    }
    return 'builtin:Object.prototype';
  };
  const dynAccMetaKey = kind === 'set' ? 'dynamicSetter' : 'dynamicGetter';
  while (work.length > 0) {
    const curId = work.pop();
    if (!curId || seen.has(curId)) continue;
    seen.add(curId);
    const cell = curId === rootId ? ownCell : readCellForNs(curId);
    const propAbsentOwn = !!(cell && namespace !== 'symbol' && cell.absentOwn && cell.absentOwn.has(prop));
    if (cell && !propAbsentOwn) {
      if (D.cellMapGet(cell, dataMap, prop) !== undefined) {
        const isMaybeAbsent = !!(namespace !== 'symbol' && cell.maybeAbsentFields && cell.maybeAbsentFields.has(prop));
        if (!isMaybeAbsent) {
          anyMissBranch = true;
          continue;
        }
        anyMissBranch = true;
      }
      const accVal = D.cellMapGet(cell, accMap, prop);
      if (accVal !== undefined) {
        const cls = closuresOf(accVal);
        for (let ci = 0; ci < cls.length; ci++) {
          const key = cls[ci].functionId || cls[ci];
          if (!seenFnIds.has(key)) { seenFnIds.add(key); foundClosures.push(cls[ci]); }
        }
        if (cls.length > 0) exactHit = true;
        continue;
      }
      if (namespace !== 'symbol') {
        const dynAcc = D.cellMeta(cell, dynAccMetaKey);
        if (dynAcc !== undefined) {
          const cwKey = D.cellMeta(cell, 'computedWriteKey');
          const cwVars = cwKey ? D.disjunctVariants(cwKey) : [];
          const excluded = cwVars.length > 0 && cwVars.every(kv =>
            kv && kv.sanitizedFor && kv.sanitizedFor.has('!' + prop)
          );
          if (!excluded) {
            const cls = closuresOf(dynAcc);
            for (let ci = 0; ci < cls.length; ci++) {
              const key = cls[ci].functionId || cls[ci];
              if (!seenFnIds.has(key)) { seenFnIds.add(key); foundClosures.push(cls[ci]); }
            }
            if (cls.length > 0) anyMissBranch = true;
          }
        }
      }
    }
    if (typeof curId === 'string' && curId.endsWith(CLASS_PROTO_SUFFIX)) {
      const clsCell = D.overlayGet(state.heap, curId.slice(0, -CLASS_PROTO_SUFFIX.length));
      if (clsCell && clsCell.kind === 'Class') {
        if (D.cellMapGet(clsCell, bodyDataMap, prop) !== undefined) {
          anyMissBranch = true;
          continue;
        }
        const bAcc = D.cellMapGet(clsCell, bodyAccMap, prop);
        if (bAcc !== undefined) {
          const cls = closuresOf(bAcc);
          for (let ci = 0; ci < cls.length; ci++) {
            const key = cls[ci].functionId || cls[ci];
            if (!seenFnIds.has(key)) { seenFnIds.add(key); foundClosures.push(cls[ci]); }
          }
          if (cls.length > 0) exactHit = true;
          continue;
        }
        const nextProtos = cell ? D.cellProtoIds(cell) : [];
        if (nextProtos.length > 0) {
          for (let pi = 0; pi < nextProtos.length; pi++) {
            if (!seen.has(nextProtos[pi])) work.push(nextProtos[pi]);
          }
        } else {
          const pp = classProtoParentId(state, curId);
          if (typeof pp === 'string') {
            if (!seen.has(pp)) work.push(pp);
          } else if (pp !== null && !(cell && cell.nullProto) && !seen.has('builtin:Object.prototype')) {
            work.push('builtin:Object.prototype');
          }
        }
        continue;
      }
    }
    if (!cell) {
      const imp = implicitBuiltinProtoOf(curId, null);
      if (imp && !seen.has(imp)) work.push(imp);
      continue;
    }
    const nextProtos = D.cellProtoIds(cell);
    if (nextProtos.length > 0) {
      for (let pi = 0; pi < nextProtos.length; pi++) {
        if (!seen.has(nextProtos[pi])) work.push(nextProtos[pi]);
      }
      if (cell.protoUnknown && !seen.has('builtin:Object.prototype')) {
        work.push('builtin:Object.prototype');
      }
    } else if (!cell.nullProto || cell.protoUnknown) {
      const imp = implicitBuiltinProtoOf(curId, cell);
      if (imp && !seen.has(imp)) work.push(imp);
    }
  }
  if (foundClosures.length > 0) {
    if (!exactHit || anyMissBranch) foundClosures.mayMiss = true;
    return foundClosures;
  }
  const ownAbsent = !!(ownCell && namespace !== 'symbol' && ownCell.absentOwn && ownCell.absentOwn.has(prop));
  if (!ownCell || (!ownAbsent && D.cellMapGet(ownCell, dataMap, prop) !== undefined &&
      !(namespace !== 'symbol' && ownCell.maybeAbsentFields && ownCell.maybeAbsentFields.has(prop)))) {
    return [];
  }
  // Instance of a user class: its classes' prototype objects.
  const protoCells = classPrototypeCells(state, ownCell);
  for (let i = 0; i < protoCells.length; i++) {
    const pc = protoCells[i];
    if (D.cellMapGet(pc, dataMap, prop) !== undefined) return [];
    const accVal = D.cellMapGet(pc, accMap, prop);
    if (accVal !== undefined) return closuresOf(accVal);
  }
  return [];
}

// The call-site record for a call the source does not spell out (an
// accessor, a coercion method, an iterator step): it happens AT the
// instruction currently being applied, so it shares that
// instruction's identity and its view of the live captured slots.
function implicitCallInstr(ctx, tag) {
  const cur = ctx.step.currentInstr || null;
  return {
    _id: (cur && cur._id != null ? cur._id : 'x') + ':' + tag,
    calleeName: null,
    methodName: null,
    args: [],
    spreadAt: null,
    liveBindings: (cur && cur.liveBindings) || null,
  };
}

// iteratedElementType — the type a typed iterable yields when
// indexed or iterated, declared as `iteratesType` on the
// TypeDB's type descriptor (NodeList → HTMLElement,
// HTMLCollection → HTMLElement, FileList → File). Returns null
// for anything that doesn't declare one, which leaves the read
// untyped exactly as before.
function iteratedElementType(ctx, typeName) {
  const desc = dbType(ctx.typeDB, typeName);
  return (desc && desc.iteratesType) || null;
}

function iteratedElementTypeForValue(ctx, v) {
  if (!v) return null;
  if (v.innerType && dbType(ctx.typeDB, v.innerType)) return v.innerType;
  return v.typeName ? iteratedElementType(ctx, v.typeName) : null;
}

// --- Generator, capture, and allocation-site helpers --------------------

// What a generator's body throws reaches whoever consumes it.
function raiseGeneratorThrow(state, cell) {
  const t = D.cellMeta(cell, 'genThrown');
  if (!t || t.kind === D.V.BOTTOM) return state;
  return D.addPendingThrown(state, t);
}

function getCapturedSlotKeySet(ctx) {
  if (!ctx || !ctx.module) return null;
  if (ctx.module._capturedSlotKeys) return ctx.module._capturedSlotKeys;
  const set = new Set();
  const fns = ctx.module.functions || [];
  for (let i = 0; i < fns.length; i++) {
    const f = fns[i];
    if (!f || !Array.isArray(f.captures)) continue;
    for (let j = 0; j < f.captures.length; j++) {
      const c = f.captures[j];
      if (c && c.slotKey) set.add(c.slotKey);
    }
  }
  ctx.module._capturedSlotKeys = set;
  return set;
}

function siteContextSuffix(state, includeRoot) {
  let cs = '';
  if (!state || !state.callStack || state.callStack.length === 0) return cs;
  const top = state.callStack[state.callStack.length - 1];
  const topCs = (top && top.callSiteId != null && !String(top.callSiteId).startsWith('cb:'))
    ? top.callSiteId : null;
  if (topCs != null) cs = '@c' + topCs;
  if (!includeRoot) return cs;
  let inCallback = false;
  let rootCs = null;
  for (let i = 0; i < state.callStack.length; i++) {
    const f = state.callStack[i];
    if (!f || f.callSiteId == null) continue;
    if (String(f.callSiteId).startsWith('cb:')) {
      inCallback = true;
      break;
    }
    if (rootCs == null && !f.isRecursive) rootCs = f.callSiteId;
  }
  if (!inCallback && rootCs != null && rootCs !== topCs) {
    cs += '@r' + rootCs;
  }
  if (!(top && top.isRecursive) && state.callStack.length >= 2) {
    const parent = state.callStack[state.callStack.length - 2];
    const parentCs = (parent && !parent.isRecursive &&
      parent.callSiteId != null && !String(parent.callSiteId).startsWith('cb:'))
      ? parent.callSiteId : null;
    if (parentCs != null && parentCs !== topCs && (inCallback || parentCs !== rootCs)) {
      cs += '@p' + parentCs;
    }
  }
  // Bounded 1-Object-Sensitivity: inside a non-recursive constructor or method
  // that reads `this` on a single `new`- or factory-allocated receiver
  // (`O:n:...` or `O:a:...`), propagate at most ONE receiver-origin tag
  // (`@t:<site>`) to nested internal allocations (`this.__data__ = new Inner()`,
  // `this.__data__ = []`, `u.push([e, t])`) so distinct instances (`new Stack()`
  // or `T.Callbacks()` at S1 vs S2) never alias backing cells while keeping the
  // abstract heap strictly finite (at most one `@t:` tag, no `@r` root tag).
  if (top && !top.widenedRec &&
      top.usesThis &&
      top.thisVal && top.thisVal.kind === D.V.OBJECT &&
      typeof top.thisVal.objId === 'string' &&
      (top.thisVal.objId.startsWith('O:n:') || top.thisVal.objId.startsWith('O:a:'))) {
    const tid = top.thisVal.objId;
    const tIdx = tid.indexOf('@t:');
    let ownerTag = null;
    if (tIdx !== -1) {
      let end = tid.indexOf('@', tIdx + 3);
      const til = tid.indexOf('~', tIdx + 3);
      if (til !== -1 && (end === -1 || til < end)) end = til;
      ownerTag = end === -1 ? tid.slice(tIdx + 3) : tid.slice(tIdx + 3, end);
    } else {
      const m = /^O:[na]:(i\d+|u\d+)(#[^@~]+)?(@c\d+)?(?:@r\d+)?(@p\d+)?/.exec(tid);
      if (m) {
        ownerTag = m[1] + (m[2] || '') +
          (m[3] ? '_' + m[3].slice(1) : '') +
          (m[4] ? '_' + m[4].slice(1) : '');
      }
    }
    if (ownerTag) cs += '@t:' + ownerTag;
  }
  // Exact concrete recursion-depth sensitivity: when a function recurses
  // with strictly concrete arguments (`!hasOpaqueArg`) outside any active
  // recursion fixpoint (`pass === 1 && !cutoffHit`), distinct active depths
  // allocate disjoint local arrays/instances so recursive tree builders
  // never alias parent and child cells. Opaque or fixpoint recursions omit
  // `@d` so all depths share a finite cell and converge in few passes.
  if (!inCallback && top && top.funcId && !top.hasOpaqueArg && state.callStack.length >= 2) {
    let sameFnDepth = 0;
    let blocked = !!(top.recFixpoint && (top.recFixpoint.pass > 1 || top.recFixpoint.cutoffHit));
    if (!blocked) {
      for (let i = state.callStack.length - 2; i >= 0; i--) {
        const f = state.callStack[i];
        if (f && f.funcId === top.funcId) {
          if (f.hasOpaqueArg || (f.recFixpoint && (f.recFixpoint.pass > 1 || f.recFixpoint.cutoffHit))) {
            blocked = true;
            break;
          }
          sameFnDepth++;
        }
      }
    }
    if (sameFnDepth > 0 && !blocked) cs += '@d' + sameFnDepth;
  }
  return cs;
}

// Compute the exact subset of the caller's `state.callStack` that `siteObjId` /
// `currentEnvCellId` inside `calleeFn` (or any transitive callee in `calledFns`)
// can observe once `calleeFrame` is pushed: `inCallback`, `rootCs`, `parentCs`
// (caller's top frame only when non-recursive), `allowDeep`,
// `isRecursive`, and non-opaque recursion depths of `calleeFnId`/`calledFns`.
// Excludes irrelevant caller fields (`callerGrandparent`, `callerThisVal`)
// that previously caused spurious `siteCtxDiff` misses.
function calleeSiteContextKey(state, calleeFnId, calledFns) {
  if (!state || !state.callStack || state.callStack.length === 0) return '';
  const cs = state.callStack;
  const len = cs.length;
  let inCallback = false;
  let rootCs = null;
  let allowDeep = true;
  let isRec = false;
  let recDepthMap = null;
  for (let i = 0; i < len; i++) {
    const f = cs[i];
    if (!f) continue;
    if (allowDeep && ((f.hasOpaqueArg && (f.isRecursive || f.inLoop)) ||
        (f.recFixpoint && (f.recFixpoint.pass > 1 || f.recFixpoint.cutoffHit)))) {
      allowDeep = false;
    }
    if (!inCallback && f.callSiteId != null) {
      if (String(f.callSiteId).startsWith('cb:')) {
        inCallback = true;
      } else if (rootCs === null && !f.isRecursive) {
        rootCs = f.callSiteId;
      }
    }
    if (f.funcId) {
      if (f.funcId === calleeFnId) isRec = true;
      if (!inCallback && (f.funcId === calleeFnId || (calledFns && calledFns.has(f.funcId)))) {
        if (!recDepthMap) recDepthMap = new Map();
        const cur = recDepthMap.get(f.funcId);
        if (f.hasOpaqueArg || (f.recFixpoint && (f.recFixpoint.pass > 1 || f.recFixpoint.cutoffHit))) {
          recDepthMap.set(f.funcId, -1);
        } else if (cur !== -1) {
          recDepthMap.set(f.funcId, (cur || 0) + 1);
        }
      }
    }
  }
  const callerTop = cs[len - 1];
  const parentCs = (!isRec && callerTop && !callerTop.isRecursive &&
    callerTop.callSiteId != null && !String(callerTop.callSiteId).startsWith('cb:'))
    ? callerTop.callSiteId : null;
  if (inCallback) {
    return 'cb' + (parentCs !== null ? ('|p' + parentCs) : '') +
      (allowDeep ? '|1' : '|0') + (isRec ? '|R' : '');
  }
  let key = (rootCs !== null ? ('r' + rootCs) : '') +
    (parentCs !== null && parentCs !== rootCs ? ('|p' + parentCs) : '') +
    (allowDeep ? '|1' : '|0') +
    (isRec ? '|R' : '');
  if (recDepthMap && recDepthMap.size > 0) {
    const keys = Array.from(recDepthMap.keys()).sort();
    for (let i = 0; i < keys.length; i++) {
      key += '|' + keys[i] + ':' + recDepthMap.get(keys[i]);
    }
  }
  return key;
}

function currentEnvCellId(state, fnId, ctx) {
  if (ctx && ctx.epochs) {
    ctx.epochs.siteAlloc = (ctx.epochs.siteAlloc || 0) + 1;
    ctx.epochs.forInKeyUsed = (ctx.epochs.forInKeyUsed || 0) + 1;
  }
  let keySuffix = '';
  if (state && state.callStack && state.callStack.length > 0) {
    const top = state.callStack[state.callStack.length - 1];
    if (top && typeof top.forInKey === 'string') keySuffix = '#k:' + top.forInKey;
    else if (top && typeof top.finiteTableKey === 'string') keySuffix = '#t:' + top.finiteTableKey;
  }
  return 'env:' + fnId + keySuffix + siteContextSuffix(state, true);
}

// --- Site-keyed object id allocator (1-CFA) -----------------------------
//
// Per ABSTRACT-DOMAIN.md, ObjIds are stable per allocation site +
// immediate call site (1-CFA) rather than monotonically incremented per
// execution or unboundedly suffixed with the full call stack. Repeated
// iterations of a loop or whole-program callback fixpoint reuse the same
// ObjId (finite heap height), distinct direct call sites to a factory
// function (`makeObj()` at line 10 vs line 20) still get distinct ObjIds,
// and calling a shared UI/helper function (`renderTaint()`) from 40
// different event handlers does not mint 40 redundant copies of every
// internal allocation and registered callback.
function frameHasObjId(frame, id) {
  if (!frame) return false;
  if (frame.argObjIds && frame.argObjIds.has(id)) return true;
  const tv = frame.thisVal;
  if (tv) {
    if (tv.kind === D.V.OBJECT && tv.objId === id) return true;
    if (tv.kind === D.V.DISJUNCT) {
      for (let i = 0; i < tv.variants.length; i++) {
        if (tv.variants[i] && tv.variants[i].kind === D.V.OBJECT && tv.variants[i].objId === id) return true;
      }
    }
  }
  return false;
}

function callStackAllowsDeepPeerSlots(callStack, inLoopBlock) {
  if (!Array.isArray(callStack) || callStack.length === 0) return false;
  for (let i = callStack.length - 1; i >= 0; i--) {
    const fr = callStack[i];
    if (!fr) continue;
    if (fr.hasOpaqueArg && (fr.isRecursive || fr.inLoop || inLoopBlock)) return false;
    if (fr.recFixpoint && (fr.recFixpoint.pass > 1 || fr.recFixpoint.cutoffHit)) return false;
  }
  return true;
}

const _stackDirectObjIdsCache = new WeakMap();
const _stackDeepObjIdsCache = new WeakMap();

function getStackDirectObjIds(callStack) {
  let set = _stackDirectObjIdsCache.get(callStack);
  if (set !== undefined) return set;
  set = new Set();
  const addVal = (v) => {
    if (!v || typeof v !== 'object') return;
    if (v.kind === D.V.OBJECT && v.objId) {
      set.add(v.objId);
    } else if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      for (let vi = 0; vi < v.variants.length; vi++) {
        addVal(v.variants[vi]);
      }
    }
  };
  for (let i = callStack.length - 1; i >= 0; i--) {
    const fr = callStack[i];
    if (!fr) continue;
    if (fr.thisVal) addVal(fr.thisVal);
    if (fr.argObjIds && fr.argObjIds.size > 0) {
      for (const aid of fr.argObjIds) {
        if (aid) set.add(aid);
      }
    }
  }
  if (Object.isFrozen(callStack)) _stackDirectObjIdsCache.set(callStack, set);
  return set;
}

function stackHasObjId(callStack, id, heap) {
  if (!Array.isArray(callStack) || callStack.length === 0) return false;
  const direct = getStackDirectObjIds(callStack);
  if (direct.has(id)) return true;
  if (heap && direct.size > 0 && callStackAllowsDeepPeerSlots(callStack) && D.overlayGetRaw(heap, id) !== undefined) {
    const useTrieKey = !!(heap._trie && !heap._mutable && (!heap.own || heap.own.size === 0));
    const cacheRoot = useTrieKey ? heap._trie : heap;
    const trie = heap._trie;
    const ver = useTrieKey ? 0 : (heap._ver || 0);
    const ownSize = useTrieKey ? 0 : (heap.own ? heap.own.size : 0);
    let entry = Object.isFrozen(callStack) ? _stackDeepObjIdsCache.get(callStack) : null;
    if (!entry || entry.cacheRoot !== cacheRoot || entry.trie !== trie ||
        entry.ver !== ver || entry.ownSize !== ownSize) {
      const seen = new Set(direct);
      const queue = Array.from(direct);
      const pushVal = (v) => {
        if (!v || typeof v !== 'object') return;
        if (v.kind === D.V.OBJECT && v.objId) {
          if (!seen.has(v.objId)) {
            seen.add(v.objId);
            queue.push(v.objId);
          }
          return;
        }
        if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
          for (let vi = 0; vi < v.variants.length; vi++) pushVal(v.variants[vi]);
        }
      };
      let head = 0;
      let levelEnd = queue.length;
      let depth = 0;
      while (head < queue.length && depth < 2) {
        const cid = queue[head++];
        const cell = D.overlayGetRaw(heap, cid);
        if (cell && cell.fields) {
          for (const fk in cell.fields) pushVal(cell.fields[fk]);
        }
        if (head === levelEnd) {
          depth++;
          levelEnd = queue.length;
        }
      }
      entry = { cacheRoot, trie, ver, ownSize, seen };
      if (Object.isFrozen(callStack)) _stackDeepObjIdsCache.set(callStack, entry);
    }
    return entry.seen.has(id);
  }
  return false;
}

function receiverReachableHasObjId(state, thisVal, targetId) {
  if (!state || !state.heap || !thisVal || !targetId) return false;
  const queue = [];
  const seen = new Set();
  const pushVal = (v) => {
    if (!v || typeof v !== 'object') return false;
    if (v.kind === D.V.OBJECT && v.objId) {
      if (v.objId === targetId) return true;
      if (!seen.has(v.objId) && seen.size < 24) {
        seen.add(v.objId);
        queue.push(v.objId);
      }
      return false;
    }
    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      for (let i = 0; i < v.variants.length; i++) {
        if (pushVal(v.variants[i])) return true;
      }
    }
    return false;
  };
  if (pushVal(thisVal)) return true;
  let head = 0;
  let depthLimit = queue.length;
  let depth = 0;
  while (head < queue.length && depth < 3) {
    const cid = queue[head++];
    const cell = D.overlayGet(state.heap, cid);
    if (cell) {
      if (D.cellMeta(cell, 'widened')) {
        if (head === depthLimit) {
          depth++;
          depthLimit = queue.length;
        }
        continue;
      }
      if (cell.fields) {
        for (const fk in cell.fields) {
          if (pushVal(cell.fields[fk])) return true;
        }
      }
      if (cell.meta) {
        if (cell.meta.any && pushVal(cell.meta.any)) return true;
        if (cell.meta.computedWrite && pushVal(cell.meta.computedWrite)) return true;
      }
      if (cell.symbols) {
        for (const sk in cell.symbols) {
          if (pushVal(cell.symbols[sk])) return true;
        }
      }
    }
    if (head === depthLimit) {
      depth++;
      depthLimit = queue.length;
    }
  }
  return false;
}

// Bounded 1-Arg-Kind Type Sensitivity (Smaragdakis et al., POPL 2011):
// when a non-top-level function allocates an object/array literal (`effTag === 'a'`)
// on a path where its first parameter is provably all-`Array` or all-plain-`Object`
// (either by caller type or after an `Array.isArray` branch refinement), tag the
// cell ID with `#ak:A` or `#ak:O` (strictly finite cardinality <= 2) so polymorphic
// wrapper factories never merge Array and plain-Object backing state cells.
function param0KindSuffix(ctx, state) {
  if (!ctx || !ctx.module || !state || !state.callStack || state.callStack.length === 0) return '';
  const top = state.callStack[state.callStack.length - 1];
  if (!top || !top.funcId || top.funcId === 'F1') return '';
  const fn = getFunctionById(ctx.module, top.funcId);
  if (!fn || !fn.params || fn.params.length === 0) return '';
  const p0Val = D.getReg(state, fn.params[0]);
  if (!p0Val || p0Val.kind === D.V.BOTTOM || p0Val.kind === D.V.TOP) return '';
  const vars = D.disjunctVariants(p0Val);
  if (vars.length === 0) return '';
  let allArr = true;
  let allObj = true;
  for (let i = 0; i < vars.length; i++) {
    const v = vars[i];
    if (!v || v.kind === D.V.BOTTOM) continue;
    let isArr = false;
    let isObj = false;
    if (v.kind === D.V.OBJECT && v.objId) {
      const c = state.heap ? D.overlayGetRaw(state.heap, v.objId) : null;
      if (c) {
        if (c.kind === 'Array' || (c.kind === 'Proxy' && v.typeName === 'Array')) isArr = true;
        else if (c.kind === 'Object' || c.kind === 'object' || (c.kind === 'Proxy' && v.typeName === 'Object')) isObj = true;
      } else if (v.typeName === 'Array') {
        isArr = true;
      } else if (v.typeName === 'Object' || v.typeName === 'object') {
        isObj = true;
      }
    } else if (v.kind === D.V.OPAQUE && !(v.typeNames && v.typeNames.size > 1)) {
      if (v.typeName === 'Array') isArr = true;
      else if (v.typeName === 'Object' || v.typeName === 'object') isObj = true;
    }
    if (!isArr) allArr = false;
    if (!isObj) allObj = false;
    if (!allArr && !allObj) return '';
  }
  if (allArr) return '#ak:A';
  if (allObj) return '#ak:O';
  return '';
}

function siteObjId(ctx, state, instr, tag) {
  if (ctx && ctx.epochs) ctx.epochs.siteAlloc = (ctx.epochs.siteAlloc || 0) + 1;
  const site = (instr && instr._id != null)
    ? ('i' + instr._id)
    : ('u' + (++ctx.nextObjId));
  const effTag = tag || 'a';
  const includeRoot = (effTag !== 'fn' && effTag !== 'args');
  let keySuffix = '';
  if (effTag === 'a' || effTag === 'n' || effTag === 'spl' || effTag === 'rm') {
    if (ctx && ctx.epochs) ctx.epochs.forInKeyUsed = (ctx.epochs.forInKeyUsed || 0) + 1;
    let fk = (ctx && ctx.frame && typeof ctx.frame.activeForInKey === 'string') ? ctx.frame.activeForInKey : null;
    if (fk === null && state && state.callStack && state.callStack.length > 0) {
      const top = state.callStack[state.callStack.length - 1];
      if (top && typeof top.forInKey === 'string') fk = top.forInKey;
    }
    if (fk !== null) {
      keySuffix = '#k:' + fk.replace(/[@~\r\n]/g, '_');
    } else if (state && state.callStack && state.callStack.length > 0) {
      const top = state.callStack[state.callStack.length - 1];
      if (top && typeof top.finiteTableKey === 'string') keySuffix = '#t:' + top.finiteTableKey;
    }
    if (effTag === 'a') {
      const ak = param0KindSuffix(ctx, state);
      if (ak) keySuffix += ak;
    }
  }
  let id = 'O:' + effTag + ':' + site + keySuffix + siteContextSuffix(state, includeRoot);
  // Bounded 1-Closure-Env Sensitivity: inside a closure that captures a
  // context-qualified mutable closure cell (`O:cc:...@c...@p...`), tag
  // internal allocations (`u = []`, `a = []`, `t = [e, ...]`, `arguments`)
  // with at most ONE capture-cell owner tag (`@e:<site>_<c>_<p>`) from
  // `top.capVals` so distinct closure instances (`done` vs `fail` vs `ready`,
  // or distinct factory-created stores/queues) never alias freshly allocated
  // backing cells when invoked via shared dispatch call sites, while keeping
  // the abstract heap strictly finite.
  if (effTag !== 'cc' && id.indexOf('@e:') === -1 &&
      state && state.callStack && state.callStack.length > 0) {
    const top = state.callStack[state.callStack.length - 1];
    if (top && Array.isArray(top.capVals)) {
      for (let ci = 0; ci < top.capVals.length; ci++) {
        const cv = top.capVals[ci];
        if (!cv || cv.kind === D.V.BOTTOM) continue;
        const cVars = D.disjunctVariants(cv);
        let firstTag = null;
        let allMatched = cVars.length > 0;
        let commonSite = null;
        let commonP = null;
        let allSameSite = true;
        let allSameP = true;
        let distinctTags = null;
        for (let vi = 0; vi < cVars.length; vi++) {
          const v = cVars[vi];
          if (!v || v.kind !== D.V.OBJECT || typeof v.objId !== 'string' || !v.objId.startsWith('O:cc:')) {
            allMatched = false;
            break;
          }
          const m = /^O:cc:(i\d+|u\d+)(#[^@~]+)?(@c\d+)?(?:@r\d+)?(@p\d+)?/.exec(v.objId);
          if (!m || (!m[3] && !m[4])) {
            allMatched = false;
            break;
          }
          const sitePart = m[1];
          const pPart = m[4] ? m[4].slice(1) : '';
          const tagPart = sitePart +
            (m[3] ? '_' + m[3].slice(1) : '') +
            (pPart ? '_' + pPart : '');
          if (firstTag === null) {
            firstTag = tagPart;
            commonSite = sitePart;
            commonP = pPart;
          } else {
            if (sitePart !== commonSite) allSameSite = false;
            if (pPart !== commonP) allSameP = false;
            if (tagPart !== firstTag) {
              if (!distinctTags) distinctTags = new Set([firstTag]);
              distinctTags.add(tagPart);
            }
          }
        }
        if (allMatched && firstTag) {
          let envTag;
          if (!distinctTags) {
            envTag = firstTag;
          } else if (distinctTags.size <= 2) {
            envTag = Array.from(distinctTags).sort().join('+');
          } else if (allSameSite && allSameP && commonP) {
            envTag = commonSite + '_' + commonP;
          } else {
            envTag = Array.from(distinctTags).sort()[0];
          }
          id += '@e:' + envTag;
          break;
        }
      }
    }
  }
  // ECMA-262 §10.1.12 / §10.4.2.2: a freshly allocated JS object/array/instance
  // can never alias an existing object already live in any active call frame on
  // `state.callStack` (its incoming args/`this`/closure captures) or stored
  // inside `this`'s backing storage. When 1-CFA reuse collides `id` with a live
  // stack or receiver-owned object, pick a bounded peer slot (`~1`..`~3`) so
  // concurrent allocations stay disjoint while keeping the abstract heap finite.
  const isFreshCopyTag = effTag === 'rm' || effTag === 'spl' || effTag === 'as' ||
    effTag.startsWith('as_') || effTag === 'ac' || effTag === 'am' || effTag === 'af' ||
    effTag === 'tr' || effTag === 'aw' || effTag === 'ts' || effTag === 'tsp' || effTag === 'sp';
  let wantBirthHeap = isFreshCopyTag || id.indexOf('@t:') !== -1;
  if (effTag !== 'fn' && effTag !== 'args' && effTag !== 'cc' &&
      effTag !== 'cel' && effTag !== 'prom' && effTag !== 'thn') {
    const hasStack = !!(state && state.callStack && state.callStack.length > 0);
    const top = hasStack ? state.callStack[state.callStack.length - 1] : null;
    const checkRecv = !!(
      (isFreshCopyTag && (!top || !top.isRecursive)) ||
      (top && !top.isRecursive && top.usesThis && top.thisVal && effTag === 'a')
    );
    if (checkRecv) wantBirthHeap = true;
    const baseId = id;
    const excludeReg = (instr && instr.dest) ? instr.dest : null;
    const blockLiveInfo = (isFreshCopyTag && ctx && ctx.module && ctx.step && ctx.step.currentFnId &&
      ctx.frame && ctx.frame.blockId && instr)
      ? getBlockLiveAfterIndex(getFunctionById(ctx.module, ctx.step.currentFnId), ctx.frame.blockId)
      : null;
    const stopInstrIdx = blockLiveInfo ? blockLiveInfo.instrIdx.get(instr) : undefined;
    const isSlotLive = (cand) => (top && frameHasObjId(top, cand)) ||
      (top && top.usesThis && top.thisVal && receiverReachableHasObjId(state, top.thisVal, cand)) ||
      (isFreshCopyTag && stateRegsMentionObjId(state, cand, excludeReg, blockLiveInfo, stopInstrIdx));
    if (checkRecv && isSlotLive(id)) {
      let picked = id + '~3';
      for (let slot = 1; slot <= 3; slot++) {
        const cand = id + '~' + slot;
        if (!isSlotLive(cand)) {
          picked = cand;
          break;
        }
      }
      id = picked;
    } else if (hasStack) {
      const inLoopSite = !!(ctx && ctx.step && ctx.step.inLoopBlock);
      const allowDeep = callStackAllowsDeepPeerSlots(state.callStack, inLoopSite);
      if (allowDeep || !inLoopSite) {
        const rawHeap = (allowDeep && state.heap) ? D.overlayWithoutReadLog(state.heap) : null;
        const maxSlots = allowDeep ? 3 : 1;
        if (stackHasObjId(state.callStack, baseId, rawHeap)) {
          let picked = baseId + '~' + maxSlots;
          for (let slot = 1; slot <= maxSlots; slot++) {
            const alt = baseId + '~' + slot;
            if (!stackHasObjId(state.callStack, alt, rawHeap)) {
              picked = alt;
              break;
            }
          }
          id = picked;
        }
        if (ctx) {
          if (!ctx.frame.stackAllocObjIds) ctx.frame.stackAllocObjIds = new Set();
          ctx.frame.stackAllocObjIds.add(inLoopSite ? ('\x01' + baseId) : baseId);
        }
      }
    }
  }
  if (ctx && ctx.alloc && state && state.heap &&
      wantBirthHeap &&
      !ctx.alloc.birthHeap.has(id)) {
    const rawH = D.overlayWithoutReadLog(state.heap);
    if (!D.overlayGetRaw(rawH, id)) {
      ctx.alloc.birthHeap.set(id, D.overlayFreeze(rawH));
    }
  }
  return id;
}

function nextObjId(ctx) {
  if (ctx && ctx.epochs) ctx.epochs.siteAlloc = (ctx.epochs.siteAlloc || 0) + 1;
  ctx.nextObjId = (ctx.nextObjId || 0) + 1;
  return 'O' + ctx.nextObjId;
}

// --- Throw & nullishness classification ---------------------------------

function isGuaranteedNonNullOpaqueType(typeName) {
  if (!typeName) return false;
  return NON_NULL_PRIM_TYPES.has(typeName) || D.isTruthyOpaqueType(typeName);
}

function markMayThrow(state) {
  return D.setMayThrow(state, true);
}

function markDefiniteThrow(ctx, state, errVal, loc) {
  const ev = errVal || D.opaque([], 'Error', loc);
  state = D.addPendingThrown(state, ev);
  state = D.setDefiniteThrow(state, true);
  ctx.step.instrThrew = true;
  return state;
}

// Classify nullishness of a member-access receiver for runtime TypeError checks:
// returns 'definite' (always null/undefined), 'may' (nullable opaque/disjunct/top), or null.
// Strictly iterative over nested Disjunct trees.
function receiverNullishThrowKind(val) {
  if (!val || val.kind === D.V.BOTTOM) return null;
  const stack = [val];
  let anyNull = false;
  let allDef = true;
  let sawLeaf = false;
  while (stack.length > 0) {
    const cur = stack.pop();
    if (!cur || cur.kind === D.V.BOTTOM) {
      allDef = false;
      continue;
    }
    if (cur.kind === D.V.DISJUNCT && Array.isArray(cur.variants)) {
      if (cur.variants.length === 0) {
        allDef = false;
      } else {
        for (let i = cur.variants.length - 1; i >= 0; i--) {
          stack.push(cur.variants[i]);
        }
      }
      continue;
    }
    sawLeaf = true;
    if (cur.kind === D.V.CONCRETE) {
      if (cur.value === null || cur.value === undefined) anyNull = true;
      else allDef = false;
    } else if (cur.kind === D.V.TOP) {
      anyNull = true;
      allDef = false;
    } else if (cur.kind === D.V.OPAQUE) {
      allDef = false;
      if (cur.objectOrNull) {
        anyNull = true;
      } else if (cur.typeNames && cur.typeNames.size > 0) {
        for (const tn of cur.typeNames) {
          if (!isGuaranteedNonNullOpaqueType(tn)) { anyNull = true; break; }
        }
      } else if (!isGuaranteedNonNullOpaqueType(cur.typeName)) {
        anyNull = true;
      }
    } else if (cur.kind === D.V.ONE_OF && Array.isArray(cur.values)) {
      let localAnyNull = false;
      let localAllNull = cur.values.length > 0;
      for (let i = 0; i < cur.values.length; i++) {
        if (cur.values[i] === null || cur.values[i] === undefined) localAnyNull = true;
        else localAllNull = false;
      }
      if (localAnyNull) anyNull = true;
      if (!localAllNull) allDef = false;
    } else {
      allDef = false;
    }
  }
  if (!sawLeaf) return null;
  if (allDef) return 'definite';
  if (anyNull) return 'may';
  return null;
}

// --- Escape tracking ----------------------------------------------------

function markEscapedObjIds(ctx, val) {
  if (!val || !ctx || !ctx.alloc || typeof val !== 'object') return;
  if (val.kind === D.V.OBJECT && val.objId) {
    ctx.alloc.escapedObjIds.add(val.objId);
    return;
  }
  if (val.kind === D.V.DISJUNCT && Array.isArray(val.variants)) {
    for (let i = 0; i < val.variants.length; i++) {
      const v = val.variants[i];
      if (v && v.kind === D.V.OBJECT && v.objId) {
        ctx.alloc.escapedObjIds.add(v.objId);
      }
    }
  }
}

function regValMentionsObjId(v, objId) {
  if (!v) return false;
  if (v.kind === D.V.OBJECT) return v.objId === objId;
  if (v.kind === D.V.CLOSURE) {
    if (Array.isArray(v.captures)) {
      for (let ci = 0; ci < v.captures.length; ci++) {
        const cv = v.captures[ci] && v.captures[ci].value;
        if (!cv) continue;
        if (cv.kind === D.V.OBJECT && cv.objId === objId) return true;
        if (cv.kind === D.V.DISJUNCT && Array.isArray(cv.variants)) {
          for (let j = 0; j < cv.variants.length; j++) {
            if (cv.variants[j] && cv.variants[j].kind === D.V.OBJECT && cv.variants[j].objId === objId) return true;
          }
        }
      }
    }
    return false;
  }
  if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
    for (let i = 0; i < v.variants.length; i++) {
      const vv = v.variants[i];
      if (!vv) continue;
      if (vv.kind === D.V.OBJECT && vv.objId === objId) return true;
      if (vv.kind === D.V.CLOSURE && Array.isArray(vv.captures)) {
        for (let ci = 0; ci < vv.captures.length; ci++) {
          const cv = vv.captures[ci] && vv.captures[ci].value;
          if (cv && cv.kind === D.V.OBJECT && cv.objId === objId) return true;
        }
      }
    }
  }
  return false;
}

const _blockLiveAfterCache = new WeakMap();
const _lbFlatRegsCache = new WeakMap();

function getLbFlatRegs(lb) {
  let hit = _lbFlatRegsCache.get(lb);
  if (hit !== undefined) return hit;
  const chain = [];
  let cur = lb;
  while (cur && cur !== Object.prototype && !_lbFlatRegsCache.has(cur)) {
    chain.push(cur);
    cur = Object.getPrototypeOf(cur);
  }
  for (let ci = chain.length - 1; ci >= 0; ci--) {
    const node = chain[ci];
    const proto = Object.getPrototypeOf(node);
    const hasProto = !!(proto && proto !== Object.prototype);
    const ownKs = Object.keys(node);
    let arr = null;
    if (hasProto && _lbFlatRegsCache.has(proto)) {
      let shadows = false;
      for (let ki = 0; ki < ownKs.length; ki++) {
        if (proto[ownKs[ki]] !== undefined) { shadows = true; break; }
      }
      if (!shadows) {
        const pArr = _lbFlatRegsCache.get(proto);
        arr = pArr.slice();
        for (let ki = 0; ki < ownKs.length; ki++) {
          const r = node[ownKs[ki]];
          if (typeof r === 'string') arr.push(r);
        }
      }
    }
    if (!arr) {
      arr = [];
      const seenKeys = new Set();
      let p = node;
      while (p && p !== Object.prototype) {
        const pks = Object.keys(p);
        for (let ki = 0; ki < pks.length; ki++) {
          const k = pks[ki];
          if (seenKeys.has(k)) continue;
          seenKeys.add(k);
          const r = p[k];
          if (typeof r === 'string') arr.push(r);
        }
        p = Object.getPrototypeOf(p);
      }
    }
    _lbFlatRegsCache.set(node, arr);
  }
  return _lbFlatRegsCache.get(lb);
}

function getBlockLiveAfterIndex(fn, blockId) {
  if (!fn || fn.hasDirectEval || !fn._liveAfterPhis || !blockId) return null;
  const blk = fn.cfg && fn.cfg.blocks && fn.cfg.blocks.get(blockId);
  if (!blk || !Array.isArray(blk.instructions)) return null;
  let cached = _blockLiveAfterCache.get(blk);
  if (cached !== undefined) return cached;
  const ins = blk.instructions;
  const n = ins.length;
  const instrIdx = new Map();
  for (let i = 0; i < n; i++) {
    if (ins[i]) instrIdx.set(ins[i], i);
  }
  const recorded = new Set();
  const orderedRegs = [];
  const orderedLastUse = [];
  let curIdx = n;
  const addReg = (r) => {
    if (typeof r === 'string' && !recorded.has(r)) {
      recorded.add(r);
      orderedRegs.push(r);
      orderedLastUse.push(curIdx);
    }
  };
  if (fn._finalSlotRegs) {
    for (const sk in fn._finalSlotRegs) addReg(fn._finalSlotRegs[sk]);
  }
  if (fn._branchPhiRefRegs) {
    const refSet = fn._branchPhiRefRegs.get(blockId);
    if (refSet) for (const r of refSet) addReg(r);
  }
  const succs = blk.succs || [];
  for (let si = 0; si < succs.length; si++) {
    const sid = succs[si];
    const sLive = fn._liveAfterPhis.get(sid);
    if (!sLive) continue;
    const sBlk = fn.cfg.blocks.get(sid);
    let sPhiDefs = null;
    if (sBlk && Array.isArray(sBlk.instructions)) {
      for (let pi = 0; pi < sBlk.instructions.length; pi++) {
        const phi = sBlk.instructions[pi];
        if (!phi || phi.op !== OP.PHI) break;
        if (phi.dest != null) {
          if (!sPhiDefs) sPhiDefs = new Set();
          sPhiDefs.add(phi.dest);
          if (sLive.has(phi.dest) && Array.isArray(phi.incoming)) {
            for (let ki = 0; ki < phi.incoming.length; ki++) {
              const inc = phi.incoming[ki];
              if (inc && inc.pred === blockId) addReg(inc.value);
            }
          }
        }
      }
    }
    for (const r of sLive) {
      if (!sPhiDefs || !sPhiDefs.has(r)) addReg(r);
    }
  }
  const term = blk.terminator;
  if (term) {
    addReg(term.cond);
    addReg(term.value);
    addReg(term.discriminant);
    if (term.exitSlotCopies) {
      for (let ci = 0; ci < term.exitSlotCopies.length; ci++) addReg(term.exitSlotCopies[ci][1]);
    }
    if (fn._defs && ((term.op === OP.BRANCH && typeof term.cond === 'string') ||
        (term.op === OP.RETURN && typeof term.value === 'string'))) {
      const rootR = term.op === OP.BRANCH ? term.cond : term.value;
      const seen = new Set([rootR]);
      const stk = [rootR];
      while (stk.length > 0) {
        const r = stk.pop();
        addReg(r);
        const d = fn._defs.get(r);
        if (!d) continue;
        if (d.op === OP.UN_OP) {
          if (typeof d.operand === 'string' && !seen.has(d.operand)) { seen.add(d.operand); stk.push(d.operand); }
        } else if (d.op === OP.BIN_OP) {
          if (typeof d.left === 'string' && !seen.has(d.left)) { seen.add(d.left); stk.push(d.left); }
          if (typeof d.right === 'string' && !seen.has(d.right)) { seen.add(d.right); stk.push(d.right); }
        } else if (d.op === OP.GET_PROP) {
          if (typeof d.object === 'string' && !seen.has(d.object)) { seen.add(d.object); stk.push(d.object); }
        } else if (d.op === OP.GET_INDEX) {
          if (typeof d.object === 'string' && !seen.has(d.object)) { seen.add(d.object); stk.push(d.object); }
          if (typeof d.key === 'string' && !seen.has(d.key)) { seen.add(d.key); stk.push(d.key); }
        } else if (d.op === OP.CALL) {
          if (typeof d.callee === 'string' && !seen.has(d.callee)) { seen.add(d.callee); stk.push(d.callee); }
          if (typeof d.thisArg === 'string' && !seen.has(d.thisArg)) { seen.add(d.thisArg); stk.push(d.thisArg); }
          if (d.args) {
            for (let ai = 0; ai < d.args.length; ai++) {
              const a = d.args[ai];
              if (typeof a === 'string' && !seen.has(a)) { seen.add(a); stk.push(a); }
            }
          }
        }
      }
    }
  }
  const seenLb = new Set();
  const processedChildOf = new Map();
  for (let j = n - 1; j >= 0; j--) {
    const ci = ins[j];
    if (!ci) continue;
    curIdx = j;
    addReg(ci.operand);
    addReg(ci.left);
    addReg(ci.right);
    addReg(ci.object);
    addReg(ci.key);
    addReg(ci.value);
    addReg(ci.src);
    addReg(ci.source);
    addReg(ci.callee);
    addReg(ci.thisArg);
    addReg(ci.ctor);
    addReg(ci.restSource);
    addReg(ci.catchFallbackReg);
    addReg(ci.savedThrowReg);
    addReg(ci.savedDefReg);
    if (ci.args) for (let k = 0; k < ci.args.length; k++) addReg(ci.args[k]);
    if (ci.elements) for (let k = 0; k < ci.elements.length; k++) addReg(ci.elements[k]);
    if (ci.properties) for (const pk in ci.properties) addReg(ci.properties[pk]);
    if (ci.liveBindings) {
      const lb = ci.liveBindings;
      if (!seenLb.has(lb)) {
        seenLb.add(lb);
        const shadowedKeys = processedChildOf.get(lb);
        if (shadowedKeys !== undefined) {
          for (let ki = 0; ki < shadowedKeys.length; ki++) addReg(lb[shadowedKeys[ki]]);
        } else {
          const flatRegs = getLbFlatRegs(lb);
          for (let ri = 0; ri < flatRegs.length; ri++) addReg(flatRegs[ri]);
        }
        const proto = Object.getPrototypeOf(lb);
        if (proto && proto !== Object.prototype && !seenLb.has(proto) && !processedChildOf.has(proto)) {
          processedChildOf.set(proto, Object.keys(lb));
        }
      }
    }
    if (ci.captures) {
      for (let k = 0; k < ci.captures.length; k++) {
        const cap = ci.captures[k];
        if (cap) { addReg(cap.outerReg); addReg(cap.finalOuterReg); }
      }
    }
    if (ci.fields) for (let k = 0; k < ci.fields.length; k++) if (Array.isArray(ci.fields[k])) addReg(ci.fields[k][1]);
    if (ci.getters) for (let k = 0; k < ci.getters.length; k++) if (Array.isArray(ci.getters[k])) addReg(ci.getters[k][1]);
    if (ci.setters) for (let k = 0; k < ci.setters.length; k++) if (Array.isArray(ci.setters[k])) addReg(ci.setters[k][1]);
    if (ci.meta) for (let k = 0; k < ci.meta.length; k++) if (Array.isArray(ci.meta[k])) addReg(ci.meta[k][1]);
    if (ci.entries) {
      for (let k = 0; k < ci.entries.length; k++) {
        const e = ci.entries[k];
        if (e) { addReg(e.valReg); addReg(e.keyReg); addReg(e.reg); }
      }
    }
    if (ci.computed) {
      for (let k = 0; k < ci.computed.length; k++) {
        const p = ci.computed[k];
        if (p) { addReg(p.keyReg); addReg(p.valReg); }
      }
    }
    if (ci.spreads) {
      for (let k = 0; k < ci.spreads.length; k++) {
        const sp = ci.spreads[k];
        if (typeof sp === 'string') addReg(sp);
        else if (sp) addReg(sp.reg);
      }
    }
  }
  cached = {
    instrIdx,
    orderedRegs,
    orderedLastUse: Int32Array.from(orderedLastUse),
  };
  _blockLiveAfterCache.set(blk, cached);
  return cached;
}

function stateRegsMentionObjId(state, objId, excludeReg, blockLiveInfo, stopInstrIdx) {
  if (!state || !state.regs) return false;
  if (blockLiveInfo && stopInstrIdx !== undefined) {
    const regs = blockLiveInfo.orderedRegs;
    const lastUse = blockLiveInfo.orderedLastUse;
    const len = regs.length;
    for (let k = 0; k < len; k++) {
      if (lastUse[k] <= stopInstrIdx) break;
      const reg = regs[k];
      if (excludeReg && reg === excludeReg) continue;
      const v = D.overlayGetRaw(state.regs, reg);
      if (v && regValMentionsObjId(v, objId)) return true;
    }
    return false;
  }
  for (const [reg, v] of D.overlayEntries(state.regs)) {
    if (excludeReg && reg === excludeReg) continue;
    if (v && regValMentionsObjId(v, objId)) return true;
  }
  return false;
}

function valueMentionsObjId(val, objId, sharedSeen) {
  if (!val || typeof val !== 'object') return false;
  if (val.kind !== D.V.OBJECT && val.kind !== D.V.CLOSURE && val.kind !== D.V.DISJUNCT &&
      !val.boundCall && !val.fnCell && !val.domCell && !val._promiseBox &&
      !val.resolutionValue && !val.rejectionValue && !val.refinedProps) {
    return false;
  }
  if (val.kind === D.V.OBJECT && !val.refinedProps && !val._promiseBox &&
      !val.resolutionValue && !val.rejectionValue && !val.boundCall && !val.fnCell && !val.domCell) {
    return val.objId === objId;
  }
  if (sharedSeen && sharedSeen.has(val)) return false;
  const stack = [val];
  const seen = sharedSeen || new Set();
  while (stack.length > 0) {
    const v = stack.pop();
    if (!v || typeof v !== 'object') continue;
    if (v.kind === D.V.OBJECT && !v.refinedProps && !v._promiseBox &&
        !v.resolutionValue && !v.rejectionValue && !v.boundCall && !v.fnCell && !v.domCell) {
      if (v.objId === objId) return true;
      continue;
    }
    if (v.kind !== D.V.OBJECT && v.kind !== D.V.CLOSURE && v.kind !== D.V.DISJUNCT &&
        !v.boundCall && !v.fnCell && !v.domCell && !v._promiseBox &&
        !v.resolutionValue && !v.rejectionValue && !v.refinedProps) {
      continue;
    }
    if (seen.has(v)) continue;
    seen.add(v);
    if (v.kind === D.V.OBJECT) {
      if (v.objId === objId) return true;
    } else if (v.kind === D.V.CLOSURE) {
      if (v.fnCell === objId) return true;
      if (Array.isArray(v.captures)) {
        for (let ci = 0; ci < v.captures.length; ci++) {
          const cap = v.captures[ci];
          if (!cap) continue;
          if (cap.envCellId === objId) return true;
          if (cap.envCellIds && cap.envCellIds.has(objId)) return true;
          if (cap.value) stack.push(cap.value);
        }
      }
    } else if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      for (let i = 0; i < v.variants.length; i++) stack.push(v.variants[i]);
    }
    if (v.boundCall) {
      if (v.boundCall.target) stack.push(v.boundCall.target);
      if (v.boundCall.thisArg) stack.push(v.boundCall.thisArg);
      if (v.boundCall.boundThis) stack.push(v.boundCall.boundThis);
      if (Array.isArray(v.boundCall.args)) {
        for (let bi = 0; bi < v.boundCall.args.length; bi++) stack.push(v.boundCall.args[bi]);
      }
      if (Array.isArray(v.boundCall.boundArgs)) {
        for (let bi = 0; bi < v.boundCall.boundArgs.length; bi++) stack.push(v.boundCall.boundArgs[bi]);
      }
    }
    if (v.fnCell === objId) return true;
    if (v.domCell === objId) return true;
    if (v._promiseBox && v._promiseBox.objId === objId) return true;
    if (v.resolutionValue) stack.push(v.resolutionValue);
    if (v.rejectionValue) stack.push(v.rejectionValue);
    if (v.refinedProps && typeof v.refinedProps === 'object') {
      for (const pk in v.refinedProps) {
        if (pk !== '_epoch') stack.push(v.refinedProps[pk]);
      }
    }
  }
  return false;
}

function cellMentionsObjId(cell, objId, sharedSeen) {
  if (!cell || typeof cell !== 'object') return false;
  if (sharedSeen && sharedSeen.has(cell)) return false;
  if (cell.proto === objId) return true;
  if (cell.copiedFrom && cell.copiedFrom.srcId === objId) return true;
  if (cell.cwCopiedFrom && cell.cwCopiedFrom.srcId === objId) return true;
  if (cell.protos) {
    if (typeof cell.protos.has === 'function') {
      if (cell.protos.has(objId)) return true;
    } else if (Array.isArray(cell.protos)) {
      for (let i = 0; i < cell.protos.length; i++) {
        if (cell.protos[i] === objId) return true;
      }
    }
  }
  if (Array.isArray(cell.classChain)) {
    for (let i = 0; i < cell.classChain.length; i++) {
      if (cell.classChain[i] === objId) return true;
    }
  }
  const maps = D.CELL_VALUE_MAPS;
  for (let mi = 0; mi < maps.length; mi++) {
    const m = cell[maps[mi]];
    if (!m) continue;
    for (const k in m) {
      if (valueMentionsObjId(m[k], objId, sharedSeen)) return true;
    }
  }
  if (sharedSeen) sharedSeen.add(cell);
  return false;
}

// Sound GC-unreachability check: returns true only when `objId` is provably
// unreachable from current registers, every enclosing caller frame's registers /
// `this` / arguments / callStack, pending throws, dynIdx entries, generator
// yields, registered callbacks, opaque JSON escape sets, and every other heap
// cell in `state.heap`. Used to permit strong-overwrite when a fresh allocation
// reuses a dead slot instead of joining with unreachable garbage.
function isObjIdDeadGarbage(ctx, state, objId, excludeReg) {
  if (!ctx || !state || !objId) return false;
  if (ctx.opaque.jsonEscapedObjIds && ctx.opaque.jsonEscapedObjIds.has(objId)) return false;
  if (ctx.opaque.jsonOrProtoEscapedObjIds && ctx.opaque.jsonOrProtoEscapedObjIds.has(objId)) return false;
  if (state.callStack && stackHasObjId(state.callStack, objId)) return false;
  const seen = new Set();
  if (state.regs) {
    if (D.overlaySome(state.regs, (reg, v) => (!excludeReg || reg !== excludeReg) && valueMentionsObjId(v, objId, seen))) {
      return false;
    }
  }
  const callerStack = ctx.walk.callerRegsStack;
  if (Array.isArray(callerStack)) {
    for (let fi = 0; fi < callerStack.length; fi++) {
      const fr = callerStack[fi];
      if (!fr) continue;
      if (fr.thisVal && valueMentionsObjId(fr.thisVal, objId, seen)) return false;
      if (Array.isArray(fr.args)) {
        for (let ai = 0; ai < fr.args.length; ai++) {
          if (valueMentionsObjId(fr.args[ai], objId, seen)) return false;
        }
      }
      if (fr.regs) {
        if (D.overlaySome(fr.regs, (_reg, v) => valueMentionsObjId(v, objId, seen))) return false;
      }
    }
  }
  if (state.throws) {
    if (state.throws.pending && valueMentionsObjId(state.throws.pending, objId, seen)) return false;
    if (state.throws.value && valueMentionsObjId(state.throws.value, objId, seen)) return false;
  }
  if (state.dynIdx) {
    for (const dk in state.dynIdx) {
      const entry = state.dynIdx[dk];
      if (!entry) continue;
      if (entry.val && valueMentionsObjId(entry.val, objId, seen)) return false;
      if (Array.isArray(entry.objIds) && entry.objIds.indexOf(objId) !== -1) return false;
      if (Array.isArray(entry.cells) && entry.cells.indexOf(objId) !== -1) return false;
    }
  }
  if (Array.isArray(ctx.frame.generatorYields) && ctx.frame.generatorYields.length > 0) {
    for (let gi = 0; gi < ctx.frame.generatorYields.length; gi++) {
      if (valueMentionsObjId(ctx.frame.generatorYields[gi], objId, seen)) return false;
    }
  }
  const cbs = ctx.events.registeredCallbacks;
  if (Array.isArray(cbs) && cbs.length > 0) {
    for (let ci = 0; ci < cbs.length; ci++) {
      const cb = cbs[ci];
      if (!cb) continue;
      if (cb.thisVal && valueMentionsObjId(cb.thisVal, objId, seen)) return false;
      if (cb.fnCell === objId) return false;
      if (Array.isArray(cb.boundArgs)) {
        for (let bi = 0; bi < cb.boundArgs.length; bi++) {
          if (valueMentionsObjId(cb.boundArgs[bi], objId, seen)) return false;
        }
      }
      if (Array.isArray(cb.captures)) {
        for (let ki = 0; ki < cb.captures.length; ki++) {
          const cap = cb.captures[ki];
          if (!cap) continue;
          if (cap.envCellId === objId) return false;
          if (cap.envCellIds && cap.envCellIds.has(objId)) return false;
          if (cap.value && valueMentionsObjId(cap.value, objId, seen)) return false;
        }
      }
    }
  }
  if (state.heap) {
    // Strip any active callee readLog: dead-GC validity is already tracked
    // explicitly via `deadGcObjIds` on call summaries and re-checked on replay,
    // so scanning the heap here must never poison `_readLog._fullScan`.
    const rawHeap = D.overlayWithoutReadLog(state.heap);
    const hint = ctx.alloc && ctx.alloc.lastLiveHolder ? ctx.alloc.lastLiveHolder.get(objId) : null;
    if (hint && hint !== objId) {
      const hc = D.overlayGetRaw(rawHeap, hint);
      if (hc && cellMentionsObjId(hc, objId, seen)) return false;
    }
    const birth = ctx.alloc && ctx.alloc.birthHeap ? ctx.alloc.birthHeap.get(objId) : null;
    if (birth) {
      // Every cell identical (by HAMT structural sharing) to the snapshot taken
      // before `objId` was first created cannot possibly contain `objId`.
      const delta = D.overlaysDelta(birth, rawHeap);
      for (const k of delta.keys) {
        if (k === objId || k === hint) continue;
        const c = D.overlayGetRaw(rawHeap, k);
        if (c && cellMentionsObjId(c, objId, seen)) {
          if (ctx.alloc.lastLiveHolder) ctx.alloc.lastLiveHolder.set(objId, k);
          return false;
        }
      }
    } else {
      let holder = null;
      D.overlaySome(rawHeap, (k, c) => {
        if (k === objId || k === hint) return false;
        if (cellMentionsObjId(c, objId, seen)) { holder = k; return true; }
        return false;
      });
      if (holder !== null) {
        if (ctx.alloc && ctx.alloc.lastLiveHolder) ctx.alloc.lastLiveHolder.set(objId, holder);
        return false;
      }
    }
  }
  return true;
}

// Pure read-log-free check: returns the key of a heap cell (`!== objId`) in
// `rawHeap` that mentions `objId`, or `null` if none exists. Uses the
// `lastLiveHolder` hint and `birthHeap` HAMT delta so summary-replay
// `unaliasedObjIds` guards run in O(delta) without scanning unchanged cells.
function findHeapCellMentioningObjId(ctx, rawHeap, objId) {
  if (!rawHeap || !objId) return null;
  const seen = new Set();
  const hint = ctx && ctx.alloc && ctx.alloc.lastLiveHolder ? ctx.alloc.lastLiveHolder.get(objId) : null;
  if (hint && hint !== objId) {
    const hc = D.overlayGetRaw(rawHeap, hint);
    if (hc && cellMentionsObjId(hc, objId, seen)) return hint;
  }
  const birth = ctx && ctx.alloc && ctx.alloc.birthHeap ? ctx.alloc.birthHeap.get(objId) : null;
  if (birth) {
    const delta = D.overlaysDelta(birth, rawHeap);
    for (const k of delta.keys) {
      if (k === objId || k === hint) continue;
      const c = D.overlayGetRaw(rawHeap, k);
      if (c && cellMentionsObjId(c, objId, seen)) {
        if (ctx.alloc.lastLiveHolder) ctx.alloc.lastLiveHolder.set(objId, k);
        return k;
      }
    }
    return null;
  }
  let holder = null;
  D.overlaySome(rawHeap, (k, c) => {
    if (k === objId || k === hint) return false;
    if (cellMentionsObjId(c, objId, seen)) { holder = k; return true; }
    return false;
  });
  if (holder !== null) {
    if (ctx && ctx.alloc && ctx.alloc.lastLiveHolder) ctx.alloc.lastLiveHolder.set(objId, holder);
    return holder;
  }
  return null;
}

function markEscapedArgsValue(ctx, val, onlyInactive) {
  if (!val || !ctx) return;
  markEscapedObjIds(ctx, val);
  const stack = [val];
  const seen = new Set();
  while (stack.length > 0) {
    const v = stack.pop();
    if (!v || typeof v !== 'object' || seen.has(v)) continue;
    seen.add(v);
    if (v.kind === D.V.OBJECT && v.objId && v.objId.startsWith('O:args:')) {
      if (!onlyInactive || !(ctx.walk.activeArgsCount && ctx.walk.activeArgsCount.get(v.objId) > 0)) {
        if (ctx.alloc) ctx.alloc.escapedArgsIds.add(v.objId);
      }
      continue;
    }
    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      for (let i = 0; i < v.variants.length; i++) stack.push(v.variants[i]);
    }
    if (v.resolutionValue) stack.push(v.resolutionValue);
    if (v.rejectionValue) stack.push(v.rejectionValue);
  }
}

function exactStrOfOpaque(v) {
  if (v && v.kind === D.V.OPAQUE && v.strPattern &&
      typeof v.strPattern.exactLength === 'number') {
    const p = v.strPattern.prefix || '';
    if (p.length === v.strPattern.exactLength) return p;
    const s = v.strPattern.suffix || '';
    if (s.length === v.strPattern.exactLength) return s;
  }
  return null;
}

// Extract all concrete string candidates from a Value (CONCRETE, ONE_OF,
// exact-length strPattern Opaque, or DISJUNCT of those) for conditional
// call-arg sink matching and property-key resolution.
function extractStringCandidates(val) {
  const out = [];
  if (!val || val.kind === D.V.BOTTOM) return out;
  const primToStr = (x) => (x === null || typeof x !== 'object') ? String(x) : null;
  for (const v of D.disjunctVariants(val)) {
    if (!v) continue;
    if (v.kind === D.V.CONCRETE) {
      const s = primToStr(v.value);
      if (s !== null) out.push(s);
    } else if (v.kind === D.V.ONE_OF && Array.isArray(v.values)) {
      for (let i = 0; i < v.values.length; i++) {
        const s = primToStr(v.values[i]);
        if (s !== null) out.push(s);
      }
    } else {
      const es = exactStrOfOpaque(v);
      if (es !== null) out.push(es);
    }
  }
  return out;
}

function noteObjectAllocation(ctx, state, objId) {
  if (!ctx || !ctx.alloc || !objId) return;
  const existed = !!(state && state.heap && D.overlayGetRaw(state.heap, objId));
  if (existed) {
    ctx.alloc.singletonObjIds.delete(objId);
    ctx.alloc.multiAllocObjIds.add(objId);
  } else if (!ctx.alloc.multiAllocObjIds.has(objId)) {
    ctx.alloc.singletonObjIds.add(objId);
  }
}

module.exports = {
  ERROR_CTORS,
  CLASS_PROTO_SUFFIX,
  DEFAULT_ITERATOR_METHOD,
  RAW_TEXT_DOM_TYPES,
  RAW_TEXT_TAG_NAMES,
  isStringLikeValue,
  extractStringCandidates,
  hasOwn,
  dbRoot,
  dbType,
  dbEvent,
  mergeLabelSets,
  unwrapPromiseVariant,
  unwrapPromiseValue,
  collectReachableHeapTaint,
  getAnalyseFunction,
  getFunctionById,
  accessorClosures,
  classPrototypeCells,
  classBodyMember,
  classProtoParentId,
  intrinsicDefaultParentId,
  builtinCtorDefaultParent,
  materializeProtoTargetCell,
  implicitCallInstr,
  iteratedElementType,
  iteratedElementTypeForValue,
  raiseGeneratorThrow,
  getCapturedSlotKeySet,
  calleeSiteContextKey,
  currentEnvCellId,
  callStackAllowsDeepPeerSlots,
  stackHasObjId,
  siteObjId,
  nextObjId,
  markMayThrow,
  markDefiniteThrow,
  receiverNullishThrowKind,
  markEscapedObjIds,
  stateRegsMentionObjId,
  valueMentionsObjId,
  cellMentionsObjId,
  isObjIdDeadGarbage,
  findHeapCellMentioningObjId,
  markEscapedArgsValue,
  noteObjectAllocation,
  noteArrayLengthShrunk(ctx) {
    if (!ctx) return;
    ctx.epochs.arrShrink = (ctx.epochs.arrShrink || 0) + 1;
    ctx.frame.shrunkArrLength = true;
  },
};
