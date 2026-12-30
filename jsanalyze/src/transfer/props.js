// transfer/props.js — property/index read, write, delete, prototype lookup,
// Proxy trap dispatch, and DOM state mirroring facade.
//
// Strictly iterative, zero silent catches, zero circular requires (wired via
// createProps(deps) from transfer.js).

'use strict';

const { OP } = require('../ir.js');
const D = require('../domain.js');
const TDB = require('../typedb.js');
const {
  FN_PROTO_KEYS,
  KNOWN_BUILTIN_CTOR_PROPS,
  KNOWN_JSON_PROTO_PROPS,
  boundMethodCellKey,
  builtinIteratorSpec,
  builtinProtoHasUnknownSymbol,
  cwKeyCouldMatchProp,
  globalVarAliasGap,
  keyDisjointFromPattern,
  narrowComputedWriteForProp,
  numericKeyCouldMatchProp,
  readOpaqueWriteSummary,
  strPatternMatches,
  strPatternOfKey,
} = require('./props/helpers.js');
const {
  NON_CALLABLE_JSON_OR_PROTO_TYPES,
  cellHasCustomProtoForMeta,
  jsonPropCallableMayMatchProp,
  noteOpaquePropWrite,
  protoCellHasNoExoticStringProto,
  protoCellStaysInJsonClosure,
  valueMayBeCallable,
  valueMayContainExoticStringProto,
  valueStaysInJsonClosure,
  verifyJsonEscapedHeapCells,
} = require('./props/json-closure.js');
const {
  recordProtoPollutionWrite,
  tagProtoPollutionRead,
} = require('./props/proto-provenance.js');
const { createDeleteProp } = require('./props/delete-prop.js');
const { createGetProp } = require('./props/get-prop.js');
const { createGetIndex } = require('./props/get-index.js');
const { createSetProp } = require('./props/set-prop.js');
const { createSetIndex } = require('./props/set-index.js');

function createProps(deps) {
  const {
    DEFAULT_ITERATOR_METHOD, classProtoParentId, dbRoot, dbType, getFunctionById, hasOwn, intrinsicDefaultParentId, receiverNullishThrowKind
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
    const curFn = (ctx && ctx.module && ctx.step.currentFnId != null)
      ? getFunctionById(ctx.module, ctx.step.currentFnId)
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
    if (curRegIn != null && ctx && ctx.module && ctx.step.currentFnId != null) {
      const topFn = getFunctionById(ctx.module, ctx.step.currentFnId);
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
      if (!ctx.caches.ownKeyCellUids) {
        if (!allocate) return null;
        ctx.caches.ownKeyCellUids = new WeakMap();
      }
      let uid = ctx.caches.ownKeyCellUids.get(cell);
      if (uid === undefined) {
        if (!allocate) return null;
        uid = ++ctx.epochs.ownKeyCellUid;
        ctx.caches.ownKeyCellUids.set(cell, uid);
      }
      return 'cell:' + ref.cellId + '#' + uid;
    }
    if (ref.reg != null && ctx && ctx.module && ctx.step.currentFnId != null) {
      const fnStack = ctx.walk.fnStack;
      const actStack = ctx.walk.fnActStack;
      if (!fnStack || !actStack || fnStack.length === 0 || fnStack.length !== actStack.length) return null;
      let curFn = getFunctionById(ctx.module, ctx.step.currentFnId);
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
      if (ctx.epochs) ctx.epochs.actKeyOwnerMint = (ctx.epochs.actKeyOwnerMint || 0) + 1;
      return 'reg:' + curFn.id + '#' + actId + ':' + curReg;
    }
    return null;
  }

  function resolveSummaryArrRegToken(ctx, reg, state) {
    if (reg == null || !ctx || !ctx.walk.fnStack || !ctx.walk.fnActStack ||
        ctx.walk.fnStack.length === 0 || ctx.walk.fnStack.length !== ctx.walk.fnActStack.length) {
      return null;
    }
    let curFn = ctx.walk.fnStack[ctx.walk.fnStack.length - 1];
    if (!curFn) return null;
    let cur = reg;
    const peelCopies = (fn, r, curState, isTopFrame) => {
      const defs = fn && fn._defs;
      if (!defs) return r;
      let x = r;
      const seen = new Set();
      const rawFb = isTopFrame ? ((curState && curState._fromBlock) || ctx.frame.fromBlock) : null;
      const fb = (rawFb && rawFb !== '__backedge__') ? rawFb : null;
      const curBlk = (fb && ctx.frame.blockId != null && fn.cfg && fn.cfg.blocks)
        ? fn.cfg.blocks.get(ctx.frame.blockId) : null;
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
    for (let si = ctx.walk.fnStack.length - 1; si >= 0; si--) {
      if (ctx.walk.fnStack[si] && ctx.walk.fnStack[si].id === curFn.id) {
        actId = ctx.walk.fnActStack[si];
        break;
      }
    }
    if (actId == null) return null;
    if (ctx.epochs) ctx.epochs.actKeyOwnerMint = (ctx.epochs.actKeyOwnerMint || 0) + 1;
    return 'sreg:' + curFn.id + '#' + actId + ':' + cur;
  }

  function canonicalSregRoot(ctx, tok) {
    if (!tok) return null;
    const m = ctx && ctx.walk.fnParamSregMap;
    if (!m || m.size === 0) return tok;
    let cur = tok;
    const seen = new Set();
    while (m.has(cur) && !seen.has(cur)) {
      seen.add(cur);
      const next = m.get(cur);
      if (!next || next === cur) break;
      cur = next;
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
    return (Number.isInteger(ep) && ep === ((ctx && ctx.epochs.arrShrink) || 0))
      ? tok.slice(0, seIdx)
      : null;
  }

  function inBoundsSetMatchesToken(ctx, ibSet, targetTok, cellHasLengthShrunk) {
    if (!ibSet || ibSet.size === 0 || !targetTok) return false;
    if (!cellHasLengthShrunk && ibSet.has(targetTok)) return true;
    const m = ctx && ctx.walk.fnParamSregMap;
    const targetRoot = (m && m.size > 0) ? canonicalSregRoot(ctx, targetTok) : null;
    for (const rawTok of ibSet) {
      const tok = stripValidInBoundsShrinkEpoch(ctx, rawTok, !!cellHasLengthShrunk);
      if (!tok) continue;
      if (tok === targetTok) return true;
      if (targetRoot && canonicalSregRoot(ctx, tok) === targetRoot) return true;
    }
    return false;
  }

  function isKeyInBoundsForDenseArray(ctx, cell, objId, objReg, keyVal, heap) {
    if (!cell || cell.kind !== 'Array' || !keyVal || !keyVal.inBoundsOf) return false;
    if (D.cellMeta(cell, 'hasDeletedProp') || D.cellMeta(cell, 'hasHoles')) {
      return false;
    }
    const shrunk = !!D.cellMeta(cell, 'lengthShrunk');
    if (heap) D.noteAuxMetaRead(heap, objId, D.AUX_META_IS_SUMMARY | D.AUX_META_LENGTH_SHRUNK);
    if (!cell.isSummary) {
      for (const rawTok of keyVal.inBoundsOf) {
        if (stripValidInBoundsShrinkEpoch(ctx, rawTok, shrunk) === objId) return true;
      }
    }
    const sTok = resolveSummaryArrRegToken(ctx, objReg);
    return !!(sTok && inBoundsSetMatchesToken(ctx, keyVal.inBoundsOf, sTok, shrunk));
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
  // the type itself, its TypeDB `extends` ancestors, `Function` for callable /
  // constructor intrinsics (ECMA-262 §17: built-in functions have
  // [[Prototype]] = %Function.prototype%), then `Object`.
  function builtinProtoChain(db, typeName) {
    const chain = [];
    const seen = new Set();
    let cur = typeName;
    let isCallableType = false;
    while (typeof cur === 'string' && cur && !seen.has(cur)) {
      seen.add(cur);
      chain.push(cur);
      const td = dbType(db, cur);
      if (td && (td.call || td.construct || td.prototypeName)) {
        isCallableType = true;
      }
      cur = (td && typeof td.extends === 'string') ? td.extends : null;
    }
    if (isCallableType && !seen.has('Function')) {
      seen.add('Function');
      chain.push('Function');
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
      const c = state && state.heap ? D.overlayGetStruct(state.heap, id) : null;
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
    const c = state && state.heap ? D.overlayGetStruct(state.heap, protoId) : null;
    if (!c) return false;
    if (c.kind === 'Proxy' || c.protoUnknown) return true;
    const ps = D.cellProtos(c);
    if (ps.length === 0) return false;
    const dp = intrinsicDefaultParentId(ctx ? ctx.typeDB : null, protoId);
    return !(ps.length === 1 && ps[0] === dp);
  }

  function flushDirectIndexOut(ctx, key, out) {
    const bulk = ctx && ctx.step.idxProtoDedup && ctx.step.idxProtoDedup.key === key &&
      ctx.step.idxProtoDedup.directBuf ? ctx.step.idxProtoDedup : null;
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
      const pc = D.overlayGetStruct(state.heap, pid);
      if (!pc) return true;
      if (D.cellMeta(pc, 'anySymbol')) return false;
      if (pc.symbols && (hasOwn(pc.symbols, 'toPrimitive') || hasOwn(pc.symbols, 'any'))) return false;
      if (pc.symbolGetters && (hasOwn(pc.symbolGetters, 'toPrimitive') || hasOwn(pc.symbolGetters, 'any'))) return false;
      return true;
    };
    const jsonClosureClean = !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonOrProtoMutated)) &&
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

  // ECMA-262 §7.1.19 (`ToPropertyKey`) for Proxy trap keys (`get`, `set`,
  // `has`, `deleteProperty`). Converts non-Symbol keys to String while
  // preserving String/Symbol facets (and soundly dropping `!str:*` exclusions
  // when coercing a non-String value such as `["__proto__"]` to String).
  function toProxyTrapKey(ctx, state, key, loc) {
    if (!key || key.kind === D.V.BOTTOM) return D.concrete('undefined', 'string', loc);
    if (key.kind === D.V.CONCRETE) {
      if (typeof key.value === 'string' || typeof key.value === 'symbol') return key;
      let sk = D.concrete(String(key.value), 'string', loc, key.labels);
      if (key.assumptionIds && key.assumptionIds.length > 0) {
        sk = D.withAssumptionIds(sk, key.assumptionIds);
      }
      return sk;
    }
    if (key.kind === D.V.ONE_OF && Array.isArray(key.values) && key.values.length > 0) {
      if (key.values.every(x => typeof x === 'string')) return key;
      if (key.values.every(x => typeof x !== 'symbol')) {
        let sk = D.oneOf(key.values.map(x => String(x)), 'string', loc, key.labels);
        if (key.assumptionIds && key.assumptionIds.length > 0) {
          sk = D.withAssumptionIds(sk, key.assumptionIds);
        }
        return sk;
      }
      return key;
    }
    if (key.kind === D.V.INTERVAL) {
      return D.opaque(key.assumptionIds || [], 'String', loc, key.labels);
    }
    if (key.kind === D.V.STR_PATTERN) return key;
    if (key.kind === D.V.OPAQUE) {
      if (key.typeName === 'String' || key.typeName === 'Symbol') return key;
      if (!indexKeyCouldBeSymbol(ctx, state, key)) {
        return D.opaque(key.assumptionIds || [], 'String', loc, key.labels);
      }
      return key;
    }
    if (key.kind === D.V.DISJUNCT && Array.isArray(key.variants) && key.variants.length > 0) {
      const mapped = [];
      let changed = false;
      for (let i = 0; i < key.variants.length; i++) {
        const mv = toProxyTrapKey(ctx, state, key.variants[i], loc);
        if (mv !== key.variants[i]) changed = true;
        mapped.push(mv);
      }
      return changed ? D.joinMany(mapped, ctx ? ctx.typeDB : null) : key;
    }
    if (!indexKeyCouldBeSymbol(ctx, state, key)) {
      return D.opaque(key.assumptionIds || [], 'String', loc, key.labels);
    }
    return key;
  }

  function protoOpaqueReadValue(ctx, state, po, loc, isSymKey, symName, noSpecialProtoCtor) {
    const poVars = po ? D.disjunctVariants(po) : [];
    const CLOSED_PO_CTORS = {
      GlobalObjectCtor:   { name: 'Object',   inst: 'Object',   numConsts: false },
      GlobalArrayCtor:    { name: 'Array',    inst: 'Array',    numConsts: false },
      GlobalFunctionCtor: { name: 'Function', inst: 'Function', numConsts: false },
      GlobalStringCtor:   { name: 'String',   inst: 'String',   numConsts: false },
      GlobalNumber:       { name: 'Number',   inst: 'Number',   numConsts: true  },
      GlobalBoolean:      { name: 'Boolean',  inst: 'Boolean',  numConsts: false },
    };
    if (isSymKey && typeof symName === 'string' && symName.length > 0 && symName !== 'any' && poVars.length > 0) {
      const symClean = symName === 'toStringTag'
        ? !(ctx && ctx.opaque.toStringTagMutated)
        : !(ctx && ctx.opaque.metaMutated);
      if (symClean) {
        const symParts = [];
        let symAllClosed = true;
        const collectOwnBuiltinSym = (jt, pAssump, pLabels) => {
          if (builtinProtoHasUnknownSymbol(state, jt)) return false;
          if (state && state.heap) {
            const pIds = jt === 'Object'
              ? ['builtin:Object.prototype']
              : ['builtin:' + jt + '.prototype', 'builtin:Object.prototype'];
            for (let pi = 0; pi < pIds.length; pi++) {
              const pc = D.overlayGet(state.heap, pIds[pi]);
              const hit = D.cellMapGet(pc, 'symbols', symName);
              if (hit !== undefined) {
                symParts.push(tagProtoPollutionRead(ctx, hit, pIds[pi], symName, loc));
              }
            }
          }
          if (symName === 'iterator') {
            const itSpec = builtinIteratorSpec(jt, DEFAULT_ITERATOR_METHOD);
            if (itSpec) {
              symParts.push(D.boundMethod(itSpec.ownerType, itSpec.methodName, loc, pLabels, pAssump));
            } else {
              symParts.push(D.concrete(undefined, undefined, loc));
            }
          } else if (symName === 'unscopables' && jt === 'Array') {
            const unscopExtra = !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonOrProtoMutated))
              ? { notArray: true, jsonOrProto: true }
              : { notArray: true };
            symParts.push(Object.freeze(Object.assign({}, D.opaque(pAssump || [], 'Object', loc), unscopExtra)));
          } else if (symName === 'hasInstance' && jt === 'Function') {
            symParts.push(Object.freeze(Object.assign({}, D.opaque(pAssump || [], 'Function', loc), { jsonOrProto: true })));
          } else if (symName === 'species' && jt === 'Function') {
            symParts.push(D.opaque(pAssump || [], 'GlobalArrayCtor', loc));
            symParts.push(D.concrete(undefined, undefined, loc));
          } else {
            symParts.push(D.concrete(undefined, undefined, loc));
          }
          return true;
        };
        for (let vi = 0; vi < poVars.length; vi++) {
          const pv = poVars[vi];
          if (!pv || pv.kind === D.V.BOTTOM) continue;
          if (pv.kind === D.V.CONCRETE || pv.kind === D.V.ONE_OF ||
              pv.kind === D.V.INTERVAL || pv.kind === D.V.STR_PATTERN) {
            symParts.push(D.concrete(undefined, undefined, loc));
            continue;
          }
          if (pv.kind === D.V.BOUND_METHOD) {
            const bmKey = boundMethodCellKey(pv);
            const bmCell = bmKey && state && state.heap ? D.overlayGet(state.heap, bmKey) : null;
            if (bmCell && (D.cellMeta(bmCell, 'anySymbol') || D.cellMeta(bmCell, 'opaqueSource') ||
                (bmCell.symbolGetters && hasOwn(bmCell.symbolGetters, symName)))) {
              symAllClosed = false;
              break;
            }
            const ownBmSym = D.cellMapGet(bmCell, 'symbols', symName);
            if (ownBmSym !== undefined) { symParts.push(ownBmSym); continue; }
            if (!collectOwnBuiltinSym('Function', pv.assumptionIds, pv.labels)) {
              symAllClosed = false;
              break;
            }
            continue;
          }
          if (pv.kind === D.V.OPAQUE && !pv.domCell) {
            if (pv.typeName && !(pv.typeNames && pv.typeNames.size > 1) && hasOwn(CLOSED_PO_CTORS, pv.typeName)) {
              const cm = CLOSED_PO_CTORS[pv.typeName];
              const gc = state && state.heap ? D.overlayGet(state.heap, 'dom:global:' + cm.name) : null;
              if (gc && (D.cellMeta(gc, 'anySymbol') || D.cellMeta(gc, 'opaqueSource') ||
                  D.cellMeta(gc, 'hasAccessor') || (gc.symbolGetters && Object.keys(gc.symbolGetters).length > 0))) {
                symAllClosed = false;
                break;
              }
              const ownG = D.cellMapGet(gc, 'symbols', symName);
              if (ownG !== undefined) { symParts.push(ownG); continue; }
              if (symName === 'species' && cm.name === 'Array') {
                symParts.push(D.opaque(pv.assumptionIds || [], 'GlobalArrayCtor', loc));
                continue;
              }
              if (!collectOwnBuiltinSym('Function', pv.assumptionIds, pv.labels)) {
                symAllClosed = false;
                break;
              }
              continue;
            }
            const isJsonOrProtoSym = !!(pv.jsonOrProto && !(ctx && ctx.opaque.jsonOrProtoMutated));
            if ((pv.jsonDecoded || isJsonOrProtoSym) &&
                (!pv.typeName || pv.typeName === 'Object' || pv.typeName === 'Array' ||
                 pv.typeName === 'String' || pv.typeName === 'Number' || pv.typeName === 'Boolean' ||
                 (isJsonOrProtoSym && pv.typeName === 'Function'))) {
              const candTypes = pv.typeName === 'Array' ? ['Array']
                : pv.typeName === 'String' ? ['String']
                : pv.typeName === 'Number' ? ['Number']
                : pv.typeName === 'Boolean' ? ['Boolean']
                : pv.typeName === 'Function' ? ['Function']
                : (pv.typeName === 'Object' || pv.objectOrNull)
                  ? (isJsonOrProtoSym
                      ? (pv.notArray ? ['Object', 'Function'] : ['Object', 'Array', 'Function'])
                      : (pv.notArray ? ['Object'] : ['Object', 'Array']))
                  : (isJsonOrProtoSym
                      ? (pv.notArray ? ['Object', 'Function', 'String', 'Number', 'Boolean'] : ['Object', 'Array', 'Function', 'String', 'Number', 'Boolean'])
                      : (pv.notArray ? ['Object', 'String', 'Number', 'Boolean'] : ['Object', 'Array', 'String', 'Number', 'Boolean']));
              let pvOk = true;
              for (let ci = 0; ci < candTypes.length; ci++) {
                const jt = candTypes[ci];
                if (jt === 'Function' && isJsonOrProtoSym && state && state.heap) {
                  const gNames = ['Object', 'Array', 'Function', 'String', 'Number', 'Boolean'];
                  for (let gi = 0; gi < gNames.length; gi++) {
                    const gc = D.overlayGet(state.heap, 'dom:global:' + gNames[gi]);
                    if (!gc) continue;
                    if (D.cellMeta(gc, 'anySymbol') || D.cellMeta(gc, 'opaqueSource') ||
                        D.cellMeta(gc, 'hasAccessor') || (gc.symbolGetters && Object.keys(gc.symbolGetters).length > 0)) {
                      pvOk = false;
                      break;
                    }
                    const gSym = D.cellMapGet(gc, 'symbols', symName);
                    if (gSym !== undefined) symParts.push(gSym);
                  }
                  if (!pvOk) break;
                }
                if (!collectOwnBuiltinSym(jt, pv.assumptionIds, pv.labels)) {
                  pvOk = false;
                  break;
                }
              }
              if (pvOk) continue;
            }
          }
          symAllClosed = false;
          break;
        }
        if (symAllClosed && symParts.length > 0) {
          return D.joinMany(symParts, ctx ? ctx.typeDB : null);
        }
      }
    }
    if (!isSymKey && poVars.length > 0 && !(ctx && ctx.opaque.metaMutated)) {
      const fpc = state && state.heap ? D.overlayGet(state.heap, 'builtin:Function.prototype') : null;
      const opc = state && state.heap ? D.overlayGet(state.heap, 'builtin:Object.prototype') : null;
      const badAcc = (c) => !!(c && (
        D.cellMeta(c, 'hasAccessor') || D.cellMeta(c, 'opaqueSource') ||
        (c.getters && Object.keys(c.getters).length > 0) ||
        (c.symbolGetters && Object.keys(c.symbolGetters).length > 0)
      ));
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
    if (!isSymKey && typeof symName === 'string' && symName.length > 0 && poVars.length > 0 &&
        !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonPropMutated)) &&
        symName !== '__proto__' &&
        (symName === 'constructor' || !hasOwn(Object.prototype, symName))) {
      let allJsonOrPrim = true;
      let mayBeArr = false;
      let mayBePrim = false;
      for (let vi = 0; vi < poVars.length; vi++) {
        const pv = poVars[vi];
        if (!pv || pv.kind === D.V.BOTTOM) continue;
        if (pv.kind === D.V.CONCRETE || pv.kind === D.V.INTERVAL || pv.kind === D.V.STR_PATTERN) continue;
        if (pv.kind === D.V.ONE_OF && Array.isArray(pv.values) &&
            pv.values.every(x => x === null || typeof x !== 'object')) continue;
        if (pv.kind === D.V.OPAQUE && pv.jsonDecoded && !pv.domCell) {
          if (pv.typeName === 'Array' || (!pv.notArray && (!pv.typeName || pv.typeName === 'Object'))) mayBeArr = true;
          if (!pv.typeName && !pv.objectOrNull) mayBePrim = true;
          continue;
        }
        allJsonOrPrim = false;
        break;
      }
      if (allJsonOrPrim && (symName === 'constructor' || !(mayBeArr && (symName === 'length' || hasOwn(Array.prototype, symName))))) {
        const db = ctx ? ctx.typeDB : null;
        const cands = ['Object'];
        if (mayBeArr) cands.push('Array');
        if (mayBePrim) cands.push('String', 'Number', 'Boolean');
        let cleanBuiltins = true;
        const jdParts = [Object.freeze(Object.assign({}, base, { jsonDecoded: true }))];
        for (let ci = 0; ci < cands.length; ci++) {
          const jt = cands[ci];
          if (symName === 'constructor') {
            const cv = builtinCtorValue(ctx, jt, loc);
            if (cv) jdParts.push(cv);
          } else if (db && (TDB.lookupMethod(db, jt, symName) || TDB.lookupProp(db, jt, symName))) {
            cleanBuiltins = false;
            break;
          }
          const pc = state && state.heap ? D.overlayGet(state.heap, 'builtin:' + jt + '.prototype') : null;
          if (!pc) continue;
          if (D.cellMeta(pc, 'any') || D.cellMeta(pc, 'opaqueSource') || D.cellMeta(pc, 'hasAccessor') ||
              (pc.getters && hasOwn(pc.getters, symName))) {
            cleanBuiltins = false;
            break;
          }
          if (pc.fields && hasOwn(pc.fields, symName)) {
            jdParts.push(tagProtoPollutionRead(ctx, pc.fields[symName], 'builtin:' + jt + '.prototype', symName, loc));
          }
          const pcw = D.cellMeta(pc, 'computedWrite');
          if (pcw && pcw.kind !== D.V.BOTTOM) {
            const effPcw = narrowComputedWriteForProp(pc, pcw, symName, loc, NON_CALLABLE_JSON_OR_PROTO_TYPES);
            if (effPcw) {
              jdParts.push(tagProtoPollutionRead(ctx, effPcw, 'builtin:' + jt + '.prototype', symName, loc));
            }
          }
        }
        if (cleanBuiltins) {
          return jdParts.length === 1 ? jdParts[0] : D.joinMany(jdParts, db);
        }
      }
    }
    if (!isSymKey && po && !(ctx && ctx.opaque.jsonOrProtoMutated) &&
        valueStaysInJsonClosure(state, po, true) &&
        protoCellStaysInJsonClosure(state, 'builtin:Object.prototype', false, true) &&
        protoCellStaysInJsonClosure(state, 'builtin:Array.prototype', false, true) &&
        protoCellStaysInJsonClosure(state, 'builtin:Function.prototype', false, true) &&
        protoCellStaysInJsonClosure(state, 'builtin:String.prototype', false, true) &&
        protoCellStaysInJsonClosure(state, 'builtin:Number.prototype', false, true) &&
        protoCellStaysInJsonClosure(state, 'builtin:Boolean.prototype', false, true)) {
      const markNspPo = !!(
        !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonOrProtoExoticWritten)) &&
        !valueMayBeCallable(state, po) &&
        !valueMayContainExoticStringProto(state, po) &&
        protoCellHasNoExoticStringProto(state, 'builtin:Object.prototype') &&
        protoCellHasNoExoticStringProto(state, 'builtin:Array.prototype') &&
        protoCellHasNoExoticStringProto(state, 'builtin:Boolean.prototype') &&
        protoCellHasNoExoticStringProto(state, 'builtin:Number.prototype')
      );
      const jpVal = Object.freeze(Object.assign({}, base, markNspPo ? { jsonOrProto: true, noStringProto: true } : { jsonOrProto: true }));
      const protoCellHasNoCallableForSym = (pid, prop) => {
        const pc = state && state.heap ? D.overlayGet(state.heap, pid) : null;
        if (!pc) return true;
        if ((pc.getters && Object.keys(pc.getters).length > 0) ||
            D.cellMeta(pc, 'hasAccessor') || D.cellMeta(pc, 'any') ||
            D.cellMeta(pc, 'widened') || D.cellMeta(pc, 'opaqueSource') ||
            pc.protoUnknown) {
          return false;
        }
        if (D.cellProtos(pc).some(p => p !== null && !(pid !== 'builtin:Object.prototype' && p === 'builtin:Object.prototype'))) {
          return false;
        }
        if (typeof prop === 'string' && prop.length > 0) {
          if (pc.fields && hasOwn(pc.fields, prop) && valueMayBeCallable(state, pc.fields[prop])) {
            return false;
          }
          const cw = D.cellMeta(pc, 'computedWrite');
          if (cw && cwKeyCouldMatchProp(D.cellMeta(pc, 'computedWriteKey'), prop)) {
            if (!D.cellMeta(pc, 'cwCallableTracked')) return false;
            const cwCk = D.cellMeta(pc, 'cwCallableKey');
            if (cwCk && cwCk.kind !== D.V.BOTTOM && cwKeyCouldMatchProp(cwCk, prop)) return false;
          }
        } else {
          if (pc.fields) {
            for (const fk in pc.fields) {
              if (valueMayBeCallable(state, pc.fields[fk])) return false;
            }
          }
          if (D.cellMeta(pc, 'computedWrite')) {
            if (!D.cellMeta(pc, 'cwCallableTracked')) return false;
            const cwCk = D.cellMeta(pc, 'cwCallableKey');
            if (cwCk && cwCk.kind !== D.V.BOTTOM) return false;
          }
        }
        return true;
      };
      if (!(ctx && ctx.opaque.metaMutated) && !valueMayBeCallable(state, po) &&
          protoCellHasNoCallableForSym('builtin:Object.prototype', symName) &&
          protoCellHasNoCallableForSym('builtin:Array.prototype', symName) &&
          protoCellHasNoCallableForSym('builtin:String.prototype', symName) &&
          protoCellHasNoCallableForSym('builtin:Number.prototype', symName) &&
          protoCellHasNoCallableForSym('builtin:Boolean.prototype', symName)) {
        if (typeof symName === 'string' && symName.length > 0 &&
            !KNOWN_JSON_PROTO_PROPS.has(symName) &&
            !jsonPropCallableMayMatchProp(ctx, symName)) {
          return D.withTypeNames(jpVal, NON_CALLABLE_JSON_OR_PROTO_TYPES);
        }
        if (symName === 'constructor' && !jsonPropCallableMayMatchProp(ctx, 'constructor')) {
          const db = ctx ? ctx.typeDB : null;
          let mayBeArrPo = false;
          let mayBeStrPo = false;
          let mayBeNumPo = false;
          let mayBeBoolPo = false;
          for (let vi = 0; vi < poVars.length; vi++) {
            const pv = poVars[vi];
            if (!pv || pv.kind === D.V.BOTTOM) continue;
            if (pv.kind === D.V.OPAQUE) {
              const tns = (pv.typeName || (pv.typeNames && pv.typeNames.size > 0)) ? D.allTypeNames(pv) : null;
              if (!tns || tns.size === 0) {
                if (!pv.notArray) mayBeArrPo = true;
                if (!pv.objectOrNull) { mayBeStrPo = true; mayBeNumPo = true; mayBeBoolPo = true; }
              } else {
                if (tns.has('Array') || (tns.has('Object') && !pv.notArray)) mayBeArrPo = true;
                if (tns.has('String')) mayBeStrPo = true;
                if (tns.has('Number')) mayBeNumPo = true;
                if (tns.has('Boolean')) mayBeBoolPo = true;
              }
            } else if (pv.kind === D.V.OBJECT && pv.objId) {
              const vc = state && state.heap ? D.overlayGet(state.heap, pv.objId) : null;
              if (vc && vc.kind === 'Array') mayBeArrPo = true;
              else if (vc && vc.kind === 'String') mayBeStrPo = true;
              else if (vc && vc.kind === 'Number') mayBeNumPo = true;
              else if (vc && vc.kind === 'Boolean') mayBeBoolPo = true;
            }
          }
          const ctorCands = ['Object'];
          if (mayBeArrPo) ctorCands.push('Array');
          if (mayBeStrPo) ctorCands.push('String');
          if (mayBeNumPo) ctorCands.push('Number');
          if (mayBeBoolPo) ctorCands.push('Boolean');
          const ctorParts = [D.withTypeNames(jpVal, NON_CALLABLE_JSON_OR_PROTO_TYPES)];
          for (let ci = 0; ci < ctorCands.length; ci++) {
            const jt = ctorCands[ci];
            const cv = builtinCtorValue(ctx, jt, loc);
            if (cv) ctorParts.push(cv);
            const pc = state && state.heap ? D.overlayGet(state.heap, 'builtin:' + jt + '.prototype') : null;
            if (!pc) continue;
            if (pc.fields && hasOwn(pc.fields, 'constructor')) {
              ctorParts.push(tagProtoPollutionRead(ctx, pc.fields.constructor, 'builtin:' + jt + '.prototype', 'constructor', loc));
            }
            const pcw = D.cellMeta(pc, 'computedWrite');
            if (pcw && pcw.kind !== D.V.BOTTOM) {
              const effPcw = narrowComputedWriteForProp(pc, pcw, 'constructor', loc, NON_CALLABLE_JSON_OR_PROTO_TYPES);
              if (effPcw) {
                ctorParts.push(tagProtoPollutionRead(ctx, effPcw, 'builtin:' + jt + '.prototype', 'constructor', loc));
              }
            }
          }
          return D.joinMany(ctorParts, db);
        }
        if (noSpecialProtoCtor) {
          const nonCallPo = D.withTypeNames(jpVal, NON_CALLABLE_JSON_OR_PROTO_TYPES);
          const fnJpPo = Object.freeze(Object.assign({}, D.opaque((po && po.assumptionIds) || [], 'Function', loc, po && po.labels), { jsonOrProto: true }));
          return D.disjunct([nonCallPo, fnJpPo], loc, ctx ? ctx.typeDB : null);
        }
      }
      return jpVal;
    }
    return base;
  }

  function pushProtoChainIndexMatches(ctx, state, startIds, key, readPat, out, loc, enumOnly) {
    const ch = dynamicProtoChainIds(ctx, state, startIds);
    const dedup = ctx && ctx.step.idxProtoDedup && ctx.step.idxProtoDedup.heap === state.heap &&
      ctx.step.idxProtoDedup.key === key ? ctx.step.idxProtoDedup : null;
    const ePfx = enumOnly ? 'WE:' : 'W:';
    for (let pi = 0; pi < ch.ids.length; pi++) {
      const pid = ch.ids[pi];
      if (dedup) {
        const dkN = ePfx + 'N:' + pid;
        const dk = readPat ? (ePfx + 'P:' + pid) : dkN;
        if (dedup.seen.has(dkN) || (readPat && dedup.seen.has(dk))) continue;
        dedup.seen.add(dk);
      }
      const pc = state.heap ? D.overlayGet(state.heap, pid) : null;
      if (!pc) continue;
      if (pc.fields) {
        for (const pk in pc.fields) {
          if (enumOnly && pc.nonEnum && pc.nonEnum.has(pk)) continue;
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
          if (enumOnly && pc.nonEnum && pc.nonEnum.has(pk)) continue;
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

  const attachViaIfFlowCarrier = D.attachViaIfFlowCarrier;

  // A property that analysed code defined on a built-in prototype the
  // receiver inherits from. Returns the stored Value or undefined.
  // Gated on `ctx.tamper.builtinProtoTouched`, which is set the first time
  // the program evaluates any `X.prototype` of a built-in.
  function lookupUserBuiltinProto(ctx, state, typeName, propName, mapName, loc) {
    if (!ctx || !ctx.tamper.builtinProtoTouched || !typeName || !state || !state.heap) return undefined;
    const targetMap = mapName || 'fields';
    const dedup = ctx.step && ctx.step.propProtoDedup;
    const useDedup = !!(dedup && dedup.heap === state.heap &&
      dedup.propName === propName && dedup.mapName === targetMap && dedup.loc === loc);
    if (useDedup && dedup.builtinProto && dedup.builtinProto.has(typeName)) {
      return dedup.builtinProto.get(typeName);
    }
    const cacheRet = (val) => {
      if (useDedup) {
        if (!dedup.builtinProto) dedup.builtinProto = new Map();
        dedup.builtinProto.set(typeName, val);
      }
      return val;
    };
    const chain = builtinProtoChain(ctx.typeDB, typeName);
    const db = ctx.typeDB;
    const hasSpecMember = !!(db && typeof propName === 'string' &&
      (TDB.lookupProp(db, typeName, propName) || TDB.lookupMethod(db, typeName, propName)));
    for (let i = 0; i < chain.length; i++) {
      const protoId = builtinProtoId(chain[i]);
      const cell = targetMap === 'fields'
        ? D.overlayGetField(state.heap, protoId, propName)
        : D.overlayGetStruct(state.heap, protoId);
      const hit = D.cellMapGet(cell, targetMap, propName);
      if (hit !== undefined) {
        return cacheRet(tagProtoPollutionRead(ctx, hit, protoId, propName, loc));
      }
      // ECMA-262 §10.1.8.1: own built-in properties/methods on `chain[i].prototype`
      // (e.g. `Array.prototype.forEach`, `String.prototype.slice`) resolve on
      // `chain[i].prototype` itself before walking its `[[Prototype]]`, so
      // mutating `chain[i].prototype.__proto__` never shadows or deletes them.
      if (targetMap === 'fields' && typeof propName === 'string' && propName.length > 0) {
        const ownTd = db ? dbType(db, chain[i]) : null;
        const isCtorLink = !!(ownTd && (ownTd.call || ownTd.construct || ownTd.prototypeName));
        const ownSpecOnLink = (!isCtorLink && propName === 'constructor') ||
          !!(ownTd && ((ownTd.methods && hasOwn(ownTd.methods, propName)) ||
                       (ownTd.props && hasOwn(ownTd.props, propName))));
        const deletedOnLink = !!(cell && ((cell.deleted && cell.deleted.has(propName)) || D.cellMeta(cell, 'hasDeletedProp')));
        if (ownSpecOnLink && !deletedOnLink) return cacheRet(undefined);
      }
      const replaced = !!cell && protoId !== 'builtin:Object.prototype' && intrinsicProtoReplaced(ctx, state, protoId);
      let cwPart = null;
      if (targetMap === 'fields' && cell && typeof propName === 'string' && propName.length > 0 &&
          !hasSpecMember && propName !== 'constructor' && propName !== '__proto__') {
        const cw = D.cellMeta(cell, 'computedWrite');
        if (cw && cw.kind !== D.V.BOTTOM) {
          const effCw = narrowComputedWriteForProp(cell, cw, propName, loc, NON_CALLABLE_JSON_OR_PROTO_TYPES);
          if (effCw) {
            const taggedCw = tagProtoPollutionRead(ctx, effCw, protoId, propName, loc);
            if (!replaced) return cacheRet(D.join(taggedCw, D.concrete(undefined, undefined, null), db));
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
          const cc = targetMap === 'fields'
            ? D.overlayGetField(state.heap, cid, propName)
            : D.overlayGetStruct(state.heap, cid);
          const cHit = D.cellMapGet(cc, targetMap, propName);
          if (cHit !== undefined) parts.push(tagProtoPollutionRead(ctx, cHit, cid, propName, loc));
          if (cc && cc.getters && targetMap === 'fields' && hasOwn(cc.getters, propName)) parts.push(D.opaque([], null, loc));
          const isIntrinsic = cid.startsWith('builtin:') && cid.endsWith('.prototype');
          const owner = isIntrinsic ? cid.slice(8, -10) : null;
          if (targetMap === 'symbols') {
            if (owner && cHit === undefined && propName !== 'any') {
              const isDeletedSym = !!(cc && cc.absentOwn && cc.absentOwn.has('\x01sym:' + propName));
              if (!isDeletedSym) {
                if (propName === 'iterator') {
                  const itSpec = builtinIteratorSpec(owner, DEFAULT_ITERATOR_METHOD);
                  if (itSpec) parts.push(D.boundMethod(itSpec.ownerType, itSpec.methodName, loc));
                } else if (propName === 'unscopables' && owner === 'Array') {
                  const unscopExtra = !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonOrProtoMutated))
                    ? { notArray: true, jsonOrProto: true }
                    : { notArray: true };
                  parts.push(Object.freeze(Object.assign({}, D.opaque([], 'Object', loc), unscopExtra)));
                } else if (propName === 'hasInstance' && owner === 'Function') {
                  parts.push(Object.freeze(Object.assign({}, D.opaque([], 'Function', loc), { jsonOrProto: true })));
                }
              }
            }
          } else {
            const specMember = !!(owner && (propName === 'constructor' || propName === '__proto__' ||
              (db && typeof propName === 'string' && (TDB.lookupProp(db, owner, propName) || TDB.lookupMethod(db, owner, propName)))));
            if (specMember && cHit === undefined) {
              const isStdJsonOwner = owner === 'Object' || owner === 'Array' || owner === 'Function' ||
                owner === 'String' || owner === 'Number' || owner === 'Boolean';
              let sv = D.opaque([], null, loc);
              if (isStdJsonOwner && !(ctx && ctx.opaque.jsonOrProtoMutated)) {
                sv = Object.freeze(Object.assign({}, sv, { jsonOrProto: true }));
              }
              parts.push(sv);
            }
            if (cc && !specMember && typeof propName === 'string' && propName.length > 0) {
              const ccw = D.cellMeta(cc, 'computedWrite');
              if (ccw && ccw.kind !== D.V.BOTTOM) {
                const effCcw = narrowComputedWriteForProp(cc, ccw, propName, loc, NON_CALLABLE_JSON_OR_PROTO_TYPES);
                if (effCcw) parts.push(tagProtoPollutionRead(ctx, effCcw, cid, propName, loc));
              }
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
          for (let oi = 0; oi < pos.length; oi++) {
            parts.push(protoOpaqueReadValue(ctx, state, pos[oi], loc, isSymMap, propName));
          }
        }
        if (parts.length === 0) return cacheRet(undefined);
        parts.push(D.concrete(undefined, undefined, loc));
        return cacheRet(D.joinMany(parts, db));
      }
    }
    return cacheRet(undefined);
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

  const {
    applyDeleteIndex, applyDeleteProp, deletePropFromObjectCell, deletePropWithProxy
  } = createDeleteProp(deps, { toProxyTrapKey });

  const {
    PROMISE_METHODS, applyGetProp, closureDefaultProtoId, lookupFnCellCustomProto, lookupInProtoChain, propLookupForVariant
  } = createGetProp(deps, {
    attachViaIfFlowCarrier, builtinCtorValue, builtinInstanceTypeOfCtor, builtinProtoId, concreteRegExpProp, dynamicProtoChainIds, functionMemberFallback, lookupUserBuiltinProto, primitiveTypeOfValue, protoOpaqueReadValue, resolveDynRef, resolveDynRefWithDefs, unknownBuiltinMember
  });

  const {
    applyGetIndex, indexLookupForVariant, keyCouldBeSpecial
  } = createGetIndex(deps, {
    PROMISE_METHODS, applyGetProp, attachViaIfFlowCarrier, builtinCtorValue, builtinProtoId, closureDefaultProtoId, ctorGlobalProtoStart, dynamicProtoChainIds, flushDirectIndexOut, highestNumericKey, inBoundsSetMatchesToken, indexKeyCouldBeSymbol, isDefinitelyNumberVal, isKeyInBoundsForDenseArray, lookupFnCellCustomProto, primitiveWrapperType, propLookupForVariant, protoOpaqueReadValue, pushProtoChainIndexMatches, resolveDynRef, resolveOwnKeyRefToken, resolveSummaryArrRegToken, toProxyTrapKey
  });

  const {
    applySetGlobal, applySetProp, coerceForStringSink, coerceSinkArgs, maybeStampDenseOnLengthWrite, propCouldMutateDomAttrs, recordOpaqueWriteSummary, writePropCore
  } = createSetProp(deps, {
    builtinInstanceTypeOfCtor, closureDefaultProtoId, isIntrinsicGetterOnlyProp
  });

  const {
    applySetIndex, recordDynamicOpaqueWrite
  } = createSetIndex(deps, {
    closureDefaultProtoId, indexKeyCouldBeSymbol, isIntrinsicGetterOnlyProp, isKeyInBoundsForDenseArray, keyCouldBeSpecial, maybeStampDenseOnLengthWrite, propCouldMutateDomAttrs, recordOpaqueWriteSummary, resolveDynRef, resolveOwnKeyRefToken, toProxyTrapKey, writePropCore
  });


  return {
    PROMISE_METHODS,
    knownBuiltinCtorProps: (typeName) => KNOWN_BUILTIN_CTOR_PROPS[typeName] || null,
    getFnProtoKeys: () => FN_PROTO_KEYS,
    boundMethodCellKey,
    strPatternOfKey,
    strPatternMatches,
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

module.exports = Object.freeze({
  createProps,
});
