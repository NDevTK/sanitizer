// transfer/effects.js — explicit per-function transitive EffectSummary and
// structured `ctx` epoch snapshots.
//
// Replaces scattered ad-hoc flags (`_readsGlobalHeap`, `_hasNestedClosureCall`,
// inline epoch strings) with a single iterative call-graph fixed-point summary
// over IR modules, driving both k-CFA summary-cache keying and callback purity
// verification uniformly.
//
// Strictly iterative, zero silent catches, zero external dependencies.

'use strict';

const { OP } = require('../ir.js');
const { freezeSet } = require('../immutable.js');
const D = require('../domain.js');
const { getFunctionById } = require('./primitives.js');

function hasOwn(obj, k) {
  return obj != null && Object.prototype.hasOwnProperty.call(obj, k);
}

/**
 * @typedef {object} EffectSummary
 * @property {boolean} usesThis
 * @property {boolean} readsGlobalHeap
 * @property {boolean} writesGlobalHeap
 * @property {boolean} readsClosureSlots
 * @property {boolean} writesClosureSlots
 * @property {boolean} mutatesHeap
 * @property {boolean} accessesProps
 * @property {boolean} invokesDynamic
 * @property {boolean} hasNestedFunc
 * @property {boolean} pure
 * @property {ReadonlySet<string> | null} usedSlotKeys
 */

/**
 * @typedef {object} EpochSnapshot
 * @property {number} mutSeq
 * @property {number} mutCount
 * @property {number} tamperEpoch
 * @property {number} promiseEpoch
 * @property {boolean} hasPromiseBoxes
 * @property {number} flowEmitCount
 * @property {boolean} builtinProtoTouched
 * @property {string} jobInvalidatedKey
 * @property {string} tamperedMethodsKey
 */

/**
 * Compute frozen transitive `EffectSummary` records for every function in `mod`
 * via a strictly iterative fixed-point over direct static call edges.
 *
 * @param {object} mod
 * @returns {Map<string, Readonly<EffectSummary>>}
 */
const NON_CALLBACK_GLOBAL_METHODS = Object.freeze({
  Object: new Set(['defineProperty', 'defineProperties', 'getPrototypeOf', 'setPrototypeOf', 'hasOwn', 'keys', 'values', 'entries', 'getOwnPropertyNames', 'getOwnPropertySymbols', 'getOwnPropertyDescriptor', 'getOwnPropertyDescriptors', 'create', 'assign', 'freeze', 'seal', 'preventExtensions', 'isFrozen', 'isSealed', 'isExtensible', 'is', 'fromEntries']),
  Array: new Set(['isArray', 'of']),
  Math: new Set(['abs', 'acos', 'acosh', 'asin', 'asinh', 'atan', 'atan2', 'atanh', 'cbrt', 'ceil', 'clz32', 'cos', 'cosh', 'exp', 'expm1', 'floor', 'fround', 'hypot', 'imul', 'log', 'log1p', 'log10', 'log2', 'max', 'min', 'pow', 'random', 'round', 'sign', 'sin', 'sinh', 'sqrt', 'tan', 'tanh', 'trunc']),
  Number: new Set(['isFinite', 'isInteger', 'isNaN', 'isSafeInteger', 'parseFloat', 'parseInt']),
  Date: new Set(['now', 'parse', 'UTC']),
});

const READONLY_GLOBAL_METHODS = Object.freeze({
  Object: new Set(['create', 'getPrototypeOf', 'hasOwn', 'keys', 'values', 'entries', 'getOwnPropertyNames', 'getOwnPropertySymbols', 'getOwnPropertyDescriptor', 'getOwnPropertyDescriptors', 'isFrozen', 'isSealed', 'isExtensible', 'is', 'fromEntries']),
  Array: new Set(['isArray', 'of']),
  Math: NON_CALLBACK_GLOBAL_METHODS.Math,
  Number: NON_CALLBACK_GLOBAL_METHODS.Number,
  Date: NON_CALLBACK_GLOBAL_METHODS.Date,
});
const READONLY_CONSTRUCTORS = new Set(['Map', 'Set', 'Array', 'Object', 'Date', 'RegExp', 'Error', 'TypeError', 'RangeError']);
const READONLY_PROTO_METHODS = new Set([
  'entries', 'values', 'keys', 'slice', 'concat', 'indexOf', 'lastIndexOf',
  'includes', 'join', 'flat', 'toString', 'valueOf', 'hasOwnProperty',
  'isPrototypeOf', 'propertyIsEnumerable', 'has',
]);
const READONLY_CALLBACK_PROTO_METHODS = new Set(['map', 'filter', 'flatMap', 'every', 'some', 'find', 'findIndex']);

function computeModuleEffectSummaries(mod) {
  if (!mod || !Array.isArray(mod.functions)) return new Map();
  if (mod._effectSummaries instanceof Map) return mod._effectSummaries;

  const byId = new Map();
  for (let i = 0; i < mod.functions.length; i++) {
    const fn = mod.functions[i];
    if (fn && fn.id) byId.set(fn.id, fn);
  }

  // Pass 0: collect per-function `OP.FUNC` register -> `functionId` maps,
  // flat `OP.COPY` pairs, per-slotKey observed live registers, and module-wide
  // `OP.SET_GLOBAL` names in a single scan per function.
  const funcRegByFn = new Map(); // fnId -> Map<reg, targetFnId>
  const copyPairsByFn = new Map(); // fnId -> Array<dest, src, ...> | null
  const slotRegsByFn = new Map(); // defFnId -> Map<slotKey, Set<reg>>
  const setGlobalNames = new Set();

  const recordSlotReg = (defFnId, slotKey, reg) => {
    if (!defFnId || !slotKey || !reg) return;
    let sm = slotRegsByFn.get(defFnId);
    if (!sm) { sm = new Map(); slotRegsByFn.set(defFnId, sm); }
    let set = sm.get(slotKey);
    if (!set) { set = new Set(); sm.set(slotKey, set); }
    set.add(reg);
  };

  const propagateCopies = (fmap, copyPairs) => {
    if (!copyPairs || copyPairs.length === 0 || fmap.size === 0) return;
    let copyChanged = true;
    while (copyChanged) {
      copyChanged = false;
      for (let i = 0; i < copyPairs.length; i += 2) {
        const dest = copyPairs[i];
        if (fmap.has(dest)) continue;
        const tid = fmap.get(copyPairs[i + 1]);
        if (tid) {
          fmap.set(dest, tid);
          copyChanged = true;
        }
      }
    }
  };

  for (const [fnId, fn] of byId) {
    const fmap = new Map();
    const seenLiveBindings = new Set();
    if (fn._finalSlotRegs) {
      for (const sk in fn._finalSlotRegs) {
        if (hasOwn(fn._finalSlotRegs, sk)) recordSlotReg(fnId, sk, fn._finalSlotRegs[sk]);
      }
    }
    let copyPairs = null;
    if (fn.cfg && fn.cfg.blocks) {
      for (const [, blk] of fn.cfg.blocks) {
        const instrs = blk.instructions;
        if (!instrs) continue;
        for (let i = 0; i < instrs.length; i++) {
          const ins = instrs[i];
          const op = ins.op;
          if (op === OP.FUNC) {
            if (ins.dest != null && ins.functionId) fmap.set(ins.dest, ins.functionId);
            if (Array.isArray(ins.captures)) {
              for (let ci = 0; ci < ins.captures.length; ci++) {
                const cap = ins.captures[ci];
                if (!cap || !cap.slotKey) continue;
                if (cap.outerReg) recordSlotReg(fnId, cap.slotKey, cap.outerReg);
                if (cap.finalOuterReg) recordSlotReg(fnId, cap.slotKey, cap.finalOuterReg);
              }
            }
          } else if (op === OP.COPY) {
            if (ins.dest != null && ins.src != null) {
              if (!copyPairs) copyPairs = [];
              copyPairs.push(ins.dest, ins.src);
            }
          } else if (op === OP.SET_GLOBAL && ins.name) {
            setGlobalNames.add(ins.name);
          }
          if (ins.liveBindings) {
            let lb = ins.liveBindings;
            while (lb && lb !== Object.prototype && !seenLiveBindings.has(lb)) {
              seenLiveBindings.add(lb);
              const ks = Object.keys(lb);
              for (let ki = 0; ki < ks.length; ki++) {
                const sk = ks[ki];
                recordSlotReg(fnId, sk, lb[sk]);
              }
              lb = Object.getPrototypeOf(lb);
            }
          }
        }
      }
      if (copyPairs && fmap.size > 0) {
        propagateCopies(fmap, copyPairs);
      }
    }
    funcRegByFn.set(fnId, fmap);
    if (copyPairs) copyPairsByFn.set(fnId, copyPairs);
  }

  // Resolve whether a capture entry `c` statically denotes a single immutable
  // `OP.FUNC` target (e.g. a hoisted function declaration that is never
  // reassigned or boxed). Returns `targetFnId` or `null`.
  function staticCapturedFunctionId(c) {
    if (!c || c.boxed || !c.definingFn || !c.definingFn.id || !c.slotKey || !c.outerReg) {
      return null;
    }
    const defFn = c.definingFn;
    const defId = defFn.id;
    if (c.name && setGlobalNames.has(c.name)) return null;
    const defFmap = funcRegByFn.get(defId);
    if (!defFmap) return null;
    const targetId = defFmap.get(c.outerReg);
    if (!targetId || !byId.has(targetId)) return null;
    const finalReg = defFn._finalSlotRegs && hasOwn(defFn._finalSlotRegs, c.slotKey)
      ? defFn._finalSlotRegs[c.slotKey]
      : null;
    if (finalReg && defFmap.get(finalReg) !== targetId) return null;
    const sm = slotRegsByFn.get(defId);
    const observed = sm && sm.get(c.slotKey);
    if (observed) {
      for (const reg of observed) {
        if (defFmap.get(reg) !== targetId) return null;
      }
    }
    return targetId;
  }

  // Propagate immutable static function captures across multi-level nested
  // closures via a reverse-dependency worklist (defFnId -> consumerFnIds).
  const capConsumersByDef = new Map(); // defFnId -> Array<consumerFnId>
  const staticCapQueue = [];
  const inStaticCapQueue = new Set();
  const enqueueStaticCap = (id) => {
    if (!inStaticCapQueue.has(id)) {
      inStaticCapQueue.add(id);
      staticCapQueue.push(id);
    }
  };
  for (const [fnId, fn] of byId) {
    let hasCandidate = fn.selfReg != null;
    if (Array.isArray(fn.captures)) {
      let seenDefs = null;
      for (let ci = 0; ci < fn.captures.length; ci++) {
        const c = fn.captures[ci];
        if (!c || c.innerReg == null || c.boxed || !c.definingFn || !c.definingFn.id || !c.slotKey || !c.outerReg) continue;
        if (c.name && setGlobalNames.has(c.name)) continue;
        hasCandidate = true;
        const defId = c.definingFn.id;
        if (!seenDefs) seenDefs = new Set();
        if (!seenDefs.has(defId)) {
          seenDefs.add(defId);
          let arr = capConsumersByDef.get(defId);
          if (!arr) { arr = []; capConsumersByDef.set(defId, arr); }
          arr.push(fnId);
        }
      }
    }
    if (hasCandidate) enqueueStaticCap(fnId);
  }
  for (let qi = 0; qi < staticCapQueue.length; qi++) {
    const fnId = staticCapQueue[qi];
    inStaticCapQueue.delete(fnId);
    const fn = byId.get(fnId);
    const fmap = funcRegByFn.get(fnId);
    if (!fn || !fmap) continue;
    let fnAdded = false;
    if (fn.selfReg != null && !fmap.has(fn.selfReg)) {
      fmap.set(fn.selfReg, fnId);
      fnAdded = true;
    }
    if (Array.isArray(fn.captures)) {
      for (let ci = 0; ci < fn.captures.length; ci++) {
        const c = fn.captures[ci];
        if (!c || c.innerReg == null || fmap.has(c.innerReg)) continue;
        const tid = staticCapturedFunctionId(c);
        if (tid) {
          fmap.set(c.innerReg, tid);
          fnAdded = true;
        }
      }
    }
    if (fnAdded) {
      propagateCopies(fmap, copyPairsByFn.get(fnId));
      const consumers = capConsumersByDef.get(fnId);
      if (consumers) {
        for (let ci = 0; ci < consumers.length; ci++) enqueueStaticCap(consumers[ci]);
      }
    }
  }

  // Local pass: collect direct instruction effects and statically resolved
  // call edges per function in a single scan over each function's CFG.
  const local = new Map();
  const directEdges = new Map(); // fnId -> Set<calleeFnId>
  const localSlotKeys = new Map(); // fnId -> Set<slotKey>
  const readonlyMethodsByFn = new Map(); // fnId -> Set<string>
  const nonLocalMutEdges = new Map(); // fnId -> Set<calleeFnId> (includes static callback callees)
  const revDirectEdges = new Map(); // calleeFnId -> Set<callerFnId>
  const revMutEdges = new Map(); // calleeFnId -> Set<callerFnId>
  const addRevEdge = (revMap, calleeId, callerId) => {
    let s = revMap.get(calleeId);
    if (!s) { s = new Set(); revMap.set(calleeId, s); }
    s.add(callerId);
  };

  for (const [fnId, fn] of byId) {
    const funcRegToId = funcRegByFn.get(fnId);
    const capturedRegs = new Set();
    const slotKeys = new Set();
    let hasNonStaticCapture = false;

    if (Array.isArray(fn.captures)) {
      for (let i = 0; i < fn.captures.length; i++) {
        const c = fn.captures[i];
        if (!c || c.innerReg == null) continue;
        capturedRegs.add(c.innerReg);
        if (c.slotKey) slotKeys.add(c.slotKey);
        if (!staticCapturedFunctionId(c)) {
          hasNonStaticCapture = true;
        }
      }
    }

    const eff = {
      usesThis: false,
      observesThis: !!(fn.thisReg != null || fn.hasDirectEval || fn.hasExplicitSuper || fn.isArrow),
      returnsThis: false,
      returnsOnlyThis: false,
      readsGlobalHeap: false,
      writesGlobalHeap: false,
      readsClosureSlots: hasNonStaticCapture,
      writesClosureSlots: false,
      mutatesHeap: false,
      mutatesNonLocalHeap: false,
      accessesProps: false,
      invokesDynamic: false,
      callsDynamicUserFn: false,
      hasNestedFunc: false,
    };
    const edges = new Set();
    const mutEdges = new Set();
    const checkedRoMethods = new Set();

    if (fn.cfg && fn.cfg.blocks) {
      let globalNameByReg = null;
      let localAllocRegs = null;
      let protoPropInstrs = null;
      let roPropInstrs = null;
      let writePropObjs = null;
      let callNewInstrs = null;
      let allocPropInstrs = null;
      let thisRegs = null;

      // Single pass over all instructions in `fn.cfg.blocks`:
      for (const [, blk] of fn.cfg.blocks) {
        const instrs = blk.instructions;
        if (!instrs) continue;
        for (let i = 0; i < instrs.length; i++) {
          const ins = instrs[i];
          const op = ins.op;
          if (op === OP.GET_GLOBAL) {
            eff.readsGlobalHeap = true;
            if (ins.dest != null && typeof ins.name === 'string') {
              if (!globalNameByReg) globalNameByReg = new Map();
              globalNameByReg.set(ins.dest, ins.name);
            }
          } else if (op === OP.GET_PROP) {
            eff.accessesProps = true;
            if (ins.dest != null && ins.object != null) {
              if (ins.propName === 'prototype') {
                if (!protoPropInstrs) protoPropInstrs = [];
                protoPropInstrs.push(ins);
              } else if (READONLY_PROTO_METHODS.has(ins.propName)) {
                if (!roPropInstrs) roPropInstrs = [];
                roPropInstrs.push(ins);
              }
            }
          } else if (op === OP.GET_INDEX) {
            eff.accessesProps = true;
          } else if (op === OP.ALLOC) {
            if (ins.dest != null && ins.kind !== 'Proxy' && ins.kind !== 'ClosureCell') {
              if (!localAllocRegs) localAllocRegs = new Set();
              localAllocRegs.add(ins.dest);
            }
          } else if (op === OP.CALL || op === OP.NEW) {
            if (!callNewInstrs) callNewInstrs = [];
            callNewInstrs.push(ins);
          } else if (op === OP.SET_PROP || op === OP.SET_INDEX ||
                     op === OP.DELETE_PROP || op === OP.DELETE_INDEX) {
            eff.accessesProps = true;
            eff.mutatesHeap = true;
            if (!eff.mutatesNonLocalHeap) {
              if (!writePropObjs) writePropObjs = [];
              writePropObjs.push(ins.object);
            }
            if (capturedRegs.has(ins.object)) {
              eff.writesClosureSlots = true;
            }
          } else if (op === OP.COPY || op === OP.PHI) {
            if (ins.dest != null) {
              if (!allocPropInstrs) allocPropInstrs = [];
              allocPropInstrs.push(ins);
            }
          } else if (op === OP.GET_THIS) {
            eff.usesThis = true;
            if (ins.isNewTarget) {
              eff.observesThis = true;
            } else if (ins.dest != null) {
              if (!thisRegs) thisRegs = new Set();
              thisRegs.add(ins.dest);
            }
          } else if (op === OP.SET_GLOBAL) {
            eff.readsGlobalHeap = true;
            eff.writesGlobalHeap = true;
            eff.mutatesHeap = true;
            eff.mutatesNonLocalHeap = true;
          } else if (op === OP.FUNC) {
            eff.hasNestedFunc = true;
            if (Array.isArray(ins.captures) && ins.captures.length > 0) {
              eff.readsClosureSlots = true;
              for (let ci = 0; ci < ins.captures.length; ci++) {
                const cap = ins.captures[ci];
                if (cap && cap.slotKey) slotKeys.add(cap.slotKey);
              }
            }
          }
        }
      }

      // Resolve `globalProtoByReg` and `builtinMethodByReg` only when needed.
      let globalProtoByReg = null;
      let builtinMethodByReg = null;
      if (globalNameByReg && protoPropInstrs) {
        for (let i = 0; i < protoPropInstrs.length; i++) {
          const ins = protoPropInstrs[i];
          const gn = globalNameByReg.get(ins.object);
          if (gn && !setGlobalNames.has(gn)) {
            if (!globalProtoByReg) globalProtoByReg = new Map();
            globalProtoByReg.set(ins.dest, gn);
          }
        }
      }
      if ((globalNameByReg || globalProtoByReg) && roPropInstrs) {
        for (let i = 0; i < roPropInstrs.length; i++) {
          const ins = roPropInstrs[i];
          const gn = globalNameByReg ? globalNameByReg.get(ins.object) : undefined;
          if (gn && !setGlobalNames.has(gn)) {
            if (!builtinMethodByReg) builtinMethodByReg = new Map();
            builtinMethodByReg.set(ins.dest, ins.propName);
          } else if (globalProtoByReg && globalProtoByReg.has(ins.object)) {
            if (!builtinMethodByReg) builtinMethodByReg = new Map();
            builtinMethodByReg.set(ins.dest, ins.propName);
          }
        }
      }

      // Compute `localAllocRegs` fixpoint ONLY when the function has property
      // writes that haven't already marked `mutatesNonLocalHeap`.
      if (writePropObjs && !eff.mutatesNonLocalHeap) {
        if (callNewInstrs && globalNameByReg) {
          for (let i = 0; i < callNewInstrs.length; i++) {
            const ins = callNewInstrs[i];
            if (ins.dest == null) continue;
            if (ins.op === OP.NEW && ins.ctor != null) {
              const gn = globalNameByReg.get(ins.ctor);
              if (gn && !setGlobalNames.has(gn) && READONLY_CONSTRUCTORS.has(gn)) {
                if (!localAllocRegs) localAllocRegs = new Set();
                localAllocRegs.add(ins.dest);
              }
            } else if (ins.op === OP.CALL && ins.thisArg != null) {
              const gn = globalNameByReg.get(ins.thisArg);
              if (gn && !setGlobalNames.has(gn) &&
                  ((gn === 'Object' && ins.methodName === 'create') ||
                   (gn === 'Array' && (ins.methodName === 'from' || ins.methodName === 'of')))) {
                if (!localAllocRegs) localAllocRegs = new Set();
                localAllocRegs.add(ins.dest);
              }
            }
          }
        }
        if (localAllocRegs && allocPropInstrs) {
          let allocChanged = true;
          while (allocChanged) {
            allocChanged = false;
            for (let i = 0; i < allocPropInstrs.length; i++) {
              const ins = allocPropInstrs[i];
              if (localAllocRegs.has(ins.dest)) continue;
              if (ins.op === OP.COPY) {
                if (ins.src != null && localAllocRegs.has(ins.src)) {
                  localAllocRegs.add(ins.dest);
                  allocChanged = true;
                }
              } else if (Array.isArray(ins.incoming) && ins.incoming.length > 0) {
                let allLocal = true;
                for (let j = 0; j < ins.incoming.length; j++) {
                  const e = ins.incoming[j];
                  if (!e || !localAllocRegs.has(e.reg)) { allLocal = false; break; }
                }
                if (allLocal) {
                  localAllocRegs.add(ins.dest);
                  allocChanged = true;
                }
              }
            }
          }
        }
        for (let i = 0; i < writePropObjs.length; i++) {
          if (!localAllocRegs || !localAllocRegs.has(writePropObjs[i])) {
            eff.mutatesNonLocalHeap = true;
            break;
          }
        }
      }

      // Inspect `CALL` and `NEW` instructions.
      if (callNewInstrs) {
        for (let i = 0; i < callNewInstrs.length; i++) {
          const ins = callNewInstrs[i];
          const op = ins.op;
          const targetId = (op === OP.CALL && ins.thisArg == null && ins.callee != null)
            ? funcRegToId.get(ins.callee)
            : null;
          if (targetId && byId.has(targetId)) {
            edges.add(targetId);
            mutEdges.add(targetId);
          } else {
            // Indirect, method, constructor, or external call: conservatively
            // assume it may read globals/closures or mutate heap. Note: we do
            // NOT set `writesGlobalHeap` or `writesClosureSlots` on unknown
            // method calls (e.g. `c.toUpperCase()`) so callback purity checks
            // still run dynamic verification instead of false-rejecting pure
            // string helpers.
            eff.invokesDynamic = true;
            eff.readsGlobalHeap = true;
            eff.readsClosureSlots = true;
            eff.mutatesHeap = true;
            const recvGlobal = (op === OP.CALL && ins.thisArg != null && globalNameByReg)
              ? globalNameByReg.get(ins.thisArg)
              : null;
            const knownSafeMethods = (recvGlobal && !setGlobalNames.has(recvGlobal))
              ? NON_CALLBACK_GLOBAL_METHODS[recvGlobal]
              : null;
            if (!(knownSafeMethods && typeof ins.methodName === 'string' && knownSafeMethods.has(ins.methodName))) {
              eff.callsDynamicUserFn = true;
            }
            let callIsReadonly = false;
            if (op === OP.NEW && ins.ctor != null) {
              const ctorG = globalNameByReg ? globalNameByReg.get(ins.ctor) : null;
              if (ctorG && !setGlobalNames.has(ctorG) && READONLY_CONSTRUCTORS.has(ctorG)) {
                callIsReadonly = true;
              }
            } else if (op === OP.CALL) {
              const roGlobal = (recvGlobal && !setGlobalNames.has(recvGlobal)) ? READONLY_GLOBAL_METHODS[recvGlobal] : null;
              if (roGlobal && typeof ins.methodName === 'string' && roGlobal.has(ins.methodName)) {
                callIsReadonly = true;
                checkedRoMethods.add(ins.methodName);
              } else if (recvGlobal === 'Array' && !setGlobalNames.has('Array') && ins.methodName === 'from') {
                const args = Array.isArray(ins.args) ? ins.args : [];
                if (args.length <= 1) {
                  callIsReadonly = true;
                  checkedRoMethods.add('from');
                } else if (args.length >= 2 && funcRegToId.has(args[1])) {
                  callIsReadonly = true;
                  checkedRoMethods.add('from');
                  mutEdges.add(funcRegToId.get(args[1]));
                }
              } else if (ins.thisArg != null && (ins.methodName === 'call' || ins.methodName === 'apply') &&
                  builtinMethodByReg && builtinMethodByReg.has(ins.thisArg)) {
                callIsReadonly = true;
                checkedRoMethods.add(ins.methodName);
                checkedRoMethods.add(builtinMethodByReg.get(ins.thisArg));
              } else if (ins.thisArg != null && typeof ins.methodName === 'string' &&
                  READONLY_PROTO_METHODS.has(ins.methodName)) {
                callIsReadonly = true;
                checkedRoMethods.add(ins.methodName);
              } else if (ins.thisArg != null && typeof ins.methodName === 'string' &&
                  READONLY_CALLBACK_PROTO_METHODS.has(ins.methodName) &&
                  Array.isArray(ins.args) && ins.args.length >= 1 && funcRegToId.has(ins.args[0])) {
                callIsReadonly = true;
                checkedRoMethods.add(ins.methodName);
                mutEdges.add(funcRegToId.get(ins.args[0]));
              }
            }
            if (!callIsReadonly) {
              eff.mutatesNonLocalHeap = true;
            }
          }
        }
      }
      if (!eff.observesThis && thisRegs) {
        if (allocPropInstrs) {
          let thisChanged = true;
          while (thisChanged) {
            thisChanged = false;
            for (let i = 0; i < allocPropInstrs.length; i++) {
              const ins = allocPropInstrs[i];
              if (thisRegs.has(ins.dest)) continue;
              if (ins.op === OP.COPY) {
                const copySrc = ins.src != null ? ins.src : ins.source;
                if (copySrc != null && thisRegs.has(copySrc)) {
                  thisRegs.add(ins.dest);
                  thisChanged = true;
                }
              } else if (Array.isArray(ins.incoming) && ins.incoming.length > 0) {
                let allThis = true;
                for (let j = 0; j < ins.incoming.length; j++) {
                  const e = ins.incoming[j];
                  const incReg = e ? (e.value != null ? e.value : e.reg) : null;
                  if (incReg == null || !thisRegs.has(incReg)) { allThis = false; break; }
                }
                if (allThis) {
                  thisRegs.add(ins.dest);
                  thisChanged = true;
                }
              }
            }
          }
        }
        const liveBindingsUseThis = (lb) => {
          let cur = lb;
          const seen = new Set();
          while (cur && cur !== Object.prototype && !seen.has(cur)) {
            seen.add(cur);
            const ks = Object.keys(cur);
            for (let ki = 0; ki < ks.length; ki++) {
              if (thisRegs.has(cur[ks[ki]])) return true;
            }
            cur = Object.getPrototypeOf(cur);
          }
          return false;
        };
        const instrObservesThis = (ins) => {
          const op = ins.op;
          if (op === OP.GET_THIS || op === OP.CONST || op === OP.GET_GLOBAL || op === OP.GET_ARGS) return false;
          if (op === OP.COPY) {
            const copySrc = ins.src != null ? ins.src : ins.source;
            return !thisRegs.has(ins.dest) && thisRegs.has(copySrc);
          }
          if (op === OP.PHI) {
            if (thisRegs.has(ins.dest)) return false;
            if (Array.isArray(ins.incoming)) {
              for (let j = 0; j < ins.incoming.length; j++) {
                const e = ins.incoming[j];
                const incReg = e ? (e.value != null ? e.value : e.reg) : null;
                if (incReg != null && thisRegs.has(incReg)) return true;
              }
            }
            return false;
          }
          if (op === OP.YIELD) return thisRegs.has(ins.value);
          if (op === OP.BIN_OP) return thisRegs.has(ins.left) || thisRegs.has(ins.right);
          if (op === OP.UN_OP) return thisRegs.has(ins.operand);
          if (op === OP.GET_PROP) return thisRegs.has(ins.object) || thisRegs.has(ins.superFallbackThis);
          if (op === OP.GET_INDEX) return thisRegs.has(ins.object) || thisRegs.has(ins.key) || thisRegs.has(ins.superFallbackThis);
          if (op === OP.SET_PROP) return thisRegs.has(ins.object) || thisRegs.has(ins.value);
          if (op === OP.SET_INDEX) return thisRegs.has(ins.object) || thisRegs.has(ins.key) || thisRegs.has(ins.value);
          if (op === OP.SET_GLOBAL) return thisRegs.has(ins.value);
          if (op === OP.DELETE_PROP) return thisRegs.has(ins.object);
          if (op === OP.DELETE_INDEX) return thisRegs.has(ins.object) || thisRegs.has(ins.key);
          if (op === OP.ALLOC) {
            if (ins.entries) {
              for (let j = 0; j < ins.entries.length; j++) {
                const e = ins.entries[j];
                if (e && (thisRegs.has(e.valReg) || thisRegs.has(e.keyReg) || thisRegs.has(e.reg))) return true;
              }
            }
            if (ins.fields) {
              for (let j = 0; j < ins.fields.length; j++) {
                const pair = ins.fields[j];
                if (Array.isArray(pair) && thisRegs.has(pair[1])) return true;
              }
            }
            if (ins.getters) {
              for (let j = 0; j < ins.getters.length; j++) {
                const pair = ins.getters[j];
                if (Array.isArray(pair) && thisRegs.has(pair[1])) return true;
              }
            }
            if (ins.setters) {
              for (let j = 0; j < ins.setters.length; j++) {
                const pair = ins.setters[j];
                if (Array.isArray(pair) && thisRegs.has(pair[1])) return true;
              }
            }
            if (ins.meta) {
              for (let j = 0; j < ins.meta.length; j++) {
                const pair = ins.meta[j];
                if (Array.isArray(pair) && thisRegs.has(pair[1])) return true;
              }
            }
            if (ins.spreads) {
              for (let j = 0; j < ins.spreads.length; j++) {
                const sp = ins.spreads[j];
                if (typeof sp === 'string' ? thisRegs.has(sp) : (sp && thisRegs.has(sp.reg))) return true;
              }
            }
            if (ins.computed) {
              for (let j = 0; j < ins.computed.length; j++) {
                const pair = ins.computed[j];
                if (pair && (thisRegs.has(pair.keyReg) || thisRegs.has(pair.valReg))) return true;
              }
            }
            return thisRegs.has(ins.restSource);
          }
          if (op === OP.FUNC) {
            if (ins.captures) {
              for (let j = 0; j < ins.captures.length; j++) {
                const c = ins.captures[j];
                if (c && (thisRegs.has(c.outerReg) || thisRegs.has(c.finalOuterReg))) return true;
              }
            }
            return false;
          }
          if (op === OP.CALL) {
            if (thisRegs.has(ins.callee) || thisRegs.has(ins.thisArg)) return true;
            if (ins.args) {
              for (let j = 0; j < ins.args.length; j++) {
                if (thisRegs.has(ins.args[j])) return true;
              }
            }
            if (ins.liveBindings && liveBindingsUseThis(ins.liveBindings)) return true;
            return false;
          }
          if (op === OP.NEW) {
            if (thisRegs.has(ins.ctor)) return true;
            if (ins.args) {
              for (let j = 0; j < ins.args.length; j++) {
                if (thisRegs.has(ins.args[j])) return true;
              }
            }
            if (ins.liveBindings && liveBindingsUseThis(ins.liveBindings)) return true;
            return false;
          }
          if (op === OP.CAST) return thisRegs.has(ins.source) || thisRegs.has(ins.catchFallbackReg);
          if (op === OP.OPAQUE) return thisRegs.has(ins.catchFallbackReg) || thisRegs.has(ins.savedThrowReg) || thisRegs.has(ins.savedDefReg);
          // Unknown op: conservatively assume `this` may be observed.
          return true;
        };
        let observed = false;
        let returnCount = 0;
        let anyReturnsThis = false;
        let allReturnsThis = true;
        if (fn._exitSlotFallbackCopies) {
          for (let ci = 0; ci < fn._exitSlotFallbackCopies.length; ci++) {
            if (thisRegs.has(fn._exitSlotFallbackCopies[ci][1])) { observed = true; break; }
          }
        }
        if (!observed && fn._finalSlotRegs) {
          for (const k in fn._finalSlotRegs) {
            if (thisRegs.has(fn._finalSlotRegs[k])) { observed = true; break; }
          }
        }
        for (const [, blk] of fn.cfg.blocks) {
          if (observed) break;
          const instrs = blk.instructions;
          if (instrs) {
            for (let i = 0; i < instrs.length; i++) {
              if (instrObservesThis(instrs[i])) { observed = true; break; }
            }
          }
          if (observed) break;
          const term = blk.terminator;
          if (!term) continue;
          if (term.op === OP.RETURN) {
            returnCount++;
            if (typeof term.value === 'string' && thisRegs.has(term.value)) {
              anyReturnsThis = true;
            } else {
              allReturnsThis = false;
            }
            if (term.exitSlotCopies) {
              for (let ci = 0; ci < term.exitSlotCopies.length; ci++) {
                if (thisRegs.has(term.exitSlotCopies[ci][1])) { observed = true; break; }
              }
            }
          } else if (term.op === OP.THROW) {
            if (thisRegs.has(term.value)) observed = true;
          } else if (term.op === OP.BRANCH) {
            if (thisRegs.has(term.cond)) observed = true;
          } else if (term.op === OP.SWITCH) {
            if (thisRegs.has(term.disc)) observed = true;
            if (!observed && Array.isArray(term.cases)) {
              for (let ci = 0; ci < term.cases.length; ci++) {
                const cs = term.cases[ci];
                if (cs && (thisRegs.has(cs.test) || thisRegs.has(cs.value))) { observed = true; break; }
              }
            }
          } else if (term.op !== OP.JUMP && term.op !== OP.UNREACHABLE) {
            observed = true;
          }
        }
        eff.observesThis = observed;
        eff.returnsThis = anyReturnsThis;
        eff.returnsOnlyThis = !observed && allReturnsThis && returnCount > 0 && !fn.isAsync && !fn.isGenerator;
      }
    }

    eff.staticFuncRegs = funcRegToId;
    local.set(fnId, eff);
    directEdges.set(fnId, edges);
    nonLocalMutEdges.set(fnId, mutEdges);
    readonlyMethodsByFn.set(fnId, checkedRoMethods);
    localSlotKeys.set(fnId, slotKeys);
    for (const calleeId of edges) addRevEdge(revDirectEdges, calleeId, fnId);
    for (const calleeId of mutEdges) addRevEdge(revMutEdges, calleeId, fnId);
  }

  // Worklist fixed-point propagation along direct static call edges.
  const fpQueue = [];
  const inFpQueue = new Set();
  const enqueueFp = (id) => {
    if (!inFpQueue.has(id)) {
      inFpQueue.add(id);
      fpQueue.push(id);
    }
  };
  for (const [fnId] of local) {
    const edges = directEdges.get(fnId);
    const mEdges = nonLocalMutEdges.get(fnId);
    if ((edges && edges.size > 0) || (mEdges && mEdges.size > 0)) {
      enqueueFp(fnId);
    }
  }
  for (let qi = 0; qi < fpQueue.length; qi++) {
    const fnId = fpQueue[qi];
    inFpQueue.delete(fnId);
    const eff = local.get(fnId);
    let fnChanged = false;
    const edges = directEdges.get(fnId);
    const myKeys = localSlotKeys.get(fnId);
    if (edges && edges.size > 0) {
      for (const calleeId of edges) {
        const ce = local.get(calleeId);
        if (!ce) continue;
        if (ce.readsGlobalHeap && !eff.readsGlobalHeap) { eff.readsGlobalHeap = true; fnChanged = true; }
        if (ce.writesGlobalHeap && !eff.writesGlobalHeap) { eff.writesGlobalHeap = true; fnChanged = true; }
        if (ce.readsClosureSlots && !eff.readsClosureSlots) { eff.readsClosureSlots = true; fnChanged = true; }
        if (ce.writesClosureSlots && !eff.writesClosureSlots) { eff.writesClosureSlots = true; fnChanged = true; }
        if (ce.mutatesHeap && !eff.mutatesHeap) { eff.mutatesHeap = true; fnChanged = true; }
        if (ce.accessesProps && !eff.accessesProps) { eff.accessesProps = true; fnChanged = true; }
        if (ce.invokesDynamic && !eff.invokesDynamic) { eff.invokesDynamic = true; fnChanged = true; }
        if (ce.callsDynamicUserFn && !eff.callsDynamicUserFn) { eff.callsDynamicUserFn = true; fnChanged = true; }
        if (ce.hasNestedFunc && !eff.hasNestedFunc) { eff.hasNestedFunc = true; fnChanged = true; }
        if (!eff.callsDynamicUserFn) {
          const cKeys = localSlotKeys.get(calleeId);
          if (cKeys && cKeys.size > 0) {
            for (const sk of cKeys) {
              if (!myKeys.has(sk)) { myKeys.add(sk); fnChanged = true; }
            }
          }
        }
      }
    }
    const mEdges = nonLocalMutEdges.get(fnId);
    if (mEdges && mEdges.size > 0) {
      const myRo = readonlyMethodsByFn.get(fnId);
      for (const calleeId of mEdges) {
        const ce = local.get(calleeId);
        if (!ce) continue;
        if (ce.mutatesNonLocalHeap && !eff.mutatesNonLocalHeap) {
          eff.mutatesNonLocalHeap = true;
          fnChanged = true;
        }
        if (!eff.mutatesNonLocalHeap) {
          const cRo = readonlyMethodsByFn.get(calleeId);
          if (cRo && cRo.size > 0) {
            for (const mn of cRo) {
              if (!myRo.has(mn)) { myRo.add(mn); fnChanged = true; }
            }
          }
        }
      }
    }
    if (fnChanged) {
      const dCallers = revDirectEdges.get(fnId);
      if (dCallers) for (const cid of dCallers) enqueueFp(cid);
      const mCallers = revMutEdges.get(fnId);
      if (mCallers) for (const cid of mCallers) enqueueFp(cid);
    }
  }

  const frozen = new Map();
  for (const [fnId, eff] of local) {
    eff.pure = !eff.readsGlobalHeap && !eff.writesGlobalHeap &&
      !eff.readsClosureSlots && !eff.writesClosureSlots &&
      !eff.mutatesHeap && !eff.invokesDynamic;
    const frozenSlots = freezeSet(localSlotKeys.get(fnId));
    eff.usedSlotKeys = eff.callsDynamicUserFn ? null : frozenSlots;
    eff.checkedReadonlyMethods = eff.mutatesNonLocalHeap ? null : freezeSet(readonlyMethodsByFn.get(fnId));
    frozen.set(fnId, Object.freeze(eff));
  }
  mod._effectSummaries = frozen;
  return frozen;
}

const CONSERVATIVE_SUMMARY = Object.freeze({
  usesThis: true,
  observesThis: true,
  returnsThis: true,
  returnsOnlyThis: false,
  readsGlobalHeap: true,
  writesGlobalHeap: true,
  readsClosureSlots: true,
  writesClosureSlots: true,
  mutatesHeap: true,
  mutatesNonLocalHeap: true,
  accessesProps: true,
  invokesDynamic: true,
  callsDynamicUserFn: true,
  hasNestedFunc: true,
  pure: false,
  usedSlotKeys: null,
  checkedReadonlyMethods: null,
});

// Record closure slot keys transitively reachable by an installed getter,
// setter, or Proxy trap so callers that access heap properties (`eff.accessesProps`)
// keep those live outer lexical slots visible in `ctx.frame.liveSlots` and
// `effLiveSlotsKey` without copying unrelated slots.
function noteAccessorClosures(ctx, val, propName, namespace) {
  if (!ctx) return;
  if (ctx.tamper) {
    ctx.tamper.hasAccessor = true;
    if (typeof propName === 'string' && propName.length > 0 && propName !== 'any') {
      ctx.tamper.accessorPropNames.add((namespace || 'field') + '\0' + propName);
    } else {
      ctx.tamper.accessorPropWildcard = true;
    }
  }
  if (ctx.tamper.accessorSlotKeysWildcard || !val) return;
  const stack = [val];
  const seen = new Set();
  while (stack.length > 0) {
    const v = stack.pop();
    if (!v || typeof v !== 'object' || seen.has(v)) continue;
    seen.add(v);
    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      for (let i = 0; i < v.variants.length; i++) stack.push(v.variants[i]);
      continue;
    }
    if (v.boundCall && v.boundCall.target) {
      stack.push(v.boundCall.target);
      continue;
    }
    if (v.kind === D.V.CLOSURE && v.functionId) {
      const fn = ctx.module ? getFunctionById(ctx.module, v.functionId) : null;
      const eff = fn ? effectSummaryOf(ctx, fn) : null;
      if (!eff || eff.usedSlotKeys === null) {
        ctx.tamper.accessorSlotKeysWildcard = true;
        return;
      }
      if (!ctx.tamper.accessorSlotKeys) ctx.tamper.accessorSlotKeys = new Set();
      for (const sk of eff.usedSlotKeys) ctx.tamper.accessorSlotKeys.add(sk);
      if (Array.isArray(v.captures)) {
        for (let i = 0; i < v.captures.length; i++) {
          const c = v.captures[i];
          if (c && c.slotKey) ctx.tamper.accessorSlotKeys.add(c.slotKey);
        }
      }
      continue;
    }
    if (v.kind === D.V.OPAQUE || v.kind === D.V.TOP) {
      ctx.tamper.accessorSlotKeysWildcard = true;
      return;
    }
  }
}

// O(1) lookup of the transitive EffectSummary for `fn` (lazily computed per module).
function effectSummaryOf(ctx, fn) {
  if (!fn || !fn.id) return CONSERVATIVE_SUMMARY;
  const mod = ctx && ctx.module;
  if (!mod) return CONSERVATIVE_SUMMARY;
  const map = computeModuleEffectSummaries(mod);
  return map.get(fn.id) || CONSERVATIVE_SUMMARY;
}

// Structured snapshot of every non-heap side-channel mutation epoch on `ctx`.
// Single source of truth used by both summary-cache keying and callback purity.
// Monotonic Set/counter cache keyed per `ctx` avoids O(N log N) Set sorting and
// tag concatenation on every function call while remaining exact across every
// mutation or `_jobInvalidated` save/restore.
const _epochSnapCache = new WeakMap();
const _EMPTY_EPOCH_SNAP = Object.freeze({
  mutSeq: 0,
  mutCount: 0,
  objMutBumps: 0,
  tamperEpoch: 0,
  promiseEpoch: 0,
  hasPromiseBoxes: false,
  flowEmitCount: 0,
  builtinProtoTouched: false,
  opaqueBits: 0,
  jobInvalidatedKey: '',
  tamperedMethodsKey: '',
  _tagBase: '',
  _tagMc: '',
});

function snapshotEpochs(ctx) {
  if (!ctx) return _EMPTY_EPOCH_SNAP;
  const mutSeq = (ctx.epochs && ctx.epochs.mutSeq) || 0;
  const mutCount = (ctx.epochs && ctx.epochs.mutCount) || 0;
  const objMutBumps = (ctx.gens && ctx.gens.objMutBumps) || 0;
  const tamperEpoch = (ctx.tamper && ctx.tamper.epoch) || 0;
  const hasPromiseBoxes = !!(ctx.events && ctx.events.promiseResolveBoxes.size > 0);
  const promiseEpoch = hasPromiseBoxes ? ((ctx.epochs && ctx.epochs.promise) || 0) : 0;
  const flowEmitCount = (ctx.epochs && ctx.epochs.flowEmit) || 0;
  const builtinProtoTouched = !!(ctx.tamper && ctx.tamper.builtinProtoTouched);
  const op = ctx.opaque;
  const opaqueBits = op
    ? ((op.metaMutated ? 1 : 0) |
       (op.nonEnumMutated ? 2 : 0) |
       (op.arraySparseMutated ? 4 : 0) |
       (op.jsonPropDeleted ? 8 : 0) |
       (op.jsonTreeMutated ? 16 : 0) |
       (op.integrityMutated ? 32 : 0) |
       (op.jsonPropMutated ? 64 : 0) |
       (op.jsonPropCallableWritten ? 128 : 0) |
       (op.jsonOrProtoMutated ? 256 : 0) |
       (op.jsonOrProtoExoticWritten ? 512 : 0) |
       (op.toStringTagMutated ? 1024 : 0) |
       (op.arrayNonIdxMutated ? 2048 : 0))
    : 0;
  const opaqueCallableKeysEpoch = op ? (op.jsonPropCallableKeysEpoch || 0) : 0;
  const jiRef = (ctx.gens && ctx.gens.jobInvalidated) || null;
  const jiSize = jiRef ? jiRef.size : 0;
  const tmRef = (ctx.tamper && ctx.tamper.methodNames) || null;
  const tmSize = tmRef ? tmRef.size : 0;
  let rec = _epochSnapCache.get(ctx);
  if (rec &&
      rec.mutSeq === mutSeq &&
      rec.mutCount === mutCount &&
      rec.objMutBumps === objMutBumps &&
      rec.tamperEpoch === tamperEpoch &&
      rec.promiseEpoch === promiseEpoch &&
      rec.hasPromiseBoxes === hasPromiseBoxes &&
      rec.flowEmitCount === flowEmitCount &&
      rec.builtinProtoTouched === builtinProtoTouched &&
      rec.opaqueBits === opaqueBits &&
      rec.opaqueCallableKeysEpoch === opaqueCallableKeysEpoch &&
      rec.jiRef === jiRef &&
      rec.jiSize === jiSize &&
      rec.tmRef === tmRef &&
      rec.tmSize === tmSize) {
    return rec.snap;
  }
  const jobInvalidatedKey = (rec && rec.jiRef === jiRef && rec.jiSize === jiSize)
    ? rec.snap.jobInvalidatedKey
    : (jiSize > 0 ? Array.from(jiRef).sort().join(',') : '');
  const tamperedMethodsKey = (rec && rec.tmRef === tmRef && rec.tmSize === tmSize)
    ? rec.snap.tamperedMethodsKey
    : (tmSize > 0 ? Array.from(tmRef).sort().join(',') : '');
  const tagBase = (jobInvalidatedKey ? '|inv=' + jobInvalidatedKey : '') +
    (tamperedMethodsKey ? '|tm=' + tamperedMethodsKey : '') +
    (tamperEpoch ? '|te=' + tamperEpoch : '') +
    (builtinProtoTouched ? '|bp=1' : '') +
    (opaqueBits ? '|ob=' + opaqueBits : '') +
    (opaqueCallableKeysEpoch ? '|ck=' + opaqueCallableKeysEpoch : '');
  const tagMc = mutCount
    ? ((jobInvalidatedKey ? '|inv=' + jobInvalidatedKey : '') +
        (tamperedMethodsKey ? '|tm=' + tamperedMethodsKey : '') +
        (tamperEpoch ? '|te=' + tamperEpoch : '') +
        '|mc=' + mutCount +
        (builtinProtoTouched ? '|bp=1' : '') +
        (opaqueBits ? '|ob=' + opaqueBits : '') +
        (opaqueCallableKeysEpoch ? '|ck=' + opaqueCallableKeysEpoch : ''))
    : tagBase;
  const snap = Object.freeze({
    mutSeq,
    mutCount,
    objMutBumps,
    tamperEpoch,
    promiseEpoch,
    hasPromiseBoxes,
    flowEmitCount,
    builtinProtoTouched,
    opaqueBits,
    opaqueCallableKeysEpoch,
    jobInvalidatedKey,
    tamperedMethodsKey,
    _tagBase: tagBase,
    _tagMc: tagMc,
  });
  if (!rec) {
    rec = {
      mutSeq, mutCount, objMutBumps, tamperEpoch, promiseEpoch, hasPromiseBoxes,
      flowEmitCount, builtinProtoTouched, opaqueBits, opaqueCallableKeysEpoch, jiRef, jiSize, tmRef, tmSize, snap,
    };
    _epochSnapCache.set(ctx, rec);
  } else {
    rec.mutSeq = mutSeq;
    rec.mutCount = mutCount;
    rec.objMutBumps = objMutBumps;
    rec.tamperEpoch = tamperEpoch;
    rec.promiseEpoch = promiseEpoch;
    rec.hasPromiseBoxes = hasPromiseBoxes;
    rec.flowEmitCount = flowEmitCount;
    rec.builtinProtoTouched = builtinProtoTouched;
    rec.opaqueBits = opaqueBits;
    rec.opaqueCallableKeysEpoch = opaqueCallableKeysEpoch;
    rec.jiRef = jiRef;
    rec.jiSize = jiSize;
    rec.tmRef = tmRef;
    rec.tmSize = tmSize;
    rec.snap = snap;
  }
  return snap;
}

function epochsChanged(before, after, opts) {
  if (before === after) return false;
  if (!before || !after) return true;
  if (before.mutSeq !== after.mutSeq) return true;
  if (before.mutCount !== after.mutCount) return true;
  if (before.tamperEpoch !== after.tamperEpoch) return true;
  if (before.promiseEpoch !== after.promiseEpoch) return true;
  if (before.builtinProtoTouched !== after.builtinProtoTouched) return true;
  if (before.opaqueBits !== after.opaqueBits) return true;
  if (before.opaqueCallableKeysEpoch !== after.opaqueCallableKeysEpoch) return true;
  if (before.jobInvalidatedKey !== after.jobInvalidatedKey) return true;
  if (before.tamperedMethodsKey !== after.tamperedMethodsKey) return true;
  if (opts && opts.includeFlows && before.flowEmitCount !== after.flowEmitCount) return true;
  return false;
}

function epochCacheTag(ep, includeMutCount, includePromiseEpoch) {
  if (!ep) return '';
  const pePrefix = (includePromiseEpoch && ep.hasPromiseBoxes) ? ('|pe=' + ep.promiseEpoch) : '';
  if (ep._tagBase !== undefined) {
    const core = includeMutCount ? ep._tagMc : ep._tagBase;
    return pePrefix ? (pePrefix + core) : core;
  }
  return pePrefix +
    (ep.jobInvalidatedKey ? '|inv=' + ep.jobInvalidatedKey : '') +
    (ep.tamperedMethodsKey ? '|tm=' + ep.tamperedMethodsKey : '') +
    (ep.tamperEpoch ? '|te=' + ep.tamperEpoch : '') +
    (includeMutCount && ep.mutCount ? '|mc=' + ep.mutCount : '') +
    (ep.builtinProtoTouched ? '|bp=1' : '') +
    (ep.opaqueBits ? '|ob=' + ep.opaqueBits : '') +
    (ep.opaqueCallableKeysEpoch ? '|ck=' + ep.opaqueCallableKeysEpoch : '');
}

module.exports = {
  computeModuleEffectSummaries,
  effectSummaryOf,
  noteAccessorClosures,
  snapshotEpochs,
  epochsChanged,
  epochCacheTag,
};
