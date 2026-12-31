// transfer/alloc.js — Object, array, RegExp, class, closure allocation,
// object-spread expansion, and enumerable own-entry collection.
//
// Wired via a scoped `TransferRegistry` view (`deps`). Strictly iterative; zero catch.

"use strict";

const D = require("../domain.js");
const SMT = require("../smt.js");
const { OP } = require("../ir.js");
const { getFunctionById, noteObjectAllocation, frameMatchesAllocObjId } = require("./primitives.js");
const { noteAccessorClosures } = require("./effects.js");
const { tryRolloverRecencyId } = require("./interproc/recency-fold.js");

// Statically identify `OP.ALLOC` Object/Array literal destinations in `fn`
// whose value has zero local property/index writes, reads, receiver method
// calls, spreads, captures, comparisons, or return/throw escapes. Under
// Balakrishnan–Reps recency abstraction, such literals gain no intra-procedural
// strong-update initialization benefit from a transient `#r` cell and can fold
// directly into their summary `objId` without leaking `#r` across inner calls.
function getWriteReadFreeAllocDests(fn) {
  if (!fn || !fn.cfg || !fn.cfg.blocks || fn.hasDirectEval) return null;
  if (fn._writeReadFreeAllocDests !== undefined) return fn._writeReadFreeAllocDests;
  const usedRegs = new Set();
  const markUse = (r) => { if (typeof r === 'string') usedRegs.add(r); };
  const readProps = new Set();
  const readPropObjs = new Set();
  let hasGetIndex = false;
  for (const [, block] of fn.cfg.blocks) {
    if (!block) continue;
    const instrs = block.instructions;
    if (Array.isArray(instrs)) {
      for (let i = 0; i < instrs.length; i++) {
        const ins = instrs[i];
        if (!ins) continue;
        markUse(ins.object); markUse(ins.key); markUse(ins.value);
        markUse(ins.left); markUse(ins.right); markUse(ins.operand);
        markUse(ins.source); markUse(ins.callee); markUse(ins.thisArg); markUse(ins.ctor);
        if (ins.op === OP.GET_INDEX) {
          hasGetIndex = true;
        } else if (ins.op === OP.GET_PROP) {
          if (typeof ins.prop === 'string') readProps.add(ins.prop);
          if (typeof ins.object === 'string') readPropObjs.add(ins.object);
        }
        if (Array.isArray(ins.args)) { for (let k = 0; k < ins.args.length; k++) markUse(ins.args[k]); }
        if (Array.isArray(ins.incoming)) { for (let k = 0; k < ins.incoming.length; k++) if (ins.incoming[k]) markUse(ins.incoming[k].value); }
        if (ins.fields instanceof Map) { for (const v of ins.fields.values()) markUse(v); }
        if (ins.getters instanceof Map) { for (const v of ins.getters.values()) markUse(v); }
        if (ins.setters instanceof Map) { for (const v of ins.setters.values()) markUse(v); }
        if (Array.isArray(ins.computed)) { for (let k = 0; k < ins.computed.length; k++) { const c = ins.computed[k]; if (c) { markUse(c.keyReg); markUse(c.valReg); } } }
        if (Array.isArray(ins.entries)) { for (let k = 0; k < ins.entries.length; k++) { const e = ins.entries[k]; if (e) { markUse(e.reg); markUse(e.valReg); markUse(e.keyReg); markUse(e.value); markUse(e.key); } } }
        if (Array.isArray(ins.elements)) { for (let k = 0; k < ins.elements.length; k++) { const e = ins.elements[k]; if (typeof e === 'string') markUse(e); else if (e) markUse(e.reg || e.value); } }
        if (Array.isArray(ins.spreads)) { for (let k = 0; k < ins.spreads.length; k++) { const s = ins.spreads[k]; if (typeof s === 'string') markUse(s); else if (s) markUse(s.reg); } }
        if (Array.isArray(ins.captures)) { for (let k = 0; k < ins.captures.length; k++) if (ins.captures[k]) markUse(ins.captures[k].outerReg); }
      }
    }
    const term = block.terminator;
    if (term) { markUse(term.cond); markUse(term.value); markUse(term.discriminant); }
  }
  const allocDests = [];
  const closureCellRegs = new Set();
  if (Array.isArray(fn.captures)) {
    for (let ci = 0; ci < fn.captures.length; ci++) {
      const cap = fn.captures[ci];
      if (cap && typeof cap.reg === 'string') closureCellRegs.add(cap.reg);
    }
  }
  const dirty = new Set();
  const fwd = new Map();
  const addEdge = (from, to) => {
    if (typeof from !== 'string' || typeof to !== 'string' || from === to) return;
    let list = fwd.get(from);
    if (!list) { list = []; fwd.set(from, list); }
    list.push(to);
  };
  for (const [, block] of fn.cfg.blocks) {
    if (!block) continue;
    const instrs = block.instructions;
    if (Array.isArray(instrs)) {
      for (let i = 0; i < instrs.length; i++) {
        const ins = instrs[i];
        if (!ins) continue;
        const op = ins.op;
        if (op === OP.ALLOC) {
          if (ins.kind === 'ClosureCell' && typeof ins.dest === 'string') {
            closureCellRegs.add(ins.dest);
          }
          if ((ins.kind === 'Object' || ins.kind === 'object' || ins.kind === 'Array') &&
              typeof ins.dest === 'string') {
            allocDests.push(ins.dest);
          }
          if (ins.fields instanceof Map && typeof ins.dest === 'string') {
            for (const v of ins.fields.values()) addEdge(v, ins.dest);
          }
          if (Array.isArray(ins.computed) && typeof ins.dest === 'string') {
            for (let ci = 0; ci < ins.computed.length; ci++) {
              const c = ins.computed[ci];
              if (c && typeof c.valReg === 'string') addEdge(c.valReg, ins.dest);
            }
          }
          if (Array.isArray(ins.spreads)) {
            for (let si = 0; si < ins.spreads.length; si++) {
              const sp = ins.spreads[si];
              if (typeof sp === 'string') dirty.add(sp);
              else if (sp && typeof sp.reg === 'string') dirty.add(sp.reg);
            }
          }
          if (Array.isArray(ins.entries)) {
            for (let ei = 0; ei < ins.entries.length; ei++) {
              const en = ins.entries[ei];
              if (!en) continue;
              if ((en.spread || en.kind === 'spread') && typeof en.reg === 'string') dirty.add(en.reg);
              else if (typeof ins.dest === 'string' && typeof en.valReg === 'string') addEdge(en.valReg, ins.dest);
            }
          }
          if (Array.isArray(ins.elements)) {
            for (let ei = 0; ei < ins.elements.length; ei++) {
              const el = ins.elements[ei];
              if (el && el.spread && typeof el.reg === 'string') dirty.add(el.reg);
            }
          }
        } else if (op === OP.PHI) {
          if (typeof ins.dest === 'string' && Array.isArray(ins.incoming)) {
            for (let ii = 0; ii < ins.incoming.length; ii++) {
              const inc = ins.incoming[ii];
              if (inc && typeof inc.value === 'string') addEdge(inc.value, ins.dest);
            }
          }
        } else if (op === OP.CAST) {
          if (typeof ins.source === 'string' && typeof ins.dest === 'string') {
            addEdge(ins.source, ins.dest);
          }
        } else if (op === OP.GET_PROP || op === OP.GET_INDEX ||
                   op === OP.DELETE_PROP || op === OP.DELETE_INDEX) {
          if (typeof ins.object === 'string') dirty.add(ins.object);
        } else if (op === OP.SET_INDEX) {
          if (typeof ins.object === 'string') dirty.add(ins.object);
          if (typeof ins.value === 'string') dirty.add(ins.value);
        } else if (op === OP.SET_PROP) {
          if (typeof ins.object === 'string') dirty.add(ins.object);
          if (typeof ins.value === 'string') {
            const isClosureWrite = typeof ins.object === 'string' && closureCellRegs.has(ins.object);
            if (hasGetIndex ||
                (isClosureWrite ? readPropObjs.has(ins.object) : (typeof ins.prop === 'string' && readProps.has(ins.prop)))) {
              dirty.add(ins.value);
            }
          }
        } else if (op === OP.CALL) {
          if (typeof ins.thisArg === 'string') dirty.add(ins.thisArg);
          if (typeof ins.callee === 'string') dirty.add(ins.callee);
          const resultUsed = typeof ins.dest === 'string' && usedRegs.has(ins.dest);
          if (Array.isArray(ins.args)) {
            if (!ins.thisArg || resultUsed || hasGetIndex) {
              for (let ai = 0; ai < ins.args.length; ai++) {
                if (typeof ins.args[ai] === 'string') dirty.add(ins.args[ai]);
              }
            } else if (Array.isArray(ins.spreadIndices)) {
              for (let si = 0; si < ins.spreadIndices.length; si++) {
                const r = ins.args[ins.spreadIndices[si]];
                if (typeof r === 'string') dirty.add(r);
              }
            }
          }
        } else if (op === OP.NEW) {
          if (typeof ins.ctor === 'string') dirty.add(ins.ctor);
          if (Array.isArray(ins.args)) {
            for (let ai = 0; ai < ins.args.length; ai++) {
              if (typeof ins.args[ai] === 'string') dirty.add(ins.args[ai]);
            }
          }
        } else if (op === OP.BIN_OP) {
          if (typeof ins.left === 'string') dirty.add(ins.left);
          if (typeof ins.right === 'string') dirty.add(ins.right);
        } else if (op === OP.UN_OP) {
          if (typeof ins.operand === 'string') dirty.add(ins.operand);
        } else if (op === OP.FUNC) {
          if (Array.isArray(ins.captures)) {
            for (let ci = 0; ci < ins.captures.length; ci++) {
              const cap = ins.captures[ci];
              if (cap && typeof cap.outerReg === 'string') dirty.add(cap.outerReg);
            }
          }
        } else if (op === OP.YIELD) {
          if (typeof ins.value === 'string') dirty.add(ins.value);
        }
      }
    }
    const term = block.terminator;
    if (term && (term.op === OP.RETURN || term.op === OP.THROW) && typeof term.value === 'string') {
      dirty.add(term.value);
    }
  }
  const free = new Set();
  for (let ai = 0; ai < allocDests.length; ai++) {
    const start = allocDests[ai];
    if (dirty.has(start)) continue;
    const seen = new Set([start]);
    const stk = [start];
    let isDirty = false;
    while (stk.length > 0) {
      const cur = stk.pop();
      if (dirty.has(cur)) { isDirty = true; break; }
      const next = fwd.get(cur);
      if (next) {
        for (let ni = 0; ni < next.length; ni++) {
          const nr = next[ni];
          if (!seen.has(nr)) { seen.add(nr); stk.push(nr); }
        }
      }
    }
    if (!isDirty) free.add(start);
  }
  const result = free.size > 0 ? free : null;
  fn._writeReadFreeAllocDests = result;
  return result;
}

function createAlloc(deps) {
  const {
    hasOwn, mergeLabelSets, unwrapPromiseValue, accessorClosures, invokeAccessor,
    iteratedElementTypeForValue, raiseGeneratorThrow, markMayThrow, implicitCallInstr,
    extractStringCandidates,
    currentEnvCellId, markEscapedObjIds, stateRegsMentionObjId, isObjIdDeadGarbage,
    markEscapedArgsValue, siteObjId, recordSourceDelivery, instrLoc,
    sourceLabelToReason, materializeCustomIterable, propLookupForVariant,
    highestNumericKey, collectSetElements, collectMapEntries,
    allocArrayFromValues,
    resolveProxyChain, isArrayCell, inspectArrayCell, invokeCalleeValue, isLiveEmptyDomCollection,
  } = deps;

  function mergeOpaqueSourceIntoFields(ctx, state, fields, meta, opaqueVal, loc, srcOmitVal) {
    const srcOmitStr = (srcOmitVal && srcOmitVal.kind === D.V.CONCRETE && typeof srcOmitVal.value === 'string')
      ? srcOmitVal.value
      : null;
    for (const k in fields) {
      if (srcOmitStr && srcOmitStr.indexOf('\0' + k + '\0') !== -1) continue;
      const overVal = propLookupForVariant(ctx, state, opaqueVal, { propName: k }, loc);
      fields[k] = fields[k] !== undefined ? D.join(fields[k], overVal) : overVal;
    }
    const hadOpaque = !!meta.opaqueSource;
    if (!hadOpaque) {
      if (srcOmitStr) {
        meta.restOmit = srcOmitVal;
      } else {
        delete meta.restOmit;
      }
    } else if (meta.restOmit) {
      if (srcOmitStr) {
        const prevOmit = meta.restOmit;
        if (prevOmit && prevOmit.kind === D.V.CONCRETE && typeof prevOmit.value === 'string') {
          const kept = [];
          for (const ok of prevOmit.value.split('\0')) {
            if (ok && srcOmitStr.indexOf('\0' + ok + '\0') !== -1) kept.push(ok);
          }
          if (kept.length > 0) {
            meta.restOmit = D.concrete('\0' + kept.join('\0') + '\0', 'string', loc);
          } else {
            delete meta.restOmit;
          }
        } else {
          delete meta.restOmit;
        }
      } else {
        delete meta.restOmit;
      }
    }
    meta.opaqueSource = hadOpaque
      ? D.join(meta.opaqueSource, opaqueVal)
      : opaqueVal;
    meta.any = meta.any
      ? D.join(meta.any, opaqueVal)
      : opaqueVal;
  }

  function readPlainCellOwnEntries(ctx, state, objVal, cell, loc, opts) {
    const entries = [];
    if (!cell) return { state, entries };
    const isArr = cell.kind === 'Array' || (objVal && objVal.typeName === 'Array');
    const includeNonEnum = !!(opts && opts.includeNonEnumerable);
    const keysOnly = !!(opts && opts.keysOnly);
    const includeSymbols = !!(opts && opts.includeSymbols);
    const seen = new Set();

    if (cell.fields) {
      const kKind = cell.kind;
      // ECMA-262 §10.4.5.11 (IntegerIndexedExoticObject.[[OwnPropertyKeys]]):
      // TypedArray own indices `0..length-1` precede non-index own string keys.
      if (kKind === 'TypedArray' && cell.fields.length &&
          cell.fields.length.kind === D.V.CONCRETE && typeof cell.fields.length.value === 'number' &&
          Number.isInteger(cell.fields.length.value) && cell.fields.length.value >= 0 &&
          cell.fields.length.value <= 256) {
        const taLen = cell.fields.length.value;
        const isBig = cell.typeName === 'BigInt64Array' || cell.typeName === 'BigUint64Array';
        const fallbackElem = D.cellMeta(cell, 'any') || (isBig ? D.concrete(0n, 'bigint', loc) : D.concrete(0, 'number', loc));
        for (let ti = 0; ti < taLen; ti++) {
          const tk = String(ti);
          seen.add(tk);
          const ev = hasOwn(cell.fields, tk) ? cell.fields[tk] : fallbackElem;
          entries.push({ key: tk, value: ev });
        }
      }
      for (const k in cell.fields) {
        if (isArr && k === 'length' && !includeNonEnum) continue;
        // ECMA-262 §10.4.5.11 / §23-24: `TypedArray.{length,byteLength,byteOffset,buffer,BYTES_PER_ELEMENT}`,
        // `ArrayBuffer.byteLength`, `DataView.{buffer,byteLength,byteOffset}`, and
        // `Map`/`Set.size` are prototype-inherited properties, never own properties.
        if (kKind === 'TypedArray' && (k === 'length' || k === 'byteLength' || k === 'byteOffset' || k === 'buffer' || k === 'BYTES_PER_ELEMENT')) continue;
        if (kKind === 'ArrayBuffer' && k === 'byteLength') continue;
        if (kKind === 'DataView' && (k === 'buffer' || k === 'byteLength' || k === 'byteOffset')) continue;
        if ((kKind === 'Map' || kKind === 'Set') && k === 'size') continue;
        if (seen.has(k)) continue;
        if (!includeNonEnum && cell.nonEnum && cell.nonEnum.has(k)) continue;
        seen.add(k);
        entries.push({ key: k, value: cell.fields[k] });
      }
    }
    const needGetterAsync = !keysOnly && !!(
      (cell.getters && Object.keys(cell.getters).length > 0) ||
      (includeSymbols && cell.symbolGetters && Object.keys(cell.symbolGetters).length > 0)
    );
    if (needGetterAsync) {
      return readPlainCellOwnEntriesGettersAsync(ctx, state, objVal, cell, loc, opts, entries, seen);
    }
    if (cell.getters) {
      for (const name in cell.getters) {
        if (seen.has(name)) continue;
        if (!includeNonEnum && cell.nonEnum && cell.nonEnum.has(name)) continue;
        seen.add(name);
        entries.push({ key: name, value: null });
      }
    }
    if (cell.setters) {
      for (const name in cell.setters) {
        if (seen.has(name)) continue;
        if (!includeNonEnum && cell.nonEnum && cell.nonEnum.has(name)) continue;
        seen.add(name);
        entries.push({ key: name, value: D.concrete(undefined, undefined, loc) });
      }
    }
    if (includeSymbols) {
      const seenSym = new Set();
      if (cell.symbols) {
        for (const sk in cell.symbols) {
          if (seenSym.has(sk)) continue;
          if (!includeNonEnum && cell.nonEnumSymbols && cell.nonEnumSymbols.has(sk)) continue;
          seenSym.add(sk);
          entries.push({ key: sk, isSymbol: true, value: cell.symbols[sk] });
        }
      }
      if (cell.symbolGetters) {
        for (const sk in cell.symbolGetters) {
          if (seenSym.has(sk)) continue;
          if (!includeNonEnum && cell.nonEnumSymbols && cell.nonEnumSymbols.has(sk)) continue;
          seenSym.add(sk);
          entries.push({ key: sk, isSymbol: true, value: null });
        }
      }
      if (cell.symbolSetters) {
        for (const sk in cell.symbolSetters) {
          if (seenSym.has(sk)) continue;
          if (!includeNonEnum && cell.nonEnumSymbols && cell.nonEnumSymbols.has(sk)) continue;
          seenSym.add(sk);
          entries.push({ key: sk, isSymbol: true, value: D.concrete(undefined, undefined, loc) });
        }
      }
    }
    return { state, entries };
  }

  async function readPlainCellOwnEntriesGettersAsync(ctx, state, objVal, cell, loc, opts, entries, seen) {
    const includeNonEnum = !!(opts && opts.includeNonEnumerable);
    if (cell.getters) {
      for (const name in cell.getters) {
        if (seen.has(name)) continue;
        if (!includeNonEnum && cell.nonEnum && cell.nonEnum.has(name)) continue;
        seen.add(name);
        if (opts && opts.keysOnly) { entries.push({ key: name, value: null }); continue; }
        let joined = null;
        for (const g of accessorClosures(state, objVal, 'get', name)) {
          const r = await invokeAccessor(ctx, state, g, objVal, [], loc);
          state = r.state;
          const v = r.value || D.concrete(undefined, undefined, loc);
          if (v.kind !== D.V.BOTTOM) joined = joined ? D.join(joined, v) : v;
        }
        entries.push({ key: name, value: joined || D.concrete(undefined, undefined, loc) });
      }
    }
    if (cell.setters) {
      for (const name in cell.setters) {
        if (seen.has(name)) continue;
        if (!includeNonEnum && cell.nonEnum && cell.nonEnum.has(name)) continue;
        seen.add(name);
        entries.push({ key: name, value: D.concrete(undefined, undefined, loc) });
      }
    }
    if (opts && opts.includeSymbols) {
      const seenSym = new Set();
      if (cell.symbols) {
        for (const sk in cell.symbols) {
          if (seenSym.has(sk)) continue;
          if (!includeNonEnum && cell.nonEnumSymbols && cell.nonEnumSymbols.has(sk)) continue;
          seenSym.add(sk);
          entries.push({ key: sk, isSymbol: true, value: cell.symbols[sk] });
        }
      }
      if (cell.symbolGetters) {
        for (const sk in cell.symbolGetters) {
          if (seenSym.has(sk)) continue;
          if (!includeNonEnum && cell.nonEnumSymbols && cell.nonEnumSymbols.has(sk)) continue;
          seenSym.add(sk);
          if (opts.keysOnly) { entries.push({ key: sk, isSymbol: true, value: null }); continue; }
          let joined = null;
          for (const g of accessorClosures(state, objVal, 'get', sk, 'symbol')) {
            const r = await invokeAccessor(ctx, state, g, objVal, [], loc);
            state = r.state;
            const v = r.value || D.concrete(undefined, undefined, loc);
            if (v.kind !== D.V.BOTTOM) joined = joined ? D.join(joined, v) : v;
          }
          entries.push({ key: sk, isSymbol: true, value: joined || D.concrete(undefined, undefined, loc) });
        }
      }
      if (cell.symbolSetters) {
        for (const sk in cell.symbolSetters) {
          if (seenSym.has(sk)) continue;
          if (!includeNonEnum && cell.nonEnumSymbols && cell.nonEnumSymbols.has(sk)) continue;
          seenSym.add(sk);
          entries.push({ key: sk, isSymbol: true, value: D.concrete(undefined, undefined, loc) });
        }
      }
    }
    return { state, entries };
  }

  // enumerableOwnEntries — the own enumerable string-keyed (and optionally
  // Symbol-keyed when `opts.includeSymbols`) properties of a heap object as
  // `{ key, value, isSymbol? }` pairs in property order, the way `{...o}`,
  // `Object.assign`, `Object.keys/values/entries` and JSON serialisation
  // observe them: a data property contributes its value, an ACCESSOR property
  // contributes what its getter returns (the getter runs, with the object as
  // `this`, so sinks inside it fire and its result — tainted or not — is what
  // gets copied). A setter-only property reads as `undefined`. For `Proxy`
  // cells, dispatches `ownKeys`, `getOwnPropertyDescriptor`, and `get` traps
  // (or unwraps transparent targets).
  //
  // Returns `{ state, entries: [{ key, value, isSymbol? }], opaqueSources: [{ value, omit }], computedWrite }`.
  function attachViaToOwnEntriesResult(objVal, res) {
    const objVia = (objVal && objVal._via && objVal._via.length > 0) ? objVal._via : null;
    if (!objVia) return res;
    if (Array.isArray(res.entries) && res.entries.length > 0) {
      for (let i = 0; i < res.entries.length; i++) {
        const ent = res.entries[i];
        if (ent && ent.value) {
          const nv = D.attachViaIfFlowCarrier(ent.value, objVia);
          if (nv !== ent.value) res.entries[i] = Object.assign({}, ent, { value: nv });
        }
      }
    }
    if (Array.isArray(res.opaqueSources) && res.opaqueSources.length > 0) {
      for (let i = 0; i < res.opaqueSources.length; i++) {
        const os = res.opaqueSources[i];
        if (os && os.value) {
          const nv = D.attachViaIfFlowCarrier(os.value, objVia);
          if (nv !== os.value) res.opaqueSources[i] = Object.assign({}, os, { value: nv });
        }
      }
    }
    if (res.computedWrite) {
      res.computedWrite = D.attachViaIfFlowCarrier(res.computedWrite, objVia);
    }
    return res;
  }

  function enumerableOwnEntries(ctx, state, objVal, cell, loc, opts) {
    if (!cell) return { state, entries: [], opaqueSources: [], computedWrite: null };
    if (cell.kind !== 'Proxy') {
      const wrapPlain = (res) => {
        const op = D.cellMeta(cell, 'opaqueSource');
        return attachViaToOwnEntriesResult(objVal, {
          state: res.state,
          entries: res.entries,
          opaqueSources: op ? [{ value: op, omit: D.cellMeta(cell, 'restOmit') }] : [],
          computedWrite: D.cellMeta(cell, 'computedWrite') || null,
        });
      };
      const res = readPlainCellOwnEntries(ctx, state, objVal, cell, loc, opts);
      if (res && typeof res.then === 'function') return res.then(wrapPlain);
      return wrapPlain(res);
    }
    return enumerableOwnEntriesProxyAsync(ctx, state, objVal, cell, loc, opts);
  }

  async function enumerableOwnEntriesProxyAsync(ctx, state, objVal, cell, loc, opts) {

    const includeNonEnum = !!(opts && opts.includeNonEnumerable);
    const includeSymbols = !!(opts && opts.includeSymbols);
    const keysOnly = !!(opts && opts.keysOnly);
    const ownChain = resolveProxyChain(state, objVal, 'ownKeys');
    if (ownChain.revoked && ownChain.traps.length === 0 && ownChain.targets.length === 0) {
      state = markMayThrow(state);
      return { state, entries: [], opaqueSources: [], computedWrite: null };
    }
    if (ownChain.revoked) state = markMayThrow(state);
    const getChain = keysOnly ? null : resolveProxyChain(state, objVal, 'get');
    const gopdChain = resolveProxyChain(state, objVal, 'getOwnPropertyDescriptor');
    const hasGetTrap = !!(getChain && getChain.traps.length > 0);
    const hasGopdTrap = gopdChain.traps.length > 0;
    const opaqueSources = [];
    let computedWrite = null;

    // Fast path: transparent Proxy (no ownKeys/getOwnPropertyDescriptor/get traps).
    if (ownChain.traps.length === 0 && !hasGetTrap && !hasGopdTrap) {
      const keyOrder = [];
      const valByKey = new Map();
      for (let ti = 0; ti < ownChain.targets.length; ti++) {
        const pt = ownChain.targets[ti];
        if (!pt || pt.kind === D.V.BOTTOM) continue;
        if (pt.kind === D.V.OBJECT && pt.objId) {
          const ptc = D.overlayGet(state.heap, pt.objId);
          if (ptc) {
            const sub = await readPlainCellOwnEntries(ctx, state, pt, ptc, loc, opts);
            state = sub.state;
            for (const ent of sub.entries) {
              const mapK = (ent.isSymbol ? 'S:' : 'P:') + ent.key;
              if (!valByKey.has(mapK)) {
                keyOrder.push({ mapK, key: ent.key, isSymbol: !!ent.isSymbol });
                valByKey.set(mapK, ent.value);
              } else if (!keysOnly) {
                valByKey.set(mapK, D.join(valByKey.get(mapK), ent.value));
              }
            }
            const ptOp = D.cellMeta(ptc, 'opaqueSource');
            if (ptOp) opaqueSources.push({ value: ptOp, omit: D.cellMeta(ptc, 'restOmit') });
            const ptCw = D.cellMeta(ptc, 'computedWrite');
            if (ptCw) computedWrite = computedWrite ? D.join(computedWrite, ptCw) : ptCw;
          }
        } else if (pt.kind === D.V.OPAQUE || pt.kind === D.V.TOP) {
          opaqueSources.push({ value: pt, omit: null });
        }
      }
      const entries = keyOrder.map(it => it.isSymbol
        ? { key: it.key, isSymbol: true, value: valByKey.get(it.mapK) }
        : { key: it.key, value: valByKey.get(it.mapK) });
      return attachViaToOwnEntriesResult(objVal, { state, entries, opaqueSources, computedWrite });
    }

    // Collect candidate own keys from `ownKeys` traps and unwrapped targets.
    const keyOrder = [];
    const seenKeys = new Set();
    const addKey = (k, isSymbol) => {
      if (typeof k !== 'string') return;
      const mapK = (isSymbol ? 'S:' : 'P:') + k;
      if (!seenKeys.has(mapK)) {
        seenKeys.add(mapK);
        keyOrder.push({ key: k, isSymbol: !!isSymbol });
      }
    };
    const absorbKeyVal = (el) => {
      if (!el) return;
      for (const dv of D.disjunctVariants(el)) {
        if (includeSymbols && dv && dv.kind === D.V.OPAQUE && dv.typeName === 'Symbol') {
          addKey(dv.symbolName || 'any', true);
        } else {
          for (const ks of extractStringCandidates(dv)) addKey(ks, false);
        }
      }
    };
    const ownInstr = implicitCallInstr(ctx, 'proxyOwnKeys');
    for (let ti = 0; ti < ownChain.traps.length; ti++) {
      const tr = ownChain.traps[ti];
      const r = await invokeCalleeValue(ctx, state, ownInstr, tr.trap, tr.handler, [tr.target], loc);
      state = r.state;
      for (const kv of D.disjunctVariants(r.value)) {
        if (kv && kv.kind === D.V.OBJECT && kv.objId) {
          const kc = D.overlayGet(state.heap, kv.objId);
          if (kc && isArrayCell(kv, kc)) {
            const info = inspectArrayCell(kc);
            if (info.exactLen !== null) {
              for (let ki = 0; ki < info.exactLen; ki++) {
                if (hasOwn(info.fields, String(ki))) absorbKeyVal(info.fields[String(ki)]);
              }
            } else if (info.joinedElems) {
              absorbKeyVal(info.joinedElems);
            }
          }
        }
      }
    }
    for (let ti = 0; ti < ownChain.targets.length; ti++) {
      const pt = ownChain.targets[ti];
      if (!pt || pt.kind === D.V.BOTTOM) continue;
      if (pt.kind === D.V.OBJECT && pt.objId) {
        const ptc = D.overlayGet(state.heap, pt.objId);
        if (ptc) {
          const sub = await readPlainCellOwnEntries(ctx, state, pt, ptc, loc, {
            includeNonEnumerable: includeNonEnum,
            includeSymbols,
            keysOnly: true,
          });
          state = sub.state;
          for (const ent of sub.entries) addKey(ent.key, !!ent.isSymbol);
          const ptOp = D.cellMeta(ptc, 'opaqueSource');
          if (ptOp) opaqueSources.push({ value: ptOp, omit: D.cellMeta(ptc, 'restOmit') });
          const ptCw = D.cellMeta(ptc, 'computedWrite');
          if (ptCw) computedWrite = computedWrite ? D.join(computedWrite, ptCw) : ptCw;
        }
      } else if (pt.kind === D.V.OPAQUE || pt.kind === D.V.TOP) {
        opaqueSources.push({ value: pt, omit: null });
      }
    }

    const entries = [];
    const gopdInstr = hasGopdTrap ? implicitCallInstr(ctx, 'proxyGopd') : null;
    const getInstr = !keysOnly ? implicitCallInstr(ctx, 'proxyGet') : null;
    for (let ki = 0; ki < keyOrder.length; ki++) {
      const k = keyOrder[ki].key;
      const isSym = keyOrder[ki].isSymbol;
      const kVal = isSym
        ? Object.freeze(Object.assign({}, D.opaque([], 'Symbol', loc), { symbolName: k }))
        : D.concrete(k, 'string', loc);
      if (hasGopdTrap) {
        let mayBeEnum = gopdChain.targets.length > 0 || includeNonEnum;
        for (let gi = 0; gi < gopdChain.traps.length; gi++) {
          const tr = gopdChain.traps[gi];
          const dr = await invokeCalleeValue(ctx, state, gopdInstr, tr.trap, tr.handler, [tr.target, kVal], loc);
          state = dr.state;
          if (!mayBeEnum) {
            for (const dv of D.disjunctVariants(dr.value)) {
              if (!dv || dv.kind === D.V.BOTTOM) continue;
              if (dv.kind === D.V.CONCRETE && dv.value == null) continue;
              if (dv.kind === D.V.OBJECT && dv.objId) {
                const enumVal = propLookupForVariant(ctx, state, dv, { propName: 'enumerable' }, loc);
                if (D.truthiness(enumVal) !== false) mayBeEnum = true;
              } else {
                mayBeEnum = true;
              }
            }
          }
        }
        if (!mayBeEnum) continue;
      }
      if (keysOnly) {
        entries.push(isSym ? { key: k, isSymbol: true, value: null } : { key: k, value: null });
        continue;
      }
      let readVal = null;
      for (let gi = 0; gi < getChain.traps.length; gi++) {
        const tr = getChain.traps[gi];
        const r = await invokeCalleeValue(ctx, state, getInstr, tr.trap, tr.handler, [tr.target, kVal, objVal], loc);
        state = r.state;
        if (r.value && r.value.kind !== D.V.BOTTOM) {
          readVal = readVal ? D.join(readVal, r.value, ctx.typeDB) : r.value;
        }
      }
      for (let ti = 0; ti < getChain.targets.length; ti++) {
        const pt = getChain.targets[ti];
        const getters = accessorClosures(state, pt, 'get', k, isSym ? 'symbol' : 'field');
        if (getters.length > 0) {
          for (const g of getters) {
            const ar = await invokeAccessor(ctx, state, g, objVal, [], loc);
            state = ar.state;
            const av = ar.value || D.concrete(undefined, undefined, loc);
            if (av.kind !== D.V.BOTTOM) readVal = readVal ? D.join(readVal, av, ctx.typeDB) : av;
          }
        } else {
          const pv = propLookupForVariant(ctx, state, pt, isSym ? { propName: k, propKind: 'symbol' } : { propName: k }, loc);
          if (pv && pv.kind !== D.V.BOTTOM) {
            readVal = readVal ? D.join(readVal, pv, ctx.typeDB) : pv;
          }
        }
      }
      entries.push(isSym
        ? { key: k, isSymbol: true, value: readVal || D.concrete(undefined, undefined, loc) }
        : { key: k, value: readVal || D.concrete(undefined, undefined, loc) });
    }
    return attachViaToOwnEntriesResult(objVal, { state, entries, opaqueSources, computedWrite });
  }

  async function applyObjectSpreadIntoFields(ctx, state, fields, meta, srcVal, metaOut, loc, symbolsOut) {
    const unwrapped = unwrapPromiseValue(srcVal);
    const variants = D.disjunctVariants(unwrapped);
    const weak = variants.length > 1;
    for (const sv of variants) {
      if (!sv || sv.kind === D.V.BOTTOM) continue;
      if (sv.kind === D.V.OBJECT) {
        const srcCell = D.overlayGet(state.heap, sv.objId);
        if (srcCell) {
          // Enumerable own properties (string + Symbol per ECMA-262 CopyDataProperties);
          // accessors & Proxy traps are READ and land in the copy as plain data properties.
          const own = await enumerableOwnEntries(ctx, state, sv, srcCell, loc, { includeSymbols: !!symbolsOut });
          state = own.state;
          for (const ent of own.entries) {
            const k = ent.key;
            if (ent.isSymbol && symbolsOut) {
              symbolsOut[k] = (weak && symbolsOut[k] !== undefined) ? D.join(symbolsOut[k], ent.value) : ent.value;
              metaOut.hasSymbols = true;
            } else if (!ent.isSymbol) {
              fields[k] = (weak && fields[k] !== undefined) ? D.join(fields[k], ent.value) : ent.value;
            }
          }
          const opaqueList = Array.isArray(own.opaqueSources) && own.opaqueSources.length > 0
            ? own.opaqueSources
            : (D.cellMeta(srcCell, 'opaqueSource')
                ? [{ value: D.cellMeta(srcCell, 'opaqueSource'), omit: D.cellMeta(srcCell, 'restOmit') }]
                : []);
          for (const os of opaqueList) {
            mergeOpaqueSourceIntoFields(ctx, state, fields, meta, os.value, loc, os.omit);
          }
          const srcCw = own.computedWrite || D.cellMeta(srcCell, 'computedWrite');
          if (srcCw) {
            for (const k in fields) {
              fields[k] = D.join(fields[k], srcCw);
            }
            meta.computedWrite = meta.computedWrite ? D.join(meta.computedWrite, srcCw) : srcCw;
          }
          const srcCwKey = D.cellMeta(srcCell, 'computedWriteKey');
          if (srcCwKey) {
            meta.computedWriteKey = meta.computedWriteKey ? D.join(meta.computedWriteKey, srcCwKey) : srcCwKey;
          }
        }
        if (sv.labels && sv.labels.size > 0) {
          metaOut.labels = mergeLabelSets(metaOut.labels, sv.labels);
        }
        if (sv.assumptionIds) {
          for (const id of sv.assumptionIds) metaOut.ids.push(id);
        }
      } else if (sv.kind === D.V.OPAQUE || sv.kind === D.V.TOP) {
        mergeOpaqueSourceIntoFields(ctx, state, fields, meta, sv, loc);
        if (sv.labels && sv.labels.size > 0) {
          metaOut.labels = mergeLabelSets(metaOut.labels, sv.labels);
        }
        if (sv.assumptionIds) {
          for (const id of sv.assumptionIds) metaOut.ids.push(id);
        }
      }
    }
    return state;
  }

  function collectWebPairEntries(ctx, state, val, loc) {
    if (!val) return null;
    let kind = null;
    let cell = null;
    if (val.kind === D.V.OBJECT && val.objId) {
      cell = D.overlayGet(state.heap, val.objId);
      if (cell && (cell.kind === 'URLSearchParams' || cell.kind === 'FormData' || cell.kind === 'Headers')) {
        kind = cell.kind;
      }
    } else if (val.kind === D.V.OPAQUE &&
        (val.typeName === 'URLSearchParams' || val.typeName === 'FormData' || val.typeName === 'Headers')) {
      kind = val.typeName;
    }
    if (!kind) return null;
    const fallbackLabel = kind === 'URLSearchParams' ? 'url'
      : (kind === 'FormData' ? 'postMessage' : 'network');
    const entries = [];
    let hasTainted = !cell || !!D.cellMeta(cell, 'tainted');
    if (cell) {
      if (cell.entries) {
        for (const k in cell.entries) {
          entries.push({ key: D.concrete(k, 'string', loc), val: cell.entries[k] });
        }
      }
      const anyVal = D.cellMeta(cell, 'any');
      const keysVal = D.cellMeta(cell, 'keys');
      if (anyVal || keysVal) {
        entries.push({
          key: keysVal || D.opaque([], 'String', loc),
          val: anyVal || D.opaque([], 'String', loc),
        });
      }
    }
    const chainIds = val.assumptionIds ? val.assumptionIds.slice() : [];
    const taintedLabels = mergeLabelSets(val.labels, D.freezeSet([fallbackLabel]));
    if (hasTainted && kind === 'URLSearchParams') {
      const a = ctx.assumptions.raise(
        sourceLabelToReason('url'),
        'iterating URLSearchParams yields attacker-controlled query entries',
        loc,
        { chain: chainIds.length > 0 ? chainIds : undefined }
      );
      chainIds.push(a.id);
      recordSourceDelivery(ctx, 'url', 'location-search', a.id);
    }
    return { kind, entries, hasTainted, fallbackLabel, chainIds, taintedLabels };
  }

  function applyAlloc(ctx, state, instr) {
    const loc = instrLoc(ctx, instr);
    const allocTag = instr.kind === 'ClosureCell' ? 'cc' : (instr.kind === 'Class' ? 'cls' : 'a');
    const objId = siteObjId(ctx, state, instr, allocTag);
    const fields = Object.create(null);
    const meta = Object.create(null);
    const getters = Object.create(null);
    const setters = Object.create(null);
    const symbols = Object.create(null);
    const symbolGetters = Object.create(null);
    const symbolSetters = Object.create(null);
    let hasMeta = false, hasGetters = false, hasSetters = false;
    let hasSymbols = false, hasSymbolGetters = false, hasSymbolSetters = false;
    const allocMeta = { labels: D.EMPTY_LABELS, ids: [], proto: undefined, nullProto: false };

    const setFieldOrAccessor = (key, valVal, accessorKind, weak) => {
      if (accessorKind === 'get') {
        getters[key] = (weak && getters[key] !== undefined) ? D.join(getters[key], valVal) : valVal;
        hasGetters = true;
        if (!weak) delete fields[key];
      } else if (accessorKind === 'set') {
        setters[key] = (weak && setters[key] !== undefined) ? D.join(setters[key], valVal) : valVal;
        hasSetters = true;
        if (!weak) delete fields[key];
      } else {
        fields[key] = (weak && fields[key] !== undefined) ? D.join(fields[key], valVal) : valVal;
        if (!weak) { delete getters[key]; delete setters[key]; }
      }
    };

    const setSymbolOrAccessor = (symName, valVal, accessorKind, weak) => {
      const isWeak = !!weak || symName === 'any';
      if (accessorKind === 'get') {
        symbolGetters[symName] = (isWeak && symbolGetters[symName] !== undefined) ? D.join(symbolGetters[symName], valVal) : valVal;
        hasSymbolGetters = true;
        if (!isWeak) delete symbols[symName];
      } else if (accessorKind === 'set') {
        symbolSetters[symName] = (isWeak && symbolSetters[symName] !== undefined) ? D.join(symbolSetters[symName], valVal) : valVal;
        hasSymbolSetters = true;
        if (!isWeak) delete symbols[symName];
      } else {
        symbols[symName] = (isWeak && symbols[symName] !== undefined) ? D.join(symbols[symName], valVal) : valVal;
        hasSymbols = true;
        if (!isWeak) { delete symbolGetters[symName]; delete symbolSetters[symName]; }
      }
    };

    const applyNonSpreadObjEntry = (entry) => {
      if (entry.kind === 'prop') {
        const vv = D.getReg(state, entry.valReg);
        markEscapedArgsValue(ctx, vv);
        if (!entry.accessorKind && entry.key === '__proto__' && entry.isProtoSetter !== false) {
          const pv = unwrapPromiseValue(vv);
          const pSet = new Set();
          let pUnknown = false;
          let anyProto = false;
          for (const v of D.disjunctVariants(pv)) {
            if (v && v.kind === D.V.CONCRETE && v.value === null) {
              pSet.add(null);
              anyProto = true;
            } else if (v && v.kind === D.V.OBJECT && v.objId) {
              pSet.add(v.objId);
              anyProto = true;
            } else if (v && v.kind !== D.V.BOTTOM &&
                !(v.kind === D.V.CONCRETE && (v.value === undefined || typeof v.value !== 'object'))) {
              pUnknown = true;
            }
          }
          if (anyProto) {
            allocMeta.protoSet = pSet;
            allocMeta.protoUnknown = pUnknown;
          } else if (pUnknown) {
            allocMeta.protoUnknown = true;
          }
          // Per ECMA-262 Annex B.3.1, `{ __proto__: primitive }` is a no-op
          // and never creates an own `'__proto__'` property.
          return;
        }
        setFieldOrAccessor(entry.key, vv, entry.accessorKind || null, false);
      } else if (entry.kind === 'computed') {
        const keyVal = D.getReg(state, entry.keyReg);
        const valVal = D.getReg(state, entry.valReg);
        markEscapedArgsValue(ctx, valVal);
        if (keyVal && keyVal.kind === D.V.CONCRETE) {
          setFieldOrAccessor(String(keyVal.value), valVal, entry.accessorKind || null, false);
        } else if (keyVal && keyVal.kind === D.V.OPAQUE && keyVal.typeName === 'Symbol') {
          setSymbolOrAccessor(keyVal.symbolName || 'any', valVal, entry.accessorKind || null, !!keyVal.symIsSummary);
        } else if (keyVal && keyVal.kind === D.V.ONE_OF && Array.isArray(keyVal.values)) {
          for (let ki = 0; ki < keyVal.values.length; ki++) {
            setFieldOrAccessor(String(keyVal.values[ki]), valVal, entry.accessorKind || null, true);
          }
        } else {
          meta.computedWrite = meta.computedWrite ? D.join(meta.computedWrite, valVal) : valVal;
          if (keyVal && keyVal.kind !== D.V.BOTTOM) {
            meta.computedWriteKey = meta.computedWriteKey ? D.join(meta.computedWriteKey, keyVal) : keyVal;
          }
          hasMeta = true;
        }
      }
    };

    if (instr.meta) {
      for (const [k, reg] of instr.meta) {
        const mv = D.getReg(state, reg);
        markEscapedObjIds(ctx, mv);
        meta[k] = mv;
        hasMeta = true;
      }
    }

    const hasEntrySpread = !!(instr.entries && instr.kind === 'Object' &&
      instr.entries.some(e => e && e.kind === 'spread'));
    const hasAsyncSpread = !!(
      hasEntrySpread ||
      (instr.kind === 'Object' && ((instr.spreads && instr.spreads.length > 0) || instr.restSource)) ||
      (instr.kind === 'Array' && ((instr.spreads && instr.spreads.length > 0) || instr.restSource))
    );

    const applyStaticFieldsAndComputed = () => {
      if (instr.fields) {
        for (const [key, reg] of instr.fields) {
          const fv = D.getReg(state, reg);
          markEscapedObjIds(ctx, fv);
          fields[key] = fv;
        }
      }
      if (instr.getters) {
        for (const [key, reg] of instr.getters) {
          const gv = D.getReg(state, reg);
          markEscapedObjIds(ctx, gv);
          getters[key] = gv;
          hasGetters = true;
        }
      }
      if (instr.setters) {
        for (const [key, reg] of instr.setters) {
          const sv = D.getReg(state, reg);
          markEscapedObjIds(ctx, sv);
          setters[key] = sv;
          hasSetters = true;
        }
      }
    };

    const applyComputedFallback = () => {
      if (instr.computed && instr.kind === 'Object') {
        for (let ci = 0; ci < instr.computed.length; ci++) {
          const pair = instr.computed[ci];
          const keyVal = D.getReg(state, pair.keyReg);
          const valVal = D.getReg(state, pair.valReg);
          if (keyVal && keyVal.kind === D.V.CONCRETE) {
            setFieldOrAccessor(String(keyVal.value), valVal, pair.accessorKind || null, false);
          } else if (keyVal && keyVal.kind === D.V.OPAQUE && keyVal.typeName === 'Symbol') {
            setSymbolOrAccessor(keyVal.symbolName || 'any', valVal, pair.accessorKind || null, !!keyVal.symIsSummary);
          } else {
            meta.computedWrite = meta.computedWrite ? D.join(meta.computedWrite, valVal) : valVal;
            if (keyVal && keyVal.kind !== D.V.BOTTOM) {
              meta.computedWriteKey = meta.computedWriteKey ? D.join(meta.computedWriteKey, keyVal) : keyVal;
            }
            hasMeta = true;
          }
        }
      }
    };

    if (hasAsyncSpread) {
      return (async () => {
        if (instr.entries && instr.kind === 'Object') {
          for (const entry of instr.entries) {
            if (entry.kind === 'spread') {
              state = await applyObjectSpreadIntoFields(ctx, state, fields, meta, D.getReg(state, entry.reg), allocMeta, loc, symbols);
              if (allocMeta.hasSymbols) hasSymbols = true;
              if (meta.opaqueSource || meta.any || meta.computedWrite || meta.computedWriteKey || meta.restOmit) hasMeta = true;
            } else {
              applyNonSpreadObjEntry(entry);
            }
          }
        } else {
          applyStaticFieldsAndComputed();
          if (instr.spreads && instr.kind === 'Object') {
            const staticFields = Object.create(null);
            for (const k in fields) staticFields[k] = fields[k];
            for (const k in fields) delete fields[k];
            for (const srcReg of instr.spreads) {
              state = await applyObjectSpreadIntoFields(ctx, state, fields, meta, D.getReg(state, srcReg), allocMeta, loc, symbols);
            }
            if (allocMeta.hasSymbols) hasSymbols = true;
            if (meta.opaqueSource || meta.any || meta.computedWrite || meta.computedWriteKey || meta.restOmit) hasMeta = true;
            for (const k in staticFields) {
              fields[k] = fields[k] !== undefined ? D.join(fields[k], staticFields[k]) : staticFields[k];
            }
          }
          applyComputedFallback();
        }
        return await finishAllocWithRestAndArraySpreadAsync();
      })();
    }

    if (instr.entries && instr.kind === 'Object') {
      for (const entry of instr.entries) {
        applyNonSpreadObjEntry(entry);
      }
    } else {
      applyStaticFieldsAndComputed();
      applyComputedFallback();
    }
    return finishAllocCell();

    async function finishAllocWithRestAndArraySpreadAsync() {

    // Object rest destructuring: copy all own fields from the
    // source that are NOT in the restOmit set, and preserve any
    // opaque/JSON-decoded source (excluding omitted keys).
    if (instr.restSource && instr.kind === 'Object') {
      const src = unwrapPromiseValue(D.getReg(state, instr.restSource));
      const omit = new Set(instr.restOmit || []);
      const variants = D.disjunctVariants(src);
      const weak = variants.length > 1;
      let hasOpaqueRest = false;
      for (const sv of variants) {
        if (sv && sv.kind === D.V.OBJECT) {
          const srcCell = D.overlayGet(state.heap, sv.objId);
          if (srcCell) {
            const own = await enumerableOwnEntries(ctx, state, sv, srcCell, loc, { includeSymbols: true });
            state = own.state;
            for (const ent of own.entries) {
              if (ent.isSymbol) {
                symbols[ent.key] = (weak && symbols[ent.key] !== undefined) ? D.join(symbols[ent.key], ent.value) : ent.value;
                hasSymbols = true;
                continue;
              }
              if (omit.has(ent.key)) continue;
              fields[ent.key] = (weak && fields[ent.key] !== undefined) ? D.join(fields[ent.key], ent.value) : ent.value;
            }
            const opaqueList = Array.isArray(own.opaqueSources) && own.opaqueSources.length > 0
              ? own.opaqueSources
              : (D.cellMeta(srcCell, 'opaqueSource')
                  ? [{ value: D.cellMeta(srcCell, 'opaqueSource'), omit: D.cellMeta(srcCell, 'restOmit') }]
                  : []);
            for (const os of opaqueList) {
              hasOpaqueRest = true;
              mergeOpaqueSourceIntoFields(ctx, state, fields, meta, os.value, loc);
              hasMeta = true;
              const prevOmit = os.omit;
              if (prevOmit && prevOmit.kind === D.V.CONCRETE && typeof prevOmit.value === 'string') {
                for (const ok of prevOmit.value.split('\0')) {
                  if (ok) omit.add(ok);
                }
              }
            }
            const srcCw = own.computedWrite || D.cellMeta(srcCell, 'computedWrite');
            if (srcCw) {
              hasOpaqueRest = true;
              meta.computedWrite = meta.computedWrite ? D.join(meta.computedWrite, srcCw) : srcCw;
              hasMeta = true;
            }
            const srcCwKey = D.cellMeta(srcCell, 'computedWriteKey');
            if (srcCwKey) {
              hasOpaqueRest = true;
              meta.computedWriteKey = meta.computedWriteKey ? D.join(meta.computedWriteKey, srcCwKey) : srcCwKey;
              hasMeta = true;
            }
          }
        } else if (sv && (sv.kind === D.V.OPAQUE || sv.kind === D.V.TOP)) {
          hasOpaqueRest = true;
          mergeOpaqueSourceIntoFields(ctx, state, fields, meta, sv, loc);
          hasMeta = true;
        }
        if (sv && sv.labels && sv.labels.size > 0) {
          allocMeta.labels = mergeLabelSets(allocMeta.labels, sv.labels);
        }
        if (sv && sv.assumptionIds) {
          for (const id of sv.assumptionIds) allocMeta.ids.push(id);
        }
      }
      if (hasOpaqueRest && omit.size > 0) {
        meta.restOmit = D.concrete('\0' + Array.from(omit).join('\0') + '\0', 'string', loc);
        hasMeta = true;
      }
    }

    // Array rest destructuring: copy src[restSliceFrom..length]
    // into the new array with indices starting at 0, preserving
    // `meta.any` and widened length when the source is dynamic or multi-variant.
    if (instr.restSource && instr.kind === 'Array' && instr.restSliceFrom != null) {
      const src = unwrapPromiseValue(D.getReg(state, instr.restSource));
      const variants = D.disjunctVariants(src);
      let outIdx = 0;
      let sawObject = false;
      let restExact = variants.length === 1;
      let restAny = null;
      for (const sv of variants) {
        if (sv && sv.kind === D.V.OBJECT) {
          sawObject = true;
          const srcCell = D.overlayGet(state.heap, sv.objId);
          if (srcCell && srcCell.fields) {
            let srcLen = 0;
            const lenVal = srcCell.fields.length;
            const hasExactLen = !!(lenVal && lenVal.kind === D.V.CONCRETE && typeof lenVal.value === 'number' &&
              Number.isInteger(lenVal.value) && lenVal.value >= 0);
            if (hasExactLen) {
              srcLen = lenVal.value;
            } else {
              restExact = false;
              const hi = highestNumericKey(srcCell.fields);
              if (hi !== null) srcLen = hi + 1;
            }
            const srcAny = D.cellMeta(srcCell, 'any');
            const srcWidened = !!D.cellMeta(srcCell, 'widened');
            if (srcAny || srcWidened || (srcCell.maybeAbsentFields && srcCell.maybeAbsentFields.size > 0)) {
              restExact = false;
            }
            let curIdx = 0;
            for (let j = instr.restSliceFrom; j < srcLen; j++) {
              const e = srcCell.fields[String(j)];
              if (e) {
                fields[String(curIdx)] = fields[String(curIdx)] !== undefined
                  ? D.join(fields[String(curIdx)], e)
                  : e;
                restAny = restAny ? D.join(restAny, e) : e;
              }
              curIdx++;
            }
            if (srcAny) {
              restAny = restAny ? D.join(restAny, srcAny) : srcAny;
            }
            if (srcWidened || !hasExactLen) {
              for (const k in srcCell.fields) {
                if (k === 'length') continue;
                const fv = srcCell.fields[k];
                if (fv) restAny = restAny ? D.join(restAny, fv) : fv;
              }
            }
            if (curIdx > outIdx) outIdx = curIdx;
          } else {
            restExact = false;
          }
        } else if (sv && (sv.kind === D.V.OPAQUE || sv.kind === D.V.TOP)) {
          if (isLiveEmptyDomCollection(state, sv)) {
            sawObject = true;
            continue;
          }
          restExact = false;
          const elemType = iteratedElementTypeForValue(ctx, sv);
          let elemVal = D.opaque(sv.assumptionIds || [], elemType, loc, sv.labels);
          if ((sv.typeName === 'NodeList' || sv.typeName === 'HTMLCollection') &&
              typeof sv.domCell === 'string' && sv.domCell.startsWith('celchild:')) {
            elemVal = D.withDomCell(elemVal, sv.domCell.replace(/\.(?:childNodes|children)$/, ''));
            if (sv.domHtml) elemVal = Object.freeze(Object.assign({}, elemVal, { domHtml: sv.domHtml }));
          } else if ((sv.typeName === 'NodeList' || sv.typeName === 'HTMLCollection') && sv.domMainDoc === true) {
            elemVal = Object.freeze(Object.assign({}, elemVal, { domMainDoc: true }));
          }
          fields['0'] = fields['0'] !== undefined ? D.join(fields['0'], elemVal) : elemVal;
          restAny = restAny ? D.join(restAny, elemVal) : elemVal;
          if (outIdx < 1) outIdx = 1;
          if (sv.labels && sv.labels.size > 0) {
            allocMeta.labels = mergeLabelSets(allocMeta.labels, sv.labels);
          }
        } else if (sv && sv.kind !== D.V.BOTTOM) {
          restExact = false;
        }
      }
      if (!restExact) {
        fields.length = D.interval(0, Infinity, loc, undefined, true);
        meta.widened = D.concrete(true, 'boolean', loc);
        if (restAny) {
          if (fields['0'] === undefined) fields['0'] = restAny;
          meta.any = meta.any ? D.join(meta.any, restAny) : restAny;
        }
        hasMeta = true;
      } else if (sawObject || outIdx > 0) {
        fields.length = D.concrete(outIdx, 'number', loc);
      }
    }

    // Array spread: rebuild the element sequence in source-position
    // order so static elements after a spread (`[...["x", "y"], h]`)
    // shift cleanly to their runtime indices instead of being
    // overwritten by the spread's elements.
    if (instr.spreads && instr.kind === 'Array') {
      const spreadByPos = new Map();
      for (const sp of instr.spreads) spreadByPos.set(sp.position, sp.reg);
      let nominalLen = 0;
      if (fields.length && fields.length.kind === D.V.CONCRETE && typeof fields.length.value === 'number') {
        nominalLen = fields.length.value;
      } else {
        const hi = highestNumericKey(fields);
        if (hi !== null) nominalLen = hi + 1;
        for (const sp of instr.spreads) {
          if (sp.position + 1 > nominalLen) nominalLen = sp.position + 1;
        }
      }
      const rebuilt = Object.create(null);
      let outIdx = 0;
      let spreadExact = true;
      for (let pos = 0; pos < nominalLen; pos++) {
        if (!spreadByPos.has(pos)) {
          const existing = fields[String(pos)];
          if (existing !== undefined) rebuilt[String(outIdx)] = existing;
          outIdx++;
          continue;
        }
        const srcVal = unwrapPromiseValue(D.getReg(state, spreadByPos.get(pos)));
        const srcVariants = D.disjunctVariants(srcVal);
        const spStart = outIdx;
        const singleVia = (srcVariants.length === 1 && srcVariants[0] && srcVariants[0]._via && srcVariants[0]._via.length > 0)
          ? srcVariants[0]._via : null;
        const webSingle = srcVariants.length === 1 ? collectWebPairEntries(ctx, state, srcVariants[0], loc) : null;
        if (webSingle) {
          for (let k = 0; k < webSingle.entries.length; k++) {
            const pair = allocArrayFromValues(
              ctx, state, instr, 'ws' + k, [webSingle.entries[k].key, webSingle.entries[k].val], 2, loc
            );
            state = pair.state;
            rebuilt[String(outIdx)] = pair.ref;
            outIdx++;
          }
          if (webSingle.hasTainted) {
            spreadExact = false;
            const tv = D.opaque(webSingle.chainIds, 'String', loc, webSingle.taintedLabels);
            const pair = allocArrayFromValues(ctx, state, instr, 'wst', [tv, tv], 2, loc);
            state = pair.state;
            rebuilt[String(outIdx)] = pair.ref;
            outIdx++;
          }
          const wc = (srcVariants[0] && srcVariants[0].kind === D.V.OBJECT && srcVariants[0].objId)
            ? D.overlayGet(state.heap, srcVariants[0].objId) : null;
          if (wc && ((wc.maybeAbsentEntries && wc.maybeAbsentEntries.size > 0) || D.cellMeta(wc, 'any'))) {
            spreadExact = false;
          }
        } else if (srcVariants.length === 1 && srcVariants[0].kind === D.V.CONCRETE && typeof srcVariants[0].value === 'string') {
          const sv = srcVariants[0];
          for (const chStr of Array.from(sv.value)) {
            let ch = D.concrete(chStr, 'string', loc, sv.labels);
            if (sv.assumptionIds && sv.assumptionIds.length > 0) ch = D.withAssumptionIds(ch, sv.assumptionIds);
            rebuilt[String(outIdx)] = ch;
            outIdx++;
          }
        } else if (srcVariants.length === 1 && srcVariants[0].kind === D.V.OBJECT) {
          const srcCell = D.overlayGet(state.heap, srcVariants[0].objId);
          if (srcCell && (srcCell.kind === 'Set' || srcCell.kind === 'Generator' || srcCell.kind === 'Iterator')) {
            state = raiseGeneratorThrow(state, srcCell);
            const se = collectSetElements(srcCell);
            if (!se.exact) spreadExact = false;
            for (let k = 0; k < se.items.length; k++) {
              rebuilt[String(outIdx)] = se.items[k];
              outIdx++;
            }
          } else if (srcCell && srcCell.kind === 'Map') {
            const me = collectMapEntries(srcCell, loc);
            if (me.hasDynamic || (srcCell.maybeAbsentEntries && srcCell.maybeAbsentEntries.size > 0)) {
              spreadExact = false;
            }
            for (let k = 0; k < me.entries.length; k++) {
              const pair = allocArrayFromValues(
                ctx, state, instr, 'ms' + k, [me.entries[k].key, me.entries[k].val], 2, loc
              );
              state = pair.state;
              rebuilt[String(outIdx)] = pair.ref;
              outIdx++;
            }
          } else if (srcCell && (srcCell.fields || srcCell.kind === 'Proxy')) {
            const customIt = (srcCell.kind === 'Proxy' ||
                (srcCell.kind !== 'Array' && srcCell.kind !== 'Arguments' && srcVariants[0].typeName !== 'Array'))
              ? await materializeCustomIterable(ctx, state, instr, srcVariants[0], false, loc)
              : null;
            if (customIt) {
              state = customIt.state;
              if (!customIt.exact) spreadExact = false;
              for (let k = 0; k < customIt.items.length; k++) {
                rebuilt[String(outIdx)] = customIt.items[k];
                outIdx++;
              }
            } else {
              let sLen = 0;
              const lenVal = srcCell.fields.length;
              const hasExactLen = !!(lenVal && lenVal.kind === D.V.CONCRETE && typeof lenVal.value === 'number' &&
                Number.isInteger(lenVal.value) && lenVal.value >= 0);
              if (hasExactLen) {
                sLen = lenVal.value;
              } else {
                spreadExact = false;
                const hi = highestNumericKey(srcCell.fields);
                if (hi !== null) sLen = hi + 1;
              }
              if (D.cellMeta(srcCell, 'widened') || D.cellMeta(srcCell, 'any') ||
                  (srcCell.maybeAbsentFields && srcCell.maybeAbsentFields.size > 0)) {
                spreadExact = false;
              }
              for (let k = 0; k < sLen; k++) {
                const e = srcCell.fields[String(k)];
                if (e !== undefined) rebuilt[String(outIdx)] = e;
                outIdx++;
              }
              const srcAny = D.cellMeta(srcCell, 'any');
              if (srcAny) {
                const taggedAny = singleVia ? D.attachViaIfFlowCarrier(srcAny, singleVia) : srcAny;
                meta.any = meta.any ? D.join(meta.any, taggedAny) : taggedAny;
                hasMeta = true;
              }
            }
          } else {
            spreadExact = false;
          }
        } else if (srcVariants.length === 1 && isLiveEmptyDomCollection(state, srcVariants[0])) {
          // Empty DOM collection spread appends 0 items while preserving exact length.
        } else {
          // Multi-variant Disjunct or Opaque/Top spread source: join
          // all reachable elements / labels so taint is never dropped.
          spreadExact = false;
          let joinedElem = null;
          let mvIdx = 0;
          for (const sv of srcVariants) {
            const svVia = (sv && sv._via && sv._via.length > 0) ? sv._via : null;
            const addMv = (el) => {
              if (!el) return;
              const tagged = svVia ? D.attachViaIfFlowCarrier(el, svVia) : el;
              joinedElem = joinedElem ? D.join(joinedElem, tagged) : tagged;
            };
            const wv = collectWebPairEntries(ctx, state, sv, loc);
            if (wv) {
              let jk = null;
              let jv = null;
              for (const ent of wv.entries) {
                jk = jk ? D.join(jk, ent.key) : ent.key;
                jv = jv ? D.join(jv, ent.val) : ent.val;
              }
              if (wv.hasTainted) {
                const tv = D.opaque(wv.chainIds, 'String', loc, wv.taintedLabels);
                jk = jk ? D.join(jk, tv) : tv;
                jv = jv ? D.join(jv, tv) : tv;
              }
              if (jv) {
                const pair = allocArrayFromValues(ctx, state, instr, 'wsm' + (mvIdx++), [jk || jv, jv], 2, loc);
                state = pair.state;
                addMv(pair.ref);
              }
            } else if (sv.kind === D.V.OBJECT) {
              const srcCell = D.overlayGet(state.heap, sv.objId);
              if (srcCell && (srcCell.kind === 'Set' || srcCell.kind === 'Generator' || srcCell.kind === 'Iterator')) {
                state = raiseGeneratorThrow(state, srcCell);
                const se = collectSetElements(srcCell);
                if (se.joined) addMv(se.joined);
              } else if (srcCell && srcCell.kind === 'Map') {
                const me = collectMapEntries(srcCell, loc);
                if (me.joinedVals) {
                  const pair = allocArrayFromValues(
                    ctx, state, instr, 'msm' + (mvIdx++),
                    [me.joinedKeys || D.opaque([], null, loc), me.joinedVals], 2, loc
                  );
                  state = pair.state;
                  addMv(pair.ref);
                }
              } else if (srcCell) {
                const customIt = (srcCell.kind === 'Proxy' ||
                    (srcCell.kind !== 'Array' && srcCell.kind !== 'Arguments' && sv.typeName !== 'Array'))
                  ? await materializeCustomIterable(ctx, state, instr, sv, false, loc)
                  : null;
                if (customIt) {
                  state = customIt.state;
                  for (let ck = 0; ck < customIt.items.length; ck++) {
                    addMv(customIt.items[ck]);
                  }
                } else {
                  if (srcCell.fields) {
                    for (const k in srcCell.fields) {
                      if (k === 'length') continue;
                      const e = srcCell.fields[k];
                      if (e) addMv(e);
                    }
                  }
                  const anyE = D.cellMeta(srcCell, 'any');
                  if (anyE) addMv(anyE);
                }
              }
            } else if (sv.kind === D.V.OPAQUE || sv.kind === D.V.TOP) {
              if (isLiveEmptyDomCollection(state, sv)) continue;
              const elemType = iteratedElementTypeForValue(ctx, sv);
              let e = D.opaque(sv.assumptionIds || [], elemType, loc, sv.labels);
              if ((sv.typeName === 'NodeList' || sv.typeName === 'HTMLCollection') &&
                  typeof sv.domCell === 'string' && sv.domCell.startsWith('celchild:')) {
                e = D.withDomCell(e, sv.domCell.replace(/\.(?:childNodes|children)$/, ''));
                if (sv.domHtml) e = Object.freeze(Object.assign({}, e, { domHtml: sv.domHtml }));
              } else if ((sv.typeName === 'NodeList' || sv.typeName === 'HTMLCollection') && sv.domMainDoc === true) {
                e = Object.freeze(Object.assign({}, e, { domMainDoc: true }));
              }
              addMv(e);
            } else if (sv.kind === D.V.CONCRETE && typeof sv.value === 'string') {
              for (const chStr of Array.from(sv.value)) {
                const ch = D.concrete(chStr, 'string', loc, sv.labels);
                addMv(ch);
              }
            }
          }
          if (joinedElem) {
            rebuilt[String(outIdx)] = joinedElem;
            outIdx++;
            meta.any = meta.any ? D.join(meta.any, joinedElem) : joinedElem;
            hasMeta = true;
          }
        }
        if (singleVia) {
          for (let ri = spStart; ri < outIdx; ri++) {
            const rk = String(ri);
            if (hasOwn(rebuilt, rk) && rebuilt[rk]) {
              rebuilt[rk] = D.attachViaIfFlowCarrier(rebuilt[rk], singleVia);
            }
          }
        }
      }
      for (const k in fields) delete fields[k];
      for (const k in rebuilt) fields[k] = rebuilt[k];
      if (spreadExact) {
        fields.length = D.withFormula(D.concrete(outIdx, 'number', loc), SMT.mkConst(outIdx));
      } else {
        fields.length = D.interval(0, Infinity, loc, undefined, true);
        meta.widened = D.concrete(true, 'boolean', loc);
        let anyElem = meta.any || null;
        for (const k in rebuilt) anyElem = anyElem ? D.join(anyElem, rebuilt[k]) : rebuilt[k];
        if (anyElem) meta.any = anyElem;
        hasMeta = true;
      }
    }
    return finishAllocCell();
    }

    function finishAllocCell() {
    // For class objects (kind='Class'), the typeName is the class
    // name so instances created via `new ClassName(...)` can
    // resolve their method lookups through the TypeDB (when the
    // consumer provides one) and so applyNew can surface the
    // class name on the allocated instance.
    if (instr.templateRaw && Array.isArray(instr.templateRaw) && instr.kind === 'Array') {
      const rawVals = instr.templateRaw.map(s => D.withFormula(D.concrete(s, 'string', loc), SMT.mkConst(s)));
      const rawArr = allocArrayFromValues(ctx, state, instr, 'traw', rawVals, rawVals.length, loc);
      state = rawArr.state;
      fields.raw = rawArr.ref;
    }
    const cellTypeName = instr.kind === 'Class'
      ? (instr.className || null)
      : (instr.kind === 'Array' ? 'Array' : null);
    if (instr.kind === 'Array' && !meta.any && fields.length &&
        fields.length.kind === D.V.CONCRETE && typeof fields.length.value === 'number' &&
        Number.isInteger(fields.length.value) && fields.length.value > 0) {
      for (let ai = 0; ai < fields.length.value; ai++) {
        if (fields[String(ai)] === undefined) {
          meta.hasHoles = D.concrete(true, 'boolean', loc);
          hasMeta = true;
          break;
        }
      }
    }
    const cellObj = {
      kind: instr.kind || 'object',
      fields: Object.freeze(fields),
      typeName: cellTypeName,
      origin: loc,
    };
    if (cellObj.kind === 'Proxy' && ctx) ctx.tamper.hasProxy = true;
    if (!meta.opaqueSource && !meta.hasHoles) {
      if (cellObj.kind === 'Array') {
        if (fields.length && fields.length.kind === D.V.CONCRETE &&
            typeof fields.length.value === 'number' && Number.isInteger(fields.length.value) &&
            fields.length.value >= 0) {
          cellObj.denseUpToLength = true;
        }
      } else if (cellObj.kind === 'Object' || cellObj.kind === 'object') {
        if (!(hasGetters && hasOwn(getters, 'length'))) {
          if (!hasOwn(fields, 'length')) {
            cellObj.denseUpToLength = true;
          } else if (fields.length && fields.length.kind === D.V.CONCRETE &&
              typeof fields.length.value === 'number' && Number.isInteger(fields.length.value) &&
              fields.length.value >= 0 && fields.length.value <= 64) {
            let allOwn = true;
            for (let li = 0; li < fields.length.value; li++) {
              if (!hasOwn(fields, String(li))) { allOwn = false; break; }
            }
            if (allOwn) cellObj.denseUpToLength = true;
          }
        }
      }
    }
    if (hasMeta && Object.keys(meta).length > 0) cellObj.meta = Object.freeze(meta);
    if (hasGetters && Object.keys(getters).length > 0) {
      cellObj.getters = Object.freeze(getters);
      for (const gk in getters) noteAccessorClosures(ctx, getters[gk], gk, 'field');
    }
    if (hasSetters && Object.keys(setters).length > 0) {
      cellObj.setters = Object.freeze(setters);
      for (const sk in setters) noteAccessorClosures(ctx, setters[sk], sk, 'field');
    }
    if (hasSymbols && Object.keys(symbols).length > 0) cellObj.symbols = Object.freeze(symbols);
    if (hasSymbolGetters && Object.keys(symbolGetters).length > 0) {
      cellObj.symbolGetters = Object.freeze(symbolGetters);
      for (const gk in symbolGetters) noteAccessorClosures(ctx, symbolGetters[gk], gk, 'symbol');
    }
    if (hasSymbolSetters && Object.keys(symbolSetters).length > 0) {
      cellObj.symbolSetters = Object.freeze(symbolSetters);
      for (const sk in symbolSetters) noteAccessorClosures(ctx, symbolSetters[sk], sk, 'symbol');
    }
    if (allocMeta.protoSet) {
      D.applyProtoSet(cellObj, allocMeta.protoSet, !!allocMeta.protoUnknown);
    } else {
      if (allocMeta.proto !== undefined) cellObj.proto = allocMeta.proto;
      if (allocMeta.nullProto) cellObj.nullProto = true;
      if (allocMeta.protoUnknown) cellObj.protoUnknown = true;
    }
    const cell = Object.freeze(cellObj);
    noteObjectAllocation(ctx, state, objId);
    const existingCell = D.overlayGetRaw(state.heap, objId);
    let inRecReentry = false;
    if (existingCell && ctx && ctx.step.currentFnId && Array.isArray(state.callStack) && state.callStack.length > 1) {
      let seenCur = 0;
      for (let ci = 0; ci < state.callStack.length; ci++) {
        if (state.callStack[ci] && state.callStack[ci].funcId === ctx.step.currentFnId &&
            frameMatchesAllocObjId(state.callStack[ci], objId)) {
          seenCur++;
          if (seenCur > 1) { inRecReentry = true; break; }
        }
      }
    }
    const excludeReg = (!inRecReentry && instr && instr.dest) ? instr.dest : null;
    let allocLiveFilter = null;
    if (existingCell && !inRecReentry && !ctx.alloc.escapedObjIds.has(objId) &&
        ctx && ctx.module && ctx.step.currentFnId && ctx.frame && ctx.frame.blockId) {
      const curFn = getFunctionById(ctx.module, ctx.step.currentFnId);
      if (curFn && !curFn.hasDirectEval && curFn._liveAfterPhis) {
        const bLive = curFn._liveAfterPhis.get(ctx.frame.blockId);
        const curBlk = curFn.cfg && curFn.cfg.blocks && curFn.cfg.blocks.get(ctx.frame.blockId);
        if (bLive && curBlk && Array.isArray(curBlk.instructions)) {
          allocLiveFilter = new Set(bLive);
          for (let ii = 0; ii < curBlk.instructions.length; ii++) {
            const bi = curBlk.instructions[ii];
            if (bi === instr) break;
            if (bi && bi.dest) allocLiveFilter.add(bi.dest);
          }
        }
      }
    }
    let canStrongOverwrite = !existingCell ||
      (!inRecReentry &&
       !ctx.alloc.escapedObjIds.has(objId) &&
       !stateRegsMentionObjId(state, objId, excludeReg, allocLiveFilter));
    if (!canStrongOverwrite && existingCell && !inRecReentry &&
        (objId.indexOf('@t:') !== -1 || (ctx.alloc.birthHeap && ctx.alloc.birthHeap.has(objId))) &&
        isObjIdDeadGarbage(ctx, state, objId, excludeReg)) {
      canStrongOverwrite = true;
      if (!ctx.frame.deadGcObjIds) ctx.frame.deadGcObjIds = new Set();
      ctx.frame.deadGcObjIds.add(objId);
    }
    let targetObjId = objId;
    let skipTransientRecency = false;
    if (!canStrongOverwrite && existingCell && !inRecReentry &&
        (instr.kind === 'Object' || instr.kind === 'object' || instr.kind === 'Array') &&
        instr && typeof instr.dest === 'string' &&
        ctx && ctx.module && ctx.step.currentFnId) {
      const curFnForRec = getFunctionById(ctx.module, ctx.step.currentFnId);
      const freeDests = curFnForRec ? getWriteReadFreeAllocDests(curFnForRec) : null;
      if (freeDests && freeDests.has(instr.dest)) skipTransientRecency = true;
    }
    if (!canStrongOverwrite && !skipTransientRecency && existingCell && !inRecReentry &&
        (instr.kind === 'Object' || instr.kind === 'object' ||
         instr.kind === 'Array' || instr.kind === 'ClosureCell') &&
        ctx && ctx.frame && ctx.frame.recencyPreHeap &&
        !D.isDomCellKey(objId) &&
        objId.indexOf('#r') === -1 && objId.indexOf('#init') === -1) {
      const recentId = objId + '#r';
      const rawCurHeap = D.overlayWithoutReadLog(state.heap);
      if (!(ctx.alloc && ctx.alloc.leakedRecencyIds && ctx.alloc.leakedRecencyIds.has(recentId))) {
        if (!D.overlayGetRaw(ctx.frame.recencyPreHeap, recentId) &&
            !D.overlayGetRaw(rawCurHeap, recentId)) {
          targetObjId = recentId;
          canStrongOverwrite = true;
          if (!ctx.frame.recencyAllocs) ctx.frame.recencyAllocs = new Map();
          ctx.frame.recencyAllocs.set(recentId, objId);
          if (!ctx.frame.recencyCleanHeaps) ctx.frame.recencyCleanHeaps = new Map();
          ctx.frame.recencyCleanHeaps.set(recentId, D.overlayFreeze(rawCurHeap));
        } else if (D.overlayGetRaw(rawCurHeap, recentId)) {
          const rolled = tryRolloverRecencyId(ctx, state, recentId, objId, excludeReg, instr);
          if (rolled) {
            state = rolled;
            targetObjId = recentId;
            canStrongOverwrite = true;
            if (!ctx.frame.recencyAllocs) ctx.frame.recencyAllocs = new Map();
            ctx.frame.recencyAllocs.set(recentId, objId);
          }
        }
      }
    }
    const summaryAllocCell = canStrongOverwrite
      ? null
      : Object.freeze(Object.assign({}, cell, { isSummary: true }));
    if (!canStrongOverwrite && existingCell) {
      const rl = state.heap && state.heap._readLog;
      const canTrackDirectRecJoin = !!(
        rl && !rl._fullScan &&
        (instr.kind === 'Object' || instr.kind === 'object' ||
         instr.kind === 'Array' || instr.kind === 'ClosureCell') &&
        !(rl._full && rl._full.has(objId)) &&
        !(rl._fields && rl._fields.has(objId)) &&
        !D.isDomCellKey(objId) && !objId.startsWith('builtin:') && !objId.startsWith('env:') &&
        objId.indexOf('#r') === -1 && objId.indexOf('#init') === -1 &&
        ctx && ctx.frame && ctx.frame.recencyPreHeap &&
        D.overlayGetRaw(ctx.frame.recencyPreHeap, objId) !== undefined
      );
      if (canTrackDirectRecJoin) {
        rl.add(objId);
        if (!rl._recencyJoinWrites) rl._recencyJoinWrites = new Map();
        const prev = rl._recencyJoinWrites.get(objId);
        const nextSum = (prev && prev.exitSummaryCell)
          ? D.joinObject(prev.exitSummaryCell, summaryAllocCell, null, null, { typeDB: ctx.typeDB }, D.join)
          : summaryAllocCell;
        const curFnId = ctx.step && ctx.step.currentFnId ? ctx.step.currentFnId : null;
        rl._recencyJoinWrites.set(objId, {
          byPostCell: null,
          exitSummaryCell: nextSum,
          allocFnId: (prev && prev.allocFnId) || curFnId,
        });
      } else {
        D.overlayGet(state.heap, objId);
      }
    } else if (canStrongOverwrite && targetObjId === objId &&
        !D.isDomCellKey(objId) && !objId.startsWith('builtin:') && !objId.startsWith('env:')) {
      const mrabFnId = (!skipTransientRecency &&
        (instr.kind === 'Object' || instr.kind === 'object' ||
         instr.kind === 'Array' || instr.kind === 'ClosureCell') &&
        ctx && ctx.frame && ctx.frame.recencyPreHeap && ctx.step && ctx.step.currentFnId)
        ? ctx.step.currentFnId : null;
      D.noteFreshAllocBeforeRead(state.heap, objId, mrabFnId);
    }
    const finalCell = canStrongOverwrite
      ? cell
      : D.joinObject(existingCell, summaryAllocCell, null, null, null, D.join);
    const refTypeName = instr.kind === 'Class' ? 'class:' + (instr.className || 'anon')
      : (instr.kind || null);
    let ref = D.objectRef(targetObjId, refTypeName, loc, allocMeta.labels);
    if (allocMeta.ids.length > 0) ref = D.withAssumptionIds(ref, allocMeta.ids);
    const allocPreservesDynIdx = !canStrongOverwrite &&
      (cell.kind === 'Object' || cell.kind === 'object' || cell.kind === 'Array') &&
      !cell.protoUnknown &&
      !(cell.getters && Object.keys(cell.getters).length > 0) &&
      !(cell.setters && Object.keys(cell.setters).length > 0) &&
      !(cell.symbolGetters && Object.keys(cell.symbolGetters).length > 0) &&
      !(cell.symbolSetters && Object.keys(cell.symbolSetters).length > 0) &&
      !D.cellMeta(cell, 'hasAccessor');
    const nextDynAfterAlloc = (di) => {
      if (!di) return null;
      if (!allocPreservesDynIdx) return D.invalidateDynIdxForObj(di, targetObjId);
      let next = null;
      let kept = 0;
      for (const dk in di) {
        const entry = di[dk];
        if (entry && entry.cells && entry.cells.indexOf(targetObjId) !== -1) {
          if (!next) {
            next = Object.create(null);
            for (const pk in di) {
              if (pk === dk) break;
              next[pk] = di[pk];
              kept++;
            }
          }
          continue;
        }
        if (next) {
          next[dk] = entry;
          kept++;
        }
      }
      if (!next) return di;
      return kept > 0 ? Object.freeze(next) : null;
    };
    if (!state._frozen) {
      let own = state.heap.own;
      if (!own) { own = new Map(); state.heap.own = own; }
      own.set(targetObjId, finalCell);
      state.heap._ver = (state.heap._ver || 0) + 1;
      if (state.dynIdx) state.dynIdx = nextDynAfterAlloc(state.dynIdx);
      return D.setReg(state, instr.dest, ref);
    }
    const newHeap = D.overlaySet(state.heap, targetObjId, finalCell);
    const newState = D.deriveState(state, { heap: newHeap, dynIdx: nextDynAfterAlloc(state.dynIdx) });
    return D.setReg(newState, instr.dest, ref);
    }
  }

  function applyFunc(ctx, state, instr) {
    const loc = instrLoc(ctx, instr);
    const captureEntries = [];
    if (instr.captures && instr.captures.length > 0) {
      for (const c of instr.captures) {
        const outerVal = D.getReg(state, c.outerReg);
        markEscapedArgsValue(ctx, outerVal);
        let envCellId = null;
        if (c.slotKey) {
          const colonIdx = c.slotKey.indexOf(':');
          const declFnId = colonIdx > 0 ? c.slotKey.slice(0, colonIdx) : null;
          if (declFnId) {
            if (declFnId === ctx.step.currentFnId) {
              envCellId = currentEnvCellId(state, declFnId, ctx);
            } else {
              if (!ctx.frame.usedEnvCellFns) ctx.frame.usedEnvCellFns = new Set();
              ctx.frame.usedEnvCellFns.add(declFnId);
              if (ctx.frame.envCells && ctx.frame.envCells[declFnId]) {
                envCellId = ctx.frame.envCells[declFnId];
              }
            }
          }
        }
        captureEntries.push({
          innerReg: c.innerReg,
          outerReg: c.outerReg,
          slotKey: c.slotKey || null,
          finalOuterReg: c.finalOuterReg || c.outerReg || null,
          isTopSlot: !!c.isTopSlot,
          tdzAtCapture: !!c.tdzAtCapture,
          envCellId,
          value: outerVal || null,
        });
      }
    }
    // Key the function object's heap cell on `instr.functionId` (plus call-site
    // context) so a hoisted `FunctionDeclaration`'s entry hoist and its lexical
    // capture-refresh `OP.FUNC` refer to the exact same function cell and
    // `.prototype` object within a given activation.
    const fnCell = siteObjId(ctx, state, { _id: instr.functionId }, 'fn');
    if (ctx && fnCell) {
      const topFrame = state.callStack && state.callStack.length > 0
        ? state.callStack[state.callStack.length - 1]
        : null;
      const fnId = instr.functionId;
      const inAnyLoop = !!(ctx.step.inLoopBlock || (topFrame && topFrame.inLoop));
      if (!inAnyLoop && topFrame && ctx.frame &&
          (!ctx.alloc.multiAllocFnCells.has(fnCell) || (fnId && !ctx.alloc.multiInstFnIds.has(fnId)))) {
        ctx.frame.siteCtxFlags = (ctx.frame.siteCtxFlags || 0) | 32;
      }
      const curFrameId = topFrame ? topFrame._frameId : 0;
      if (inAnyLoop || ctx.alloc.multiAllocFnCells.has(fnCell)) {
        ctx.alloc.singletonFnCells.delete(fnCell);
        ctx.alloc.multiAllocFnCells.add(fnCell);
      } else {
        const prevFrame = ctx.alloc.fnCellOwnerFrame.get(fnCell);
        if (prevFrame !== undefined && prevFrame !== curFrameId) {
          ctx.alloc.singletonFnCells.delete(fnCell);
          ctx.alloc.multiAllocFnCells.add(fnCell);
        } else {
          ctx.alloc.fnCellOwnerFrame.set(fnCell, curFrameId);
          ctx.alloc.singletonFnCells.add(fnCell);
        }
      }
      if (fnId && !ctx.alloc.multiInstFnIds.has(fnId)) {
        if (inAnyLoop) {
          ctx.alloc.multiInstFnIds.add(fnId);
        } else {
          const prevFnFrame = ctx.alloc.fnIdOwnerFrame.get(fnId);
          const prevFnCell = ctx.alloc.fnIdFirstCell.get(fnId);
          if (prevFnFrame !== undefined && (prevFnFrame !== curFrameId || prevFnCell !== fnCell)) {
            ctx.alloc.multiInstFnIds.add(fnId);
          } else {
            ctx.alloc.fnIdOwnerFrame.set(fnId, curFrameId);
            ctx.alloc.fnIdFirstCell.set(fnId, fnCell);
          }
        }
      }
    }
    return D.setReg(state, instr.dest,
      D.closure(instr.functionId, captureEntries, loc, undefined, fnCell));
  }

  return {
    mergeOpaqueSourceIntoFields,
    enumerableOwnEntries,
    applyObjectSpreadIntoFields,
    collectWebPairEntries,
    applyAlloc,
    applyFunc,
  };
}

module.exports = { createAlloc };
