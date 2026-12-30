// transfer/sinks/call-sites.js — unified TypeDB call/construct descriptor
// resolution, argument snapshotting, and trace.calls recording extracted from
// transfer/sinks.js.
//
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const D = require('../../domain.js');
const TDB = require('../../typedb.js');
const BOUNDS = require('../../bounds.js');

// Preserve observed concrete/strPattern URL and HTTP-method variants alongside
// an absorbing `OPAQUE`/`TOP` variant when merging multiple calls to one
// syntactic network-request or resource-load call site.
function preserveSpecificStringsInJoin(a, b, joined) {
  if (!joined || (!a && !b)) return joined;
  const joinedVars = D.disjunctVariants(joined);
  let hasAbsorber = false;
  for (let i = 0; i < joinedVars.length; i++) {
    const jv = joinedVars[i];
    if (jv && (jv.kind === D.V.TOP || (jv.kind === D.V.OPAQUE && !jv.strPattern))) {
      hasAbsorber = true;
      break;
    }
  }
  if (!hasAbsorber) return joined;
  const seenKeys = new Set();
  const outVars = [];
  for (let i = 0; i < joinedVars.length; i++) {
    const jv = joinedVars[i];
    if (!jv) continue;
    const k = D.variantKey(jv);
    if (!seenKeys.has(k)) {
      seenKeys.add(k);
      outVars.push(jv);
    }
  }
  let added = 0;
  const limit = BOUNDS.MAX_EXACT_LOOP_ITERATIONS;
  const collectFrom = (v) => {
    if (!v || added >= limit) return;
    const vs = D.disjunctVariants(v);
    for (let i = 0; i < vs.length && added < limit; i++) {
      const sv = vs[i];
      if (!sv) continue;
      const isSpecific = (sv.kind === D.V.CONCRETE && typeof sv.value === 'string') ||
        sv.kind === D.V.STR_PATTERN ||
        (sv.kind === D.V.OPAQUE && !!sv.strPattern) ||
        (sv.kind === D.V.ONE_OF && Array.isArray(sv.values) && sv.values.length > 0 &&
          sv.values.every(x => typeof x === 'string'));
      if (!isSpecific) continue;
      const k = D.variantKey(sv);
      if (seenKeys.has(k)) continue;
      seenKeys.add(k);
      outVars.push(sv);
      added++;
    }
  };
  collectFrom(a);
  collectFrom(b);
  if (added === 0) return joined;
  return Object.freeze({
    kind: D.V.DISJUNCT,
    variants: Object.freeze(outVars),
    typeName: joined.typeName || null,
    typeNames: joined.typeNames || D.EMPTY_TYPE_NAMES,
    labels: joined.labels || D.EMPTY_LABELS,
    assumptionIds: joined.assumptionIds || Object.freeze([]),
    sanitizedFor: joined.sanitizedFor,
  });
}

function createCallSites(deps) {
  const { dbRoot, dbType } = deps;

  // Unified TypeDB call/construct descriptor resolution. Handles:
  //   1. Direct method call (`obj.method(args)` via instr.methodName)
  //   2. Computed / aliased method (`window["eval"](x)`, `var w = document.write; w(x)`)
  //   3. Typed callable global or alias (`var e = eval; e(x)`, `(0, eval)(x)`)
  //   4. Bare global identifier fallback (`eval(x)`) when not shadowed by a user Closure
  function resolveCallDescriptor(db, instr, callee, thisValue, isConstruct) {
    if (!db) return null;
    if (!isConstruct && instr && instr.methodName && thisValue && thisValue.typeName) {
      const desc = TDB.lookupMethod(db, thisValue.typeName, instr.methodName);
      if (desc) {
        return { desc, prop: instr.methodName, targetType: thisValue.typeName };
      }
      if (thisValue.typeName === 'Node' &&
          thisValue.domSelfTag !== '#text' && thisValue.domSelfTag !== '#comment') {
        const subType = thisValue.domSelfTag === '#document-fragment' ? 'DocumentFragment' : 'Element';
        const subDesc = TDB.lookupMethod(db, subType, instr.methodName);
        if (subDesc) {
          return { desc: subDesc, prop: instr.methodName, targetType: subType };
        }
      }
    }
    if (callee && callee.kind === D.V.BOUND_METHOD) {
      const desc = TDB.lookupMethod(db, callee.ownerType, callee.methodName);
      if (desc) {
        return { desc, prop: callee.methodName, targetType: callee.ownerType };
      }
    }
    if (callee && callee.kind !== D.V.CLOSURE && callee.typeName) {
      const td = dbType(db, callee.typeName);
      if (td) {
        const desc = isConstruct ? (td.construct || td.call) : (td.call || td.construct);
        if (desc) {
          return {
            desc,
            prop: (instr && (instr.methodName || instr.calleeName)) || callee.typeName,
            targetType: callee.typeName,
          };
        }
      }
    }
    if (instr && instr.calleeName && (!callee || (callee.kind !== D.V.CLOSURE && callee.globalName === instr.calleeName))) {
      const rootType = dbRoot(db, instr.calleeName);
      if (rootType) {
        const td = dbType(db, rootType);
        const desc = td && (isConstruct ? (td.construct || td.call) : (td.call || td.construct));
        if (desc) {
          return { desc, prop: instr.calleeName, targetType: rootType };
        }
      }
    }
    return null;
  }

  // recordCallSite — push one CallInfo record per call instr.
  // Shape (matches docs/API.md §CallInfo):
  //
  //   {
  //     callee: { text, typeName, methodName, calleeName },
  //     args: Value[],
  //     thisArg: Value | null,
  //     site: Location,
  //     reachability: 'reachable' | 'unknown',
  //     pathFormula: Formula | null,
  //   }
  //
  // `callee.text` is a best-effort display string built from
  // the IR's calleeName / methodName hints. `callee.typeName`
  // is set when the receiver has a TypeDB type, so consumers
  // can filter by receiver type without re-classifying.
  // snapshotCallArg — iteratively resolve heap fields on ObjectRef call arguments
  // (with linear DAG memoization + cycle protection via `inProgress`/`memo`) so
  // trace consumers like fetch-trace can inspect `init.method`, `init.headers`,
  // and `init.body` off `trace.calls` without exponential tree unrolling or
  // call-stack recursion.
  function snapshotCallArg(state, rootVal, inProgress, memo) {
    if (!state || !state.heap || !rootVal) return rootVal;
    const active = inProgress || new Set();
    const cache = memo || new Map();
    let finalResult = rootVal;
    const stack = [{
      kind: 'eval',
      val: rootVal,
      deliver: (v) => { finalResult = v; },
    }];
    while (stack.length > 0) {
      const fr = stack.pop();
      if (fr.kind === 'eval') {
        const val = fr.val;
        if (!val) { fr.deliver(val); continue; }
        if (val.kind === D.V.OBJECT && val.objId != null) {
          if (cache.has(val.objId)) { fr.deliver(cache.get(val.objId)); continue; }
          if (active.has(val.objId)) { fr.deliver(val); continue; }
          const cell = D.overlayGet(state.heap, val.objId);
          const blobContentVal = (cell && cell.kind === 'Blob') ? D.cellMeta(cell, 'blobContent') : null;
          let anyElementVal = null;
          if (cell && cell.kind === 'Array') {
            const mAny = D.cellMeta(cell, 'any');
            const mCW = D.cellMeta(cell, 'computedWrite');
            if (mAny && mAny.kind !== D.V.BOTTOM) anyElementVal = mAny;
            if (mCW && mCW.kind !== D.V.BOTTOM) {
              anyElementVal = anyElementVal ? D.join(anyElementVal, mCW) : mCW;
            }
          }
          const isPairKind = cell.kind === 'Headers' || cell.kind === 'FormData' || cell.kind === 'URLSearchParams';
          const pairAnyVal = isPairKind ? D.cellMeta(cell, 'any') : null;
          const pairKeysVal = isPairKind ? D.cellMeta(cell, 'keys') : null;
          const pairTainted = isPairKind ? !!D.cellMeta(cell, 'tainted') : false;
          const hasPairDyn = !!(pairAnyVal || pairKeysVal || pairTainted);
          if (!cell || (!cell.fields && !cell.entries && !blobContentVal && !anyElementVal && !hasPairDyn)) { fr.deliver(val); continue; }
          active.add(val.objId);
          const fieldKeys = cell.fields ? Object.keys(cell.fields) : [];
          const entryKeys = (isPairKind && cell.entries) ? Object.keys(cell.entries) : [];
          const props = Object.create(null);
          const entries = isPairKind ? [] : null;
          const finishFrame = {
            kind: 'obj_finish',
            val,
            props,
            entries,
            blobContent: null,
            anyElement: null,
            anyEntryValue: null,
            anyEntryKey: null,
            taintedEntries: pairTainted,
            deliver: fr.deliver,
          };
          stack.push(finishFrame);
          if (pairAnyVal && pairAnyVal.kind !== D.V.BOTTOM) {
            stack.push({
              kind: 'eval',
              val: pairAnyVal,
              deliver: (snappedVal) => { finishFrame.anyEntryValue = snappedVal; },
            });
          }
          if (pairKeysVal && pairKeysVal.kind !== D.V.BOTTOM) {
            stack.push({
              kind: 'eval',
              val: pairKeysVal,
              deliver: (snappedVal) => { finishFrame.anyEntryKey = snappedVal; },
            });
          }
          if (anyElementVal) {
            stack.push({
              kind: 'eval',
              val: anyElementVal,
              deliver: (snappedVal) => { finishFrame.anyElement = snappedVal; },
            });
          }
          if (blobContentVal) {
            stack.push({
              kind: 'eval',
              val: blobContentVal,
              deliver: (snappedVal) => { finishFrame.blobContent = snappedVal; },
            });
          }
          for (let i = entryKeys.length - 1; i >= 0; i--) {
            const k = entryKeys[i];
            stack.push({
              kind: 'eval',
              val: cell.entries[k],
              deliver: (snappedVal) => { entries.push(Object.freeze({ key: k, value: snappedVal })); },
            });
          }
          for (let i = fieldKeys.length - 1; i >= 0; i--) {
            const k = fieldKeys[i];
            stack.push({
              kind: 'eval',
              val: cell.fields[k],
              deliver: (snappedVal) => { props[k] = snappedVal; },
            });
          }
          continue;
        }
        if (val.kind === D.V.DISJUNCT && Array.isArray(val.variants)) {
          const next = new Array(val.variants.length);
          const disjState = { changed: false };
          stack.push({
            kind: 'disj_finish',
            val,
            next,
            disjState,
            deliver: fr.deliver,
          });
          for (let i = val.variants.length - 1; i >= 0; i--) {
            const idx = i;
            const origV = val.variants[idx];
            stack.push({
              kind: 'eval',
              val: origV,
              deliver: (s) => {
                if (s !== origV) disjState.changed = true;
                next[idx] = s;
              },
            });
          }
          continue;
        }
        fr.deliver(val);
      } else if (fr.kind === 'obj_finish') {
        active.delete(fr.val.objId);
        const extra = { props: Object.freeze(fr.props) };
        if (fr.entries) extra.entries = Object.freeze(fr.entries);
        if (fr.blobContent) extra.blobContent = fr.blobContent;
        if (fr.anyElement) extra.anyElement = fr.anyElement;
        if (fr.anyEntryValue) extra.anyEntryValue = fr.anyEntryValue;
        if (fr.anyEntryKey) extra.anyEntryKey = fr.anyEntryKey;
        if (fr.taintedEntries) extra.taintedEntries = true;
        const out = Object.freeze(Object.assign({}, fr.val, extra));
        cache.set(fr.val.objId, out);
        fr.deliver(out);
      } else if (fr.kind === 'disj_finish') {
        const out = fr.disjState.changed
          ? Object.freeze(Object.assign({}, fr.val, { variants: Object.freeze(fr.next) }))
          : fr.val;
        fr.deliver(out);
      }
    }
    return finalResult;
  }

  function joinCallArgWithProps(rootA, rootB) {
    if (rootA === rootB) return rootA;
    if (!rootA) return rootB;
    if (!rootB) return rootA;
    const pairCache = new WeakMap();
    const getCached = (x, y) => {
      const m = pairCache.get(x);
      return m ? m.get(y) : undefined;
    };
    const setCached = (x, y, res) => {
      let m = pairCache.get(x);
      if (!m) { m = new WeakMap(); pairCache.set(x, m); }
      m.set(y, res);
    };
    let finalResult = null;
    const stack = [{
      kind: 'join',
      a: rootA,
      b: rootB,
      deliver: (v) => { finalResult = v; },
    }];
    while (stack.length > 0) {
      const fr = stack.pop();
      if (fr.kind === 'join') {
        const a = fr.a;
        const b = fr.b;
        if (a === b) { fr.deliver(a); continue; }
        if (!a) { fr.deliver(b); continue; }
        if (!b) { fr.deliver(a); continue; }
        const hit = getCached(a, b);
        if (hit !== undefined) { fr.deliver(hit); continue; }
        const deliverCached = (res) => {
          setCached(a, b, res);
          fr.deliver(res);
        };
        if (a.kind === D.V.OBJECT && b.kind === D.V.OBJECT && a.objId === b.objId) {
          const joined = D.join(a, b);
          if (a.props || b.props || a.entries || b.entries || a.blobContent || b.blobContent || a.anyElement || b.anyElement) {
            const mergedProps = Object.create(null);
            if (a.props) {
              for (const k in a.props) mergedProps[k] = a.props[k];
            }
            const overlapKeys = [];
            if (b.props) {
              for (const k in b.props) {
                if (mergedProps[k] !== undefined) {
                  overlapKeys.push(k);
                } else {
                  mergedProps[k] = b.props[k];
                }
              }
            }
            let entryOrder = null;
            let entrySlots = null;
            const entryJoins = [];
            if (a.entries || b.entries) {
              entryOrder = [];
              const mapA = new Map();
              const mapB = new Map();
              const addToMap = (arr, m) => {
                for (let i = 0; i < arr.length; i++) {
                  const e = arr[i];
                  if (!mapA.has(e.key) && !mapB.has(e.key)) entryOrder.push(e.key);
                  m.set(e.key, m.has(e.key) ? D.join(m.get(e.key), e.value) : e.value);
                }
              };
              if (a.entries) addToMap(a.entries, mapA);
              if (b.entries) addToMap(b.entries, mapB);
              entrySlots = Object.create(null);
              for (let i = 0; i < entryOrder.length; i++) {
                const ek = entryOrder[i];
                const ea = mapA.get(ek);
                const eb = mapB.get(ek);
                if (ea !== undefined && eb !== undefined) {
                  entryJoins.push({ key: ek, a: ea, b: eb });
                } else {
                  entrySlots[ek] = ea !== undefined ? ea : eb;
                }
              }
            }
            const finishFrame = {
              kind: 'obj_finish',
              joined,
              mergedProps,
              entryOrder,
              entrySlots,
              blobContent: (a.blobContent && !b.blobContent) ? a.blobContent
                : ((!a.blobContent && b.blobContent) ? b.blobContent : null),
              anyElement: (a.anyElement && !b.anyElement) ? a.anyElement
                : ((!a.anyElement && b.anyElement) ? b.anyElement : null),
              deliver: deliverCached,
            };
            stack.push(finishFrame);
            if (a.anyElement && b.anyElement) {
              stack.push({
                kind: 'join',
                a: a.anyElement,
                b: b.anyElement,
                deliver: (v) => { finishFrame.anyElement = v; },
              });
            }
            if (a.blobContent && b.blobContent) {
              stack.push({
                kind: 'join',
                a: a.blobContent,
                b: b.blobContent,
                deliver: (v) => { finishFrame.blobContent = v; },
              });
            }
            for (let i = entryJoins.length - 1; i >= 0; i--) {
              const ej = entryJoins[i];
              stack.push({
                kind: 'join',
                a: ej.a,
                b: ej.b,
                deliver: (v) => { entrySlots[ej.key] = v; },
              });
            }
            for (let i = overlapKeys.length - 1; i >= 0; i--) {
              const k = overlapKeys[i];
              stack.push({
                kind: 'join',
                a: mergedProps[k],
                b: b.props[k],
                deliver: (v) => { mergedProps[k] = v; },
              });
            }
            continue;
          }
          deliverCached(joined);
          continue;
        }
        if (a.kind === D.V.DISJUNCT || b.kind === D.V.DISJUNCT) {
          const aVars = D.disjunctVariants(a);
          const bVars = D.disjunctVariants(b);
          const groups = new Map();
          const nonObj = [];
          for (let i = 0; i < aVars.length + bVars.length; i++) {
            const v = i < aVars.length ? aVars[i] : bVars[i - aVars.length];
            if (v && v.kind === D.V.OBJECT && v.objId != null && (v.props || v.entries || v.blobContent || v.anyElement)) {
              let g = groups.get(v.objId);
              if (!g) { g = []; groups.set(v.objId, g); }
              g.push(v);
            } else if (v) {
              nonObj.push(v);
            }
          }
          if (groups.size > 0) {
            const groupLists = Array.from(groups.values());
            const folded = new Array(groupLists.length);
            stack.push({
              kind: 'disj_finish',
              folded,
              nonObj,
              deliver: deliverCached,
            });
            for (let gi = groupLists.length - 1; gi >= 0; gi--) {
              const list = groupLists[gi];
              if (list.length === 1) {
                folded[gi] = list[0];
              } else {
                const idx = gi;
                stack.push({
                  kind: 'fold_group',
                  list,
                  pos: 1,
                  acc: list[0],
                  deliver: (v) => { folded[idx] = v; },
                });
              }
            }
            continue;
          }
        }
        deliverCached(D.join(a, b));
      } else if (fr.kind === 'fold_group') {
        if (fr.pos >= fr.list.length) {
          fr.deliver(fr.acc);
          continue;
        }
        const nextFrame = {
          kind: 'fold_group',
          list: fr.list,
          pos: fr.pos + 1,
          acc: null,
          deliver: fr.deliver,
        };
        stack.push(nextFrame);
        stack.push({
          kind: 'join',
          a: fr.acc,
          b: fr.list[fr.pos],
          deliver: (v) => { nextFrame.acc = v; },
        });
      } else if (fr.kind === 'obj_finish') {
        const extra = { props: Object.freeze(fr.mergedProps) };
        if (fr.entrySlots && fr.entryOrder) {
          const mergedEntries = new Array(fr.entryOrder.length);
          for (let i = 0; i < fr.entryOrder.length; i++) {
            const ek = fr.entryOrder[i];
            mergedEntries[i] = Object.freeze({ key: ek, value: fr.entrySlots[ek] });
          }
          extra.entries = Object.freeze(mergedEntries);
        }
        if (fr.blobContent) extra.blobContent = fr.blobContent;
        if (fr.anyElement) extra.anyElement = fr.anyElement;
        fr.deliver(Object.freeze(Object.assign({}, fr.joined, extra)));
      } else if (fr.kind === 'disj_finish') {
        const nonObjJoined = fr.nonObj.length > 0 ? D.joinMany(fr.nonObj) : null;
        const outVars = fr.folded.slice();
        if (nonObjJoined) {
          const nv = D.disjunctVariants(nonObjJoined);
          for (let i = 0; i < nv.length; i++) outVars.push(nv[i]);
        }
        fr.deliver(outVars.length === 1 ? outVars[0] : D.disjunct(outVars));
      }
    }
    return finalResult;
  }

  const USER_CLOSURE_RESOLVED_META = Object.freeze({
    isUserClosure: true,
    targetType: null,
    prop: null,
    effect: null,
    returnType: null,
  });
  const EMPTY_RESOLVED_META = Object.freeze({
    isUserClosure: false,
    targetType: null,
    prop: null,
    effect: null,
    returnType: null,
  });

  const _boundCallMetaCache = new WeakMap();
  const _userClosureInstrCache = new WeakMap();

  function recordCallSite(ctx, instr, callee, thisValue, argValues, loc, state, isConstruct) {
    if (!ctx.calls) return;
    const effMethod = instr.methodName || (callee && callee.kind === D.V.BOUND_METHOD && callee.methodName) || null;
    let effType = (thisValue && thisValue.typeName) ||
      (callee && callee.kind === D.V.BOUND_METHOD && callee.ownerType) || null;

    // Fast path for repeated plain user-closure calls at the same IR instruction:
    // bypasses `ck` string concatenation and `callsByKey.get(ck)` hash lookup.
    // Keyed by `ctx.epochs.recRollback` so `rollbackCtxForRecPass` truncations
    // of `ctx.calls` / `callsByKey` invalidate cached records in O(1).
    const isPlainUserClosure = !isConstruct && !!(callee && callee.kind === D.V.CLOSURE && loc);
    const curRb = isPlainUserClosure ? ((ctx.epochs && ctx.epochs.recRollback) || 0) : 0;
    let uCache = null;
    if (isPlainUserClosure) {
      uCache = _userClosureInstrCache.get(ctx.dedup.callsByKey);
      if (!uCache) {
        uCache = new WeakMap();
        _userClosureInstrCache.set(ctx.dedup.callsByKey, uCache);
      }
      const hit = uCache.get(instr);
      if (hit && hit.rb === curRb && hit.effType === effType && hit.loc === loc) {
        const prev = hit.rec;
        const maxLen = Math.max(prev.args.length, argValues.length);
        for (let ai = 0; ai < maxLen; ai++) {
          const pa = ai < prev.args.length ? prev.args[ai] : null;
          const ca = ai < argValues.length ? argValues[ai] : null;
          if (pa === ca && !(prev._argAcc && prev._argAcc[ai])) continue;
          if (pa && ca) {
            if (!pa.props && !pa.entries && !pa.blobContent &&
                !ca.props && !ca.entries && !ca.blobContent) {
              if (!prev._argAcc) {
                prev._argAcc = [];
                prev._argSeen = [];
              }
              let acc = prev._argAcc[ai];
              let seen = prev._argSeen[ai];
              if (!acc) {
                acc = [pa];
                seen = new Set([pa]);
                prev._argAcc[ai] = acc;
                prev._argSeen[ai] = seen;
              }
              if (!seen.has(ca)) {
                seen.add(ca);
                acc.push(ca);
              }
            } else {
              let basePa = pa;
              if (prev._argAcc && prev._argAcc[ai]) {
                const acc = prev._argAcc[ai];
                basePa = acc.length === 1 ? acc[0] : D.joinMany(acc, ctx.typeDB);
                prev._argAcc[ai] = null;
                prev._argSeen[ai] = null;
              }
              prev.args[ai] = joinCallArgWithProps(basePa, ca);
            }
          } else if (ca && !pa) {
            prev.args[ai] = ca;
          }
        }
        if (thisValue && (prev.thisArg !== thisValue || prev._thisAcc)) {
          if (!prev.thisArg) {
            prev.thisArg = thisValue;
          } else {
            if (!prev._thisAcc) {
              prev._thisAcc = [prev.thisArg];
              prev._thisSeen = new Set([prev.thisArg]);
            }
            if (!prev._thisSeen.has(thisValue)) {
              prev._thisSeen.add(thisValue);
              prev._thisAcc.push(thisValue);
            }
          }
        }
        const curPath = ctx.frame.path || null;
        if (prev.pathFormula !== curPath) {
          prev.pathFormula = D.joinPaths(prev.pathFormula, curPath);
        }
        return;
      }
    }

    // TypeDB-driven API classification (single source of truth for all consumers —
    // eliminates bare string name-matching FPs on shadowed globals or plain objects).
    let allUserClosures = false;
    let resolvedMeta = null;
    if (callee && callee.kind === D.V.CLOSURE) {
      allUserClosures = true;
      resolvedMeta = USER_CLOSURE_RESOLVED_META;
    } else if (!isConstruct && callee && callee.kind === D.V.BOUND_METHOD &&
        !callee.typeName && !callee.globalName &&
        ctx.typeDB && (!thisValue || (thisValue.kind !== D.V.DISJUNCT && thisValue.typeName !== 'Node')) &&
        !(thisValue && ((thisValue.kind === D.V.OPAQUE && !thisValue.typeName) || thisValue.kind === D.V.TOP))) {
      const bmOwner = callee.ownerType || '';
      const bmMethod = callee.methodName || '';
      const tvType = (thisValue && thisValue.typeName) || '';
      const bmKey = bmOwner + '\0' + bmMethod + '\0' + tvType + '\0' + (instr.methodName || '');
      let byDb = _boundCallMetaCache.get(ctx.typeDB);
      if (!byDb) { byDb = new Map(); _boundCallMetaCache.set(ctx.typeDB, byDb); }
      const cached = byDb.get(bmKey);
      if (cached !== undefined) {
        if (cached && cached._dynamicReturn) {
          const argStrings = argValues.map(a =>
            (a && a.kind === D.V.CONCRETE && typeof a.value === 'string') ? a.value : null);
          const rt = TDB.resolveReturnType(cached.desc, argStrings) || null;
          resolvedMeta = Object.freeze({
            isUserClosure: false,
            targetType: cached.targetType,
            prop: cached.prop,
            effect: cached.effect,
            returnType: rt,
          });
        } else {
          resolvedMeta = cached;
        }
      } else {
        const res = resolveCallDescriptor(ctx.typeDB, instr, callee, thisValue || null, false);
        if (res && res.desc && (res.targetType || res.desc.effect)) {
          const hasDynRt = !!(res.desc.returnType && typeof res.desc.returnType === 'object');
          if (hasDynRt) {
            const stub = {
              _dynamicReturn: true,
              desc: res.desc,
              targetType: res.targetType || null,
              prop: res.prop || null,
              effect: res.desc.effect || null,
            };
            byDb.set(bmKey, stub);
            const argStrings = argValues.map(a =>
              (a && a.kind === D.V.CONCRETE && typeof a.value === 'string') ? a.value : null);
            resolvedMeta = Object.freeze({
              isUserClosure: false,
              targetType: stub.targetType,
              prop: stub.prop,
              effect: stub.effect,
              returnType: TDB.resolveReturnType(res.desc, argStrings) || null,
            });
          } else {
            const rt = res.desc.returnType ? (TDB.resolveReturnType(res.desc, []) || null) : null;
            resolvedMeta = Object.freeze({
              isUserClosure: false,
              targetType: res.targetType || null,
              prop: res.prop || null,
              effect: res.desc.effect || null,
              returnType: rt,
            });
            byDb.set(bmKey, resolvedMeta);
          }
        } else {
          resolvedMeta = EMPTY_RESOLVED_META;
          byDb.set(bmKey, resolvedMeta);
        }
      }
    } else {
      const calleeVariants = callee ? D.disjunctVariants(callee) : [null];
      allUserClosures = calleeVariants.length > 0 &&
        calleeVariants.every(cv => cv && cv.kind === D.V.CLOSURE);
      if (allUserClosures) {
        resolvedMeta = USER_CLOSURE_RESOLVED_META;
      } else if (ctx.typeDB) {
        const thisVariants = thisValue ? D.disjunctVariants(thisValue) : [null];
        let targetType = null;
        let prop = null;
        let effect = null;
        let returnType = null;
        let argStrings = null;
        const getArgStrings = () => {
          if (argStrings === null) {
            argStrings = argValues.map(a =>
              (a && a.kind === D.V.CONCRETE && typeof a.value === 'string') ? a.value : null);
          }
          return argStrings;
        };
        for (let ci = 0; ci < calleeVariants.length; ci++) {
          const cv = calleeVariants[ci];
          if (cv && cv.kind === D.V.CLOSURE) continue;
          for (let ti = 0; ti < thisVariants.length; ti++) {
            const tv = thisVariants[ti];
            const res = resolveCallDescriptor(ctx.typeDB, instr, cv, tv, !!isConstruct);
            if (res && res.desc) {
              if (!targetType) targetType = res.targetType || null;
              if (!prop) prop = res.prop || null;
              if (!effect && res.desc.effect) effect = res.desc.effect;
              if (!returnType && res.desc.returnType) {
                returnType = TDB.resolveReturnType(res.desc, getArgStrings()) || null;
              }
              continue;
            }
            // Sound fallback for untyped opaque/top receivers (e.g. HTML id globals or
            // unannotated DOM element parameters like `a.setAttribute("href", tainted)`):
            // ONLY when the receiver is truly unknown (`Opaque(typeName:null)` or `Top`)
            // — NEVER for plain JS Objects, primitives, or user Closures!
            if (!isConstruct && instr && instr.methodName && tv &&
                ((tv.kind === D.V.OPAQUE && !tv.typeName) || tv.kind === D.V.TOP)) {
              const domOwners = (instr.methodName === 'createContextualFragment')
                ? ['Range']
                : ((instr.methodName === 'setAttribute' || instr.methodName === 'setAttributeNS' ||
                    instr.methodName === 'insertAdjacentHTML' || instr.methodName === 'setHTMLUnsafe')
                  ? ['Element']
                  : null);
              if (domOwners) {
                for (let oi = 0; oi < domOwners.length; oi++) {
                  const owner = domOwners[oi];
                  const d = TDB.lookupMethod(ctx.typeDB, owner, instr.methodName);
                  if (d) {
                    if (!targetType) targetType = owner;
                    if (!prop) prop = instr.methodName;
                    if (!effect && d.effect) effect = d.effect;
                    if (!returnType && d.returnType) {
                      returnType = TDB.resolveReturnType(d, getArgStrings()) || null;
                    }
                    break;
                  }
                }
              }
            }
          }
        }
        if (targetType || effect) {
          resolvedMeta = Object.freeze({
            isUserClosure: false,
            targetType,
            prop,
            effect: effect || null,
            returnType: returnType || null,
          });
        }
      }
      if (!resolvedMeta) resolvedMeta = EMPTY_RESOLVED_META;
    }
    if (!effType && resolvedMeta && resolvedMeta.targetType &&
        thisValue && thisValue.kind === D.V.DISJUNCT) {
      effType = resolvedMeta.targetType;
    }

    // Only snapshot deep heap fields on arguments for TypeDB effect calls
    // (`fetch`, `XMLHttpRequest`, `Request`, `sendBeacon`, etc.) where consumers
    // inspect `init.method`/`headers`/`body`; `code-eval` (`eval`, `Function`,
    // string timers) and internal user-closure calls never need deep heap
    // snapshots on `trace.calls`.
    const needsHeapSnapshot = !!(resolvedMeta.effect != null &&
      resolvedMeta.effect.kind !== 'code-eval' && state && state.heap);

    // Incremental deduplication by `(file:pos | typeName | methodOrCalleeName)`
    // matching `index.js` projection so hot library call sites don't accumulate
    // tens of thousands of redundant call records in memory.
    let xhrExtraKey = '';
    const ceff = resolvedMeta && resolvedMeta.effect;
    if (ceff && ceff.kind === 'network-request') {
      const singleRecvId = (thisValue && thisValue.kind === D.V.OBJECT && thisValue.objId)
        ? thisValue.objId : '';
      if (ceff.transport === 'XMLHttpRequest' && ceff.xhrOp) {
        if (singleRecvId) xhrExtraKey += '|xhr=' + singleRecvId;
        if (ceff.xhrOp === 'setRequestHeader' &&
            argValues.length > 0 && argValues[0] &&
            argValues[0].kind === D.V.CONCRETE && typeof argValues[0].value === 'string') {
          xhrExtraKey += '|hdr=' + argValues[0].value.toLowerCase();
        }
      } else if (ceff.transport === 'NodeClientRequest' && ceff.reqOp) {
        if (singleRecvId) xhrExtraKey += '|req=' + singleRecvId;
        if (ceff.reqOp === 'setHeader' &&
            argValues.length > 0 && argValues[0] &&
            argValues[0].kind === D.V.CONCRETE && typeof argValues[0].value === 'string') {
          xhrExtraKey += '|hdr=' + argValues[0].value.toLowerCase();
        }
      }
    }
    const ck = (loc ? (loc.file + ':' + loc.pos) : '?') +
      '|' + (effType || '') +
      '|' + (effMethod || instr.calleeName || '') +
      '|' + (isConstruct ? '1' : '0') +
      xhrExtraKey;
    if (resolvedMeta.effect) {
      ctx.epochs.pathObs = (ctx.epochs.pathObs || 0) + 1;
      ctx.epochs.pathPruned = (ctx.epochs.pathPruned || 0) + 1;
      ctx.epochs.sinkObs = (ctx.epochs.sinkObs || 0) + 1;
      ctx.epochs.sideOutput = (ctx.epochs.sideOutput || 0) + 1;
    } else if (resolvedMeta.targetType &&
        (resolvedMeta.returnType === 'HTMLStyleElement' ||
         resolvedMeta.prop === 'appendChild' || resolvedMeta.prop === 'append')) {
      ctx.epochs.sideOutput = (ctx.epochs.sideOutput || 0) + 1;
    }
    const prev = ctx.dedup.callsByKey.get(ck);
    if (prev) {
      if (uCache) uCache.set(instr, { effType, loc, rb: curRb, rec: prev });
      const snappedArgs = needsHeapSnapshot
        ? argValues.map(a => snapshotCallArg(state, a, new Set(), new Map()))
        : argValues;
      const preserveUrlArgIdx = (ceff && (ceff.kind === 'network-request' || ceff.kind === 'resource-load') &&
        typeof ceff.urlArg === 'number') ? ceff.urlArg : -1;
      const preserveMethodArgIdx = (ceff && ceff.kind === 'network-request' &&
        ceff.transport === 'XMLHttpRequest' && !ceff.xhrOp) ? 0 : -1;
      const maxLen = Math.max(prev.args.length, snappedArgs.length);
      for (let ai = 0; ai < maxLen; ai++) {
        const pa = ai < prev.args.length ? prev.args[ai] : null;
        const ca = ai < snappedArgs.length ? snappedArgs[ai] : null;
        if (pa === ca && !(prev._argAcc && prev._argAcc[ai])) continue;
        if (pa && ca) {
          if (!needsHeapSnapshot && !pa.props && !pa.entries && !pa.blobContent &&
              !ca.props && !ca.entries && !ca.blobContent) {
            if (!prev._argAcc) {
              prev._argAcc = [];
              prev._argSeen = [];
            }
            let acc = prev._argAcc[ai];
            let seen = prev._argSeen[ai];
            if (!acc) {
              acc = [pa];
              seen = new Set([pa]);
              prev._argAcc[ai] = acc;
              prev._argSeen[ai] = seen;
            }
            if (!seen.has(ca)) {
              seen.add(ca);
              acc.push(ca);
            }
          } else {
            let basePa = pa;
            if (prev._argAcc && prev._argAcc[ai]) {
              const acc = prev._argAcc[ai];
              basePa = acc.length === 1 ? acc[0] : D.joinMany(acc, ctx.typeDB);
              prev._argAcc[ai] = null;
              prev._argSeen[ai] = null;
            }
            const joinedArg = joinCallArgWithProps(basePa, ca);
            prev.args[ai] = (ai === preserveUrlArgIdx || ai === preserveMethodArgIdx)
              ? preserveSpecificStringsInJoin(basePa, ca, joinedArg)
              : joinedArg;
          }
        } else if (ca && !pa) {
          prev.args[ai] = ca;
        }
      }
      if (thisValue && (prev.thisArg !== thisValue || prev._thisAcc)) {
        if (!prev.thisArg) {
          prev.thisArg = thisValue;
        } else {
          if (!prev._thisAcc) {
            prev._thisAcc = [prev.thisArg];
            prev._thisSeen = new Set([prev.thisArg]);
          }
          if (!prev._thisSeen.has(thisValue)) {
            prev._thisSeen.add(thisValue);
            prev._thisAcc.push(thisValue);
          }
        }
      }
      if (resolvedMeta && prev.resolved && prev.resolved !== resolvedMeta) {
        const pr = prev.resolved;
        const nextUser = !!(pr.isUserClosure && resolvedMeta.isUserClosure);
        const nextType = pr.targetType || resolvedMeta.targetType || null;
        const nextProp = pr.prop || resolvedMeta.prop || null;
        const nextEff = pr.effect || resolvedMeta.effect || null;
        const nextRet = pr.returnType || resolvedMeta.returnType || null;
        if (nextUser !== pr.isUserClosure || nextType !== pr.targetType ||
            nextProp !== pr.prop || nextEff !== pr.effect || nextRet !== pr.returnType) {
          prev.resolved = Object.freeze({
            isUserClosure: nextUser,
            targetType: nextType,
            prop: nextProp,
            effect: nextEff,
            returnType: nextRet,
          });
        }
      }
      const curPath = ctx.frame.path || null;
      if (prev.pathFormula !== curPath) {
        prev.pathFormula = D.joinPaths(prev.pathFormula, curPath);
      }
      return;
    }

    const text = effMethod
      ? (effType ? effType + '.' + effMethod : effMethod)
      : (instr.calleeName || '<anonymous>');
    const snappedArgs = needsHeapSnapshot
      ? argValues.map(a => snapshotCallArg(state, a, new Set(), new Map()))
      : argValues.slice();
    const rec = {
      callee: {
        text,
        typeName: effType,
        methodName: effMethod,
        calleeName: instr.calleeName || null,
        // Expose the callee's Value so consumers can inspect its
        // labels/assumptionIds without a second lookup.
        value: callee || null,
      },
      resolved: resolvedMeta,
      isConstruct: !!isConstruct,
      args: snappedArgs,
      thisArg: thisValue || null,
      site: loc,
      reachability: 'reachable',    // if we're in transfer, the instr is reachable
      pathFormula: ctx.frame.path || null,
    };
    ctx.dedup.callsByKey.set(ck, rec);
    if (uCache) uCache.set(instr, { effType, loc, rb: curRb, rec });
    ctx.calls.push(rec);
  }

  return {
    resolveCallDescriptor,
    snapshotCallArg,
    recordCallSite,
  };
}

module.exports = { createCallSites };
