// pipeline/finalize.js — Stage 3 of the analysis pipeline
//
// Projects per-unit analysis results into the public Trace schema (stripping
// engine-internal value facets via ValueView.projectValue, remapping inline
// HTML locations, merging multi-variant B4 observations), then runs the
// post-pass Z3 refutation, fires streaming finding watchers, evaluates
// rejected assumptions, and delivers warnings to an optional logger.

'use strict';

const { REASONS } = require('../assumptions.js');
const { deepFreeze, markDeepFrozen, freezeMap } = require('../immutable.js');
const D = require('../domain.js');
const { overlayEntries } = D;
const SMT = require('../smt.js');
const HTML = require('../html/tree-builder.js');
const ValueView = require('../value-view.js');
const {
  remapLocation,
  remapHandlerContext,
  remapFlowLocations,
  remapLocationField,
  collectHtmlResources,
} = require('./prepare.js');
const { checkAborted, checkBudget, finalizeProfilerStats, finalizeProbes } = require('./context.js');
const { stampBlockControlTaint, expandControlTaintedFunctions } = require('../taint-sites.js');
const BOUNDS = require('../bounds.js');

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

// Iteratively join two trace-projected Values while preserving `.props` and
// `.entries` snapshots on ObjectRef arguments (so multi-variant `fetch(url, init)`
// and DOM mutations retain all reachable URLs, headers, and bodies instead of
// keeping only the first B4 variant). Strictly iterative; zero recursion.
function joinSnappedValue(rootA, rootB, db) {
  if (!rootA) return rootB;
  if (!rootB) return rootA;
  const isSnappedPair = (x, y) =>
    x && y && x.kind === D.V.OBJECT && y.kind === D.V.OBJECT && x.objId === y.objId &&
    (x.props || y.props || x.entries || y.entries || x.blobContent || y.blobContent);
  if (!isSnappedPair(rootA, rootB)) return D.join(rootA, rootB, db);

  const rootHolder = { result: null };
  const stack = [{ a: rootA, b: rootB, target: rootHolder, key: 'result', phase: 0 }];
  while (stack.length > 0) {
    const fr = stack[stack.length - 1];
    if (!fr.a) { fr.target[fr.key] = fr.b; stack.pop(); continue; }
    if (!fr.b) { fr.target[fr.key] = fr.a; stack.pop(); continue; }
    if (!isSnappedPair(fr.a, fr.b)) {
      fr.target[fr.key] = D.join(fr.a, fr.b, db);
      stack.pop();
      continue;
    }
    if (fr.phase === 0) {
      fr.phase = 1;
      fr.mergedProps = Object.create(null);
      fr.entrySlots = null;
      fr.blobBox = null;
      const pa = fr.a.props || Object.create(null);
      const pb = fr.b.props || Object.create(null);
      const keys = Object.keys(pa);
      for (const k in pb) {
        if (!Object.prototype.hasOwnProperty.call(pa, k)) keys.push(k);
      }
      for (let i = keys.length - 1; i >= 0; i--) {
        const k = keys[i];
        const va = pa[k];
        const vb = pb[k];
        if (va !== undefined && vb !== undefined) {
          stack.push({ a: va, b: vb, target: fr.mergedProps, key: k, phase: 0 });
        } else {
          fr.mergedProps[k] = va !== undefined ? va : vb;
        }
      }
      if (fr.a.entries || fr.b.entries) {
        const order = [];
        const mapA = new Map();
        const mapB = new Map();
        const addToMap = (arr, m) => {
          for (let i = 0; i < arr.length; i++) {
            const e = arr[i];
            if (!mapA.has(e.key) && !mapB.has(e.key)) order.push(e.key);
            m.set(e.key, m.has(e.key) ? D.join(m.get(e.key), e.value, db) : e.value);
          }
        };
        if (fr.a.entries) addToMap(fr.a.entries, mapA);
        if (fr.b.entries) addToMap(fr.b.entries, mapB);
        fr.entryOrder = order;
        fr.entrySlots = Object.create(null);
        for (let i = order.length - 1; i >= 0; i--) {
          const k = order[i];
          const ea = mapA.get(k);
          const eb = mapB.get(k);
          if (ea !== undefined && eb !== undefined) {
            stack.push({ a: ea, b: eb, target: fr.entrySlots, key: k, phase: 0 });
          } else {
            fr.entrySlots[k] = ea !== undefined ? ea : eb;
          }
        }
      }
      if (fr.a.blobContent || fr.b.blobContent) {
        fr.blobBox = { val: null };
        if (fr.a.blobContent && fr.b.blobContent) {
          stack.push({ a: fr.a.blobContent, b: fr.b.blobContent, target: fr.blobBox, key: 'val', phase: 0 });
        } else {
          fr.blobBox.val = fr.a.blobContent || fr.b.blobContent;
        }
      }
      continue;
    }
    stack.pop();
    const base = D.join(fr.a, fr.b, db);
    const extra = { props: Object.freeze(fr.mergedProps) };
    if (fr.entrySlots) {
      const mergedEntries = new Array(fr.entryOrder.length);
      for (let i = 0; i < fr.entryOrder.length; i++) {
        const k = fr.entryOrder[i];
        mergedEntries[i] = Object.freeze({ key: k, value: fr.entrySlots[k] });
      }
      extra.entries = Object.freeze(mergedEntries);
    }
    if (fr.blobBox && fr.blobBox.val) extra.blobContent = fr.blobBox.val;
    fr.target[fr.key] = Object.freeze(Object.assign({}, base, extra));
  }
  return rootHolder.result;
}

function mergeUnitIntoTrace(filename, module, ctx, result, trace, workingFiles, inlineOrigin) {
  const db = ctx.typeDB;

  if (result.exitState && result.exitState.regs) {
    for (const [reg, value] of overlayEntries(result.exitState.regs)) {
      trace.bindings[reg] = ValueView.projectValue(value);
    }
  }

  // Named variable value sets (`trace.mayBe` / `query.valueSetOf`).
  if (ctx.walk.fnMayBe) {
    for (const name in ctx.walk.fnMayBe) {
      const projected = ValueView.projectValue(ctx.walk.fnMayBe[name]);
      trace.mayBe[name] = trace.mayBe[name]
        ? D.join(trace.mayBe[name], projected, db)
        : projected;
    }
  }
  if (module.top && module.top._finalScope && result.exitState && result.exitState.regs) {
    for (const varName in module.top._finalScope) {
      const reg = module.top._finalScope[varName];
      const val = D.getReg(result.exitState, reg);
      if (!val || val.kind === D.V.BOTTOM) continue;
      const projected = ValueView.projectValue(val);
      trace.mayBe[varName] = trace.mayBe[varName]
        ? D.join(trace.mayBe[varName], projected, db)
        : projected;
    }
  }

  // Function index (`fnId -> { id, name, file, location }`) so consumers
  // can resolve `sink.fnId`, `flow.callStack`, `probes`, and `stats.hotspots`
  // without re-parsing source.
  const hasInlineOrigin = inlineOrigin && Object.keys(inlineOrigin).length > 0;
  const remappedLocCache = hasInlineOrigin ? new Map() : null;
  const resolveFrozenLoc = (rawLoc) => {
    if (!rawLoc) return null;
    if (!remappedLocCache || !inlineOrigin[rawLoc.file]) return markDeepFrozen(rawLoc);
    let cached = remappedLocCache.get(rawLoc);
    if (!cached) {
      cached = markDeepFrozen(remapLocation(rawLoc, inlineOrigin));
      remappedLocCache.set(rawLoc, cached);
    }
    return cached;
  };

  for (const fn of module.functions) {
    if (!fn || !fn.id) continue;
    if (!trace.functions[fn.id]) {
      const rawLoc = fn.location || fn.loc || null;
      const loc = rawLoc ? resolveFrozenLoc(rawLoc) : null;
      const file = (loc && loc.file) || (inlineOrigin[filename] || filename);
      trace.functions[fn.id] = markDeepFrozen({
        id: fn.id,
        name: fn.name || null,
        file,
        location: loc,
      });
    }
  }

  // Reachability: record reachability across ALL functions in the
  // module (top-level, nested functions, and callbacks), remapping
  // inline-script filenames back to their originating HTML file.
  const reachMap = trace.reachability;
  const srcMap = module.sourceMap;
  const recordReachLoc = (rawLoc, status) => {
    if (!rawLoc) return;
    const loc = resolveFrozenLoc(rawLoc);
    const prev = reachMap.get(loc);
    if (prev === status || prev === 'reachable') return;
    reachMap.set(loc, status);
  };
  const reachedBlocksSet = ctx.walk.reachedBlocks;
  for (let fi = 0; fi < module.functions.length; fi++) {
    const fn = module.functions[fi];
    if (!fn || !fn.cfg) continue;
    const isTop = fn === module.top;
    const fnPrefix = fn.id + ':';
    for (const [blockId, block] of fn.cfg.blocks) {
      const reached = (isTop && result.blockVariants.has(blockId) && result.blockVariants.get(blockId).length > 0) ||
        !!(reachedBlocksSet && reachedBlocksSet.has(fnPrefix + blockId));
      const status = reached ? 'reachable' : 'unreachable';
      const instrs = block.instructions;
      let lastRawLoc = null;
      for (let ii = 0; ii < instrs.length; ii++) {
        const rawLoc = srcMap.get(instrs[ii]._id);
        if (rawLoc && rawLoc !== lastRawLoc) {
          lastRawLoc = rawLoc;
          recordReachLoc(rawLoc, status);
        }
      }
      if (block.terminator) {
        const rawLoc = srcMap.get(block.terminator._id);
        if (rawLoc && rawLoc !== lastRawLoc) {
          recordReachLoc(rawLoc, status);
        }
      }
    }
  }

  // Copy taint flows emitted during the walk into the trace.
  // `watchers.onFinding` is fired after Z3 post-pass refutation
  // so streaming consumers never receive refuted dead-branch flows.
  for (const flow of ctx.taintFlows) {
    remapFlowLocations(flow, inlineOrigin);
    flow.id = trace.taintFlows.length + 1;
    trace.taintFlows.push(flow);
  }

  // Taint escapes: same location remapping; ids are trace-global,
  // and `expression` is the source text of the call / assignment.
  for (const esc of ctx.taintEscapes) {
    const rawSite = esc.site;
    const srcText = rawSite && rawSite.file != null ? workingFiles[rawSite.file] : null;
    esc.expression = (typeof srcText === 'string' && rawSite.pos != null && rawSite.endPos != null)
      ? srcText.slice(rawSite.pos, rawSite.endPos)
      : null;
    esc.site = remapLocation(rawSite, inlineOrigin);
    for (const s of esc.source) {
      if (s && s.location) s.location = remapLocation(s.location, inlineOrigin);
      if (s && s.handlerContext) s.handlerContext = remapHandlerContext(s.handlerContext, inlineOrigin);
    }
    esc.id = trace.taintEscapes.length + 1;
    trace.taintEscapes.push(esc);
  }

  // Instruction-level taint sites (data- and control-dependent) for
  // `query.attackerSlice()`. Expand control-tainted functions transitively
  // across call edges so callees served from summary cache still stamp their
  // reached blocks, then project with inlineOrigin remapping.
  if (ctx.walk.ctrlTaintedFns && ctx.walk.ctrlTaintedFns.size > 0) {
    const expandedCtrl = expandControlTaintedFunctions(ctx.walk.ctrlTaintedFns, ctx.walk.fnCallees);
    if (expandedCtrl.size > 0) {
      const fnById = new Map();
      for (const fn of module.functions) {
        if (fn && fn.id) fnById.set(fn.id, fn);
      }
      for (const [fnId, lbls] of expandedCtrl) {
        const fn = fnById.get(fnId);
        if (!fn || !fn.cfg) continue;
        for (const [blockId] of fn.cfg.blocks) {
          const reached = (fn === module.top && result.blockVariants.has(blockId) && result.blockVariants.get(blockId).length > 0) ||
            !!(ctx.walk.reachedBlocks && ctx.walk.reachedBlocks.has(fn.id + ':' + blockId));
          if (reached) stampBlockControlTaint(ctx, module, fn, blockId, lbls);
        }
      }
    }
  }
  if (ctx.walk.taintSites && ctx.walk.taintSites.size > 0) {
    const dynOriginByFnId = new Map();
    if (module && Array.isArray(module.functions)) {
      for (let i = 0; i < module.functions.length; i++) {
        const fn = module.functions[i];
        if (fn && fn.id && fn.dynamicOrigin) dynOriginByFnId.set(fn.id, fn.dynamicOrigin);
      }
    }
    const siteByKey = new Map();
    for (let i = 0; i < trace.taintSites.length; i++) {
      const prev = trace.taintSites[i];
      const pl = prev.location;
      const pk = (pl ? (pl.file + ':' + pl.line + ':' + pl.col + ':' + pl.pos) : '?') + '|' + prev.fnId + '|' + prev.op;
      siteByKey.set(pk, {
        fnId: prev.fnId,
        op: prev.op,
        hasData: prev.kind === 'data' || prev.kind === 'both',
        hasControl: prev.kind === 'control' || prev.kind === 'both',
        labels: new Set(prev.labels),
        location: pl,
      });
    }
    for (const raw of ctx.walk.taintSites.values()) {
      const baseLoc = (raw.fnId && dynOriginByFnId.has(raw.fnId))
        ? dynOriginByFnId.get(raw.fnId)
        : raw.location;
      const loc = remapLocation(baseLoc, inlineOrigin);
      if (!loc || !loc.file) continue;
      const sk = loc.file + ':' + (loc.line || 0) + ':' + (loc.col || 0) + ':' + (loc.pos != null ? loc.pos : -1) +
        '|' + raw.fnId + '|' + raw.op;
      let acc = siteByKey.get(sk);
      if (!acc) {
        acc = {
          fnId: raw.fnId,
          op: raw.op,
          hasData: raw.hasData,
          hasControl: raw.hasControl,
          labels: new Set(raw.labels),
          location: loc,
        };
        siteByKey.set(sk, acc);
      } else {
        if (raw.hasData) acc.hasData = true;
        if (raw.hasControl) acc.hasControl = true;
        for (const l of raw.labels) acc.labels.add(l);
      }
    }
    const projected = Array.from(siteByKey.values()).map((e) => markDeepFrozen({
      fnId: e.fnId,
      op: e.op,
      kind: e.hasData && e.hasControl ? 'both' : (e.hasData ? 'data' : 'control'),
      labels: markDeepFrozen(Array.from(e.labels).sort()),
      location: markDeepFrozen(e.location),
    }));
    projected.sort((a, b) => {
      if (a.location.file !== b.location.file) return a.location.file < b.location.file ? -1 : 1;
      if ((a.location.line || 0) !== (b.location.line || 0)) return (a.location.line || 0) - (b.location.line || 0);
      if ((a.location.col || 0) !== (b.location.col || 0)) return (a.location.col || 0) - (b.location.col || 0);
      if ((a.location.pos || 0) !== (b.location.pos || 0)) return (a.location.pos || 0) - (b.location.pos || 0);
      if (a.fnId !== b.fnId) return a.fnId < b.fnId ? -1 : 1;
      return a.op < b.op ? -1 : (a.op > b.op ? 1 : 0);
    });
    trace.taintSites = projected;
  }

  if (ctx.symbols && ctx.symbols.table) {
    const symTable = ctx.symbols.table;
    for (const name in symTable) {
      if (trace.symbolTable[name]) continue;
      const entry = Object.assign({}, symTable[name]);
      entry.location = remapLocation(entry.location, inlineOrigin);
      if (entry.handlerContext) {
        entry.handlerContext = remapHandlerContext(entry.handlerContext, inlineOrigin);
      }
      trace.symbolTable[name] = entry;
    }
  }

  if (ctx.symbols && ctx.symbols.children) {
    const symChildren = ctx.symbols.children;
    for (const parent in symChildren) {
      if (!trace.sourceSchema[parent]) {
        trace.sourceSchema[parent] = [];
      }
      const seen = new Set(trace.sourceSchema[parent].map(c => c.name));
      for (const c of symChildren[parent]) {
        if (!seen.has(c.name)) {
          trace.sourceSchema[parent].push(c);
          seen.add(c.name);
        }
      }
    }
  }

  // Merge multi-variant B4 observations at the same `(file, pos, kind)` site
  // so an empty/static 0-iteration loop variant never masks a dynamic/tainted
  // variant or tricks dom-convert into replacing dynamic HTML with `""`.
  const mergedIhBySite = new Map();
  const mergedIhList = [];
  for (const ih of ctx.innerHtmlAssignments) {
    const siteKey = (ih.location ? ih.location.file + ':' + ih.location.pos : '?') +
      '|' + (ih.kind || ih.prop || '');
    const prev = mergedIhBySite.get(siteKey);
    if (prev) {
      if (ih.value) {
        prev.value = prev.value ? D.join(prev.value, ih.value, db) : ih.value;
      }
      if (ih.labels && ih.labels.length > 0) {
        const lset = new Set(prev.labels || []);
        for (const l of ih.labels) lset.add(l);
        prev.labels = Array.from(lset).sort();
      }
    } else {
      const entry = Object.assign({}, ih, {
        labels: Array.isArray(ih.labels) ? ih.labels.slice() : [],
      });
      mergedIhBySite.set(siteKey, entry);
      mergedIhList.push(entry);
    }
  }
  for (const ih of mergedIhList) {
    if (ih.value) ih.value = ValueView.projectValue(ih.value);
    const v = ih.value;
    if (v && v.kind === D.V.CONCRETE && typeof v.value === 'string') {
      ih.parsedHtml = HTML.parse(v.value);
      ih.htmlTokens = HTML.tokenize(v.value);
      ih.concrete = v.value;
    } else {
      ih.parsedHtml = null;
      ih.htmlTokens = null;
      ih.concrete = null;
    }
    remapLocationField(ih, inlineOrigin);
    trace.innerHtmlAssignments.push(ih);
  }

  const mergedCallByKey = new Map();
  const dedupCalls = [];
  for (const c of ctx.calls) {
    if (c._argAcc) {
      for (let ai = 0; ai < c._argAcc.length; ai++) {
        const acc = c._argAcc[ai];
        if (acc && acc.length > 0) {
          c.args[ai] = acc.length === 1 ? acc[0] : D.joinMany(acc, db);
        }
      }
      delete c._argAcc;
      delete c._argSeen;
    }
    if (c._thisAcc) {
      c.thisArg = c._thisAcc.length === 1 ? c._thisAcc[0] : D.joinMany(c._thisAcc, db);
      delete c._thisAcc;
      delete c._thisSeen;
    }
    if (c.site) c.site = remapLocation(c.site, inlineOrigin);
    let xhrExtraKey = '';
    const ceff = c.resolved && c.resolved.effect;
    if (ceff && ceff.kind === 'network-request') {
      const singleRecvId = (c.thisArg && c.thisArg.kind === D.V.OBJECT && c.thisArg.objId)
        ? c.thisArg.objId : '';
      if (ceff.transport === 'XMLHttpRequest' && ceff.xhrOp) {
        if (singleRecvId) xhrExtraKey += '|xhr=' + singleRecvId;
        if (ceff.xhrOp === 'setRequestHeader' &&
            Array.isArray(c.args) && c.args.length > 0 && c.args[0] &&
            c.args[0].kind === D.V.CONCRETE && typeof c.args[0].value === 'string') {
          xhrExtraKey += '|hdr=' + c.args[0].value.toLowerCase();
        }
      } else if (ceff.transport === 'NodeClientRequest' && ceff.reqOp) {
        if (singleRecvId) xhrExtraKey += '|req=' + singleRecvId;
        if (ceff.reqOp === 'setHeader' &&
            Array.isArray(c.args) && c.args.length > 0 && c.args[0] &&
            c.args[0].kind === D.V.CONCRETE && typeof c.args[0].value === 'string') {
          xhrExtraKey += '|hdr=' + c.args[0].value.toLowerCase();
        }
      }
    }
    const ck = (c.site ? c.site.file + ':' + c.site.pos : '?') +
      '|' + ((c.callee && c.callee.typeName) || '') +
      '|' + ((c.callee && (c.callee.methodName || c.callee.calleeName)) || '') +
      xhrExtraKey;
    const prev = mergedCallByKey.get(ck);
    if (prev) {
      const preserveUrlArgIdx = (ceff && (ceff.kind === 'network-request' || ceff.kind === 'resource-load') &&
        typeof ceff.urlArg === 'number') ? ceff.urlArg : -1;
      const preserveMethodArgIdx = (ceff && ceff.kind === 'network-request' &&
        ceff.transport === 'XMLHttpRequest' && !ceff.xhrOp) ? 0 : -1;
      const maxLen = Math.max((prev.args && prev.args.length) || 0, (c.args && c.args.length) || 0);
      const nextArgs = new Array(maxLen);
      for (let ai = 0; ai < maxLen; ai++) {
        const pa = prev.args && ai < prev.args.length ? prev.args[ai] : null;
        const ca = c.args && ai < c.args.length ? c.args[ai] : null;
        if (pa && ca) {
          const joinedArg = joinSnappedValue(pa, ca, db);
          nextArgs[ai] = (ai === preserveUrlArgIdx || ai === preserveMethodArgIdx)
            ? preserveSpecificStringsInJoin(pa, ca, joinedArg)
            : joinedArg;
        } else {
          nextArgs[ai] = pa || ca;
        }
      }
      prev.args = nextArgs;
      if (c.thisArg) {
        prev.thisArg = prev.thisArg ? D.join(prev.thisArg, c.thisArg, db) : c.thisArg;
      }
      if (c.resolved) {
        const pr = prev.resolved;
        if (!pr) {
          prev.resolved = c.resolved;
        } else {
          prev.resolved = Object.freeze({
            isUserClosure: !!(pr.isUserClosure && c.resolved.isUserClosure),
            targetType: pr.targetType || c.resolved.targetType || null,
            prop: pr.prop || c.resolved.prop || null,
            effect: pr.effect || c.resolved.effect || null,
            returnType: pr.returnType || c.resolved.returnType || null,
          });
        }
      }
      prev.pathFormula = D.joinPaths(prev.pathFormula, c.pathFormula);
    } else {
      const entry = Object.assign({}, c, {
        args: Array.isArray(c.args) ? c.args.slice() : [],
      });
      mergedCallByKey.set(ck, entry);
      dedupCalls.push(entry);
      trace.calls.push(entry);
    }
  }
  for (const entry of dedupCalls) {
    if (Array.isArray(entry.args)) {
      for (let ai = 0; ai < entry.args.length; ai++) {
        if (entry.args[ai]) entry.args[ai] = ValueView.projectValue(entry.args[ai], inlineOrigin);
      }
    }
    if (entry.thisArg) entry.thisArg = ValueView.projectValue(entry.thisArg, inlineOrigin);
    if (entry.callee && entry.callee.value) {
      entry.callee = Object.assign({}, entry.callee, {
        value: ValueView.projectValue(entry.callee.value, inlineOrigin),
      });
    }
  }

  const seenStrKeys = new Set();
  for (const s of ctx.stringLiterals) {
    if (s.site) s.site = remapLocation(s.site, inlineOrigin);
    remapLocationField(s, inlineOrigin);
    const sk = (s.site ? s.site.file + ':' + s.site.pos : '?') + '|' + (s.context || '') + '|' + s.value;
    if (seenStrKeys.has(sk)) continue;
    seenStrKeys.add(sk);
    trace.stringLiterals.push(s);
  }

  const mergedDomByKey = new Map();
  const dedupDom = [];
  for (const d of ctx.domMutations) {
    if (d.site) d.site = remapLocation(d.site, inlineOrigin);
    const isSetAttrNS = d.category === 'method' && (d.kind === 'setAttributeNS' || d.method === 'setAttributeNS');
    const attrIdx = isSetAttrNS ? 1 : 0;
    const argKey = (d.category === 'method' && Array.isArray(d.args) && d.args[attrIdx] && d.args[attrIdx].kind === D.V.CONCRETE)
      ? ('|' + typeof d.args[attrIdx].value + ':' + String(d.args[attrIdx].value))
      : '';
    const nsKey = (isSetAttrNS && Array.isArray(d.args) && d.args[0] && d.args[0].kind === D.V.CONCRETE)
      ? ('|ns=' + typeof d.args[0].value + ':' + String(d.args[0].value))
      : '';
    const dk = (d.site ? d.site.file + ':' + d.site.pos : '?') + '|' + (d.category || '') + '|' + (d.targetType || '') + '|' + (d.kind || '') + '|' + (d.prop || d.method || '') + nsKey + argKey;
    const prev = mergedDomByKey.get(dk);
    if (prev) {
      if (d.value) {
        prev.value = prev.value ? D.join(prev.value, d.value, db) : d.value;
      }
      if (Array.isArray(d.args) || Array.isArray(prev.args)) {
        const maxLen = Math.max((prev.args && prev.args.length) || 0, (d.args && d.args.length) || 0);
        const nextArgs = new Array(maxLen);
        for (let ai = 0; ai < maxLen; ai++) {
          const pa = prev.args && ai < prev.args.length ? prev.args[ai] : null;
          const da = d.args && ai < d.args.length ? d.args[ai] : null;
          nextArgs[ai] = (pa && da) ? joinSnappedValue(pa, da, db) : (pa || da);
        }
        prev.args = nextArgs;
      }
      if (d.target) {
        prev.target = prev.target ? D.join(prev.target, d.target, db) : d.target;
      }
      prev.pathFormula = D.joinPaths(prev.pathFormula, d.pathFormula);
    } else {
      const entry = Object.assign({}, d, Array.isArray(d.args) ? { args: d.args.slice() } : {});
      mergedDomByKey.set(dk, entry);
      dedupDom.push(entry);
      trace.domMutations.push(entry);
    }
  }
  for (const entry of dedupDom) {
    if (entry.value) entry.value = ValueView.projectValue(entry.value);
    if (entry.target) entry.target = ValueView.projectValue(entry.target);
    if (Array.isArray(entry.args)) {
      for (let ai = 0; ai < entry.args.length; ai++) {
        if (entry.args[ai]) entry.args[ai] = ValueView.projectValue(entry.args[ai]);
      }
    }
  }

  const seenWalkedKeys = new Set();
  for (const w of ctx.walkedHtmlSites) {
    if (w.file && inlineOrigin[w.file]) {
      w.file = inlineOrigin[w.file];
    }
    const wk = (w.file || '') + ':' + (w.pos != null ? w.pos : -1);
    if (seenWalkedKeys.has(wk)) continue;
    seenWalkedKeys.add(wk);
    trace.walkedHtmlSites.push(w);
  }

  for (const c of dedupCalls) {
    const calleeId = (c.callee.typeName ? c.callee.typeName + '.' : '') +
      (c.callee.methodName || c.callee.calleeName || '<anonymous>');
    if (!trace.callGraph.nodes.some(n => n.id === calleeId)) {
      trace.callGraph.nodes.push({ id: calleeId, kind: 'callee' });
    }
    const callerId = filename;
    if (!trace.callGraph.nodes.some(n => n.id === callerId)) {
      trace.callGraph.nodes.push({ id: callerId, kind: 'file' });
    }
    trace.callGraph.edges.push({
      from: callerId,
      to: calleeId,
      site: c.site,
    });
  }
}

const DYN_HTML_SLOT = '\u0007JSA_DYN_SLOT\u0007';
const LOCKED_DYN_HTML_ORIGIN_RE = /^(?:(?:data|blob|filesystem|mediastream):|(?:(?:https?|wss?|ftp):)?\/\/[^/?#\\@\u0000-\u0020]+[/?#])/i;
const CSS_UNCLOSED_FETCH_BEFORE_SLOT_RE = /(?:@import\s+(?:url\(\s*)?["']?[^"')\s;]*|(?:url|(?:-webkit-)?image-set|src)\(\s*["']?[^"')\s]*)$/i;

function lockedOriginPrefixBeforeSlot(rawUrl) {
  if (typeof rawUrl !== 'string') return null;
  const idx = rawUrl.indexOf(DYN_HTML_SLOT);
  if (idx < 0) return rawUrl;
  const cleaned = rawUrl.slice(0, idx)
    .replace(/[\t\n\r]+/g, '')
    .replace(/^[\u0000-\u0020]+/, '');
  if (!cleaned) return null;
  if (LOCKED_DYN_HTML_ORIGIN_RE.test(cleaned)) return cleaned;
  // WHATWG URL §4.3: root-relative `/x` (not `//` or `/\`), query `?`, hash `#`,
  // or a relative prefix containing `/`, `?`, `#`, or a non-scheme character
  // before any `:` or `\` cannot override the document origin.
  if (cleaned.length >= 2 && cleaned[0] === '/' && cleaned[1] !== '/' && cleaned[1] !== '\\') {
    return cleaned;
  }
  if (cleaned[0] === '?' || cleaned[0] === '#') {
    return cleaned;
  }
  if (cleaned[0] !== '/' && cleaned[0] !== '\\') {
    const firstNonScheme = cleaned.search(/[^A-Za-z0-9+.-]/);
    if (firstNonScheme >= 0 && cleaned[firstNonScheme] !== ':' && cleaned[firstNonScheme] !== '\\') {
      return cleaned;
    }
  }
  return null;
}

function collectDynamicHtmlWriteResources(trace) {
  const hr = trace && trace.htmlResources;
  if (!hr) return;
  const seenDirKeys = new Set();
  for (let i = 0; i < hr.directives.length; i++) {
    const d = hr.directives[i];
    if (d) seenDirKeys.add(d.directive + '|' + d.url + '|' + (d.site ? (d.site.file + ':' + d.site.pos) : ''));
  }
  const seenCssMap = new Map();
  const cssDedupKey = (entry) => (
    (entry.site ? (entry.site.file + ':' + entry.site.pos) : '') + '|' +
    (entry.source || '') + '|' + (entry.dynamic ? '1' : '0') + '|' + entry.css
  );
  const pushUniqueCssText = (entry) => {
    if (!entry || typeof entry.css !== 'string') return;
    const ck = cssDedupKey(entry);
    const prev = seenCssMap.get(ck);
    if (!prev) {
      seenCssMap.set(ck, entry);
      hr.cssTexts.push(entry);
    } else if (entry.labels && entry.labels.length > 0) {
      if (!prev.labels) {
        prev.labels = entry.labels.slice();
      } else {
        for (let li = 0; li < entry.labels.length; li++) {
          if (prev.labels.indexOf(entry.labels[li]) < 0) prev.labels.push(entry.labels[li]);
        }
      }
    }
  };
  for (let i = 0; i < hr.cssTexts.length; i++) {
    const c = hr.cssTexts[i];
    if (c && typeof c.css === 'string') seenCssMap.set(cssDedupKey(c), c);
  }
  const ingestDynamicTemplate = (parts, isFragment, site, sourceLabel, srcVal, patExact) => {
    if (!Array.isArray(parts) || parts.length === 0) return;
    let hasHtmlTag = false;
    let synthetic = '';
    for (let i = 0; i < parts.length; i++) {
      const part = parts[i];
      if (typeof part === 'string') {
        if (part.indexOf('<') >= 0) hasHtmlTag = true;
        synthetic += part;
      } else {
        synthetic += DYN_HTML_SLOT;
      }
    }
    if (!hasHtmlTag) return;
    const file = (site && site.file) || '<dynamic>';
    const tokens = HTML.tokenize(synthetic, { context: isFragment ? 'div' : '#document' });
    const tmpHr = {
      directives: [],
      cssTexts: [],
      hasInlineScript: false,
      hasSpeculationRules: false,
      hasInlineStyle: false,
      hasInlineHandler: false,
      hasJavascriptUrl: false,
      hasSrcdoc: false,
    };
    collectHtmlResources(file, tokens, tmpHr, {
      isFragment,
      siteOverride: site || null,
      sourceLabel,
    });
    if (tmpHr.hasInlineScript) hr.hasInlineScript = true;
    if (tmpHr.hasSpeculationRules) hr.hasSpeculationRules = true;
    if (tmpHr.hasInlineStyle) hr.hasInlineStyle = true;
    if (tmpHr.hasInlineHandler) hr.hasInlineHandler = true;
    if (tmpHr.hasJavascriptUrl) hr.hasJavascriptUrl = true;
    if (tmpHr.hasSrcdoc) hr.hasSrcdoc = true;
    const srcLabels = srcVal ? ValueView.labels(srcVal) : [];
    const safeCssSlots = !!(patExact && srcVal && ValueView.hasSafeCssHoles(srcVal));
    for (let i = 0; i < tmpHr.directives.length; i++) {
      const d = tmpHr.directives[i];
      if (!d || typeof d.url !== 'string') continue;
      const safeUrl = lockedOriginPrefixBeforeSlot(d.url);
      if (!safeUrl) {
        const dk = d.directive + '|*|' + (d.site ? (d.site.file + ':' + d.site.pos) : '');
        if (seenDirKeys.has(dk)) continue;
        seenDirKeys.add(dk);
        const entry = {
          directive: d.directive,
          url: '*',
          dynamicWildcard: true,
          site: d.site,
          source: (d.source || sourceLabel || 'html') + '.dynamic',
        };
        if (srcLabels.length > 0) entry.labels = srcLabels;
        hr.directives.push(entry);
        continue;
      }
      const dk = d.directive + '|' + safeUrl + '|' + (d.site ? (d.site.file + ':' + d.site.pos) : '');
      if (seenDirKeys.has(dk)) continue;
      seenDirKeys.add(dk);
      hr.directives.push(safeUrl === d.url ? d : {
        directive: d.directive,
        url: safeUrl,
        site: d.site,
        source: d.source,
      });
    }
    for (let i = 0; i < tmpHr.cssTexts.length; i++) {
      const c = tmpHr.cssTexts[i];
      if (!c || typeof c.css !== 'string') continue;
      if (c.css.indexOf(DYN_HTML_SLOT) < 0) {
        pushUniqueCssText(c);
      } else {
        const segs = c.css.split(DYN_HTML_SLOT);
        let slotInFetch = false;
        let prefixAcc = '';
        for (let si = 0; si < segs.length - 1; si++) {
          prefixAcc += segs[si];
          if (CSS_UNCLOSED_FETCH_BEFORE_SLOT_RE.test(prefixAcc)) {
            slotInFetch = true;
            break;
          }
        }
        // Strip dynamic slots while preserving surrounding static CSS url()/import
        // rules; only widen to dynamic wildcard when slots are not provably CSS-safe
        // or sit inside an unclosed fetch construct.
        const outCss = {
          css: segs.join(' '),
          site: c.site,
          source: c.source,
        };
        if (!safeCssSlots || slotInFetch) {
          outCss.dynamic = true;
          if (srcLabels.length > 0) outCss.labels = srcLabels.slice();
        }
        pushUniqueCssText(outCss);
      }
    }
  };
  const ingestConcreteHtml = (file, tokens, isFragment, site, sourceLabel) => {
    const tmpHr = {
      directives: [],
      cssTexts: [],
      hasInlineScript: false,
      hasSpeculationRules: false,
      hasInlineStyle: false,
      hasInlineHandler: false,
      hasJavascriptUrl: false,
      hasSrcdoc: false,
      hasDynamicHtmlWrite: false,
    };
    collectHtmlResources(file, tokens, tmpHr, {
      isFragment,
      siteOverride: site || null,
      sourceLabel,
    });
    if (tmpHr.hasInlineScript) hr.hasInlineScript = true;
    if (tmpHr.hasSpeculationRules) hr.hasSpeculationRules = true;
    if (tmpHr.hasInlineStyle) hr.hasInlineStyle = true;
    if (tmpHr.hasInlineHandler) hr.hasInlineHandler = true;
    if (tmpHr.hasJavascriptUrl) hr.hasJavascriptUrl = true;
    if (tmpHr.hasSrcdoc) hr.hasSrcdoc = true;
    for (let i = 0; i < tmpHr.directives.length; i++) {
      const d = tmpHr.directives[i];
      if (!d) continue;
      const dk = d.directive + '|' + d.url + '|' + (d.site ? (d.site.file + ':' + d.site.pos) : '');
      if (seenDirKeys.has(dk)) continue;
      seenDirKeys.add(dk);
      hr.directives.push(d);
    }
    for (let i = 0; i < tmpHr.cssTexts.length; i++) {
      pushUniqueCssText(tmpHr.cssTexts[i]);
    }
  };
  const ingestHtmlValue = (val, isFragment, site, sourceLabel, preTokenizedStr, preTokens) => {
    if (!val) {
      hr.hasDynamicHtmlWrite = true;
      return;
    }
    const prims = ValueView.concretePrimitives(val);
    if (prims.complete) {
      const file = (site && site.file) || '<dynamic>';
      for (let i = 0; i < prims.values.length; i++) {
        const x = prims.values[i];
        if (typeof x !== 'string' || !x) continue;
        const tokens = (preTokens && preTokenizedStr === x && isFragment)
          ? preTokens
          : HTML.tokenize(x, { context: isFragment ? 'div' : '#document' });
        ingestConcreteHtml(file, tokens, isFragment, site, sourceLabel);
      }
      return;
    }
    hr.hasDynamicHtmlWrite = true;
    const vars = D.disjunctVariants(val);
    const file = (site && site.file) || '<dynamic>';
    for (let vi = 0; vi < vars.length; vi++) {
      const vr = vars[vi];
      if (!vr) continue;
      const vPrims = ValueView.concretePrimitives(vr);
      if (vPrims.complete) {
        for (let i = 0; i < vPrims.values.length; i++) {
          const x = vPrims.values[i];
          if (typeof x !== 'string' || !x) continue;
          const tokens = HTML.tokenize(x, { context: isFragment ? 'div' : '#document' });
          ingestConcreteHtml(file, tokens, isFragment, site, sourceLabel);
        }
        continue;
      }
      const pat = ValueView.concatPattern(vr);
      if (pat && Array.isArray(pat.parts) && pat.parts.length > 0) {
        ingestDynamicTemplate(pat.parts, isFragment, site, sourceLabel, vr, !!pat.exact);
        continue;
      }
      const fExpr = ValueView.formulaExpr(vr);
      if (fExpr) {
        const prefix = SMT.extractStaticPrefix(fExpr);
        if (prefix && prefix.indexOf('<') >= 0) {
          ingestDynamicTemplate([prefix, null], isFragment, site, sourceLabel, vr, false);
        }
      }
    }
  };

  for (const ih of trace.innerHtmlAssignments || []) {
    if (!ih) continue;
    const tt = ih.targetType || '';
    if (/Script/i.test(tt)) {
      hr.hasInlineScript = true;
      continue;
    }
    if (/Style/i.test(tt)) {
      hr.hasInlineStyle = true;
      const val = ih.value;
      if (val) {
        const prims = ValueView.concretePrimitives(val);
        if (prims.complete) {
          for (let i = 0; i < prims.values.length; i++) {
            if (typeof prims.values[i] === 'string' && prims.values[i].trim()) {
              pushUniqueCssText({ css: prims.values[i], site: ih.location || null, source: 'dom-style-el' });
            }
          }
        } else {
          hr.cssTexts.push({ css: '', dynamic: true, value: val, site: ih.location || null, source: 'dom-style-el' });
        }
      } else {
        pushUniqueCssText({ css: '', dynamic: true, site: ih.location || null, source: 'dom-style-el' });
      }
      continue;
    }
    ingestHtmlValue(ih.value, true, ih.location, 'innerHTML', ih.concrete, ih.htmlTokens);
  }
  for (const c of trace.calls || []) {
    if (!c || c.reachability === 'unreachable') continue;
    const eff = c.resolved && c.resolved.effect;
    if (!eff || eff.kind !== 'html-write') continue;
    if (!eff.inlineHtml) {
      if (eff.method !== 'createContextualFragment') continue;
      if (c.thisArg) {
        const rv = D.disjunctVariants(c.thisArg);
        if (rv.length > 0 && rv.every(v => v && v.domCell === 'celrange:inert')) continue;
      }
    }
    const htmlArg = typeof eff.htmlArg === 'number' ? (c.args && c.args[eff.htmlArg]) : null;
    const scriptsExecutable = eff.method === 'document.write' || eff.method === 'document.writeln' ||
      eff.method === 'createContextualFragment';
    ingestHtmlValue(htmlArg, !scriptsExecutable, c.site, eff.method || 'html-write', null, null);
  }
  for (const m of trace.domMutations || []) {
    if (!m || !/Iframe|Frame/i.test(m.targetType || '')) continue;
    if (m.category === 'property-set' && m.kind === 'srcdoc') {
      hr.hasSrcdoc = true;
      ingestHtmlValue(m.args && m.args[0], false, m.site, 'srcdoc', null, null);
    } else if (m.category === 'method' && (m.kind === 'setAttribute' || m.kind === 'setAttributeNS')) {
      const attrArg = m.kind === 'setAttributeNS' ? (m.args && m.args[1]) : (m.args && m.args[0]);
      const valArg = m.kind === 'setAttributeNS' ? (m.args && m.args[2]) : (m.args && m.args[1]);
      const { values } = ValueView.concreteStrings(attrArg);
      if (values.some(a => a.toLowerCase() === 'srcdoc')) {
        hr.hasSrcdoc = true;
        ingestHtmlValue(valArg, false, m.site, 'srcdoc', null, null);
      }
    }
  }
}

async function finalizeTrace(trace, options, activeSolver, assumptions, accept, smtSkipped, smtTimeoutMs, watchers, inlineOrigin, signal, budgetState, profiler, probeCollector, scheduleProgress) {
  const activeSignal = signal || (options && options.signal) || null;
  const finalizeStart = profiler ? Date.now() : 0;
  checkAborted(activeSignal);
  let effectiveSmtTimeout = smtTimeoutMs;
  let budgetSkippedSmt = false;
  if (budgetState) {
    if (budgetState.exceeded && !budgetState.unitSliceOnly) {
      budgetSkippedSmt = true;
    } else if (budgetState.deadlineMs != null) {
      const rem = budgetState.deadlineMs - Date.now();
      if (rem <= 0) {
        checkBudget(budgetState, null, null, false);
        budgetSkippedSmt = true;
      } else if (rem < effectiveSmtTimeout) {
        effectiveSmtTimeout = rem;
      }
    }
  }
  if (!smtSkipped && !budgetSkippedSmt) {
    await activeSolver.refuteTrace(trace, {
      timeoutMs: effectiveSmtTimeout,
      assumptions,
      signal: activeSignal,
    });
    checkAborted(activeSignal);
  } else if (smtSkipped) {
    assumptions.raise(
      REASONS.SMT_SKIPPED,
      'Z3 post-pass refutation skipped because consumer accepted smt-skipped',
      { file: '<solver>', line: 0, col: 0, pos: 0 }
    );
  }

  collectDynamicHtmlWriteResources(trace);

  if (watchers && typeof watchers.onFinding === 'function') {
    for (const flow of trace.taintFlows) {
      watchers.onFinding(flow);
    }
  }

  trace.assumptions = assumptions.snapshot();
  if (Object.keys(inlineOrigin).length > 0) {
    trace.assumptions = trace.assumptions.map((a) => {
      if (!a || !a.location || !inlineOrigin[a.location.file]) return a;
      const clone = Object.assign({}, a);
      clone.location = remapLocation(a.location, inlineOrigin);
      return Object.freeze(clone);
    });
  }

  for (const a of trace.assumptions) {
    if (!accept.has(a.reason)) {
      trace.rejectedAssumptions.push(a);
    }
  }
  if (trace.rejectedAssumptions.length > 0) {
    trace.partial = true;
  }

  if (trace.partial) {
    const reasons = [];
    if ((budgetState && budgetState.exceeded) ||
        trace.assumptions.some(a => a && a.reason === REASONS.BUDGET_EXCEEDED)) {
      reasons.push('budget-exceeded');
    }
    if (trace.rejectedAssumptions.length > 0) reasons.push('rejected-assumptions');
    if (trace.warnings.length > 0) reasons.push('engine-warning');
    let budgetInfo = null;
    if (budgetState && budgetState.exceeded) {
      const ex = budgetState.exceeded;
      const remappedLoc = ex.loc ? remapLocation(ex.loc, inlineOrigin) : null;
      budgetInfo = Object.freeze({
        kind: ex.kind,
        limit: ex.limit,
        observed: ex.observed,
        isDefault: !!budgetState.isDefault,
        fnId: ex.fnId || null,
        fnName: ex.fnName || null,
        blockId: ex.blockId != null ? ex.blockId : null,
        loc: remappedLoc ? Object.freeze(remappedLoc) : null,
      });
    }
    const cbInfo = (scheduleProgress && scheduleProgress.callbacks)
      ? Object.freeze({
          total: scheduleProgress.callbacks.total,
          completed: scheduleProgress.callbacks.completed,
          remaining: scheduleProgress.callbacks.remaining,
        })
      : null;
    trace.partialInfo = Object.freeze({
      reasons: Object.freeze(reasons),
      budget: budgetInfo,
      phase: (scheduleProgress && scheduleProgress.phase) || (budgetInfo ? 'top-level' : null),
      activeFnId: (budgetInfo && budgetInfo.fnId) || (scheduleProgress && scheduleProgress.activeFnId) || null,
      callbacks: cbInfo,
      rejectedCount: trace.rejectedAssumptions.length,
      warningCount: trace.warnings.length,
    });
  } else {
    trace.partialInfo = null;
  }

  if (probeCollector) {
    trace.probes = finalizeProbes(probeCollector, remapLocation, inlineOrigin);
  }

  if (profiler) {
    profiler.stages.finalizeMs = Date.now() - finalizeStart;
    trace.stats = finalizeProfilerStats(profiler, budgetState, trace, inlineOrigin);
  }

  // A library does not write to the console. Warnings are data
  // (`trace.warnings`, each mirrored by a soundness assumption and
  // `trace.partial`); a consumer that wants them logged passes
  // `options.logger(warning)`.
  if (typeof options.logger === 'function') {
    for (const w of trace.warnings) options.logger(w);
  }

  if (trace.reachability instanceof Map) {
    trace.reachability = markDeepFrozen(freezeMap(trace.reachability));
  }
  if (trace.functions && typeof trace.functions === 'object') {
    markDeepFrozen(trace.functions);
  }

  return deepFreeze(trace);
}

module.exports = {
  mergeUnitIntoTrace,
  finalizeTrace,
};
