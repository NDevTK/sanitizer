// transfer/sinks/taint-flows.js — message-origin trust entailment, taint
// source attribution, and TaintFlow emission for writes and calls extracted
// from transfer/sinks.js.
//
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const D = require('../../domain.js');
const TDB = require('../../typedb.js');
const SMT = require('../../smt.js');
const TF = require('../../taint-facts.js');
const GEN = require('../../generations.js');

function createTaintFlows(deps, hooks) {
  const {
    hasOwn, dbType, unwrapPromiseValue,
    extractStringCandidates, classifyBlobMime,
  } = deps;
  const {
    extractValueFormula, resolveCallDescriptor,
    resolveTagFromType, sourceDeliveryForLabel,
  } = hooks;

  // --- Message-origin trust ------------------------------------------------
  //
  // Data of a cross-document message is attacker-controlled unless the
  // handler checked who sent it. That check is an ordinary PATH fact:
  // `ev.origin` is a symbolic string, the comparison constrains it on
  // the branch edges, and at the sink the message data is trusted only
  // if the path condition ENTAILS that the origin of the very event the
  // data came from equals the page's own origin (or, when the TypeDB
  // opts in with `trustConcreteOrigins`, a concrete origin literal /
  // allowlist member). Joins are sound by construction (a path that is the
  // disjunction of a checked and an unchecked route does not entail it),
  // and `indexOf` / `startsWith` / `endsWith` / unanchored-regex tests
  // never produce the required equality.
  //
  // The TypeDB names the mechanism (`originChecks`: the taint label of
  // message data and the delivery code of the sender-origin property).
  function isFromTrustedOrigin(ctx, value) {
    const oc = ctx.typeDB && ctx.typeDB.originChecks;
    if (!oc || !ctx.frame.path) return false;
    const variants = D.disjunctVariants(value);
    let any = false;
    for (let i = 0; i < variants.length; i++) {
      const v = variants[i];
      if (!v || !v.labels || v.labels.size === 0) continue;
      any = true;
      for (const l of v.labels) if (l !== oc.label) return false;
      const f = v.formula;
      if (!f || !f.sorts || f.witnessOnly) return false;
      const events = messageEventsOf(ctx, f, oc);
      if (!events || events.size === 0) return false;
      for (const ev of events) {
        const originSyms = ctx.symbols.originSymsByEvent[ev];
        if (!originSyms || !pathEntailsTrustedOrigin(ctx, ctx.frame.path, originSyms)) return false;
      }
    }
    return any;
  }

  // The events whose data the symbols of `formula` denote; null when a
  // symbol is not (current-invocation) message data.
  function messageEventsOf(ctx, formula, oc) {
    const table = ctx.symbols.table;
    const events = new Set();
    const seen = new Set();
    const work = [];
    for (const s in formula.sorts) work.push(s);
    while (work.length > 0) {
      const name = work.pop();
      if (seen.has(name)) continue;
      seen.add(name);
      const meta = table[name];
      if (!meta) return null;
      // A value stored by an earlier invocation is not this event's data.
      if (GEN.isInstance(ctx, name)) return null;
      if (meta.parent) { work.push(meta.parent); continue; }
      let viaSource = false;
      for (const mk in meta) {
        if (!(mk.length > 11 && mk.endsWith('SourceSorts')) || !meta[mk]) continue;
        for (const sn in meta[mk]) { work.push(sn); viaSource = true; }
      }
      if (viaSource) continue;
      if (meta.label !== oc.label || !meta.eventKey) return null;
      events.add(meta.eventKey);
    }
    return events;
  }

  // Does `path` entail `origin == <trusted origin>` for one of the
  // symbols in `originSyms`? Structural entailment over the path AST:
  // a conjunction entails it if some conjunct does, a disjunction only
  // if every disjunct does.
  function pathEntailsTrustedOrigin(ctx, path, originSyms) {
    const root = SMT.astOf(path);
    if (!root) return false;
    const quotedOrigins = new Set();
    for (let i = 0; i < originSyms.length; i++) quotedOrigins.add(SMT.mkSym(originSyms[i], 'String').ast.sym);
    const isOriginSym = (n) => !!(n && n.sym !== undefined && n.piped && quotedOrigins.has(n.sym));
    const isTrustedTerm = (n) => {
      if (!n) return false;
      if (n.lit !== undefined) {
        return ctx.typeDB.originChecks.trustConcreteOrigins === true &&
          /^[a-z][a-z0-9+.-]*:\/\/[^\/?#\s@\\]+$/i.test(n.lit);
      }
      if (n.sym !== undefined && n.piped) {
        const meta = ctx.symbols.table[SMT._internals.unquoteName('|' + n.sym + '|')];
        const self = ctx.typeDB.originChecks.selfOrigin || [];
        if (!meta) return false;
        for (let i = 0; i < self.length; i++) {
          if (meta.typeName === self[i].type && meta.prop === self[i].prop) return true;
        }
      }
      return false;
    };
    const atom = (n) => {
      if (!n || n.op !== '=' || !Array.isArray(n.args) || n.args.length !== 2) return false;
      return (isOriginSym(n.args[0]) && isTrustedTerm(n.args[1])) ||
        (isOriginSym(n.args[1]) && isTrustedTerm(n.args[0]));
    };
    // Post-order evaluation with an explicit stack.
    const result = new Map();
    const stack = [root];
    while (stack.length > 0) {
      const n = stack[stack.length - 1];
      if (result.has(n)) { stack.pop(); continue; }
      if (n && (n.op === 'and' || n.op === 'or') && Array.isArray(n.args)) {
        let pending = false;
        for (let i = 0; i < n.args.length; i++) {
          if (!result.has(n.args[i])) { stack.push(n.args[i]); pending = true; }
        }
        if (pending) continue;
        stack.pop();
        let r = n.op === 'or';
        for (let i = 0; i < n.args.length; i++) {
          const c = result.get(n.args[i]);
          if (n.op === 'and') { if (c) r = true; } else if (!c) r = false;
        }
        result.set(n, n.args.length > 0 && r);
        continue;
      }
      stack.pop();
      // `(not (not A))` / `(not (distinct a b))`.
      if (n && n.op === 'not' && n.args && n.args.length === 1 && n.args[0] &&
          n.args[0].op === 'distinct' && n.args[0].args && n.args[0].args.length === 2) {
        result.set(n, atom({ op: '=', args: n.args[0].args }));
      } else {
        result.set(n, atom(n));
      }
    }
    return result.get(root) === true;
  }

  // Pure source attribution: resolve `{ source, assumptionIds, pathFormula, deliveriesByLabel }`
  // for a tainted Value at `loc` without mutating `ctx.taintFlows`, dedup maps, or flow ids.
  // Returns `null` when `value` has no taint labels or is proven from a trusted origin.
  function attributeTaintSources(ctx, loc, value, precomputedFormula, savedCtx) {
    if (!value || !value.labels || value.labels.size === 0) return null;
    if (isFromTrustedOrigin(ctx, value)) return null;
    const vf = precomputedFormula !== undefined ? precomputedFormula : extractValueFormula(value);
    const effHandlerCtx = savedCtx ? savedCtx.handlerContext : (ctx.frame.handlerContext || null);
    const effStateAssumpIds = savedCtx ? savedCtx.stateAssumptionIds : ctx.step.stateAssumptionIds;
    const effPath = savedCtx ? savedCtx.path : (ctx.frame.path || null);
    const deliveriesByLabel = Object.create(null);
    function addLabelDelivery(lbl, deliv, queryParam, storageKey, cookieKey) {
      if (!lbl || !deliv) return;
      if (!deliveriesByLabel[lbl]) deliveriesByLabel[lbl] = [];
      const qp = queryParam || null;
      const sk = storageKey || null;
      const ck = cookieKey || null;
      if (!deliveriesByLabel[lbl].some(e => e.delivery === deliv && e.queryParam === qp && e.storageKey === sk && e.cookieKey === ck)) {
        deliveriesByLabel[lbl].push({ delivery: deliv, queryParam: qp, storageKey: sk, cookieKey: ck });
      }
    }
    if (vf && vf.sorts) {
      for (const symName in vf.sorts) {
        const meta = ctx.symbols.table[symName];
        if (meta && meta.label && meta.delivery) {
          addLabelDelivery(meta.label, meta.delivery, meta.queryParam || null, meta.storageKey || null, meta.cookieKey || null);
        }
      }
    }
    if (value.assumptionIds) {
      for (let i = 0; i < value.assumptionIds.length; i++) {
        const rec = ctx.symbols.deliveryByAssumptionId[value.assumptionIds[i]];
        if (rec && rec.label && rec.delivery) {
          addLabelDelivery(rec.label, rec.delivery, rec.queryParam || null, rec.storageKey || null, rec.cookieKey || null);
        }
      }
    }
    const prov = (value.provenance && value.provenance.length > 0) ? value.provenance : [loc];
    const source = [];
    for (const label of value.labels) {
      const delivs = deliveriesByLabel[label];
      if (delivs && delivs.length > 0) {
        for (const d of delivs) {
          const srcEntry = {
            label,
            location: prov[prov.length - 1] || loc,
            delivery: d.delivery,
            handlerContext: effHandlerCtx,
          };
          if (d.queryParam) srcEntry.queryParam = d.queryParam;
          if (d.storageKey) srcEntry.storageKey = d.storageKey;
          if (d.cookieKey) srcEntry.cookieKey = d.cookieKey;
          source.push(srcEntry);
        }
      } else {
        source.push({
          label,
          location: prov[prov.length - 1] || loc,
          delivery: sourceDeliveryForLabel(ctx, label),
          handlerContext: effHandlerCtx,
        });
      }
    }
    const valueAssumptionIds = [];
    if (value.assumptionIds && value.assumptionIds.length > 0) {
      const seenV = new Set();
      for (let i = 0; i < value.assumptionIds.length; i++) {
        const id = value.assumptionIds[i];
        if (!seenV.has(id)) { seenV.add(id); valueAssumptionIds.push(id); }
      }
    }
    const reachabilityAssumptionIds = [];
    if (effStateAssumpIds && effStateAssumpIds.length > 0) {
      const seenB = new Set();
      for (let i = 0; i < effStateAssumpIds.length; i++) {
        const id = effStateAssumpIds[i];
        if (!seenB.has(id)) { seenB.add(id); reachabilityAssumptionIds.push(id); }
      }
    }
    const assumptionIds = valueAssumptionIds.slice();
    if (reachabilityAssumptionIds.length > 0) {
      const seen = new Set(assumptionIds);
      for (const id of reachabilityAssumptionIds) {
        if (!seen.has(id)) { seen.add(id); assumptionIds.push(id); }
      }
    }
    return {
      source,
      assumptionIds,
      valueAssumptionIds,
      reachabilityAssumptionIds,
      pathFormula: effPath,
      deliveriesByLabel,
    };
  }

  function copyLocObj(rawLoc) {
    if (!rawLoc) return null;
    const copy = {
      file: rawLoc.file || null,
      line: rawLoc.line || 0,
      col: rawLoc.col || 0,
      pos: rawLoc.pos || 0,
    };
    if (rawLoc.endPos != null) copy.endPos = rawLoc.endPos;
    return copy;
  }

  function buildFlowCallStack(ctx) {
    const stack = ctx && ctx.walk && Array.isArray(ctx.walk.fnStack) ? ctx.walk.fnStack : null;
    if (!stack || stack.length === 0) return [];
    const callerStack = ctx && ctx.walk && Array.isArray(ctx.walk.callerRegsStack)
      ? ctx.walk.callerRegsStack
      : null;
    const sourceMap = ctx && ctx.module && ctx.module.sourceMap ? ctx.module.sourceMap : null;
    const callSites = new Array(stack.length);
    if (callerStack && callerStack.length > 0 && sourceMap) {
      let ci = callerStack.length - 1;
      for (let i = stack.length - 1; i >= 1 && ci >= 0; i--) {
        const prevFn = stack[i - 1];
        let matched = null;
        for (let probe = ci; probe >= 0; probe--) {
          const entry = callerStack[probe];
          if (!entry) continue;
          if (!entry.callerFn || (prevFn && entry.callerFn.id === prevFn.id)) {
            matched = entry;
            ci = probe - 1;
            break;
          }
        }
        if (matched && matched.callInstr && matched.callInstr._id != null) {
          const rawCallLoc = sourceMap.get(matched.callInstr._id);
          if (rawCallLoc) callSites[i] = copyLocObj(rawCallLoc);
        }
      }
    }
    const out = new Array(stack.length);
    for (let i = 0; i < stack.length; i++) {
      const fn = stack[i];
      const rawLoc = fn && (fn.location || fn.loc) ? (fn.location || fn.loc) : null;
      out[i] = {
        fnId: (fn && fn.id) || null,
        name: (fn && fn.name) || null,
        location: copyLocObj(rawLoc),
        callSite: callSites[i] || null,
      };
    }
    return out;
  }

  function extractCallerCallSites(callStack, sinkLoc) {
    if (!Array.isArray(callStack) || callStack.length === 0) return [];
    const sinkFile = sinkLoc && sinkLoc.file ? sinkLoc.file : null;
    const seen = new Set();
    const out = [];
    for (let i = callStack.length - 1; i >= 0; i--) {
      const cs = callStack[i] && callStack[i].callSite;
      if (!cs || !cs.file || !cs.line) continue;
      if (sinkFile && cs.file === sinkFile) continue;
      const k = cs.file + ':' + cs.line + ':' + (cs.col || 0);
      if (seen.has(k)) continue;
      seen.add(k);
      out.push(cs);
    }
    return out;
  }

  function summarizeSinkValue(val) {
    if (!val || typeof val !== 'object') {
      return {
        kind: null,
        typeName: null,
        typeNames: [],
        variantCount: 0,
        sanitizedFor: [],
        labels: [],
      };
    }
    const vars = D.disjunctVariants(val);
    const tnSet = new Set();
    for (let i = 0; i < vars.length; i++) {
      const v = vars[i];
      if (!v) continue;
      const tns = D.allTypeNames(v);
      if (tns && tns.length > 0) {
        for (let j = 0; j < tns.length; j++) {
          if (tns[j]) tnSet.add(tns[j]);
        }
      } else if (v.typeName) {
        tnSet.add(v.typeName);
      }
    }
    const typeNames = Array.from(tnSet).sort();
    const san = [];
    if (val.sanitizedFor && val.sanitizedFor.size > 0) {
      for (const f of val.sanitizedFor) {
        if (typeof f === 'string') san.push(f);
      }
      san.sort();
    }
    const lbls = [];
    if (val.labels && val.labels.size > 0) {
      for (const l of val.labels) {
        if (typeof l === 'string') lbls.push(l);
      }
      lbls.sort();
    }
    return {
      kind: val.kind || null,
      typeName: val.typeName || (typeNames.length === 1 ? typeNames[0] : null),
      typeNames,
      variantCount: vars.length,
      sanitizedFor: san,
      labels: lbls,
    };
  }

  function mergeSinkValueSummary(prev, next) {
    if (!prev) return next;
    if (!next) return prev;
    const tnSet = new Set(prev.typeNames || []);
    for (const t of (next.typeNames || [])) tnSet.add(t);
    const typeNames = Array.from(tnSet).sort();
    const nextSanSet = new Set(next.sanitizedFor || []);
    const sanitizedFor = (prev.sanitizedFor || []).filter(s => nextSanSet.has(s));
    const lblSet = new Set(prev.labels || []);
    for (const l of (next.labels || [])) lblSet.add(l);
    const labels = Array.from(lblSet).sort();
    const kind = prev.kind === next.kind ? prev.kind : D.V.DISJUNCT;
    const typeName = typeNames.length === 1 ? typeNames[0] : null;
    const variantCount = Math.max(prev.variantCount || 0, next.variantCount || 0);
    const sameArr = (a, b) => a.length === b.length && a.every((x, i) => x === b[i]);
    if (prev.kind === kind && prev.typeName === typeName && prev.variantCount === variantCount &&
        sameArr(prev.typeNames || [], typeNames) &&
        sameArr(prev.sanitizedFor || [], sanitizedFor) &&
        sameArr(prev.labels || [], labels)) {
      return prev;
    }
    return {
      kind,
      typeName,
      typeNames,
      variantCount,
      sanitizedFor,
      labels,
    };
  }

  function formatFlowTrigger(ctx) {
    const trig = ctx && ctx.frame && ctx.frame.callbackTrigger ? ctx.frame.callbackTrigger : null;
    if (!trig) return { phase: 'sync', trigger: null };
    let regSite = null;
    if (trig.registrationSite) {
      regSite = {
        file: trig.registrationSite.file || null,
        line: trig.registrationSite.line || 0,
        col: trig.registrationSite.col || 0,
        pos: trig.registrationSite.pos || 0,
      };
      if (trig.registrationSite.endPos != null) regSite.endPos = trig.registrationSite.endPos;
    }
    return {
      phase: trig.phase || 'callback',
      trigger: {
        kind: trig.kind || 'callback',
        name: trig.name || null,
        event: trig.event || null,
        calleeName: trig.calleeName || null,
        registrationSite: regSite,
      },
    };
  }

  // WHATWG HTML §2.5.3 / RFC 3986 §5.2: a document's fallback base URL is
  // already its own URL (`location.href`, `document.URL`, `document.documentURI`,
  // `document.baseURI`, `location.origin`). Assigning an unmodified direct read
  // of the current document's own URL to `<base href>` (`HTMLBaseElement`) sets
  // the base URL to the identical origin/scheme/path without fetching or
  // executing a script response (unlike `<script src>`).
  function isDirectCurrentDocUrl(ctx, value) {
    if (!ctx || !ctx.symbols || !ctx.symbols.table || !value) return false;
    const vars = D.disjunctVariants(value);
    let sawTainted = false;
    for (let i = 0; i < vars.length; i++) {
      const v = vars[i];
      if (!v || !v.labels || v.labels.size === 0) continue;
      sawTainted = true;
      if (!v.sanitizedFor || !v.sanitizedFor.has(TF.U_PREFIX + 'W')) return false;
      const symName = v.formula && v.formula.symName;
      if (!symName) return false;
      const meta = ctx.symbols.table[symName];
      if (!meta || meta.delivery !== 'location-href') return false;
      const isSelfDocUrl =
        (meta.typeName === 'Location' && (meta.prop === 'href' || meta.prop === 'origin')) ||
        (meta.typeName === 'Document' && (meta.prop === 'URL' || meta.prop === 'documentURI' || meta.prop === 'baseURI')) ||
        (meta.typeName === 'Window' && meta.prop === 'origin');
      if (!isSelfDocUrl) return false;
    }
    return sawTainted;
  }

  function emitTaintFlow(ctx, sinkInfo, sinkLoc, value, targetType, savedCtx) {
    if (!ctx.taintFlows) return;
    if (ctx.taintEnabled === false) return;
    if (!savedCtx && ctx.step && ctx.step.instrSliced) return;
    if (!value || !value.labels || value.labels.size === 0) return;
    ctx.epochs.pathObs = (ctx.epochs.pathObs || 0) + 1;
    ctx.epochs.pathPruned = (ctx.epochs.pathPruned || 0) + 1;
    ctx.epochs.sinkObs = (ctx.epochs.sinkObs || 0) + 1;
    if (isFromTrustedOrigin(ctx, value)) return;
    // A flow is dropped only when the value's sanitizer / guard facts
    // PROVE it inert for this sink class (see src/taint-facts.js): the
    // facts were derived for the exact context the tainted text sits in.
    if (sinkInfo && TF.isInertAtSink(ctx.typeDB, sinkInfo, targetType, value)) return;
    if (sinkInfo && sinkInfo.type === 'url' &&
        (sinkInfo.prop === 'href' || sinkInfo.prop === 'setAttribute(href)') &&
        targetType === 'HTMLBaseElement' &&
        isDirectCurrentDocUrl(ctx, value)) {
      return;
    }
  
    // For Blob/File object URLs flowing directly to navigation / iframe / script /
    // worker sinks, the attacker-controlled payload is the Blob's CONTENT formula
    // (not the `blob:` URL string formula), and the exploit shape matches the
    // Blob MIME / sink destination.
    const blobInfo = value && value.blobInfo ? value.blobInfo : null;
    let effectiveExploit = sinkInfo.exploit || null;
    let valueFormula = extractValueFormula(value);
    if (blobInfo) {
      const isNavOrUrl = effectiveExploit === 'url-javascript-scheme' ||
        sinkInfo.type === 'navigation' || sinkInfo.type === 'url';
      if (effectiveExploit === 'url-script') {
        effectiveExploit = 'js-expression';
        valueFormula = blobInfo.contentFormula || null;
      } else if (blobInfo.kind === 'html' && isNavOrUrl) {
        effectiveExploit = 'html-document-write';
        valueFormula = blobInfo.contentFormula || null;
      } else if (blobInfo.kind === 'svg-xml' && isNavOrUrl) {
        effectiveExploit = 'svg-xml';
        valueFormula = blobInfo.contentFormula || null;
      } else if (blobInfo.kind === 'unknown' && isNavOrUrl) {
        effectiveExploit = 'html-document-write';
        valueFormula = blobInfo.contentFormula || null;
      }
    }
    // Dedup/merge key: one flow per (sinkLoc, sinkType, sinkProp,
    // targetType, effectiveExploit). Multiple taint label subsets
    // (e.g. `url`, `network`, `network+url`) or distinct paths reaching
    // the exact same sink merge their sources, callSites, pathFormula,
    // and valueFormula into one flow rather than emitting duplicate rows.
    const sinkKey = (sinkLoc ? sinkLoc.file + ':' + sinkLoc.pos : '?') +
      '|' + (sinkInfo.type || '') + '|' + (sinkInfo.prop || '') +
      '|' + (targetType || '') + '|' + (effectiveExploit || '');
    const attributed = attributeTaintSources(ctx, sinkLoc, value, valueFormula, savedCtx);
    if (!attributed) return;
    const {
      source: sources,
      assumptionIds: flowIds,
      valueAssumptionIds,
      reachabilityAssumptionIds,
    } = attributed;
    const effPath = savedCtx ? savedCtx.path : (ctx.frame.path || null);
    const effCallStack = savedCtx ? savedCtx.callStack : buildFlowCallStack(ctx);
    const effFnId = savedCtx ? savedCtx.currentFnId : (ctx.step.currentFnId != null ? ctx.step.currentFnId : null);
    const sinkValueSummary = summarizeSinkValue(value);
    const symTable = (ctx && ctx.symbols && ctx.symbols.table) || null;
    const ppSymInfo = (sym) => {
      if (!sym) return { root: '', depth: 1e9 };
      if (!symTable || !symTable[sym]) {
        return { root: String(sym), depth: String(sym).split('.').length };
      }
      let cur = sym;
      let depth = 0;
      const seen = new Set();
      while (cur && symTable[cur] && !seen.has(cur)) {
        seen.add(cur);
        const meta = symTable[cur];
        const parent = meta.parent || meta.splitRoot || null;
        if (!parent || parent === cur) break;
        cur = parent;
        depth++;
      }
      return { root: String(cur), depth };
    };
    const cleanFlowVia = (raw) => {
      if (!Array.isArray(raw) || raw.length === 0) return [];
      const concreteTargets = new Set();
      for (let i = 0; i < raw.length; i++) {
        const s = raw[i];
        if (s && s.kind === 'prototype-pollution' && s.property) concreteTargets.add(s.target);
      }
      const out = [];
      const ppBestIdx = new Map();
      const ppBestDepth = new Map();
      for (let i = 0; i < raw.length; i++) {
        const s = raw[i];
        if (s && s.kind === 'prototype-pollution') {
          if (!s.property && concreteTargets.has(s.target)) continue;
          const kp = Array.isArray(s.keyPath) ? s.keyPath.join('.') : '';
          const wl = s.writeLoc ? (s.writeLoc.file + ':' + s.writeLoc.pos) : '';
          const info = ppSymInfo(s.writeKeySymbol);
          const dk = (s.target || '') + '|' + (s.property || '') + '|' + kp + '|' + wl + '|' + info.root;
          if (ppBestIdx.has(dk)) {
            if (info.depth < ppBestDepth.get(dk)) {
              out[ppBestIdx.get(dk)] = s;
              ppBestDepth.set(dk, info.depth);
            }
            continue;
          }
          ppBestIdx.set(dk, out.length);
          ppBestDepth.set(dk, info.depth);
        }
        out.push(s);
      }
      return out;
    };
    const valVia = D.collectTaintedVia(value);

    const unconstrained = ctx.dedup.unconstrainedFlows;
    const existingFlow = ctx.dedup.emittedFlowsByKey.get(sinkKey);
    if (existingFlow) {
      ctx.epochs.flowEmit = (ctx.epochs.flowEmit || 0) + 1;
      let flowChanged = false;
      if (valVia && valVia.length > 0) {
        const prevVia = existingFlow.via;
        const mergedV = D.mergeVia(prevVia, valVia);
        const nextVia = cleanFlowVia(mergedV);
        if (!prevVia || nextVia.length !== prevVia.length) {
          flowChanged = true;
        } else {
          for (let vi = 0; vi < nextVia.length; vi++) {
            if (nextVia[vi] !== prevVia[vi]) { flowChanged = true; break; }
          }
        }
        existingFlow.via = nextVia;
      }
      const oldPath = existingFlow.pathFormula || null;
      const newPath = effPath;
      const nextPath = D.joinPaths(oldPath, newPath);
      if (nextPath !== oldPath && (nextPath ? nextPath.expr : null) !== (oldPath ? oldPath.expr : null)) {
        flowChanged = true;
      }
      existingFlow.pathFormula = nextPath;
      const oldF = existingFlow.valueFormula || null;
      const newF = valueFormula || null;
      const wasUnconstrained = unconstrained.has(existingFlow);
      if (wasUnconstrained || !newF) {
        if (existingFlow.valueFormula !== null || !wasUnconstrained) flowChanged = true;
        existingFlow.valueFormula = null;
        unconstrained.add(existingFlow);
      } else if (!oldF) {
        if (!wasUnconstrained) flowChanged = true;
        unconstrained.add(existingFlow);
      } else if (oldF.expr !== newF.expr) {
        flowChanged = true;
        if (oldPath && newPath && oldPath.expr !== newPath.expr && oldF.sort === newF.sort) {
          existingFlow.valueFormula = SMT.mkIte(newPath, newF, oldF);
        } else {
          // Two distinct values reach the same sink on unconditional or
          // indistinguishable paths (e.g. Disjunct variants): clear
          // valueFormula rather than pinning to the first variant (which
          // could be unexploitable like `h.slice(0, 0)` and falsely refute
          // a real second variant `h`).
          existingFlow.valueFormula = null;
          unconstrained.add(existingFlow);
        }
      }
      const mergeIdList = (prevList, nextList) => {
        const prevLen = prevList ? prevList.length : 0;
        const idSet = new Set(prevList || []);
        if (nextList) for (const id of nextList) idSet.add(id);
        if (idSet.size !== prevLen) {
          flowChanged = true;
          return Array.from(idSet);
        }
        return prevList || [];
      };
      existingFlow.valueAssumptionIds = mergeIdList(existingFlow.valueAssumptionIds, valueAssumptionIds);
      existingFlow.reachabilityAssumptionIds = mergeIdList(existingFlow.reachabilityAssumptionIds, reachabilityAssumptionIds);
      existingFlow.assumptionIds = mergeIdList(existingFlow.assumptionIds, flowIds);
      const mergedSinkVal = mergeSinkValueSummary(existingFlow.sinkValue, sinkValueSummary);
      if (mergedSinkVal !== existingFlow.sinkValue) {
        existingFlow.sinkValue = mergedSinkVal;
        flowChanged = true;
      }
      // Merge any newly discovered source labels and specific deliveries.
      if (existingFlow.source && Array.isArray(sources)) {
        const seenSrc = new Set();
        const seenLabels = new Set();
        for (const s of existingFlow.source) {
          seenLabels.add(s.label);
          seenSrc.add(s.label + '|' + (s.delivery || '') + '|' + (s.queryParam || '') + '|' + (s.storageKey || '') + '|' + (s.cookieKey || ''));
        }
        for (let si = 0; si < sources.length; si++) {
          const ns = sources[si];
          if (!ns || !ns.label) continue;
          const k = ns.label + '|' + (ns.delivery || '') + '|' + (ns.queryParam || '') + '|' + (ns.storageKey || '') + '|' + (ns.cookieKey || '');
          if (seenSrc.has(k)) continue;
          if (!ns.delivery && seenLabels.has(ns.label)) continue;
          flowChanged = true;
          if (ns.delivery) {
            // Upgrade an existing null-delivery placeholder for this label first.
            const placeholder = existingFlow.source.find(s => s.label === ns.label && !s.delivery);
            if (placeholder) {
              placeholder.delivery = ns.delivery;
              if (ns.queryParam) placeholder.queryParam = ns.queryParam;
              if (ns.storageKey) placeholder.storageKey = ns.storageKey;
              if (ns.cookieKey) placeholder.cookieKey = ns.cookieKey;
              if (ns.handlerContext && !placeholder.handlerContext) placeholder.handlerContext = ns.handlerContext;
              seenSrc.add(k);
              continue;
            }
          }
          seenSrc.add(k);
          seenLabels.add(ns.label);
          existingFlow.source.push(ns);
        }
      }
      const newCallSites = extractCallerCallSites(effCallStack, sinkLoc);
      if (newCallSites.length > 0) {
        if (!Array.isArray(existingFlow.callSites)) existingFlow.callSites = [];
        const seenCs = new Set();
        for (let ci = 0; ci < existingFlow.callSites.length; ci++) {
          const cs = existingFlow.callSites[ci];
          if (cs && cs.file) seenCs.add(cs.file + ':' + (cs.line || 0) + ':' + (cs.col || 0));
        }
        for (let ci = 0; ci < newCallSites.length; ci++) {
          const cs = newCallSites[ci];
          const k = cs.file + ':' + (cs.line || 0) + ':' + (cs.col || 0);
          if (!seenCs.has(k)) {
            seenCs.add(k);
            existingFlow.callSites.push(cs);
            flowChanged = true;
          }
        }
      }
      if (flowChanged) ctx.epochs.flowChanged = (ctx.epochs.flowChanged || 0) + 1;
      if (!savedCtx && ctx.frame) {
        ctx.frame.emittedFlowCalls = (ctx.frame.emittedFlowCalls || 0) + 1;
        if (!ctx.frame.emittedFlows) ctx.frame.emittedFlows = [];
        ctx.frame.emittedFlows.push({
          flow: existingFlow,
          sinkLoc,
          effPath,
          valueFormula: valueFormula || null,
        });
      }
      return;
    }

    const tagName = resolveTagFromType(ctx, targetType);
    const { phase, trigger } = savedCtx ? savedCtx.triggerInfo : formatFlowTrigger(ctx);
    const flow = {
      id: ctx.nextFlowId++,
      source: sources,
      sink: {
        kind: sinkInfo.type,
        prop: sinkInfo.prop,
        targetType: targetType || null,
        elementTag: tagName,
        location: sinkLoc,
        exploit: effectiveExploit,
        fnId: effFnId,
      },
      severity: sinkInfo.severity,
      pathFormula: effPath,  // SMT formula for the block's reachability
      valueFormula: valueFormula || null,    // SMT formula for the value at the sink
      assumptionIds: flowIds,
      valueAssumptionIds,
      reachabilityAssumptionIds,
      callStack: effCallStack,
      callSites: extractCallerCallSites(effCallStack, sinkLoc),
      phase,
      trigger,
      sinkValue: sinkValueSummary,
      via: cleanFlowVia(valVia),
    };
    if (!valueFormula) unconstrained.add(flow);
    ctx.dedup.emittedFlowsByKey.set(sinkKey, flow);
    ctx.taintFlows.push(flow);
    ctx.epochs.flowEmit = (ctx.epochs.flowEmit || 0) + 1;
    ctx.epochs.flowChanged = (ctx.epochs.flowChanged || 0) + 1;
    if (!savedCtx && ctx.frame) {
      ctx.frame.emittedFlowCalls = (ctx.frame.emittedFlowCalls || 0) + 1;
      if (!ctx.frame.emittedFlows) ctx.frame.emittedFlows = [];
      ctx.frame.emittedFlows.push({
        flow,
        sinkLoc,
        effPath,
        valueFormula: valueFormula || null,
      });
    }
  }

  function replayCachedTaintFlows(ctx, emittedFlows, callerPath, callLoc) {
    if (!ctx || !ctx.taintFlows || ctx.taintEnabled === false || !Array.isArray(emittedFlows) || emittedFlows.length === 0) return;
    const unconstrained = ctx.dedup.unconstrainedFlows;
    const stateIds = ctx.step && ctx.step.stateAssumptionIds;
    const effCallStack = buildFlowCallStack(ctx);
    const copiedCallLoc = (callLoc && callLoc.file && callLoc.line) ? copyLocObj(callLoc) : null;
    for (let i = 0; i < emittedFlows.length; i++) {
      const rec = emittedFlows[i];
      if (!rec || !rec.flow) continue;
      const flow = rec.flow;
      const replayPath = rec.useFixedPath
        ? (rec.effPath || null)
        : (rec.pathDelta
            ? (callerPath ? SMT.mkAnd(callerPath, rec.pathDelta) : rec.pathDelta)
            : (callerPath || null));
      ctx.epochs.pathObs = (ctx.epochs.pathObs || 0) + 1;
      ctx.epochs.pathPruned = (ctx.epochs.pathPruned || 0) + 1;
      ctx.epochs.sinkObs = (ctx.epochs.sinkObs || 0) + 1;
      ctx.epochs.flowEmit = (ctx.epochs.flowEmit || 0) + 1;
      let flowChanged = false;
      const oldPath = flow.pathFormula || null;
      const nextPath = D.joinPaths(oldPath, replayPath);
      if (nextPath !== oldPath && (nextPath ? nextPath.expr : null) !== (oldPath ? oldPath.expr : null)) {
        flowChanged = true;
      }
      flow.pathFormula = nextPath;
      const oldF = flow.valueFormula || null;
      const newF = rec.valueFormula || null;
      const wasUnconstrained = unconstrained.has(flow);
      if (wasUnconstrained || !newF) {
        if (flow.valueFormula !== null || !wasUnconstrained) flowChanged = true;
        flow.valueFormula = null;
        unconstrained.add(flow);
      } else if (!oldF) {
        if (!wasUnconstrained) flowChanged = true;
        unconstrained.add(flow);
      } else if (oldF.expr !== newF.expr) {
        flowChanged = true;
        if (oldPath && replayPath && oldPath.expr !== replayPath.expr && oldF.sort === newF.sort) {
          flow.valueFormula = SMT.mkIte(replayPath, newF, oldF);
        } else {
          flow.valueFormula = null;
          unconstrained.add(flow);
        }
      }
      if (stateIds && stateIds.length > 0) {
        const mergeIds = (prevList) => {
          const prevLen = prevList ? prevList.length : 0;
          const idSet = new Set(prevList || []);
          for (let si = 0; si < stateIds.length; si++) idSet.add(stateIds[si]);
          if (idSet.size !== prevLen) {
            flowChanged = true;
            return Array.from(idSet);
          }
          return prevList || [];
        };
        flow.reachabilityAssumptionIds = mergeIds(flow.reachabilityAssumptionIds);
        flow.assumptionIds = mergeIds(flow.assumptionIds);
      }
      const newCallSites = extractCallerCallSites(effCallStack, rec.sinkLoc);
      const sinkFile = rec.sinkLoc && rec.sinkLoc.file ? rec.sinkLoc.file : null;
      if (copiedCallLoc && (!sinkFile || copiedCallLoc.file !== sinkFile)) {
        newCallSites.push(copiedCallLoc);
      }
      if (newCallSites.length > 0) {
        if (!Array.isArray(flow.callSites)) flow.callSites = [];
        const seenCs = new Set();
        for (let ci = 0; ci < flow.callSites.length; ci++) {
          const cs = flow.callSites[ci];
          if (cs && cs.file) seenCs.add(cs.file + ':' + (cs.line || 0) + ':' + (cs.col || 0));
        }
        for (let ci = 0; ci < newCallSites.length; ci++) {
          const cs = newCallSites[ci];
          const k = cs.file + ':' + (cs.line || 0) + ':' + (cs.col || 0);
          if (!seenCs.has(k)) {
            seenCs.add(k);
            flow.callSites.push(cs);
            flowChanged = true;
          }
        }
      }
      if (flowChanged) ctx.epochs.flowChanged = (ctx.epochs.flowChanged || 0) + 1;
      if (ctx.frame) {
        ctx.frame.emittedFlowCalls = (ctx.frame.emittedFlowCalls || 0) + 1;
        if (!ctx.frame.emittedFlows) ctx.frame.emittedFlows = [];
        ctx.frame.emittedFlows.push({
          flow,
          sinkLoc: rec.sinkLoc,
          effPath: replayPath,
          valueFormula: rec.valueFormula || null,
        });
      }
    }
  }

  // WHATWG HTML §4.6.3: assigning `href` / `protocol` / `setAttribute('href', …)`
  // on a freshly-created, unattached `HTMLAnchorElement` or `HTMLAreaElement`
  // (`cel:`) parses the URL without navigating or executing script unless the
  // element is later attached to the document, activated (`click` /
  // `dispatchEvent`), cloned, serialized, or escapes to an opaque call.
  function isDeferrableDetachedAnchor(ctx, state, receiverVal, sinkInfo, targetType) {
    if (!ctx || !ctx.dedup || !state || !state.heap || !receiverVal || !sinkInfo) return null;
    if (sinkInfo.type !== 'url' && sinkInfo.type !== 'navigation') return null;
    const p = (sinkInfo.prop || '').toLowerCase();
    if (p !== 'href' && p !== 'protocol' &&
        p !== 'setattribute(href)' && p !== 'setattributens(href)' &&
        !p.endsWith('.setattribute(href)') && !p.endsWith('.setattributens(href)')) {
      return null;
    }
    const rvs = D.disjunctVariants(receiverVal);
    if (rvs.length !== 1) return null;
    const rv = rvs[0];
    if (!rv || rv.kind !== D.V.OPAQUE || typeof rv.domCell !== 'string' || !rv.domCell.startsWith('cel:')) {
      return null;
    }
    if (rv.typeNames && rv.typeNames.size > 1) return null;
    const effType = rv.typeName || targetType;
    if (effType !== 'HTMLAnchorElement' && effType !== 'HTMLAreaElement') return null;
    const celId = rv.domCell;
    if (ctx.dedup.activatedAnchorCells && ctx.dedup.activatedAnchorCells.has(celId)) return null;
    const cell = D.overlayGet(state.heap, celId);
    if (!cell || (cell.meta && cell.meta.attachedToDoc)) return null;
    return celId;
  }

  function deferOrEmitAnchorFlow(ctx, state, receiverVal, sinkInfo, loc, val, targetType) {
    if (!ctx.taintFlows || ctx.taintEnabled === false || (ctx.step && ctx.step.instrSliced)) return;
    if (!val || !val.labels || val.labels.size === 0) return;
    const celId = isDeferrableDetachedAnchor(ctx, state, receiverVal, sinkInfo, targetType);
    if (!celId) {
      emitTaintFlow(ctx, sinkInfo, loc, val, targetType);
      return;
    }
    const map = ctx.dedup.pendingDetachedAnchorFlows;
    if (!map) {
      emitTaintFlow(ctx, sinkInfo, loc, val, targetType);
      return;
    }
    let list = map.get(celId);
    if (!list) {
      list = [];
      map.set(celId, list);
    }
    const locKey = (loc ? (loc.file + ':' + loc.pos) : '?') + '|' + (sinkInfo.prop || '') + '|' + targetType;
    for (let i = 0; i < list.length; i++) {
      if (list[i].dedupKey === locKey && list[i].value === val) return;
    }
    list.push({
      dedupKey: locKey,
      sinkInfo,
      sinkLoc: loc,
      value: val,
      targetType,
      path: ctx.frame.path || null,
      handlerContext: ctx.frame.handlerContext || null,
      stateAssumptionIds: ctx.step.stateAssumptionIds ? ctx.step.stateAssumptionIds.slice() : null,
      currentFnId: ctx.step.currentFnId != null ? ctx.step.currentFnId : null,
      callStack: buildFlowCallStack(ctx),
      triggerInfo: formatFlowTrigger(ctx),
    });
  }

  function flushDetachedAnchorFlows(ctx, celId) {
    if (!ctx || !ctx.dedup || typeof celId !== 'string' || !celId.startsWith('cel:')) return;
    if (ctx.dedup.activatedAnchorCells) ctx.dedup.activatedAnchorCells.add(celId);
    const map = ctx.dedup.pendingDetachedAnchorFlows;
    if (!map || map.size === 0) return;
    const list = map.get(celId);
    if (!list || list.length === 0) return;
    for (let i = 0; i < list.length; i++) {
      const rec = list[i];
      emitTaintFlow(ctx, rec.sinkInfo, rec.sinkLoc, rec.value, rec.targetType, rec);
    }
  }

  function collectChildCelIdsFromMetaVal(v, out) {
    if (!v || v.kind === D.V.BOTTOM) return;
    const vars = D.disjunctVariants(v);
    for (let i = 0; i < vars.length; i++) {
      const cur = vars[i];
      if (!cur) continue;
      if (cur.kind === D.V.CONCRETE && typeof cur.value === 'string' && cur.value.startsWith('cel:')) {
        out.push(cur.value);
      } else if (cur.kind === D.V.ONE_OF && Array.isArray(cur.values)) {
        for (let j = 0; j < cur.values.length; j++) {
          if (typeof cur.values[j] === 'string' && cur.values[j].startsWith('cel:')) {
            out.push(cur.values[j]);
          }
        }
      }
    }
  }

  function flushDetachedAnchorSubtree(ctx, state, valOrCelId) {
    if (!ctx || !ctx.dedup || !valOrCelId) return;
    const stack = [];
    if (typeof valOrCelId === 'string') {
      if (valOrCelId.startsWith('cel:')) stack.push(valOrCelId);
      else if (valOrCelId.startsWith('celchild:cel:')) stack.push(valOrCelId.slice('celchild:'.length));
    } else {
      const vars = D.disjunctVariants(valOrCelId);
      for (let i = 0; i < vars.length; i++) {
        const v = vars[i];
        if (!v || v.kind !== D.V.OPAQUE || typeof v.domCell !== 'string') continue;
        if (v.domCell.startsWith('cel:')) stack.push(v.domCell);
        else if (v.domCell.startsWith('celchild:cel:')) stack.push(v.domCell.slice('celchild:'.length));
      }
    }
    if (stack.length === 0) return;
    const seen = new Set();
    const heap = state && state.heap ? state.heap : null;
    while (stack.length > 0) {
      const cid = stack.pop();
      if (seen.has(cid)) continue;
      seen.add(cid);
      flushDetachedAnchorFlows(ctx, cid);
      if (heap) {
        const cell = D.overlayGet(heap, cid);
        const kids = cell && cell.meta ? cell.meta.domSubtreeChildren : null;
        if (kids) collectChildCelIdsFromMetaVal(kids, stack);
      }
    }
  }

  // Exact post-analysis escape check for detached `HTMLAnchorElement` /
  // `HTMLAreaElement` (`cel:`) cells: any anchor still reachable from the
  // surviving top-level bindings, global/module heap roots, or registered
  // callback closures can still be attached or activated by later scripts /
  // handlers and is flushed. Function-local temporaries that die unreachable
  // (e.g. `u = createElement("a"); u.href = url; return u.host;`) cannot
  // execute `javascript:` per WHATWG HTML §4.6.3 and are suppressed.
  function flushEscapedDetachedAnchors(ctx, module, exitState) {
    if (!ctx || !ctx.dedup || !exitState) return;
    const pending = ctx.dedup.pendingDetachedAnchorFlows;
    if (!pending || pending.size === 0) return;
    const activated = ctx.dedup.activatedAnchorCells;
    let remaining = 0;
    for (const cid of pending.keys()) {
      if (!activated || !activated.has(cid)) remaining++;
    }
    if (remaining === 0) return;

    const heap = exitState.heap || null;
    const stack = [];
    const seenObjs = new Set();
    const seenCels = new Set();
    const pushVal = (v) => {
      if (v && v.kind !== D.V.BOTTOM) stack.push(v);
    };
    const pushCellContents = (cell) => {
      if (!cell || typeof cell !== 'object') return;
      if (cell.fields) {
        for (const k in cell.fields) pushVal(cell.fields[k]);
      }
      if (cell.getters) {
        for (const k in cell.getters) pushVal(cell.getters[k]);
      }
      if (cell.setters) {
        for (const k in cell.setters) pushVal(cell.setters[k]);
      }
      if (cell.mapVals) {
        for (const k in cell.mapVals) pushVal(cell.mapVals[k]);
      }
      if (cell.mapAnyVal) pushVal(cell.mapAnyVal);
      if (cell.setElems) {
        for (const k in cell.setElems) pushVal(cell.setElems[k]);
      }
      if (cell.setAnyVal) pushVal(cell.setAnyVal);
      if (cell.elemVal) pushVal(cell.elemVal);
      if (cell.meta) {
        if (cell.meta.computedWrite) pushVal(cell.meta.computedWrite);
        for (const mk in cell.meta) {
          if (mk.startsWith('sk:')) pushVal(cell.meta[mk]);
        }
      }
    };

    const topFn = module && module.top;
    if (topFn && topFn._finalScope) {
      for (const name in topFn._finalScope) {
        pushVal(D.getReg(exitState, topFn._finalScope[name]));
      }
    }
    if (topFn && topFn._finalSlotRegs) {
      for (const sk in topFn._finalSlotRegs) {
        const r = topFn._finalSlotRegs[sk];
        if (typeof r === 'string') pushVal(D.getReg(exitState, r));
      }
    }
    if (heap) {
      for (const [k, cell] of D.overlayEntries(heap)) {
        if (typeof k !== 'string' || !cell) continue;
        if (k.startsWith('dom:global:') || k.startsWith('esmod:') || k.startsWith('cjs:')) {
          seenObjs.add(k);
          pushCellContents(cell);
        }
      }
    }
    const cbs = (ctx.events && ctx.events.registeredCallbacks) || [];
    for (let i = 0; i < cbs.length; i++) {
      const cb = cbs[i];
      if (!cb) continue;
      if (cb.callee) pushVal(cb.callee);
      if (cb.thisArg) pushVal(cb.thisArg);
      if (Array.isArray(cb.args)) {
        for (let ai = 0; ai < cb.args.length; ai++) pushVal(cb.args[ai]);
      }
    }

    while (stack.length > 0 && remaining > 0) {
      const cur = stack.pop();
      if (!cur || cur.kind === D.V.BOTTOM) continue;
      if (cur.kind === D.V.DISJUNCT && Array.isArray(cur.variants)) {
        for (let i = 0; i < cur.variants.length; i++) pushVal(cur.variants[i]);
        continue;
      }
      if (cur.kind === D.V.OPAQUE && typeof cur.domCell === 'string') {
        const dc = cur.domCell.startsWith('celchild:cel:')
          ? cur.domCell.slice('celchild:'.length)
          : cur.domCell;
        if (dc.startsWith('cel:') && !seenCels.has(dc)) {
          seenCels.add(dc);
          if (pending.has(dc) && (!activated || !activated.has(dc))) {
            flushDetachedAnchorFlows(ctx, dc);
            remaining--;
          }
          if (heap) {
            const c = D.overlayGet(heap, dc);
            if (c) {
              pushCellContents(c);
              const kids = c.meta ? c.meta.domSubtreeChildren : null;
              if (kids) {
                const kidIds = [];
                collectChildCelIdsFromMetaVal(kids, kidIds);
                for (let ki = 0; ki < kidIds.length; ki++) {
                  const kid = kidIds[ki];
                  if (!seenCels.has(kid)) {
                    stack.push({ kind: D.V.OPAQUE, domCell: kid });
                  }
                }
              }
            }
          }
        }
        continue;
      }
      if (cur.kind === D.V.OBJECT && cur.objId && heap && !seenObjs.has(cur.objId)) {
        seenObjs.add(cur.objId);
        pushCellContents(D.overlayGet(heap, cur.objId));
        continue;
      }
      if (cur.kind === D.V.CLOSURE) {
        if (cur.env) {
          for (const ek in cur.env) pushVal(cur.env[ek]);
        }
        if (cur.fnCell && heap && !seenObjs.has(cur.fnCell)) {
          seenObjs.add(cur.fnCell);
          pushCellContents(D.overlayGet(heap, cur.fnCell));
        }
        continue;
      }
      if (cur.kind === D.V.BOUND_METHOD) {
        if (cur.thisArg) pushVal(cur.thisArg);
        if (cur.target) pushVal(cur.target);
        if (cur.callee) pushVal(cur.callee);
      }
    }
  }

  // --- Sink classification helpers -----------------------------------------
  //
  // Called by applySetProp and applySetIndex to detect
  // tainted-value-reaches-sink patterns. Does nothing if:
  //   - The receiver has no TypeDB type (we don't know what it is).
  //   - The property isn't a sink on the receiver's type chain.
  //   - The value has no taint labels.
  // Otherwise emits a TaintFlow via emitTaintFlow.
  function maybeEmitSinkFlowForWrite(ctx, obj, propName, val, loc, state) {
    if (!ctx.typeDB || !obj) return;
    const typeNames = (obj.typeNames && obj.typeNames.size > 0)
      ? D.allTypeNames(obj)
      : (obj.typeName ? [obj.typeName] : null);
    if (!typeNames) return;
    for (const tn of typeNames) {
      // Writing a property that is itself a taint source (`location.hash`,
      // `document.cookie`, `window.name`) changes what later reads of that
      // source return.
      const writtenDesc = TDB.lookupProp(ctx.typeDB, tn, propName);
      if (writtenDesc && writtenDesc.source) GEN.invalidateSource(ctx, writtenDesc.source);
    }
    if (val && (val._promiseBox || val.resolutionValue)) {
      if (val._promiseBox && ctx && ctx.frame) ctx.frame.observedPromiseBox = true;
      val = unwrapPromiseValue(val);
    }
    if (!val || !val.labels || val.labels.size === 0) return;
    const nodeMayBeElement = obj.domSelfTag !== '#text' &&
      obj.domSelfTag !== '#comment' &&
      obj.domSelfTag !== '#document-fragment';
    let emitted = null;
    for (const tn of typeNames) {
      let sinkInfo = TDB.classifySinkByTypeViaDB(ctx.typeDB, tn, propName);
      let sinkTypeName = tn;
      if (!sinkInfo && tn === 'Node' && nodeMayBeElement) {
        sinkInfo = TDB.classifySinkByTypeViaDB(ctx.typeDB, 'Element', propName);
        if (sinkInfo) sinkTypeName = 'Element';
      }
      if (!sinkInfo) continue;
      if ((obj.typeNames && obj.typeNames.size > 1) || sinkTypeName !== tn) {
        const dedupKey = sinkInfo.type + '|' + sinkInfo.severity + '|' + (sinkInfo.prop || '') + '|' + (sinkInfo.exploit || '');
        if (!emitted) emitted = new Set();
        if (emitted.has(dedupKey)) continue;
        emitted.add(dedupKey);
      }
      deferOrEmitAnchorFlow(ctx, state, obj, sinkInfo, loc, val, sinkTypeName);
    }
  }

  // Conservative sink check for dynamic property writes onto a typed
  // `V.OPAQUE` DOM object (`el[dynKey] = tainted`, `Reflect.set(el, dynKey, tainted)`,
  // `Object.assign(el, opaqueTainted)`). Walks each nominal type in
  // `D.allTypeNames(target)`'s TypeDB inheritance chain iteratively and emits a
  // single flow for the highest-priority writable sink property where `val` is
  // not provably inert.
  const SINK_KIND_PRIORITY = Object.freeze({
    code: 5,
    html: 4,
    url: 3,
    navigation: 3,
    css: 2,
    origin: 1,
  });

  function maybeEmitDynamicDomWriteSink(ctx, target, val, loc, propLabel) {
    if (!ctx.typeDB || !target) return false;
    const baseTypeNames = (target.typeNames && target.typeNames.size > 0)
      ? Array.from(D.allTypeNames(target))
      : (target.typeName ? [target.typeName] : null);
    if (!baseTypeNames) return false;
    const nodeMayBeElement = target.domSelfTag !== '#text' &&
      target.domSelfTag !== '#comment' &&
      target.domSelfTag !== '#document-fragment';
    const typeNames = (nodeMayBeElement && baseTypeNames.includes('Node') && !baseTypeNames.includes('Element'))
      ? baseTypeNames.concat(['Element'])
      : baseTypeNames;
    if (val && (val._promiseBox || val.resolutionValue)) {
      if (val._promiseBox && ctx && ctx.frame) ctx.frame.observedPromiseBox = true;
      val = unwrapPromiseValue(val);
    }
    if (!val || !val.labels || val.labels.size === 0) return false;
    const seenTypes = new Set();
    const seenProps = new Set();
    let best = null;
    let bestType = target.typeName || null;
    let bestScore = -1;
    for (const startType of typeNames) {
      let cur = startType;
      while (cur && !seenTypes.has(cur)) {
        seenTypes.add(cur);
        const td = dbType(ctx.typeDB, cur);
        if (!td) break;
        if (td.props) {
          for (const pName of Object.keys(td.props)) {
            const pKey = cur + ':' + pName;
            if (seenProps.has(pKey)) continue;
            seenProps.add(pKey);
            const pDesc = td.props[pName];
            if (!pDesc || !pDesc.sink) continue;
            const severity = pDesc.severity || TDB.defaultSinkSeverity(pDesc.sink);
            if (severity === 'safe') continue;
            const candidate = {
              type: pDesc.sink,
              severity,
              prop: propLabel || pName,
              exploit: pDesc.exploit || null,
            };
            if (TF.isInertAtSink(ctx.typeDB, candidate, startType, val)) continue;
            let score = (SINK_KIND_PRIORITY[pDesc.sink] || 0) * 10;
            if (pDesc.exploit === 'url-script') score += 5;
            if (score > bestScore) {
              bestScore = score;
              best = candidate;
              bestType = startType;
            }
          }
        }
        cur = td.extends || null;
      }
    }
    if (!best) return false;
    emitTaintFlow(ctx, best, loc, val, bestType);
    return true;
  }

  // --- Sink classification for call sites ----------------------------------
  //
  // Resolve a call to a TypeDB sink descriptor using the IR's
  // `methodName` / `calleeName` hints and callee value metadata
  // (`boundMethod`, typed callable alias, Disjunct variants), then
  // emit a TaintFlow for each argument whose sink position carries
  // taint. Supports call-level `desc.sink`, positional `desc.args[i].sink`,
  // conditional `desc.args[i].sinkIfArgEquals` (`setAttribute`), and
  // variadic `desc.restSink` (`document.write`, `new Function`).
  function maybeEmitSinkFlowForCall(ctx, instr, thisValue, argValues, loc, callee, isConstruct, state) {
    const db = ctx.typeDB;
    if (!db) return;
    if (argValues && argValues.some(a => a && (a._promiseBox || a.resolutionValue))) {
      if (ctx && ctx.frame && argValues.some(a => a && a._promiseBox)) ctx.frame.observedPromiseBox = true;
      argValues = argValues.map(a => (a && (a._promiseBox || a.resolutionValue)) ? unwrapPromiseValue(a) : a);
    }
  
    const calleeVariants = callee ? D.disjunctVariants(callee) : [null];
    for (const cv of calleeVariants) {
      const resolved = resolveCallDescriptor(db, instr, cv, thisValue, !!isConstruct);
      if (!resolved) continue;
      const desc = resolved.desc;
      const sinkProp = resolved.prop;
      const targetType = resolved.targetType;
      // TypeDB-declared mutators of an argument object (`Object.assign`) or
      // receiver object (`Array.prototype.reverse`, `sort`, `splice`, `push`, …).
      if (Array.isArray(desc.mutatesArgs)) {
        for (let mi = 0; mi < desc.mutatesArgs.length; mi++) {
          GEN.markOpaqueMutated(ctx, argValues[desc.mutatesArgs[mi]]);
        }
      }
      if (desc.mutatesThis && thisValue) {
        GEN.markOpaqueMutated(ctx, thisValue);
      }
      // TypeDB-declared mutators of a source (`history.pushState`,
      // `localStorage.setItem`, …).
      if (Array.isArray(desc.invalidatesSource)) {
        for (let si = 0; si < desc.invalidatesSource.length; si++) {
          GEN.invalidateSource(ctx, desc.invalidatesSource[si]);
        }
      }
  
      // Method-level / call-level sink: every argument contributes
      // to the sink. Report once per tainted argument.
      if (desc.sink) {
        const severity = desc.severity || TDB.defaultSinkSeverity(desc.sink);
        if (severity !== 'safe') {
          const sinkInfo = {
            type: desc.sink, severity, prop: sinkProp,
            exploit: desc.exploit || null,
          };
          for (const arg of argValues) {
            if (arg && arg.labels && arg.labels.size > 0) {
              emitTaintFlow(ctx, sinkInfo, loc, arg, targetType);
            }
          }
        }
      }
      // Per-argument sinks: check each descriptor's `args[i].sink`
      // and conditional `args[i].sinkIfArgEquals` (`setAttribute`).
      // Per ECMA-262 §20.2.1.1.1 (`CreateDynamicFunction`), for dynamic
      // `Function` / `AsyncFunction` / `GeneratorFunction` /
      // `AsyncGeneratorFunction` calls with fixed arity (`!hasSpread`),
      // arguments `0 .. argValues.length - 2` are parsed strictly as
      // `FormalParameters` while only the last argument is `FunctionBody`.
      const isFnCtor = !!(desc.effect && desc.effect.kind === 'code-eval' &&
        desc.effect.form === 'function-ctor');
      const hasSpread = !!(instr && instr.spreadAt && instr.spreadAt.size > 0);
      const isFormalParamArg = (idx) => isFnCtor && !hasSpread && idx < argValues.length - 1;
      const coveredIndices = new Set();
      if (desc.args && Array.isArray(desc.args)) {
        for (let i = 0; i < desc.args.length && i < argValues.length; i++) {
          const argDesc = desc.args[i];
          if (!argDesc) continue;
          if (argDesc.sink) {
            coveredIndices.add(i);
            const severity = argDesc.severity || TDB.defaultSinkSeverity(argDesc.sink);
            if (severity !== 'safe') {
              const arg = argValues[i];
              if (arg && arg.labels && arg.labels.size > 0) {
                let effExploit = argDesc.exploit || null;
                if ((sinkProp === 'parseFromString' || sinkProp === 'DOMParser.parseFromString') &&
                    targetType === 'DOMParser' && i === 0 && argValues[1] &&
                    argValues[1].kind === D.V.CONCRETE && typeof argValues[1].value === 'string') {
                  const mimeCls = classifyBlobMime(argValues[1].value);
                  if (mimeCls === 'svg-xml') effExploit = 'svg-xml';
                }
                const sinkInfo = {
                  type: argDesc.sink,
                  severity,
                  prop: sinkProp + '.arg' + i,
                  exploit: effExploit,
                };
                if (isFormalParamArg(i)) sinkInfo.formalParam = true;
                emitTaintFlow(ctx, sinkInfo, loc, arg, targetType);
              }
            }
          }
          if (argDesc.sinkIfArgEquals) {
            const rule = argDesc.sinkIfArgEquals;
            const targetArg = argValues[rule.arg];
            if (targetArg && targetArg.labels && targetArg.labels.size > 0) {
              const attrCandidates = extractStringCandidates(argValues[i]);
              for (const attrName of attrCandidates) {
                const lower = attrName.toLowerCase();
                const isGenericAttrTable = !rule.values || rule.values === db.attrSinks;
                const isConcreteElem = !!(isGenericAttrTable && targetType &&
                  targetType !== 'Element' && targetType !== 'HTMLElement' &&
                  targetType !== 'SVGElement' && targetType !== 'Node');
                const elemProp = isConcreteElem ? TDB.lookupProp(db, targetType, lower) : null;
                if (isConcreteElem &&
                    !lower.startsWith('on') && lower !== 'srcdoc' &&
                    lower !== 'formaction' && lower !== 'style') {
                  if (elemProp && !elemProp.sink) continue;
                }
                let attrSink = null;
                if (rule.values && hasOwn(rule.values, lower)) {
                  const entry = rule.values[lower];
                  if (entry && entry.sink) {
                    attrSink = {
                      type: entry.sink,
                      severity: entry.severity || TDB.defaultSinkSeverity(entry.sink),
                      exploit: entry.exploit || null,
                    };
                  }
                }
                if (!attrSink && isGenericAttrTable) {
                  attrSink = TDB.classifyAttrSinkViaDB(db, attrName, targetType);
                }
                // Adopt the concrete element's own sink / exploit descriptor
                // (e.g. `script.setAttribute('src', u)` enforces `exploit: 'url-script'`,
                // `base.setAttribute('href', u)` enforces `exploit: 'url-script'`).
                if (attrSink && elemProp && elemProp.sink) {
                  attrSink = {
                    type: elemProp.sink,
                    severity: elemProp.severity || TDB.defaultSinkSeverity(elemProp.sink),
                    exploit: elemProp.exploit || attrSink.exploit || null,
                  };
                }
                if (attrSink && attrSink.severity !== 'safe') {
                  deferOrEmitAnchorFlow(ctx, state, thisValue, {
                    type: attrSink.type,
                    severity: attrSink.severity,
                    prop: sinkProp + '(' + attrName + ')',
                    exploit: attrSink.exploit || null,
                  }, loc, targetArg, targetType);
                }
              }
            }
          }
        }
      }
      // Variadic rest sink (`document.write(a, b, ...)`, `new Function("a", "b", body)`):
      // applies to every argument index not already covered by a positional `args[i].sink`.
      if (desc.restSink && desc.restSink.sink) {
        const severity = desc.restSink.severity || TDB.defaultSinkSeverity(desc.restSink.sink);
        if (severity !== 'safe') {
          for (let i = 0; i < argValues.length; i++) {
            if (coveredIndices.has(i)) continue;
            const arg = argValues[i];
            if (!arg || !arg.labels || arg.labels.size === 0) continue;
            const restSinkInfo = {
              type: desc.restSink.sink,
              severity,
              prop: sinkProp + '.arg' + i,
              exploit: desc.restSink.exploit || null,
            };
            if (isFormalParamArg(i)) restSinkInfo.formalParam = true;
            emitTaintFlow(ctx, restSinkInfo, loc, arg, targetType);
          }
        }
      }
    }
  }

  return {
    attributeTaintSources,
    emitTaintFlow,
    replayCachedTaintFlows,
    flushDetachedAnchorFlows,
    flushDetachedAnchorSubtree,
    flushEscapedDetachedAnchors,
    maybeEmitSinkFlowForWrite,
    maybeEmitDynamicDomWriteSink,
    maybeEmitSinkFlowForCall,
  };
}

module.exports = { createTaintFlows };
