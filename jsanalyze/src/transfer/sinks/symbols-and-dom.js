// transfer/sinks/symbols-and-dom.js — SMT source/child symbol allocation,
// source delivery provenance tracking, DOM-state cell helpers, and formula
// extraction extracted from transfer/sinks.js.
//
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const { REASONS } = require('../../assumptions.js');
const D = require('../../domain.js');
const SMT = require('../../smt.js');
const GEN = require('../../generations.js');

function createSymbolsAndDom(deps) {
  const { hasOwn } = deps;

  // Allocate (or look up) an SMT symbolic name for a source read.
  // The name is tagged with the source label so a consumer that
  // inspects the formula can tell which source it represents.
  //
  // Uses ctx.nextSymId for global uniqueness across the analysis
  // and ctx.symbols.cache as a memoization map keyed by
  // `loc.pos + ':' + discriminator + ':' + label`. The
  // discriminator distinguishes multiple source reads at the
  // same source position (e.g. the IR builder records both
  // `GetGlobal location` and the immediately following
  // `GetProp .hash` at the same MemberExpression start position
  // — without a discriminator they'd share a sym, which would
  // make `location.hash` and `location.search` indistinguishable
  // to the SMT layer).
  //
  // Two reads of the SAME source at the SAME logical address
  // (e.g. two reads of `location.hash` in the same program)
  // SHOULD share a sym — that's what makes path-condition
  // correlation work. So the discriminator captures the address,
  // not the call site.
  // Labels whose default scope is per-invocation, not per-page.
  // Used only by the formulaForValue fallback path where we don't
  // have the source descriptor on hand (value-formula was lost
  // in a lattice merge). Sources declared with sourceScope='call'
  // in the TypeDB are handled through the normal path.
  const EPHEMERAL_SOURCE_LABELS = new Set([
    'postMessage', 'file', 'dragdrop', 'clipboard',
  ]);

  // --- DOM as a state channel ----------------------------------------------
  //
  // The DOM is shared mutable state between handlers, exactly like
  // a module global — `el.dataset.token = x` in one handler and
  // `eval(el.dataset.token)` in another is a real flow. Modelling
  // every element as an unwritable Opaque made that flow invisible:
  // the write raised `heap-escape` and the read came back as a
  // content-free `dom-state` value.
  //
  // An element's CONTENT is genuinely unknowable, but its IDENTITY
  // usually is not: `document.getElementById("out")` denotes the
  // same element on every evaluation. So each element reached
  // through an access path the TypeDB marks with `domIdentity`
  // gets a stable heap cell keyed by that path. Writes land in the
  // cell; reads consult it first and fall back to the opaque
  // `dom-state` read for anything analyzed code did not write.
  //
  // Cell keys are strings in their own namespace (`dom:` prefix)
  // so they cannot collide with the numeric object ids
  // `applyAlloc` mints.
  //
  // What this does NOT claim: that the analyzed program is the
  // only writer. A key the program never wrote still reads back
  // opaque with the `dom-state` label, which is the same answer as
  // before. Tracking only ADDS the writes we can prove.
  const DOM_CELL_PREFIX = 'dom:';


  // allocSourceSym — mint or retrieve an SMT symbol for a taint
  // source read.
  //
  // Two source kinds, distinguished by `scope`:
  //
  //   'page'  — stable across the page lifetime. A second read of
  //             `location.hash` in a later statement should
  //             observe the SAME value (the URL doesn't change
  //             mid-handler). Two such reads share the same
  //             symbol so Z3 can correlate them in path
  //             conditions. Key: `label + ':' + discriminator`.
  //
  //   'call'  — ephemeral, tied to a specific invocation. Two
  //             message handlers both reading `event.data` get
  //             DIFFERENT payloads because each postMessage
  //             delivery is a separate event. Keying only by
  //             typeName+propName would unsoundly force the two
  //             symbols to be equal. Solution: include the source
  //             location in the key so each syntactic read site
  //             gets its own symbol. Two reads at the SAME site
  //             (e.g. `event.data` accessed twice in the same
  //             handler body) still share a symbol — that
  //             correlation is within one invocation.
  //
  // Scope is carried by the TypeDB source descriptor's
  // `sourceScope` field and defaulted to `'page'` when absent.
  // recordSymbol — note in `ctx.symbols.table` where an SMT symbol
  // came from: which taint source, which delivery mechanism, and
  // which handler was executing when it was minted.
  //
  // Consumers need this because a Z3 witness is a flat map of
  // symbol names, and a witness can name symbols the flow's own
  // sources do NOT cover. A guard on cross-handler state (see
  // domain.gatherStates) puts another handler's input into the
  // path condition, so the solved model tells the attacker to
  // deliver TWO messages — but only the symbol table says which
  // mechanism delivers which one. Recording it here keeps exploit
  // shaping in the consumer (D11.1) while the engine supplies the
  // facts.
  function recordSymbol(ctx, name, meta) {
    if (!ctx || !name) return;
    if (ctx.symbols.table[name]) return;
    ctx.symbols.table[name] = Object.assign({
      name,
      fnId: ctx.step.currentFnId != null ? ctx.step.currentFnId : null,
      handlerContext: ctx.frame.handlerContext || null,
    }, meta || {});
  }

  // The identity of the event object a per-invocation ('call'-scoped)
  // source is read from: the assumption id of the runtime-supplied
  // callback argument it is (transfer.buildCallbackInitState raises one
  // per callback parameter and every value derived from the event keeps
  // it in its chain). Reads of `ev.data` / `ev.origin` in the handler,
  // in a helper it passes `ev` to, or in a continuation that captured
  // `ev` all denote the SAME event and share a symbol; two handlers get
  // distinct symbols. Falls back to the containing function when the
  // receiver is not a callback argument.
  function eventKeyOf(ctx, receiverIds) {
    const byParam = ctx.walk.calledParamAssumptionIds;
    if (byParam && receiverIds && receiverIds.length > 0) {
      for (let attempt = 0; attempt < 2; attempt++) {
        if (ctx.walk.paramIdSet) {
          for (let i = 0; i < receiverIds.length; i++) {
            if (ctx.walk.paramIdSet.has(receiverIds[i])) return 'ev:' + receiverIds[i];
          }
        }
        if (attempt === 0) {
          const set = new Set();
          for (const k in byParam) set.add(byParam[k]);
          ctx.walk.paramIdSet = set;
        }
      }
    }
    return ctx.step.currentFnId != null ? 'fn:' + ctx.step.currentFnId : null;
  }

  function allocSourceSym(ctx, label, loc, discriminator, sort, scope, meta) {
    const disc = discriminator || '';
    const s = sort || 'Int';
    let key;
    let eventKey = null;
    if (scope === 'call') eventKey = eventKeyOf(ctx, meta && meta.receiverIds);
    if (eventKey !== null) {
      key = label + ':' + disc + '@' + eventKey;
    } else {
      // A page-scoped source (`location.hash`, a storage key, the cookie
      // jar, `window.name`) denotes "the value at this moment". Two reads
      // are the same symbol only within one job and only while the job
      // has not (possibly) mutated the source in between; after that,
      // each read site gets its own symbol. Reads in different jobs —
      // module top level vs a later callback, two callbacks — are
      // independent (src/generations.js).
      key = label + ':' + disc;
      if (ctx.gens.jobKey) key += '@job:' + ctx.gens.jobKey;
      if (ctx.gens.jobInvalidated && ctx.gens.jobInvalidated.has(label)) {
        key += '@site:' + (loc ? (loc.file || '') + ':' + loc.pos : '?');
      }
      GEN.noteSourceRead(ctx);
    }
    let entry = ctx.symbols.cache.get(key);
    if (entry) return SMT.mkSym(entry.name, entry.sort);
    if (ctx.nextSymId == null) ctx.nextSymId = 1;
    const name = (disc || label) + '_' + (ctx.nextSymId++);
    ctx.symbols.cache.set(key, { name, sort: s });
    const symMeta = Object.assign({
      label, discriminator: disc || label, scope: scope || 'page',
      location: loc,
    }, meta || {});
    delete symMeta.receiverIds;
    if (eventKey === null && ctx.gens.jobKey) {
      symMeta.jobKey = ctx.gens.jobKey;
      GEN.markCurrent(ctx, name);
    }
    if (eventKey !== null) {
      symMeta.eventKey = eventKey;
      // A per-invocation value: an earlier invocation's stored copy is
      // not this read (src/generations.js).
      GEN.markCurrent(ctx, name);
      const oc = ctx.typeDB && ctx.typeDB.originChecks;
      if (oc && symMeta.delivery && symMeta.delivery === oc.originDelivery) {
        if (!ctx.symbols.originSymsByEvent[eventKey]) ctx.symbols.originSymsByEvent[eventKey] = [];
        ctx.symbols.originSymsByEvent[eventKey].push(name);
      }
    }
    recordSymbol(ctx, name, symMeta);
    return SMT.mkSym(name, s);
  }

  // allocChildSym — symbolic model for opaque-object field reads.
  //
  // Given a parent sym name (e.g. `MessageEvent.data_1`), a
  // property name (`action`), and the parent's scope, return a
  // fresh flat SMT symbol that represents the field. The parent-
  // child relationship is recorded on ctx so the PoC consumer
  // can reconstruct the object shape from the Z3 witness (a
  // witness with children `ev.data_1.action = "run"` and
  // `ev.data_1.payload = "alert(1)"` rebuilds as the object
  // `{action: "run", payload: "alert(1)"}`).
  //
  // Scope propagates through: a field of a 'call'-scoped source
  // is itself 'call'-scoped. The compound discriminator keeps
  // MessageEvent.data.action distinct from
  // MessageEvent.data.payload across sites.
  function allocChildSym(ctx, fullName, parentName, prop, scope, meta) {
    // A field of a STORED per-invocation value (an instance symbol, see
    // src/generations.js) is the instance, at the same location, of the
    // corresponding field of the base symbol. Unwind iteratively.
    const instLocs = [];
    const seenParents = new Set();
    let curParent = parentName;
    let curFull = fullName;
    while (GEN.isInstance(ctx, curParent) && !seenParents.has(curParent)) {
      seenParents.add(curParent);
      instLocs.push(GEN.locationOf(curParent));
      const baseParent = GEN.baseOf(ctx, curParent);
      curFull = curFull.startsWith(curParent)
        ? baseParent + curFull.slice(curParent.length)
        : baseParent + '.' + prop;
      curParent = baseParent;
    }
    parentName = curParent;
    fullName = curFull;
    const wrapInstanceSym = (sym) => {
      if (instLocs.length === 0) return sym;
      let symName = sym.symName;
      for (let i = instLocs.length - 1; i >= 0; i--) {
        symName = GEN.instanceFor(ctx, symName, instLocs[i]);
      }
      return SMT.mkSym(symName, 'String');
    };
    // A parent that may have been mutated: each read site is a new
    // version of the field (src/generations.js markOpaqueMutated).
    const key = 'child:' + parentName + '::' + prop +
      (scope === 'call' ? ':call' : '') +
      (GEN.isMutatedSym(ctx, parentName) ? '@site:' + (ctx.step.curInstrId != null ? ctx.step.curInstrId : '?') : '');
    let entry = ctx.symbols.cache.get(key);
    if (entry) return wrapInstanceSym(SMT.mkSym(entry.name, entry.sort));
    if (ctx.nextSymId == null) ctx.nextSymId = 1;
    const name = fullName + '_' + (ctx.nextSymId++);
    const sort = 'String';
    ctx.symbols.cache.set(key, { name, sort });
    recordSymChild(ctx, parentName, name, prop);
    GEN.noteFieldSymbol(ctx, parentName, prop, name);
    const parentMeta = ctx.symbols.table[parentName] || null;
    // Fields of a per-invocation value are per-invocation; so are the
    // pieces a virtual decoder (split / regex / JSON) cuts out of one.
    let perInvocation = GEN.isCurrent(ctx, parentName);
    if (!perInvocation && parentMeta) {
      for (const mk in parentMeta) {
        if (!(mk.length > 11 && mk.endsWith('SourceSorts')) || !parentMeta[mk]) continue;
        for (const sn in parentMeta[mk]) {
          if (GEN.isCurrent(ctx, sn)) { perInvocation = true; break; }
        }
      }
      if (perInvocation) GEN.markCurrent(ctx, parentName);
    }
    if (perInvocation) GEN.markCurrent(ctx, name);
    recordSymbol(ctx, name, Object.assign({
      label:      parentMeta ? parentMeta.label : null,
      delivery:   parentMeta ? parentMeta.delivery : null,
      discriminator: parentMeta ? parentMeta.discriminator : null,
      storageKey: parentMeta ? (parentMeta.storageKey || null) : null,
      queryParam: parentMeta ? (parentMeta.queryParam || null) : null,
      cookieKey:  parentMeta ? (parentMeta.cookieKey || null) : null,
      jsonEncoded: !!(parentMeta && parentMeta.jsonEncoded),
      scope:      scope || 'page',
      parent:     parentName,
      prop,
      location:   parentMeta ? parentMeta.location : null,
    }, meta || {}));
    return wrapInstanceSym(SMT.mkSym(name, sort));
  }

  // recordSymChild — stash the (parent → [{name, prop}]) map on
  // ctx so it can be projected onto the trace and consumed by
  // the taint-report's reproducer builder. This is the wiring
  // that lets a flat Z3 witness be regrouped into the nested
  // object the attacker must deliver.
  function recordSymChild(ctx, parentName, childName, prop) {
    if (!ctx.symbols.children[parentName]) ctx.symbols.children[parentName] = [];
    const list = ctx.symbols.children[parentName];
    // Dedup per (parent, prop) — two reads of the same field at
    // the same program point produce one child entry.
    for (const c of list) {
      if (c.prop === prop && c.name === childName) return;
    }
    list.push({ name: childName, prop });
  }

  // parentScopeFromSym — recover the scope of a sym previously
  // allocated by allocSourceSym so child-sym allocation inherits
  // it. Scope is stored implicitly in the cache entry via the
  // key shape (see allocSourceSym). We scan the cache entries
  // to find a match; `ctx.symbols.cache` is small so the O(n) cost is
  // fine per-read.
  function parentScopeFromSym(ctx, symName) {
    for (const [key, entry] of ctx.symbols.cache) {
      if (entry.name === symName) {
        // 'page' keys are `label:disc`; 'call' keys are
        // `label:disc@fn:<id>`.
        if (key.indexOf('@fn:') >= 0) return 'call';
        return 'page';
      }
    }
    return 'page';
  }

  // recordSourceDelivery — called at every source read
  // (GetProp / GetGlobal / resolveCallReturnViaDB / URLSearchParams.get)
  // with the SPECIFIC descriptor's delivery code, optional assumption id,
  // optional query parameter name, and optional `{ storageKey, cookieKey }`.
  function recordSourceDelivery(ctx, label, delivery, assumptionId, queryParam, extra) {
    if (!ctx || !label || !delivery) return;
    ctx.symbols.deliveryByLabel[label] = delivery;
    if (assumptionId != null) {
      ctx.symbols.deliveryByAssumptionId[assumptionId] = {
        label,
        delivery,
        queryParam: queryParam || null,
        storageKey: (extra && extra.storageKey) || null,
        cookieKey: (extra && extra.cookieKey) || null,
      };
    }
  }

  // sourceDeliveryForLabel — retrieve the delivery recorded at
  // the most recent source read for this label during the
  // current analysis. Returns null when no read carried a
  // declared delivery — the reproducer will fall back to a
  // placeholder comment.
  function sourceDeliveryForLabel(ctx, label) {
    if (!ctx || !label || !ctx.symbols) return null;
    return ctx.symbols.deliveryByLabel[label] || null;
  }

  const _tagByTypeMemo = new WeakMap();

  // resolveTagFromType — reverse the TypeDB's tagMap from
  // `IDL-interface-name → tagName` so taint flows can surface
  // `<iframe>` as well as `HTMLIFrameElement`. Memoized in a WeakMap
  // keyed by `ctx.typeDB` so lookups are O(1) without mutating frozen DBs.
  function resolveTagFromType(ctx, typeName) {
    if (!typeName || !ctx.typeDB || !ctx.typeDB.tagMap) return null;
    let rev = _tagByTypeMemo.get(ctx.typeDB);
    if (!rev) {
      rev = Object.create(null);
      for (const tag in ctx.typeDB.tagMap) {
        if (!hasOwn(ctx.typeDB.tagMap, tag)) continue;
        rev[ctx.typeDB.tagMap[tag]] = tag;
      }
      _tagByTypeMemo.set(ctx.typeDB, rev);
    }
    return rev[typeName] || null;
  }

  // Look up the source location for an instruction, falling back to
  // a safe placeholder if the source map doesn't have an entry (tests
  // and synthetic instructions may lack locations). AssumptionTracker
  // requires a non-null location.
  function instrLoc(ctx, instr) {
    const mapped = ctx.module.sourceMap && ctx.module.sourceMap.get(instr._id);
    if (mapped) return mapped;
    return {
      file: ctx.module.name || '<synthetic>',
      line: 0,
      col: 0,
      pos: 0,
    };
  }

  // domCellKey — build the cell key for a `domIdentity` descriptor.
  // Returns null when the identity cannot be pinned down (e.g. a
  // computed selector), which leaves the element untracked.
  function domCellKey(kind, typeName, memberName, argStrings, receiverCell) {
    if (!kind) return null;
    if (kind === 'singleton') {
      return DOM_CELL_PREFIX + typeName + '.' + memberName;
    }
    if (kind === 'derived') {
      if (!receiverCell) return null;
      return receiverCell + '.' + memberName;
    }
    if (typeof kind === 'string' && kind.indexOf('arg:') === 0) {
      const idx = Number(kind.slice(4));
      if (Number.isNaN(idx)) return null;
      const key = argStrings && argStrings[idx];
      if (typeof key !== 'string') return null;
      const prefix = (receiverCell && receiverCell !== 'dom:global:document')
        ? (receiverCell + '.')
        : DOM_CELL_PREFIX;
      return prefix + memberName + '(' + key + ')';
    }
    return null;
  }

  // domStateField — resolve the cell field a `domStateRead` /
  // `domStateWrite` descriptor addresses, e.g. `attr:data-token`
  // for `setAttribute("data-token", v)`. Returns null when the key
  // argument isn't a compile-time string, which leaves the access
  // untracked.
  function domStateField(accessor, argStrings) {
    if (!accessor) return null;
    const name = argStrings && argStrings[accessor.nameArg];
    if (typeof name !== 'string') return null;
    const key = accessor.prefix === 'attr:' ? name.toLowerCase() : name;
    return (accessor.prefix || '') + key;
  }

  // Read a field previously written into a DOM cell by analyzed
  // code. Returns null when the cell or the field is absent, which
  // sends the caller to its normal opaque-read path.
  function domCellRead(state, cellId, field) {
    if (!cellId) return null;
    const cell = D.overlayGetField(state.heap, cellId, field);
    if (!cell || !cell.fields) return null;
    const v = cell.fields[field];
    return v || null;
  }

  // Map a TypeDB readType string to the SMT sort used for the
  // symbolic variable that represents the value. Anything other
  // than `String` falls back to Int — Z3 can still solve
  // arithmetic / comparison constraints on Int-sorted syms even
  // when the underlying JS value is e.g. a number-like opaque.
  function readTypeToSort(readType) {
    if (readType === 'String') return 'String';
    return 'Int';
  }

  // Map a TypeDB source label (from DB descriptors like
  // `source: 'url'`) to the assumption reason code that explains
  // why the value is opaque. This keeps the taint vocabulary (the
  // labels attached to values) separate from the justification
  // vocabulary (why the analyzer can't see the value).
  //
  // The mapping follows from docs/ASSUMPTIONS.md:
  //
  //   url / referrer / postMessage / window.name → attacker-input
  //     (an attacker crafts the URL / source page / message and
  //     delivers it; the user doesn't type the URL)
  //
  //   cookie / storage → persistent-state
  //     (same-origin script writes to cookies / localStorage /
  //     sessionStorage / IndexedDB; the analyzer doesn't know
  //     what's there)
  //
  //   network → network
  //     (bytes from fetch / XHR / WebSocket response)
  //
  //   file / dragdrop / clipboard → ui-interaction
  //     (user actively drops a file, pastes data, picks a file
  //     — active user cooperation)
  //
  // Unknown labels fall through to opaque-call with the label
  // carried verbatim in the assumption details.
  function sourceLabelToReason(label) {
    switch (label) {
      case 'url':
      case 'referrer':
      case 'postMessage':
      case 'window.name':
      case 'argv':
      case 'stdin':
        return REASONS.ATTACKER_INPUT;
      case 'env':
        return REASONS.ENVIRONMENTAL;
      case 'cookie':
      case 'storage':
        return REASONS.PERSISTENT_STATE;
      case 'network':
        return REASONS.NETWORK;
      case 'file':
      case 'dragdrop':
      case 'clipboard':
        return REASONS.UI_INTERACTION;
      default:
        return REASONS.OPAQUE_CALL;
    }
  }

  // --- TaintFlow emission ---------------------------------------------------
  //
  // When a transfer function detects a tainted value reaching a
  // sink, it calls `emitTaintFlow` to record the flow into
  // `ctx.taintFlows`. The flow carries:
  //
  //   - A unique id (assigned from ctx.nextFlowId).
  //   - The source labels carried by the tainted value, each
  //     paired with a best-effort location. Label locations come
  //     from the value's `provenance` field; if absent, the sink
  //     location is used as a fallback.
  //   - The sink kind, prop name, severity, and location.
  //   - The list of assumption ids the value accumulated on its
  //     path from source to sink. Consumers use this to audit the
  //     trust floor for each finding.
  //
  // B3: when a flow fires, the worklist exposes the current
  // block's accumulated path via `ctx.frame.path`. We attach
  // BOTH the block-level path AND the value's own formula (built
  // up by computeBinOp / source reads) so the Z3 refutation layer
  // has the full SMT context needed to refute the flow:
  //
  //   refutable iff
  //     (path ∧ valueFormula ∧ <sink-shape-predicate>) is unsat
  //
  // The `pathConditions` array is the legacy shape (a list of
  // human-readable strings) and is left empty for now. The
  // machine-readable formulas live on `pathFormula` (current
  // block) and `valueFormula` (the value at the sink).
  // Extract a usable SMT formula from a Value, including DISJUNCT values created
  // by destructuring defaults (`const { x = "ok" } = ...`) or fallback operators
  // (`h || "default"`, `h ?? ""`), where one tainted branch carries an exact
  // formula and untainted defaults carry concrete fallback literals.
  function extractValueFormula(value) {
    if (!value) return null;
    if (value.formula) return value.formula;
    if (value.kind === D.V.DISJUNCT && Array.isArray(value.variants)) {
      let found = null;
      for (const v of value.variants) {
        if (!v || !v.labels || v.labels.size === 0) continue;
        if (!v.formula) return null;
        if (!found) {
          found = v.formula;
        } else if (found.expr !== v.formula.expr) {
          return null;
        }
      }
      return found;
    }
    return null;
  }

  return {
    EPHEMERAL_SOURCE_LABELS,
    DOM_CELL_PREFIX,
    recordSymbol,
    allocSourceSym,
    allocChildSym,
    recordSymChild,
    parentScopeFromSym,
    recordSourceDelivery,
    sourceDeliveryForLabel,
    resolveTagFromType,
    instrLoc,
    domCellKey,
    domStateField,
    domCellRead,
    readTypeToSort,
    sourceLabelToReason,
    extractValueFormula,
  };
}

module.exports = { createSymbolsAndDom };
