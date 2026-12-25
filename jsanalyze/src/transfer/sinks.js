// transfer/sinks.js — TaintFlow emission, symbol/delivery provenance tracking,
// DOM-state cell helpers, and trace-enrichment recorders (calls, domMutations,
// stringLiterals, innerHtmlAssignments). Catch-free & iterative.

'use strict';

const { REASONS } = require('../assumptions.js');
const D = require('../domain.js');
const TDB = require('../typedb.js');
const SMT = require('../smt.js');
const TF = require('../taint-facts.js');
const GEN = require('../generations.js');

function createSinks(deps) {
  const {
    hasOwn, dbRoot, dbType, unwrapPromiseValue,
    extractStringCandidates, classifyBlobMime,
  } = deps;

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

  // True iff the given TypeDB type name is in the DOM chain.
  // We walk the TypeDB's `extends` links from the given type up
  // to the root; any ancestor in the set below qualifies. The
  // check is cached per-type on the TypeDB object to avoid
  // walking the chain every time.
  const DOM_ROOT_TYPES = new Set([
    'Element', 'Node', 'HTMLElement',
    'CSSStyleDeclaration', 'DOMTokenList', 'NamedNodeMap',
    'HTMLCollection', 'NodeList',
    'EventTarget',       // addEventListener / removeEventListener
  ]);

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
  function attributeTaintSources(ctx, loc, value, precomputedFormula) {
    if (!value || !value.labels || value.labels.size === 0) return null;
    if (isFromTrustedOrigin(ctx, value)) return null;
    const vf = precomputedFormula !== undefined ? precomputedFormula : extractValueFormula(value);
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
            handlerContext: ctx.frame.handlerContext || null,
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
          handlerContext: ctx.frame.handlerContext || null,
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
    if (ctx.step.stateAssumptionIds && ctx.step.stateAssumptionIds.length > 0) {
      const seenB = new Set();
      for (let i = 0; i < ctx.step.stateAssumptionIds.length; i++) {
        const id = ctx.step.stateAssumptionIds[i];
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
      pathFormula: ctx.frame.path || null,
      deliveriesByLabel,
    };
  }

  function buildFlowCallStack(ctx) {
    const stack = ctx && ctx.walk && Array.isArray(ctx.walk.fnStack) ? ctx.walk.fnStack : null;
    if (!stack || stack.length === 0) return [];
    const out = new Array(stack.length);
    for (let i = 0; i < stack.length; i++) {
      const fn = stack[i];
      const rawLoc = fn && (fn.location || fn.loc) ? (fn.location || fn.loc) : null;
      let locCopy = null;
      if (rawLoc) {
        locCopy = {
          file: rawLoc.file || null,
          line: rawLoc.line || 0,
          col: rawLoc.col || 0,
          pos: rawLoc.pos || 0,
        };
        if (rawLoc.endPos != null) locCopy.endPos = rawLoc.endPos;
      }
      out[i] = {
        fnId: (fn && fn.id) || null,
        name: (fn && fn.name) || null,
        location: locCopy,
      };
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

  function emitTaintFlow(ctx, sinkInfo, sinkLoc, value, targetType) {
    if (!ctx.taintFlows) return;
    if (ctx.taintEnabled === false) return;
    if (ctx.step && ctx.step.instrSliced) return;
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
  
    // Dedup/merge key: one flow per (sinkLoc, sinkType, sinkProp,
    // targetType, labels). If the same sink is reached again under
    // a different path condition (e.g. first under a restricted/
    // refuted guard and later unconditionally), disjoin the new
    // pathFormula into the existing flow so an earlier restricted
    // call can never lock out a later reachable flow.
    const labelsList = [];
    for (const l of value.labels) labelsList.push(l);
    labelsList.sort();
    const sinkKey = (sinkLoc ? sinkLoc.file + ':' + sinkLoc.pos : '?') +
      '|' + (sinkInfo.type || '') + '|' + (sinkInfo.prop || '') +
      '|' + (targetType || '') + '|' + labelsList.join(',');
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
    const attributed = attributeTaintSources(ctx, sinkLoc, value, valueFormula);
    if (!attributed) return;
    const {
      source: sources,
      assumptionIds: flowIds,
      valueAssumptionIds,
      reachabilityAssumptionIds,
      deliveriesByLabel,
    } = attributed;
    const sinkValueSummary = summarizeSinkValue(value);
    const cleanFlowVia = (raw) => {
      if (!Array.isArray(raw) || raw.length === 0) return [];
      const concreteTargets = new Set();
      for (let i = 0; i < raw.length; i++) {
        const s = raw[i];
        if (s && s.kind === 'prototype-pollution' && s.property) concreteTargets.add(s.target);
      }
      if (concreteTargets.size === 0) return raw.slice();
      return raw.filter(s => !(s && s.kind === 'prototype-pollution' && !s.property && concreteTargets.has(s.target)));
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
      const newPath = ctx.frame.path || null;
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
      // Merge any newly discovered specific deliveries for existing labels.
      if (existingFlow.source) {
        const seenSrc = new Set();
        for (const s of existingFlow.source) {
          seenSrc.add(s.label + '|' + (s.delivery || '') + '|' + (s.queryParam || '') + '|' + (s.storageKey || '') + '|' + (s.cookieKey || ''));
        }
        const provNow = (value.provenance && value.provenance.length > 0)
          ? value.provenance
          : [sinkLoc];
        for (const label of value.labels) {
          const delivs = deliveriesByLabel[label];
          if (!delivs || delivs.length === 0) continue;
          for (const d of delivs) {
            const k = label + '|' + d.delivery + '|' + (d.queryParam || '') + '|' + (d.storageKey || '') + '|' + (d.cookieKey || '');
            if (seenSrc.has(k)) continue;
            flowChanged = true;
            // Upgrade an existing null-delivery placeholder for this label first.
            const placeholder = existingFlow.source.find(s => s.label === label && !s.delivery);
            if (placeholder) {
              placeholder.delivery = d.delivery;
              if (d.queryParam) placeholder.queryParam = d.queryParam;
              if (d.storageKey) placeholder.storageKey = d.storageKey;
              if (d.cookieKey) placeholder.cookieKey = d.cookieKey;
              seenSrc.add(k);
            } else {
              seenSrc.add(k);
              const srcEntry = {
                label,
                location: provNow[provNow.length - 1] || sinkLoc,
                delivery: d.delivery,
                handlerContext: ctx.frame.handlerContext || null,
              };
              if (d.queryParam) srcEntry.queryParam = d.queryParam;
              if (d.storageKey) srcEntry.storageKey = d.storageKey;
              if (d.cookieKey) srcEntry.cookieKey = d.cookieKey;
              existingFlow.source.push(srcEntry);
            }
          }
        }
      }
      if (flowChanged) ctx.epochs.flowChanged = (ctx.epochs.flowChanged || 0) + 1;
      return;
    }

    const tagName = resolveTagFromType(ctx, targetType);
    const { phase, trigger } = formatFlowTrigger(ctx);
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
        fnId: ctx.step.currentFnId != null ? ctx.step.currentFnId : null,
      },
      severity: sinkInfo.severity,
      pathFormula: ctx.frame.path || null,  // SMT formula for the block's reachability
      valueFormula: valueFormula || null,    // SMT formula for the value at the sink
      assumptionIds: flowIds,
      valueAssumptionIds,
      reachabilityAssumptionIds,
      callStack: buildFlowCallStack(ctx),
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
  }

  // --- Sink classification helpers -----------------------------------------
  //
  // Called by applySetProp and applySetIndex to detect
  // tainted-value-reaches-sink patterns. Does nothing if:
  //   - The receiver has no TypeDB type (we don't know what it is).
  //   - The property isn't a sink on the receiver's type chain.
  //   - The value has no taint labels.
  // Otherwise emits a TaintFlow via emitTaintFlow.
  function maybeEmitSinkFlowForWrite(ctx, obj, propName, val, loc) {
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
      emitTaintFlow(ctx, sinkInfo, loc, val, sinkTypeName);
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
  function maybeEmitSinkFlowForCall(ctx, instr, thisValue, argValues, loc, callee, isConstruct) {
    const db = ctx.typeDB;
    if (!db) return;
    if (argValues && argValues.some(a => a && (a._promiseBox || a.resolutionValue))) {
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
                  emitTaintFlow(ctx, {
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
          if (!cell || (!cell.fields && !cell.entries && !blobContentVal)) { fr.deliver(val); continue; }
          active.add(val.objId);
          const isPairKind = cell.kind === 'Headers' || cell.kind === 'FormData' || cell.kind === 'URLSearchParams';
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
            deliver: fr.deliver,
          };
          stack.push(finishFrame);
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
          if (a.props || b.props || a.entries || b.entries || a.blobContent || b.blobContent) {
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
              deliver: deliverCached,
            };
            stack.push(finishFrame);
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
            if (v && v.kind === D.V.OBJECT && v.objId != null && (v.props || v.entries || v.blobContent)) {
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

  function recordCallSite(ctx, instr, callee, thisValue, argValues, loc, state, isConstruct) {
    if (!ctx.calls) return;
    const effMethod = instr.methodName || (callee && callee.kind === D.V.BOUND_METHOD && callee.methodName) || null;
    const effType = (thisValue && thisValue.typeName) ||
      (callee && callee.kind === D.V.BOUND_METHOD && callee.ownerType) || null;
    const text = effMethod
      ? (effType ? effType + '.' + effMethod : effMethod)
      : (instr.calleeName || '<anonymous>');

    // TypeDB-driven API classification (single source of truth for all consumers —
    // eliminates bare string name-matching FPs on shadowed globals or plain objects).
    const calleeVariants = callee ? D.disjunctVariants(callee) : [null];
    const thisVariants = thisValue ? D.disjunctVariants(thisValue) : [null];
    const allUserClosures = calleeVariants.length > 0 &&
      calleeVariants.every(cv => cv && cv.kind === D.V.CLOSURE);
    let resolvedMeta = null;
    if (!allUserClosures && ctx.typeDB) {
      let targetType = null;
      let prop = null;
      let effect = null;
      let returnType = null;
      const argStrings = argValues.map(a =>
        (a && a.kind === D.V.CONCRETE && typeof a.value === 'string') ? a.value : null);
      for (const cv of calleeVariants) {
        if (cv && cv.kind === D.V.CLOSURE) continue;
        for (const tv of thisVariants) {
          const res = resolveCallDescriptor(ctx.typeDB, instr, cv, tv, !!isConstruct);
          if (res && res.desc) {
            if (!targetType) targetType = res.targetType || null;
            if (!prop) prop = res.prop || null;
            if (!effect && res.desc.effect) effect = res.desc.effect;
            if (!returnType && res.desc.returnType) {
              returnType = TDB.resolveReturnType(res.desc, argStrings) || null;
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
              for (const owner of domOwners) {
                const d = TDB.lookupMethod(ctx.typeDB, owner, instr.methodName);
                if (d) {
                  if (!targetType) targetType = owner;
                  if (!prop) prop = instr.methodName;
                  if (!effect && d.effect) effect = d.effect;
                  if (!returnType && d.returnType) {
                    returnType = TDB.resolveReturnType(d, argStrings) || null;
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
    if (!resolvedMeta) {
      resolvedMeta = Object.freeze({
        isUserClosure: allUserClosures,
        targetType: null,
        prop: null,
        effect: null,
        returnType: null,
      });
    }

    // Only snapshot deep heap fields on arguments for TypeDB effect calls
    // (`fetch`, `XMLHttpRequest`, `Request`, `sendBeacon`, etc.) where consumers
    // inspect `init.method`/`headers`/`body`; `code-eval` (`eval`, `Function`,
    // string timers) and internal user-closure calls never need deep heap
    // snapshots on `trace.calls`.
    const needsHeapSnapshot = !!(resolvedMeta.effect != null &&
      resolvedMeta.effect.kind !== 'code-eval' && state && state.heap);
    const snappedArgs = needsHeapSnapshot
      ? argValues.map(a => snapshotCallArg(state, a, new Set(), new Map()))
      : argValues.slice();

    // Incremental deduplication by `(file:pos | typeName | methodOrCalleeName)`
    // matching `index.js` projection so hot library call sites don't accumulate
    // tens of thousands of redundant call records in memory.
    let xhrExtraKey = '';
    if (resolvedMeta && resolvedMeta.effect &&
        resolvedMeta.effect.transport === 'XMLHttpRequest' &&
        resolvedMeta.effect.xhrOp === 'setRequestHeader' &&
        argValues.length > 0 && argValues[0] &&
        argValues[0].kind === D.V.CONCRETE && typeof argValues[0].value === 'string') {
      xhrExtraKey = '|hdr=' + argValues[0].value.toLowerCase();
    }
    const ck = (loc ? (loc.file + ':' + loc.pos) : '?') +
      '|' + (effType || '') +
      '|' + (effMethod || instr.calleeName || '') +
      '|' + (isConstruct ? '1' : '0') +
      xhrExtraKey;
    if (resolvedMeta && resolvedMeta.effect) {
      ctx.epochs.pathObs = (ctx.epochs.pathObs || 0) + 1;
      ctx.epochs.pathPruned = (ctx.epochs.pathPruned || 0) + 1;
      ctx.epochs.sinkObs = (ctx.epochs.sinkObs || 0) + 1;
    }
    const prev = ctx.dedup.callsByKey.get(ck);
    if (prev) {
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
      if (resolvedMeta && prev.resolved) {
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
    ctx.calls.push(rec);
  }

  // recordDomMutation — push one DomMutation record for every
  // call that mutates a DOM-typed receiver. The TypeDB's type
  // chain is the authority: if `thisValue.typeName` is in the
  // Element / Node / HTMLCollection / NodeList / CSSStyleDeclaration
  // / DOMTokenList / NamedNodeMap chain, the call is a DOM
  // mutation observation and goes into trace.domMutations.
  //
  // Shape (DomMutation):
  //
  //   {
  //     kind: string,           -- method name (e.g. 'setAttribute')
  //     category: 'method',
  //     targetType: string,     -- receiver's typeName
  //     target: Value,          -- receiver value
  //     args: Value[],          -- arguments
  //     site: Location,
  //     pathFormula: Formula | null,
  //   }
  //
  // SetProp observations (property assignments like `el.innerHTML = s`)
  // use the parallel `recordDomMutationForWrite` helper called
  // from applySetProp.
  function recordDomMutation(ctx, instr, thisValue, argValues, loc) {
    if (!ctx.domMutations) return;
    if (!thisValue || !instr.methodName) return;
    const typeNames = (thisValue.typeNames && thisValue.typeNames.size > 0)
      ? D.allTypeNames(thisValue)
      : (thisValue.typeName ? [thisValue.typeName] : null);
    if (!typeNames) return;
    let domType = null;
    for (const tn of typeNames) {
      if (isDomMutationType(ctx, tn)) { domType = tn; break; }
    }
    if (!domType) return;
    ctx.epochs.pathObs = (ctx.epochs.pathObs || 0) + 1;
    ctx.epochs.pathPruned = (ctx.epochs.pathPruned || 0) + 1;
    ctx.epochs.sinkObs = (ctx.epochs.sinkObs || 0) + 1;
    const arg0Key = (argValues.length > 0 && argValues[0] && argValues[0].kind === D.V.CONCRETE)
      ? ('|' + typeof argValues[0].value + ':' + String(argValues[0].value))
      : '';
    const dk = (loc ? (loc.file + ':' + loc.pos) : '?') + '|m|' + domType + '|' + instr.methodName + arg0Key;
    const prev = ctx.dedup.domMutationsByKey.get(dk);
    if (prev) {
      if (thisValue && prev.target !== thisValue && !D.leq(thisValue, prev.target, ctx.typeDB)) {
        prev.target = D.join(prev.target, thisValue, ctx.typeDB);
      }
      const maxLen = Math.max(prev.args.length, argValues.length);
      for (let ai = 0; ai < maxLen; ai++) {
        const pa = ai < prev.args.length ? prev.args[ai] : null;
        const ca = ai < argValues.length ? argValues[ai] : null;
        if (pa === ca) continue;
        if (pa && ca) {
          if (!D.leq(ca, pa, ctx.typeDB)) prev.args[ai] = D.join(pa, ca, ctx.typeDB);
        } else {
          prev.args[ai] = pa || ca;
        }
      }
      const curPath = ctx.frame.path || null;
      if (prev.pathFormula !== curPath) prev.pathFormula = D.joinPaths(prev.pathFormula, curPath);
      return;
    }
    const rec = {
      kind: instr.methodName,
      category: 'method',
      targetType: domType,
      target: thisValue,
      args: argValues.slice(),
      site: loc,
      pathFormula: ctx.frame.path || null,
    };
    ctx.dedup.domMutationsByKey.set(dk, rec);
    ctx.domMutations.push(rec);
  }

  // recordDomMutationForWrite — SetProp analogue of
  // recordDomMutation. Fired from applySetProp. Skips properties
  // already covered by the innerHtmlAssignments channel
  // (innerHTML, outerHTML, insertAdjacentHTML) so consumers
  // don't have to dedupe.
  function recordDomMutationForWrite(ctx, obj, propName, val, loc) {
    if (!ctx.domMutations) return;
    if (!obj) return;
    if (propName === 'innerHTML' || propName === 'outerHTML') return;
    const typeNames = (obj.typeNames && obj.typeNames.size > 0)
      ? D.allTypeNames(obj)
      : (obj.typeName ? [obj.typeName] : null);
    if (!typeNames) return;
    let domType = null;
    for (const tn of typeNames) {
      if (isDomMutationType(ctx, tn)) { domType = tn; break; }
    }
    if (!domType) return;
    ctx.epochs.pathObs = (ctx.epochs.pathObs || 0) + 1;
    ctx.epochs.pathPruned = (ctx.epochs.pathPruned || 0) + 1;
    ctx.epochs.sinkObs = (ctx.epochs.sinkObs || 0) + 1;
    const dk = (loc ? (loc.file + ':' + loc.pos) : '?') + '|p|' + domType + '|' + propName;
    const prev = ctx.dedup.domMutationsByKey.get(dk);
    if (prev) {
      if (obj && prev.target !== obj && !D.leq(obj, prev.target, ctx.typeDB)) {
        prev.target = D.join(prev.target, obj, ctx.typeDB);
      }
      const pa = prev.args[0];
      if (pa !== val) {
        if (pa && val) {
          if (!D.leq(val, pa, ctx.typeDB)) prev.args[0] = D.join(pa, val, ctx.typeDB);
        } else {
          prev.args[0] = pa || val;
        }
      }
      const curPath = ctx.frame.path || null;
      if (prev.pathFormula !== curPath) prev.pathFormula = D.joinPaths(prev.pathFormula, curPath);
      return;
    }
    const rec = {
      kind: propName,
      category: 'property-set',
      targetType: domType,
      target: obj,
      args: [val],
      site: loc,
      pathFormula: ctx.frame.path || null,
    };
    ctx.dedup.domMutationsByKey.set(dk, rec);
    ctx.domMutations.push(rec);
  }

  function isDomMutationType(ctx, typeName) {
    if (!typeName) return false;
    if (!ctx.typeDB || !ctx.typeDB.types) return false;
    if (!ctx.caches.domType) ctx.caches.domType = new Map();
    const cached = ctx.caches.domType.get(typeName);
    if (cached !== undefined) return cached;
    let t = typeName;
    const visited = new Set();
    while (t && !visited.has(t)) {
      visited.add(t);
      if (DOM_ROOT_TYPES.has(t)) {
        ctx.caches.domType.set(typeName, true);
        return true;
      }
      const desc = dbType(ctx.typeDB, t);
      if (!desc) break;
      t = desc.extends || null;
    }
    ctx.caches.domType.set(typeName, false);
    return false;
  }

  // recordStringLiteralArgs — push a LiteralObservation for
  // every concrete-string argument of a recorded call. The
  // context is built from the callee description so consumers
  // can filter to a specific API (e.g. "every concrete string
  // passed as the first arg of fetch").
  //
  // Shape (LiteralObservation):
  //
  //   {
  //     value: string,
  //     context: string,          -- e.g. 'fetch/0', 'Element.setAttribute/1'
  //     site: Location,
  //     sinkKind: string | null,  -- from sink classification, if any
  //   }
  function recordStringLiteralArgs(ctx, instr, callee, thisValue, argValues, loc) {
    if (!ctx.stringLiterals) return;
    const base = instr.methodName
      ? (thisValue && thisValue.typeName
          ? thisValue.typeName + '.' + instr.methodName
          : instr.methodName)
      : (instr.calleeName || '<anonymous>');
    const locPrefix = loc ? (loc.file + ':' + loc.pos) : '?';
    for (let i = 0; i < argValues.length; i++) {
      const a = argValues[i];
      if (!a || a.kind !== D.V.CONCRETE || typeof a.value !== 'string') continue;
      const context = base + '/' + i;
      const sk = locPrefix + '|' + context + '|' + a.value;
      if (ctx.dedup.stringLiteralKeys.has(sk)) continue;
      ctx.dedup.stringLiteralKeys.add(sk);
      ctx.stringLiterals.push({
        value: a.value,
        context,
        site: loc,
        sinkKind: null,
      });
    }
  }

  // recordStringLiteralSetProp — SetProp analogue: if `val` is
  // a concrete string, record it with context `<type>.<prop>`.
  function recordStringLiteralSetProp(ctx, obj, propName, val, loc) {
    if (!ctx.stringLiterals) return;
    if (!val || val.kind !== D.V.CONCRETE || typeof val.value !== 'string') return;
    const typeName = obj && obj.typeName ? obj.typeName : '<anonymous>';
    const context = typeName + '.' + propName;
    const sk = (loc ? (loc.file + ':' + loc.pos) : '?') + '|' + context + '|' + val.value;
    if (ctx.dedup.stringLiteralKeys.has(sk)) return;
    ctx.dedup.stringLiteralKeys.add(sk);
    ctx.stringLiterals.push({
      value: val.value,
      context,
      site: loc,
      sinkKind: null,
    });
  }

  // Wave 12 / Phase E: record innerHTML-family assignments so the
  // DOM-conversion consumer can iterate them post-walk. Records
  // every write to a property the TypeDB classifies as an 'html'
  // sink — regardless of whether the value is tainted — because
  // the consumer rewrites even concrete assignments into
  // createElement/appendChild trees.
  //
  // Shape (InnerHtmlAssignment):
  //   {
  //     kind: 'innerHTML' | 'outerHTML' | 'insertAdjacentHTML',
  //     targetType: string,          -- receiver's typeName
  //     value: Value,                -- the value written
  //     location: Location,          -- where the assignment sits
  //     labels: string[],            -- taint labels on value
  //   }
  //
  // `kind` is the property name. Consumers that need to
  // distinguish innerHTML from outerHTML check this field.
  function maybeRecordInnerHtmlAssignment(ctx, obj, propName, val, loc) {
    if (!ctx.innerHtmlAssignments) return;
    if (!ctx.typeDB || !obj) return;
    const typeNames = (obj.typeNames && obj.typeNames.size > 0)
      ? D.allTypeNames(obj)
      : (obj.typeName ? [obj.typeName] : null);
    if (!typeNames) return;
    let htmlType = null;
    for (const tn of typeNames) {
      const sinkInfo = TDB.classifySinkByTypeViaDB(ctx.typeDB, tn, propName);
      if (sinkInfo && sinkInfo.type === 'html') { htmlType = tn; break; }
    }
    if (!htmlType) return;
    const ihFile = loc ? loc.file : null;
    const ihPos = loc ? loc.pos : null;
    const list = ctx.innerHtmlAssignments;
    for (let i = list.length - 1; i >= 0; i--) {
      const prev = list[i];
      if (!prev || prev.kind !== propName || prev.targetType !== htmlType) continue;
      if ((prev.location ? prev.location.file : null) !== ihFile ||
          (prev.location ? prev.location.pos : null) !== ihPos) continue;
      if (val && prev.value && D.leq(val, prev.value, ctx.typeDB)) return;
    }
    const labels = val && val.labels
      ? Array.from(val.labels).sort()
      : [];
    list.push({
      kind: propName,
      targetType: htmlType,
      value: val,
      location: loc,
      labels,
    });
  }

  return {
    EPHEMERAL_SOURCE_LABELS,
    DOM_CELL_PREFIX,
    DOM_ROOT_TYPES,
    recordSymbol,
    allocSourceSym,
    allocChildSym,
    recordSymChild,
    parentScopeFromSym,
    recordSourceDelivery,
    resolveTagFromType,
    instrLoc,
    domCellKey,
    domStateField,
    domCellRead,
    readTypeToSort,
    sourceLabelToReason,
    extractValueFormula,
    attributeTaintSources,
    emitTaintFlow,
    maybeEmitSinkFlowForWrite,
    maybeEmitDynamicDomWriteSink,
    maybeEmitSinkFlowForCall,
    resolveCallDescriptor,
    snapshotCallArg,
    recordCallSite,
    recordDomMutation,
    recordDomMutationForWrite,
    isDomMutationType,
    recordStringLiteralArgs,
    recordStringLiteralSetProp,
    maybeRecordInnerHtmlAssignment,
  };
}

module.exports = { createSinks };
