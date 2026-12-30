// taint-report.js — human-friendly taint-flow presentation and
// PoC reproducer synthesis.
//
// Reads `trace.taintFlows`, then per flow:
//
//   * Looks up the attempts library at `typeDB.exploits[sink.exploit]`.
//     Every payload shape lives in the TypeDB as pure data — the
//     consumer holds zero hardcoded exploit strings.
//
//   * Builds an SMT predicate from each attempt's `trigger`
//     ('contains' / 'equals' / 'prefixof') applied to the flow's
//     `valueFormula`, conjoins it with the flow's pathFormula,
//     and asks Z3 for a model. First SAT wins.
//
//   * Emits a runnable JavaScript program — a PoC — that
//     orchestrates every source binding through its declared
//     delivery mechanism (URL construction + navigation for
//     location-*, postMessage after load for message handlers,
//     localStorage setItem before navigation, etc.). The PoC is
//     a string the consumer can paste into a browser console to
//     demonstrate the flow.
//
// The consumer does NO hardcoded mapping of sink-kind → payload
// or source-label → delivery. Every choice lives in the TypeDB:
// swap `options.typeDB` and PoCs come out different.
//
// Options:
//
//   contextUrl       — base URL the PoC navigates the victim to.
//                      Default 'https://example.com/'.
//   smtTimeoutMs     — per Z3 call.
//   deliveryEmitters — overrides for per-delivery-code JS
//                      emitters; consumer-supplied JS that takes
//                      (value, context) and returns a snippet.

'use strict';

const { query, defaultTypeDB: TDB, smt: SMT, z3: Z3 } = require('../src/index.js');
const { assertPlainOptions, resolveTrace, checkAborted } = require('./shared.js');
const PocOracle = require('./poc-oracle.js');

// Trigger predicates: map TypeDB trigger-name → SMT helper.
// The ONLY hardcoded knowledge in this consumer. These are
// mathematical primitives of the string theory Z3 implements
// — no user-facing choices encoded here.
const TRIGGERS = {
  contains:       (val, payload) => SMT.mkContains(val, SMT.mkConst(payload)),
  equals:         (val, payload) => SMT.mkCmp('===', val, SMT.mkConst(payload)),
  prefixof:       (val, payload) => SMT.mkPrefixOf(SMT.mkConst(payload), val),
  suffixof:       (val, payload) => SMT.mkSuffixOf(SMT.mkConst(payload), val),
  jsUrlAuthority: (val) => {
    const hostSym = SMT.mkSym('__uauth_host', 'String');
    const urlForm = SMT.mkConcat(
      SMT.mkConst('javascript://'),
      SMT.mkConcat(hostSym, SMT.mkConst('/%0aalert(1)'))
    );
    return SMT.mkAnd(
      SMT.mkCmp('===', val, urlForm),
      SMT.mkCmp('>', SMT.mkLength(hostSym), SMT.mkConst(0))
    );
  },
};

// Default per-delivery JS emitters. Each takes (value, ctx) —
// `value` is the string the attacker must supply at this
// source, `ctx` is the accumulated PoC-build context
// ({ contextUrl, target, seen, parts, ... }). Emitters may
// return either:
//   * a string (inline snippet), or
//   * { setup, navigate, postload } for staged delivery
//     (setup runs synchronously, navigate opens the victim,
//     postload runs after `load` fires on the opened window).
//
// Consumers can override by passing `options.deliveryEmitters`;
// unknown delivery codes fall through to a generic placeholder.
const DEFAULT_DELIVERY_EMITTERS = {
  'location-fragment': (value) => ({
    urlHash: value,
  }),
  'location-search': (value, ctx) => ({
    urlSearch: (ctx && ctx.queryParam)
      ? (encodeURIComponent(String(ctx.queryParam)) + '=' +
         encodeURIComponent(typeof value === 'string' ? value : JSON.stringify(value)))
      : value,
  }),
  'location-pathname': (value) => ({
    urlPath: value,
  }),
  'location-href': (value) => ({
    urlFull: value,
  }),
  'postMessage:data': (value) => ({
    // `value` may be a string OR an object (when the flow's
    // path references multiple fields of `ev.data`). postMessage
    // natively accepts any structured-clone-able value. When the
    // object carries an own `"__proto__"` key (prototype-pollution
    // PoC), wrap in `JSON.parse(...)` so JS object-literal syntax
    // does not turn `"__proto__"` into `[[Prototype]]`.
    postload: [
      '  w.postMessage(' + jsReprPreservingOwnProto(value) + ', "*");',
    ],
  }),
  'postMessage:origin': (value) => ({
    // The attacker can't choose origin — it's determined by
    // where the postMessage call is made from. Emit a note
    // citing the synthesized origin rather than an inert snippet.
    note: '// NOTE: the flow requires `event.origin` = ' + jsRepr(value) + '. ' +
          'Host the PoC on that origin (or use an iframe/popup ' +
          'from it) so `window.postMessage(..., "*")` delivers ' +
          'the expected origin.',
  }),
  'localStorage': (value, ctx) => ({
    setup: [
      'localStorage.setItem(' + jsRepr(ctx.storageKey || 'key') + ', ' + jsRepr(value) + ');',
    ],
  }),
  'sessionStorage': (value, ctx) => ({
    setup: [
      'sessionStorage.setItem(' + jsRepr(ctx.storageKey || 'key') + ', ' + jsRepr(value) + ');',
    ],
  }),
  'cookie': (value, ctx) => {
    const raw = typeof value === 'string' ? value : JSON.stringify(value);
    const key = ctx.cookieKey || 'key';
    if (/[;\r\n]/.test(raw)) {
      const safe = raw.replace(/;/g, '%3B').replace(/\r/g, '%0D').replace(/\n/g, '%0A');
      return {
        note: '// NOTE: cookie value for `' + key + '` contains `;` or newline which ' +
              '`document.cookie` truncates at `;`. Encoded `;` as `%3B` below; if the ' +
              'target does not URL-decode cookies, supply this value via a `Set-Cookie` header.',
        setup: [
          'document.cookie = ' + jsRepr(key + '=' + safe) + ';',
        ],
      };
    }
    return {
      setup: [
        'document.cookie = ' + jsRepr(key + '=' + raw) + ';',
      ],
    };
  },
  'window-name': (value) => ({
    // `window.name` survives cross-origin navigation when supplied as the
    // second argument to `window.open(url, name)` — assigning `w.name = ...`
    // after opening throws `SecurityError` cross-origin.
    windowName: typeof value === 'string' ? value : JSON.stringify(value),
  }),
  'referrer': (value) => ({
    note: '// NOTE: the flow reads `document.referrer` = ' + jsRepr(value) + '. ' +
          'Serve the PoC page at that URL (with `Referrer-Policy: unsafe-url`, ' +
          'or rewrite the attacker URL via `history.replaceState(null, "", ...)`) ' +
          'and navigate via a link (<a href>, Location header, etc.) to the ' +
          'target URL below.',
  }),
  'network-response': (value, ctx) => ({
    note: '// NOTE: the flow requires a specific network response ' +
          'body. Stand up a service worker or mock server ' +
          'returning ' + jsRepr(value) + ' for the relevant fetch.',
  }),
  'file-drop': (value) => ({
    // UI-interaction: self-XSS. The victim cooperates by
    // dropping a file. Build a lure page that instructs + auto-
    // fills on click (still requires user cooperation, which
    // is what `ui-interaction` means in the assumption model).
    selfXssLure: {
      kind: 'file-drop',
      value: typeof value === 'string' ? value : JSON.stringify(value),
      instruction: 'Drop a file whose content is the value shown.',
    },
  }),
  'clipboard-paste': (value) => ({
    selfXssLure: {
      kind: 'clipboard-paste',
      value: typeof value === 'string' ? value : JSON.stringify(value),
      instruction: 'Paste the following text into the target field.',
    },
  }),
  'ui-form-input': (value) => ({
    selfXssLure: {
      kind: 'form-input',
      value: typeof value === 'string' ? value : JSON.stringify(value),
      instruction: 'Type the value shown into the target field.',
    },
  }),
  'history-state': (value) => ({
    note: '// NOTE: `history.state` is scoped to the target browsing context; calling ' +
          '`history.pushState(...)` in the opener does NOT populate `w.history.state` in ' +
          'a newly opened window. Run same-origin so `w.history.replaceState` + reload ' +
          'delivers the state, or invoke `history.pushState(' + jsReprPreservingOwnProto(value) + ', "")` on the target page.',
    postload: [
      '  // Same-origin only: populate w.history.state and reload the victim window.',
      '  try { w.history.replaceState(' + jsReprPreservingOwnProto(value) + ', ""); w.location.reload(); } catch (e) {}',
    ],
  }),
};

function jsRepr(v) {
  return JSON.stringify(v);
}

function hasOwnProtoKey(v) {
  if (!v || typeof v !== 'object') return false;
  if (Array.isArray(v)) {
    for (let i = 0; i < v.length; i++) {
      if (hasOwnProtoKey(v[i])) return true;
    }
    return false;
  }
  const keys = Object.keys(v);
  for (let i = 0; i < keys.length; i++) {
    if (keys[i] === '__proto__' || hasOwnProtoKey(v[keys[i]])) return true;
  }
  return false;
}

function jsReprPreservingOwnProto(v) {
  if (hasOwnProtoKey(v)) {
    return 'JSON.parse(' + JSON.stringify(JSON.stringify(v)) + ')';
  }
  return JSON.stringify(v);
}

function acceptsSmtSkipped(options) {
  if (!options) return false;
  if (options.z3 === false) return true;
  if (!options.accept) return false;
  if (options.accept instanceof Set) return options.accept.has('smt-skipped');
  if (Array.isArray(options.accept)) return options.accept.indexOf('smt-skipped') >= 0;
  return false;
}

async function synthesisePocForFlow(flow, db, options, sourceSchema, symbolTable) {
  const timeoutMs = options.smtTimeoutMs != null ? options.smtTimeoutMs : 5000;
  const signal = (options && options.signal) || null;
  const val = flow.valueFormula;

  // Concrete-literal flow: no solving needed.
  if (val && val.value && typeof val.value.val === 'string') {
    const direct = buildDirectBindings(flow, val.value.val);
    return {
      verdict: 'trivial',
      payload: val.value.val,
      bindings: direct.bindings,
      deliveries: direct.deliveries,
      prerequisites: [],
      attempt: 'concrete',
      witness: { __const__: val.value.val },
      note: null,
    };
  }

  // Look up exploit attempts from the TypeDB.
  const exploitName = flow.sink && flow.sink.exploit;
  const exploitDesc = exploitName && db && db.exploits && db.exploits[exploitName];
  const attempts = (exploitDesc && exploitDesc.attempts) || null;

  if (!attempts || attempts.length === 0) {
    return {
      verdict: 'unsolvable',
      payload: null,
      bindings: {},
      deliveries: [],
      prerequisites: [],
      attempt: null,
      witness: null,
      note: exploitName
        ? 'no exploit attempts declared for `' + exploitName + '` in typeDB.exploits'
        : 'sink has no `exploit` tag — TypeDB needs an exploit name to drive PoC synthesis',
    };
  }

  // Direct attacker-controlled flow (no path / no symbolic value).
  if (!flow.pathFormula && !val) {
    const primary = attempts[0];
    const direct = buildDirectBindings(flow, primary.payload);
    const shaped = shapeProtoPollutionBindings(direct, flow, primary.payload, symbolTable, sourceSchema, null);
    return {
      verdict: 'synthesised',
      payload: primary.payload,
      bindings: shaped.bindings,
      deliveries: shaped.deliveries,
      prerequisites: [],
      attempt: primary.name,
      witness: null,
      note: shaped.viaNote || ('direct attacker-controlled flow; attacker-supplied ' +
        'source value equals the sink-arriving payload'),
    };
  }

  // When the caller opted into `smt-skipped` (e.g. Fast mode), do not invoke Z3.
  if (acceptsSmtSkipped(options)) {
    return {
      verdict: 'unsolvable',
      payload: null,
      bindings: {},
      deliveries: [],
      prerequisites: [],
      attempt: null,
      witness: null,
      note: 'SMT solving skipped (smt-skipped accepted) — switch to Precise mode for Z3 PoC synthesis',
    };
  }

  // Constrained flow: try each attempt. Conjoin
  // pathFormula ∧ trigger(valueFormula, payload). First SAT wins.
  // Track solver `unknown` / `incompatible` outcomes separately from `unsat`
  // so timeouts and sort conflicts NEVER get mislabeled green `infeasible`.
  const activeSolver = (options && options.solver && typeof options.solver.getModelWithStatus === 'function')
    ? options.solver
    : Z3;
  const basePath = flow.pathFormula || null;
  if (basePath) {
    checkAborted(signal);
    const baseReGuards = SMT.addRegexCaptureGuards(basePath, symbolTable);
    if (baseReGuards && typeof activeSolver.getModelWithStatus === 'function') {
      const pathCheck = SMT.mkAnd(basePath, baseReGuards);
      if (pathCheck && !pathCheck.incompatible && !pathCheck.witnessOnly) {
        const pr = await activeSolver.getModelWithStatus(pathCheck, timeoutMs, signal ? { signal } : undefined);
        if (pr && pr.status === 'unsat') {
          return {
            verdict: 'infeasible',
            payload: null,
            bindings: {},
            deliveries: [],
            prerequisites: [],
            attempt: null,
            witness: null,
            note: 'path condition contradicts regex capture-group constraints (UNSAT)',
          };
        }
      }
    }
  }
  const notes = [];
  const isWitnessOnly = !!(val && val.witnessOnly);
  let hadUnknownOrIncompatible = false;
  let hadContextRejection = false;
  if (val && val.expr && PocOracle.HTML_ORACLE_EXPLOITS.has(exploitName) &&
      PocOracle.htmlSlotsProvablyInert(val.expr, basePath ? basePath.expr : null, exploitName)) {
    return {
      verdict: 'unsolvable',
      payload: null,
      bindings: {},
      deliveries: [],
      prerequisites: [],
      attempt: null,
      witness: null,
      note: 'HTML context oracle proved every symbolic body slot cannot open a tag (< is eliminated/forbidden)',
    };
  }
  const isHtmlOracle = PocOracle.HTML_ORACLE_EXPLOITS.has(exploitName);
  const isJsOracle = PocOracle.JS_ORACLE_EXPLOITS.has(exploitName);
  const isFunctionSink = !!(flow && flow.sink &&
    (flow.sink.targetType === 'GlobalFunctionCtor' ||
     (typeof flow.sink.prop === 'string' && flow.sink.prop.startsWith('Function.'))));
  if (val && val.expr && isJsOracle &&
      PocOracle.jsSlotsProvablyInert(val.expr, basePath ? basePath.expr : null, exploitName, { allowReturn: isFunctionSink })) {
    return {
      verdict: 'unsolvable',
      payload: null,
      bindings: {},
      deliveries: [],
      prerequisites: [],
      attempt: null,
      witness: null,
      note: 'JS context oracle proved every symbolic string-literal slot cannot break out of its enclosing quote',
    };
  }
  const orderedAttempts = (isHtmlOracle && val && val.expr)
    ? PocOracle.prioritizeHtmlAttempts(attempts, val.expr)
    : (isJsOracle && val && val.expr)
      ? PocOracle.prioritizeJsAttempts(attempts, val.expr)
      : attempts;
  const stripSynthHelperSyms = (model) => {
    if (!model) return model;
    const out = Object.create(null);
    for (const k of Object.keys(model)) {
      if (k.startsWith('__rpre_') || k.startsWith('__cpre_') || k === '__uauth_host') continue;
      out[k] = model[k];
    }
    return out;
  };
  const oracleExecutes = (isHtmlOracle || isJsOracle)
    ? ((c) => isHtmlOracle
        ? PocOracle.htmlPocExecutes(c, exploitName)
        : PocOracle.jsCodePocExecutes(c, { allowReturn: isFunctionSink }))
    : null;
  for (const attempt of orderedAttempts) {
    checkAborted(signal);
    const trig = TRIGGERS[attempt.trigger];
    if (!trig) {
      notes.push(attempt.name + ': unknown trigger `' + attempt.trigger + '`');
      hadUnknownOrIncompatible = true;
      continue;
    }
    if (val && val.expr &&
        (attempt.trigger === 'contains' || attempt.trigger === 'equals' || attempt.trigger === 'prefixof') &&
        (SMT.replaceAllEliminatesSubstr(val.expr, attempt.payload) ||
         SMT.pathForbidsPayloadSubstr(basePath, val.expr, attempt.payload) ||
         PocOracle.segmentAlphabetForbidsPayload(
           val.expr, attempt.payload, attempt.trigger, basePath ? basePath.expr : null))) {
      notes.push(attempt.name + ': UNSAT (eliminated by path/replace_all)');
      continue;
    }
    let formula = basePath;
    if (val) {
      const c = trig(val, attempt.payload);
      if (c) {
        formula = formula ? SMT.mkAnd(formula, c) : c;
      }
    }
    if (!formula) {
      const direct = buildDirectBindings(flow, attempt.payload);
      const shaped = shapeProtoPollutionBindings(direct, flow, attempt.payload, symbolTable, sourceSchema, null);
      return {
        verdict: 'synthesised',
        payload: attempt.payload,
        bindings: shaped.bindings,
        deliveries: shaped.deliveries,
        prerequisites: [],
        attempt: attempt.name,
        witness: null,
        note: shaped.viaNote || 'path and value are unconstrained; direct delivery',
      };
    }
    const splitGuards = SMT.addSplitDelimiterGuards(formula, symbolTable);
    const virtualGuards = SMT.addVirtualSourceGuards(formula, symbolTable);
    const applyGuards = (candFormula) => {
      let out = candFormula;
      if (out && !out.incompatible && virtualGuards) out = SMT.mkAnd(out, virtualGuards);
      if (out && !out.incompatible && splitGuards) out = SMT.mkAnd(out, splitGuards);
      return out;
    };
    const solveFormula = applyGuards(formula);
    if (!solveFormula || solveFormula.incompatible) {
      hadUnknownOrIncompatible = true;
      notes.push(attempt.name + ': INCOMPATIBLE');
      continue;
    }
    const solveWithPreferredBrowserInv = (candFormula) => {
      checkAborted(signal);
      return typeof activeSolver.solveWithBrowserInvariants === 'function'
        ? activeSolver.solveWithBrowserInvariants(candFormula, symbolTable, timeoutMs, signal)
        : activeSolver.getModelWithStatus(candFormula, timeoutMs, signal ? { signal } : undefined);
    };
    let res = null;
    let triedCleanStrengthen = false;
    const hasNegContainsGuard = !!(virtualGuards || splitGuards ||
      (solveFormula.expr && (
        (solveFormula.expr.indexOf('(not ') !== -1 &&
         solveFormula.expr.indexOf('(str.contains ') !== -1) ||
        solveFormula.expr.indexOf('(str.indexof ') !== -1
      )));
    if (hasNegContainsGuard && val && attempt.trigger === 'contains') {
      triedCleanStrengthen = true;
      const eqC = TRIGGERS.equals(val, attempt.payload);
      if (eqC) {
        let eqFormula = basePath ? SMT.mkAnd(basePath, eqC) : eqC;
        eqFormula = applyGuards(eqFormula);
        if (eqFormula && !eqFormula.incompatible) {
          const eqRes = await solveWithPreferredBrowserInv(eqFormula);
          if (eqRes && eqRes.status === 'sat' && eqRes.model) {
            res = eqRes;
          }
        }
      }
    }
    if (!res && val && val.expr && attempt.trigger === 'contains' &&
        val.expr.indexOf('(str.replace ') !== -1) {
      // Sound strengthening for single non-global `str.replace(INNER, NEEDLE, REPL)`:
      //   - When NEEDLE occurs in `payload`, `INNER = __rpre + NEEDLE + payload`
      //     with `not(contains(__rpre, NEEDLE))` replaces only the decoy NEEDLE
      //     and leaves `payload` intact — solving in ~2ms without Z3 `str.replace`
      //     backtracking or broken-tag noise prefixes.
      //   - When NEEDLE does not occur in `payload`, `INNER = payload` with
      //     `not(contains(INNER, NEEDLE))` is a sound no-op reduction.
      const repSegs = PocOracle.singleReplaceSegments(val.expr);
      const isHtmlExploit = PocOracle.HTML_ORACLE_EXPLOITS.has(exploitName);
      for (let ri = 0; ri < repSegs.length && !res; ri++) {
        const rs = repSegs[ri];
        const innerF = { expr: rs.innerExpr, sorts: val.sorts || Object.create(null), isBool: false, stringResult: true };
        const needleLit = SMT.mkConst(rs.needle);
        const payloadLit = SMT.mkConst(attempt.payload);
        if (attempt.payload.indexOf(rs.needle) >= 0) {
          // Try minimal zero-prefix decoy `INNER = NEEDLE + payload` first:
          // avoids unconstrained prefix symbols and keeps Z3 fast & deterministic.
          let minCand = SMT.mkCmp('===', innerF, SMT.mkConst(rs.needle + attempt.payload));
          if (basePath) minCand = SMT.mkAnd(basePath, minCand);
          minCand = applyGuards(minCand);
          if (minCand && !minCand.incompatible) {
            const minRes = await solveWithPreferredBrowserInv(minCand);
            if (minRes && minRes.status === 'sat' && minRes.model) {
              res = minRes;
              triedCleanStrengthen = true;
              continue;
            }
          }
          const preSymName = '__rpre_' + ri;
          const preSym = SMT.mkSym(preSymName, 'String');
          const eqInner = SMT.mkCmp('===', innerF, SMT.mkConcat(preSym, SMT.mkConcat(needleLit, payloadLit)));
          let guard = SMT.mkNot(SMT.mkContains(preSym, needleLit));
          if (isHtmlExploit) {
            for (const mc of ['<', '>', '"', "'"]) {
              if (mc !== rs.needle) {
                guard = SMT.mkAnd(guard, SMT.mkNot(SMT.mkContains(preSym, SMT.mkConst(mc))));
              }
            }
          }
          let cand = SMT.mkAnd(eqInner, guard);
          if (basePath) cand = SMT.mkAnd(basePath, cand);
          cand = applyGuards(cand);
          if (cand && !cand.incompatible) {
            const repRes = await solveWithPreferredBrowserInv(cand);
            if (repRes && repRes.status === 'sat' && repRes.model) {
              res = { status: 'sat', model: stripSynthHelperSyms(repRes.model) };
              triedCleanStrengthen = true;
            }
          }
        } else {
          let cand = SMT.mkAnd(
            SMT.mkCmp('===', innerF, payloadLit),
            SMT.mkNot(SMT.mkContains(innerF, needleLit))
          );
          if (basePath) cand = SMT.mkAnd(basePath, cand);
          cand = applyGuards(cand);
          if (cand && !cand.incompatible) {
            const repRes = await solveWithPreferredBrowserInv(cand);
            if (repRes && repRes.status === 'sat' && repRes.model) {
              res = repRes;
              triedCleanStrengthen = true;
            }
          }
        }
      }
    }
    if (!res && val && val.expr && attempt.trigger === 'contains' &&
        val.expr.indexOf('(str.replace_all ') !== -1) {
      // Exact preimage strengthening for `str.replace_all` chains:
      // e.g. `replace(/"/g, '\\"')` with `payload = '\\\\";alert(1);//'`
      // inverts to `INNER = '\\";alert(1);//'` (verified by forward simulation).
      const raSegs = PocOracle.replaceAllSegments(val.expr);
      for (let ri = 0; ri < raSegs.length && !res; ri++) {
        const rs = raSegs[ri];
        let pre = attempt.payload;
        for (let oi = rs.ops.length - 1; oi >= 0; oi--) {
          const { needle, repl } = rs.ops[oi];
          if (repl.length > 0 && pre.indexOf(repl) >= 0) {
            pre = pre.split(repl).join(needle);
          }
        }
        let sim = pre;
        for (let oi = 0; oi < rs.ops.length; oi++) {
          sim = sim.split(rs.ops[oi].needle).join(rs.ops[oi].repl);
        }
        if (sim !== attempt.payload) continue;
        const innerF = { expr: rs.innerExpr, sorts: val.sorts || Object.create(null), isBool: false, stringResult: true };
        let cand = SMT.mkCmp('===', innerF, SMT.mkConst(pre));
        if (basePath) cand = SMT.mkAnd(basePath, cand);
        cand = applyGuards(cand);
        if (cand && !cand.incompatible) {
          const raRes = await solveWithPreferredBrowserInv(cand);
          if (raRes && raRes.status === 'sat' && raRes.model) {
            res = raRes;
            triedCleanStrengthen = true;
          }
        }
      }
    }
    if (!res && val && val.expr && attempt.trigger === 'contains' &&
        (hasNegContainsGuard || solveFormula.expr.indexOf('(str.replace_all ') !== -1)) {
      triedCleanStrengthen = true;
      // Sound strengthening: `opaqueSegment = payload` implies
      // `contains(value, payload)`. Replace_all inside the segment is reduced
      // to its argument under the sound no-occurrence guards.
      const segs = PocOracle.viableOpaqueSegments(val.expr, attempt.payload, basePath ? basePath.expr : null);
      for (const segExpr of segs) {
        const red = SMT.reduceReplaceAllNoOp({ expr: segExpr, sorts: val.sorts, stringResult: true, isBool: false });
        let cand = TRIGGERS.equals(red.formula, attempt.payload);
        if (!cand || cand.incompatible) continue;
        for (const g of red.guards) cand = SMT.mkAnd(cand, { expr: g, sorts: val.sorts, isBool: true });
        let segFormula = basePath ? SMT.mkAnd(basePath, cand) : cand;
        segFormula = applyGuards(segFormula);
        if (!segFormula || segFormula.incompatible) continue;
        const segRes = await solveWithPreferredBrowserInv(segFormula);
        if (segRes && segRes.status === 'sat' && segRes.model) { res = segRes; break; }
      }
    }
    if (!res) {
      res = await solveWithPreferredBrowserInv(solveFormula);
    }
    let status = res ? res.status : null;
    let witness = (res && res.status === 'sat') ? res.model : null;
    if (witness === null && status === 'unknown' &&
        solveFormula.expr && solveFormula.expr.indexOf('(str.replace_all ') !== -1) {
      // Sound no-op strengthening for Z3's incomplete `str.replace_all` solver:
      // `not(str.contains(s, needle)) => str.replace_all(s, needle, repl) = s`.
      // Any model satisfying the reduced formula + non-occurrence guards is a
      // mathematically valid witness for the original `replaceAll` program.
      const redVal = val ? SMT.reduceReplaceAllNoOp(val) : null;
      const redPath = basePath ? SMT.reduceReplaceAllNoOp(basePath) : null;
      const guards = [];
      if (redVal) for (const g of redVal.guards) guards.push(g);
      if (redPath) for (const g of redPath.guards) guards.push(g);
      if (guards.length > 0) {
        const allSorts = Object.assign(Object.create(null), solveFormula.sorts);
        const guardExpr = guards.length === 1 ? guards[0] : '(and ' + guards.join(' ') + ')';
        const guardFormula = { expr: guardExpr, sorts: allSorts, isBool: true };
        const baseReduced = redPath ? redPath.formula : null;
        const valReduced = redVal ? redVal.formula : val;
        const candidates = [];
        if (valReduced && attempt.trigger === 'contains') {
          const eqC = TRIGGERS.equals(valReduced, attempt.payload);
          if (eqC) candidates.push(eqC);
        }
        if (valReduced) {
          const origC = trig(valReduced, attempt.payload);
          if (origC) candidates.push(origC);
        }
        if (candidates.length === 0) candidates.push(null);
        for (const cand of candidates) {
          let rf = guardFormula;
          if (baseReduced) rf = SMT.mkAnd(baseReduced, rf);
          if (cand) rf = SMT.mkAnd(rf, cand);
          rf = applyGuards(rf);
          if (!rf || rf.incompatible) continue;
          const r2 = await solveWithPreferredBrowserInv(rf);
          if (r2 && r2.status === 'sat' && r2.model) {
            witness = r2.model;
            status = 'sat';
            break;
          }
        }
      }
    }
    if (witness !== null && oracleExecutes && val && val.expr) {
      // Concrete post-solve verification: `contains` only proves the payload
      // reaches the sink string, not that it executes in the parsed HTML or JS.
      let concrete = SMT.evalSmtString(val.expr, witness);
      if (concrete !== null && oracleExecutes(concrete) === false &&
          attempt.trigger === 'contains' && !triedCleanStrengthen) {
        // Z3 is free to pad `contains` with syntax-breaking noise (`<a`, `"`, `/*`).
        // Retry once with clean segment equality / noise-free prefix before
        // rejecting this attempt as inert in the surrounding context.
        const segs = PocOracle.viableOpaqueSegments(val.expr, attempt.payload, basePath ? basePath.expr : null);
        const retryTargets = segs.length > 0 ? segs : [val.expr];
        let recovered = null;
        for (let si = 0; si < retryTargets.length && !recovered; si++) {
          const segF = { expr: retryTargets[si], sorts: val.sorts || Object.create(null), isBool: false, stringResult: true };
          const preSym = SMT.mkSym('__cpre_' + si, 'String');
          const cleanChars = isHtmlOracle ? ['<', '>', '"', "'"] : ['"', "'", '`', '\\', '/', '\n', '\r'];
          let cleanPre = null;
          for (const mc of cleanChars) {
            const g = SMT.mkNot(SMT.mkContains(preSym, SMT.mkConst(mc)));
            cleanPre = cleanPre ? SMT.mkAnd(cleanPre, g) : g;
          }
          const shapes = [
            TRIGGERS.equals(segF, attempt.payload),
            SMT.mkAnd(SMT.mkCmp('===', segF, SMT.mkConcat(preSym, SMT.mkConst(attempt.payload))), cleanPre),
          ];
          for (const sh of shapes) {
            if (!sh || sh.incompatible) continue;
            let rf = basePath ? SMT.mkAnd(basePath, sh) : sh;
            rf = applyGuards(rf);
            if (!rf || rf.incompatible) continue;
            const rr = await solveWithPreferredBrowserInv(rf);
            if (rr && rr.status === 'sat' && rr.model) {
              const cleaned = stripSynthHelperSyms(rr.model);
              const c2 = SMT.evalSmtString(val.expr, cleaned);
              if (c2 === null || oracleExecutes(c2) !== false) {
                recovered = cleaned;
                concrete = c2;
                break;
              }
            }
          }
        }
        if (recovered) {
          witness = recovered;
        }
      }
      if (concrete !== null && oracleExecutes(concrete) === false) {
        hadContextRejection = true;
        notes.push(attempt.name + ': REJECTED by ' + (isHtmlOracle ? 'HTML' : 'JS') +
          ' context oracle (inert in rendered code ' +
          JSON.stringify(concrete.length > 120 ? concrete.slice(0, 120) + '…' : concrete) + ')');
        continue;
      }
    }
    if (witness !== null) {
      checkAborted(signal);
      const preResolvedWitness = witness;
      const resolved = typeof activeSolver.solveWitness === 'function'
        ? await activeSolver.solveWitness(solveFormula, {
            symbolTable,
            timeoutMs,
            signal,
            witness,
          })
        : null;
      if (resolved) {
        if (resolved.status === 'sat' && resolved.model) {
          witness = resolved.model;
          if (oracleExecutes && val && val.expr) {
            let postConcrete = SMT.evalSmtString(val.expr, witness);
            if (postConcrete === null) {
              const combined = Object.assign(Object.create(null), preResolvedWitness, witness);
              postConcrete = SMT.evalSmtString(val.expr, combined);
            }
            if (postConcrete !== null && oracleExecutes(postConcrete) === false) {
              hadContextRejection = true;
              notes.push(attempt.name + ': REJECTED by ' + (isHtmlOracle ? 'HTML' : 'JS') +
                ' context oracle after decoder root resolution (inert in rendered code ' +
                JSON.stringify(postConcrete.length > 120 ? postConcrete.slice(0, 120) + '…' : postConcrete) + ')');
              witness = null;
              continue;
            }
          }
        } else {
          witness = null;
          status = resolved.status || 'unknown';
        }
      }
    }
    if (witness === null) {
      if (status === 'unknown' || status === 'incompatible') {
        hadUnknownOrIncompatible = true;
        notes.push(attempt.name + ': ' + status.toUpperCase());
      } else {
        notes.push(attempt.name + ': UNSAT');
      }
      continue;
    }
    if (witness !== null && witness.__uauth_host !== undefined) {
      witness = stripSynthHelperSyms(witness);
    }
    const split = witnessToBindings(witness, flow, sourceSchema, symbolTable);
    let finalPayload = attempt.payload;
    if (attempt.trigger === 'jsUrlAuthority' && val && val.expr) {
      const evaluated = SMT.evalSmtString(val.expr, witness);
      if (evaluated) finalPayload = evaluated;
    }
    const shaped = shapeProtoPollutionBindings(split, flow, finalPayload, symbolTable, sourceSchema, witness);
    return {
      verdict: 'synthesised',
      payload: finalPayload,
      bindings: shaped.bindings,
      deliveries: shaped.deliveries,
      prerequisites: shaped.prerequisites,
      attempt: attempt.name,
      witness,
      note: shaped.viaNote || null,
    };
  }

  if (hadUnknownOrIncompatible || hadContextRejection || isWitnessOnly) {
    return {
      verdict: 'unsolvable',
      payload: null,
      bindings: {},
      deliveries: [],
      prerequisites: [],
      attempt: null,
      witness: null,
      note: (hadUnknownOrIncompatible
        ? 'solver returned unknown/incompatible for one or more exploit attempts (not proven infeasible): '
        : (isWitnessOnly
          ? 'under-approximate witness formula did not yield a PoC (not proven infeasible): '
          : 'payloads reach the sink but none execute in the ' +
            (isJsOracle ? 'parsed JS' : 'rendered HTML') +
            ' context (not proven infeasible): ')) +
        notes.join('; '),
    };
  }

  return {
    verdict: 'infeasible',
    payload: null,
    bindings: {},
    deliveries: [],
    prerequisites: [],
    attempt: null,
    witness: null,
    note: 'all ' + attempts.length + ' exploit attempts UNSAT: ' + notes.join('; '),
  };
}

const buildChildToParentMap = SMT.buildChildToParentMap;
const walkSymbolAncestry = SMT.walkSymbolAncestry;
const materializeNestedTree = SMT.materializeNestedTree;

function buildDirectBindings(flow, payload) {
  const bindings = Object.create(null);
  const deliveries = [];
  const sources = (flow && flow.source) || [];
  if (sources.length === 0) {
    bindings['attacker-input'] = payload;
    deliveries.push({ label: 'attacker-input', delivery: null, queryParam: null, value: payload, symbol: null });
    return { bindings, deliveries };
  }
  const seenDeliv = new Set();
  for (const s of sources) {
    const label = s.label || 'attacker-input';
    const delivery = s.delivery || null;
    const queryParam = s.queryParam || null;
    const storageKey = s.storageKey || null;
    const cookieKey = s.cookieKey || null;
    const key = label + '|' + (delivery || '') + '|' + (queryParam || '') + '|' + (storageKey || '') + '|' + (cookieKey || '');
    if (seenDeliv.has(key)) continue;
    seenDeliv.add(key);
    const keyName = queryParam || storageKey || cookieKey;
    const bindKey = keyName
      ? (label + ':' + keyName)
      : ((!(label in bindings)) ? label : (delivery || label));
    bindings[bindKey] = payload;
    deliveries.push({ label, delivery, queryParam, storageKey, cookieKey, value: payload, symbol: null });
  }
  return { bindings, deliveries };
}

// Group a Z3 witness by its source-schema roots, reconstructing arbitrarily
// nested objects and arrays (e.g. `ev.data.meta.type` + `ev.data.payload.user.bio`,
// `JSON.parse(localStorage.getItem("cfg")).items[0].html`). Handles both
// parent-before-child and child-before-parent key orders cleanly.
function groupWitnessByParent(witness, flow, schema, symbolTable) {
  if (!witness) return {};
  schema = schema || {};
  symbolTable = symbolTable || {};
  const groups = Object.create(null);
  const childToParent = buildChildToParentMap(schema, symbolTable);
  for (const sym of Object.keys(witness)) {
    const anc = walkSymbolAncestry(sym, childToParent);
    if (anc.path.length > 0) {
      if (!groups[anc.root]) {
        groups[anc.root] = { entries: [], members: [] };
      } else if (!groups[anc.root].entries) {
        // Root appeared earlier as a scalar truthiness check (`if (ev.data)`):
        // upgrade cleanly to the structured container so child fields populate it.
        groups[anc.root].entries = [];
        delete groups[anc.root].scalar;
      }
      groups[anc.root].entries.push({ path: anc.path, value: witness[sym] });
      groups[anc.root].members.push(sym);
    } else {
      if (!groups[sym]) {
        groups[sym] = { scalar: witness[sym], members: [sym] };
      } else {
        // Already upgraded to a structured container by a descendant — just record membership.
        groups[sym].members.push(sym);
      }
    }
  }
  for (const parent in groups) {
    const g = groups[parent];
    if (g.entries) {
      g.object = materializeNestedTree(g.entries);
      delete g.entries;
    }
  }

  const sources = (flow && flow.source) || [];
  for (const parent in groups) {
    const g = groups[parent];
    let meta = symbolTable[parent] || null;
    if (!meta) {
      for (const mSym of g.members) {
        if (symbolTable[mSym]) { meta = symbolTable[mSym]; break; }
      }
    }
    let jsonEncoded = !!(meta && meta.jsonEncoded);
    let queryParam = (meta && meta.queryParam) || null;
    let storageKey = (meta && meta.storageKey) || null;
    let cookieKey = (meta && meta.cookieKey) || null;
    for (const mSym of g.members) {
      const mMeta = symbolTable[mSym];
      if (mMeta && mMeta.jsonEncoded) jsonEncoded = true;
      if (!queryParam && mMeta && mMeta.queryParam) queryParam = mMeta.queryParam;
      if (!storageKey && mMeta && mMeta.storageKey) storageKey = mMeta.storageKey;
      if (!cookieKey && mMeta && mMeta.cookieKey) cookieKey = mMeta.cookieKey;
    }
    g.jsonEncoded = jsonEncoded;
    g.queryParam = queryParam;
    g.storageKey = storageKey;
    g.cookieKey = cookieKey;
    if (meta && (meta.label || meta.delivery)) {
      g.label    = meta.label    || null;
      g.delivery = meta.delivery || null;
    } else {
      const m = parent.match(/^(.*)_\d+$/);
      const stem = m ? m[1] : parent;
      let found = null;
      for (const s of sources) {
        if (s.discriminator === stem || s.label === stem) { found = s; break; }
      }
      g.label    = found ? found.label    : (sources.length === 1 ? sources[0].label    : null);
      g.delivery = found ? found.delivery : (sources.length === 1 ? sources[0].delivery : null);
      if (!g.queryParam && found && found.queryParam) g.queryParam = found.queryParam;
    }
    g.own = groupIsOwn(g, parent, flow, symbolTable);
    g.reachesValue = groupReachesValue(g, parent, flow);
  }
  return groups;
}

function groupReachesValue(group, parent, flow) {
  const valueSorts = (flow && flow.valueFormula && flow.valueFormula.sorts) || null;
  if (!valueSorts) return false;
  if (parent in valueSorts) return true;
  for (const sym of group.members) {
    if (sym in valueSorts) return true;
  }
  return false;
}

function groupIsOwn(group, parent, flow, symbolTable) {
  if (groupReachesValue(group, parent, flow)) return true;
  const sinkFnId = flow && flow.sink && flow.sink.fnId;
  if (sinkFnId == null) return true;
  for (const sym of group.members) {
    const meta = symbolTable[sym];
    if (!meta || meta.fnId == null) return true;
    if (meta.fnId === sinkFnId) return true;
  }
  return false;
}

function groupValue(g) {
  if (g.object) {
    return g.jsonEncoded ? JSON.stringify(g.object) : g.object;
  }
  return g.scalar;
}

// Split a witness into the flow's own source bindings/deliveries and
// prerequisite deliveries other handlers need first.
//
// `deliveries` preserves EVERY distinct own source with its exact `delivery`
// code (e.g. both `postMessage:origin` and `postMessage:data`, or both
// `location-search` and `location-fragment`, or multiple `URLSearchParams`
// query parameters) so same-label sources never clobber each other.
function witnessToBindings(witness, flow, schema, symbolTable) {
  const groups = groupWitnessByParent(witness, flow, schema, symbolTable);
  const bindings = Object.create(null);
  const deliveries = [];
  const prerequisites = [];
  const ownGroups = [];

  for (const parent in groups) {
    const g = groups[parent];
    if (g.own) {
      ownGroups.push({ parent, g });
      continue;
    }
    const meta = (symbolTable && symbolTable[parent]) || null;
    prerequisites.push({
      label:      g.label || parent,
      delivery:   g.delivery || null,
      queryParam: g.queryParam || null,
      storageKey: g.storageKey || null,
      cookieKey:  g.cookieKey || null,
      value:      groupValue(g),
      symbol:     parent,
      handlerContext: meta ? meta.handlerContext || null : null,
    });
  }

  // Order value-reaching own groups first so the primary label key in
  // `bindings` (e.g. `bindings.postMessage`) always maps to the value-carrying
  // source (`ev.data`) rather than a same-label guard (`ev.origin`), while
  // same-label guards still appear under a distinct key (`postMessage:origin`)
  // and in `deliveries`.
  ownGroups.sort((a, b) => (b.g.reachesValue ? 1 : 0) - (a.g.reachesValue ? 1 : 0));

  for (const { parent, g } of ownGroups) {
    const val = groupValue(g);
    const label = g.label || parent;
    const delivery = g.delivery || null;
    const queryParam = g.queryParam || null;
    const storageKey = g.storageKey || null;
    const cookieKey = g.cookieKey || null;
    const bindKey = queryParam
      ? (label + ':' + queryParam)
      : ((!(label in bindings))
          ? label
          : (delivery && !(delivery in bindings) ? delivery : parent));
    bindings[bindKey] = val;
    deliveries.push({
      label,
      delivery,
      queryParam,
      storageKey,
      cookieKey,
      value: val,
      symbol: parent,
    });
  }

  return { bindings, deliveries, prerequisites };
}

// --- Prototype-pollution PoC shaping ---------------------------------------
//
// When `flow.via` contains a `prototype-pollution` step (written through
// `__proto__` or `constructor.prototype` onto a built-in prototype and later
// inherited at a gadget read), the raw sink payload alone is not enough to
// trigger the pollution. Using only engine-produced provenance (`flow.via`,
// `trace.symbolTable`, `trace.sourceSchema`, and the Z3 witness), shape the
// delivery bindings into an executable payload:
//
//   * Separate path-key source (`writeKeySymbol` backed by a `splitRoot`,
//     e.g. `path.split('.')` or `pointer.split('/').slice(1)`): emit the exact
//     delimiter-joined key path (`"__proto__.prop"`, `"/__proto__/prop"`, or
//     `"constructor.prototype.prop"`) alongside the value delivery.
//   * Structured / JSON container source (deep-merge / recursive copy): wrap
//     the payload in the polluted key chain (`{"__proto__":{"prop":payload}}`
//     or `{"constructor":{"prototype":{"prop":payload}}}`) at the exact
//     ancestor path (`basePath`), preserving any concrete guard fields solved
//     by Z3 (e.g. `{"mode":"apply","data":{"__proto__":{"prop":payload}}}`).

function primaryProtoPollutionStep(flow, childToParent) {
  const via = (flow && Array.isArray(flow.via)) ? flow.via : null;
  if (!via || via.length === 0) return null;
  const symDepth = (st) => {
    if (!st || !st.writeKeySymbol) return 1e9;
    if (childToParent) {
      return walkSymbolAncestry(st.writeKeySymbol, childToParent).path.length;
    }
    return String(st.writeKeySymbol).split('.').length;
  };
  let fallback = null;
  let propFallback = null;
  let protoBest = null;
  let protoBestDepth = Infinity;
  let ctorBest = null;
  let ctorBestDepth = Infinity;
  for (let i = via.length - 1; i >= 0; i--) {
    const st = via[i];
    if (!st || st.kind !== 'prototype-pollution') continue;
    if (!fallback) fallback = st;
    if (typeof st.property === 'string' && st.property.length > 0) {
      if (!propFallback) propFallback = st;
      const kp = Array.isArray(st.keyPath) ? st.keyPath : [];
      if (kp.length === 1 && kp[0] === '__proto__') {
        const d = symDepth(st);
        if (!protoBest || d < protoBestDepth) {
          protoBest = st;
          protoBestDepth = d;
        }
      } else if (kp.length === 2 && kp[0] === 'constructor' && kp[1] === 'prototype') {
        const d = symDepth(st);
        if (!ctorBest || d < ctorBestDepth) {
          ctorBest = st;
          ctorBestDepth = d;
        }
      }
    }
  }
  return protoBest || ctorBest || propFallback || fallback;
}

function buildProtoKeyChain(pp) {
  if (!pp || typeof pp.property !== 'string' || pp.property.length === 0) return null;
  const kp = Array.isArray(pp.keyPath) ? pp.keyPath : [];
  if (kp.length === 0) return null;
  if (kp.length === 1 && kp[0] === '__proto__') {
    return ['__proto__', pp.property];
  }
  if (kp.length === 2 && kp[0] === 'constructor' && kp[1] === 'prototype') {
    return ['constructor', 'prototype', pp.property];
  }
  // Direct writes onto `Object.prototype.x = input` need no outer key wrapper.
  if (kp.length === 1 && kp[0].indexOf('.prototype') >= 0) return null;
  return kp.concat([pp.property]);
}

function defineOwnValue(obj, key, value) {
  Object.defineProperty(obj, key, {
    value,
    enumerable: true,
    writable: true,
    configurable: true,
  });
}

function setNestedOwnPath(rootObj, path, leafValue) {
  let cur = rootObj;
  for (let i = 0; i < path.length - 1; i++) {
    const k = String(path[i]);
    const existing = Object.prototype.hasOwnProperty.call(cur, k) ? cur[k] : null;
    if (existing && typeof existing === 'object' && !Array.isArray(existing)) {
      cur = existing;
    } else {
      const next = {};
      defineOwnValue(cur, k, next);
      cur = next;
    }
  }
  if (path.length > 0) {
    defineOwnValue(cur, String(path[path.length - 1]), leafValue);
  }
  return rootObj;
}

function cloneWithOwnProto(val) {
  if (!val || typeof val !== 'object') return val;
  if (Array.isArray(val)) return val.map(cloneWithOwnProto);
  const out = {};
  const keys = Object.keys(val);
  for (let i = 0; i < keys.length; i++) {
    const k = keys[i];
    defineOwnValue(out, k, cloneWithOwnProto(val[k]));
  }
  return out;
}

function symbolIsJsonEncoded(rootSym, symbolTable) {
  if (!rootSym || !symbolTable) return false;
  const rootMeta = symbolTable[rootSym];
  if (rootMeta && rootMeta.jsonEncoded) return true;
  for (const symName in symbolTable) {
    const m = symbolTable[symName];
    if (!m || !m.jsonEncoded) continue;
    let cur = symName;
    const seen = new Set();
    while (cur && !seen.has(cur)) {
      seen.add(cur);
      if (cur === rootSym) return true;
      const cm = symbolTable[cur];
      cur = cm && cm.parent ? cm.parent : null;
    }
  }
  return false;
}

function resolveSplitKeyInfo(writeKeySymbol, symbolTable) {
  if (!writeKeySymbol || !symbolTable) return null;
  const meta = symbolTable[writeKeySymbol];
  if (!meta) return null;
  let rootMeta = null;
  let leadOffset = 0;
  if (meta.splitRoot && typeof meta.splitSep === 'string') {
    rootMeta = meta;
  } else if (meta.parent && symbolTable[meta.parent] &&
      symbolTable[meta.parent].splitRoot &&
      typeof symbolTable[meta.parent].splitSep === 'string') {
    rootMeta = symbolTable[meta.parent];
    leadOffset = typeof meta.splitIndex === 'number' && meta.splitIndex > 0 ? meta.splitIndex : 0;
  }
  if (!rootMeta) return null;
  const sorts = rootMeta.splitSourceSorts || null;
  const srcSyms = sorts ? Object.keys(sorts) : [];
  const sourceSym = srcSyms.length > 0 ? srcSyms[0] : null;
  return {
    splitRoot: rootMeta.name || writeKeySymbol,
    sep: rootMeta.splitSep,
    leadOffset,
    sourceSym,
  };
}

function bindKeyForDelivery(d, bindings) {
  const keyName = d.queryParam || d.storageKey || d.cookieKey;
  if (keyName) return (d.label || 'attacker-input') + ':' + keyName;
  const label = d.label || d.symbol || 'attacker-input';
  if (!(label in bindings)) return label;
  if (d.delivery && !(d.delivery in bindings)) return d.delivery;
  return d.symbol || label;
}

function rebuildBindingsFromDeliveries(deliveries) {
  const bindings = Object.create(null);
  for (let i = 0; i < deliveries.length; i++) {
    const d = deliveries[i];
    const bk = bindKeyForDelivery(d, bindings);
    bindings[bk] = d.value;
  }
  return bindings;
}

function dedupeGenericSearchDeliveries(deliveries) {
  const hasSpecificSearch = new Set();
  for (let i = 0; i < deliveries.length; i++) {
    const d = deliveries[i];
    if (d.delivery === 'location-search' && d.queryParam) {
      hasSpecificSearch.add(d.label || '');
    }
  }
  if (hasSpecificSearch.size === 0) return deliveries;
  return deliveries.filter((d) =>
    !(d.delivery === 'location-search' && !d.queryParam && hasSpecificSearch.has(d.label || ''))
  );
}

function pathStartsWithPrefix(path, prefix) {
  if (path.length < prefix.length) return false;
  for (let i = 0; i < prefix.length; i++) {
    if (path[i] !== prefix[i]) return false;
  }
  return true;
}

function isSyntheticZeroTail(path, startIdx) {
  if (startIdx >= path.length) return false;
  for (let i = startIdx; i < path.length; i++) {
    if (path[i] !== '0') return false;
  }
  return true;
}

function describeViaStep(step) {
  if (!step) return '';
  const target = (step.target || 'Object.prototype') + (step.property ? '.' + step.property : '');
  const kp = Array.isArray(step.keyPath) && step.keyPath.length > 0
    ? JSON.stringify(step.keyPath)
    : 'direct';
  const parts = [(step.kind || 'via') + ': ' + target + ' via ' + kp];
  if (step.writeLoc && step.writeLoc.file) {
    parts.push('write ' + describeSite(step.writeLoc));
  }
  if (step.readLoc && step.readLoc.file) {
    parts.push('read ' + describeSite(step.readLoc));
  }
  return parts.join(', ');
}

function shapeProtoPollutionBindings(split, flow, payload, symbolTable, schema, witness) {
  if (!flow || !Array.isArray(flow.via) || flow.via.length === 0) {
    return Object.assign({}, split, { viaNote: null });
  }
  symbolTable = symbolTable || {};
  schema = schema || {};
  const childToParent = buildChildToParentMap(schema, symbolTable);
  const pp = primaryProtoPollutionStep(flow, childToParent);
  const ppKeys = buildProtoKeyChain(pp);
  if (!pp || !ppKeys) {
    return Object.assign({}, split, { viaNote: null });
  }
  const deliveries = (split.deliveries || []).map((d) => Object.assign({}, d));
  const prerequisites = split.prerequisites || [];

  // Case 1: Separate path-key source (`path.split('.')`, `ptr.split('/').slice(1)`).
  const splitInfo = resolveSplitKeyInfo(pp.writeKeySymbol, symbolTable);
  if (splitInfo && splitInfo.sourceSym) {
    const keyParts = splitInfo.leadOffset > 0
      ? new Array(splitInfo.leadOffset).fill('').concat(ppKeys)
      : ppKeys;
    const keyPathStr = keyParts.join(splitInfo.sep);
    const srcMeta = symbolTable[splitInfo.sourceSym] || null;
    const keyDeliv = {
      label: (srcMeta && srcMeta.label) || 'url',
      delivery: (srcMeta && srcMeta.delivery) || null,
      queryParam: (srcMeta && srcMeta.queryParam) || null,
      storageKey: (srcMeta && srcMeta.storageKey) || null,
      cookieKey: (srcMeta && srcMeta.cookieKey) || null,
      value: keyPathStr,
      symbol: splitInfo.sourceSym,
    };
    const matchIdx = deliveries.findIndex((d) =>
      (d.symbol && d.symbol === keyDeliv.symbol) ||
      (d.delivery && d.delivery === keyDeliv.delivery &&
        (d.queryParam || null) === keyDeliv.queryParam &&
        (d.storageKey || null) === keyDeliv.storageKey &&
        (d.cookieKey || null) === keyDeliv.cookieKey)
    );
    if (matchIdx >= 0) {
      deliveries[matchIdx] = Object.assign({}, deliveries[matchIdx], { value: keyPathStr });
    } else {
      deliveries.push(keyDeliv);
    }
    const cleaned = dedupeGenericSearchDeliveries(deliveries);
    return {
      bindings: rebuildBindingsFromDeliveries(cleaned),
      deliveries: cleaned,
      prerequisites,
      viaNote: 'prototype pollution (' + describeViaStep(pp) + '); synthesized key path `' + keyPathStr + '`',
    };
  }

  // Case 1b: Separate JSON-array path-key source (`JSON.parse(qs.get("path"))`
  // passed as a key-segment array alongside a distinct value source). Preserve
  // the existing value delivery (or locate the distinct non-key source from
  // `flow.source` when `valueFormula` collapsed through recursion) and emit
  // the key-array delivery (wrapping prototype-traversal segments in 1-element
  // arrays when `pp.keyCoercedNonString` proves string keys were guarded and
  // non-string `ToPropertyKey` coercion was required).
  if (pp.writeKeySymbol && symbolTable[pp.writeKeySymbol]) {
    const keyAnc = walkSymbolAncestry(pp.writeKeySymbol, childToParent);
    const keyRootMeta = keyAnc.root ? (symbolTable[keyAnc.root] || null) : null;
    const keyIsArrayPath = keyAnc.path.length > 0
      ? isSyntheticZeroTail(keyAnc.path, 0)
      : Object.values(symbolTable).some((m) => m && m.parent === keyAnc.root && m.prop === '0');
    if (keyRootMeta && keyIsArrayPath && symbolIsJsonEncoded(keyAnc.root, symbolTable)) {
      const isKeyDeliv = (d) =>
        (d.symbol && d.symbol === keyAnc.root) ||
        (d.delivery && d.delivery === (keyRootMeta.delivery || null) &&
          (d.queryParam || null) === (keyRootMeta.queryParam || null) &&
          (d.storageKey || null) === (keyRootMeta.storageKey || null) &&
          (d.cookieKey || null) === (keyRootMeta.cookieKey || null));
      const keyMatchIdx = deliveries.findIndex(isKeyDeliv);
      let hasDistinctVal = deliveries.some((d) => !isKeyDeliv(d) && (d.queryParam || d.storageKey || d.cookieKey || d.symbol));
      if (!hasDistinctVal && Array.isArray(flow.source)) {
        const distinctSrc = flow.source.find((s) =>
          s && (s.queryParam || s.storageKey || s.cookieKey) && !isKeyDeliv(s)
        );
        if (distinctSrc) {
          // Match a symbolTable entry if available so reproducer metadata stays rich.
          const symEntry = Object.values(symbolTable).find((m) =>
            m && !m.parent &&
            (m.delivery || null) === (distinctSrc.delivery || null) &&
            (m.queryParam || null) === (distinctSrc.queryParam || null) &&
            (m.storageKey || null) === (distinctSrc.storageKey || null) &&
            (m.cookieKey || null) === (distinctSrc.cookieKey || null)
          );
          deliveries.push({
            label: distinctSrc.label || (symEntry && symEntry.label) || 'url',
            delivery: distinctSrc.delivery || null,
            queryParam: distinctSrc.queryParam || null,
            storageKey: distinctSrc.storageKey || null,
            cookieKey: distinctSrc.cookieKey || null,
            value: payload,
            symbol: symEntry ? symEntry.name : null,
          });
          hasDistinctVal = true;
        }
      }
      if (keyMatchIdx < 0 || hasDistinctVal) {
        const keyArr = pp.keyCoercedNonString
          ? ppKeys.slice(0, -1).map((seg) => [seg]).concat([ppKeys[ppKeys.length - 1]])
          : ppKeys.slice();
        const keyArrJson = JSON.stringify(keyArr);
        const keyDeliv = {
          label: keyRootMeta.label || 'url',
          delivery: keyRootMeta.delivery || null,
          queryParam: keyRootMeta.queryParam || null,
          storageKey: keyRootMeta.storageKey || null,
          cookieKey: keyRootMeta.cookieKey || null,
          value: keyArrJson,
          symbol: keyAnc.root,
        };
        if (keyMatchIdx >= 0) {
          deliveries[keyMatchIdx] = Object.assign({}, deliveries[keyMatchIdx], { value: keyArrJson });
        } else {
          deliveries.push(keyDeliv);
        }
        const cleaned = dedupeGenericSearchDeliveries(deliveries);
        const filteredPrereqs = prerequisites.filter((p) => !(p && p.symbol === keyAnc.root));
        return {
          bindings: rebuildBindingsFromDeliveries(cleaned),
          deliveries: cleaned,
          prerequisites: filteredPrereqs,
          viaNote: 'prototype pollution (' + describeViaStep(pp) + '); synthesized key path `' + keyArrJson + '`',
        };
      }
    }
  }

  // Case 2: Structured / JSON container source (deep-merge / object traversal).
  let targetRoot = null;
  let basePath = [];
  if (pp.writeKeySymbol && symbolTable[pp.writeKeySymbol]) {
    const anc = walkSymbolAncestry(pp.writeKeySymbol, childToParent);
    targetRoot = anc.root;
    basePath = anc.path.slice();
    while (basePath.length > 0 && basePath[basePath.length - 1] === '0') {
      basePath.pop();
    }
    const kpPrefix = Array.isArray(pp.keyPath) ? pp.keyPath : [];
    if (kpPrefix.length > 0 && basePath.length >= kpPrefix.length) {
      let matchesTail = true;
      for (let ki = 0; ki < kpPrefix.length; ki++) {
        if (basePath[basePath.length - kpPrefix.length + ki] !== kpPrefix[ki]) {
          matchesTail = false;
          break;
        }
      }
      if (matchesTail) {
        basePath.length = basePath.length - kpPrefix.length;
      }
    }
  }
  const rootMeta = targetRoot ? (symbolTable[targetRoot] || null) : null;
  let targetIdx = -1;
  if (targetRoot) {
    targetIdx = deliveries.findIndex((d) => d.symbol === targetRoot);
  }
  if (targetIdx < 0 && rootMeta) {
    targetIdx = deliveries.findIndex((d) =>
      d.delivery === (rootMeta.delivery || null) &&
      (d.queryParam || null) === (rootMeta.queryParam || null) &&
      (d.storageKey || null) === (rootMeta.storageKey || null) &&
      (d.cookieKey || null) === (rootMeta.cookieKey || null)
    );
  }
  if (targetIdx < 0) {
    targetIdx = deliveries.findIndex((d) =>
      (d.symbol && symbolIsJsonEncoded(d.symbol, symbolTable)) ||
      d.delivery === 'postMessage:data' ||
      d.delivery === 'history-state'
    );
  }
  if (targetIdx < 0 && deliveries.length > 0) {
    const specificIdx = deliveries.findIndex((d) => !!(d.queryParam || d.storageKey || d.cookieKey));
    targetIdx = specificIdx >= 0 ? specificIdx : 0;
  }

  if (targetIdx < 0 && rootMeta) {
    deliveries.push({
      label: rootMeta.label || 'attacker-input',
      delivery: rootMeta.delivery || null,
      queryParam: rootMeta.queryParam || null,
      storageKey: rootMeta.storageKey || null,
      cookieKey: rootMeta.cookieKey || null,
      value: null,
      symbol: targetRoot,
    });
    targetIdx = deliveries.length - 1;
  }
  if (targetIdx < 0) {
    return Object.assign({}, split, { viaNote: null });
  }

  const targetDelivery = deliveries[targetIdx];
  if (!targetRoot && targetDelivery.symbol) targetRoot = targetDelivery.symbol;
  const isStructuredDelivery = targetDelivery.delivery === 'postMessage:data' ||
    targetDelivery.delivery === 'history-state';
  const jsonEncoded = symbolIsJsonEncoded(targetRoot, symbolTable) || !isStructuredDelivery;

  // Build the polluted object while preserving concrete guard fields from the
  // Z3 witness (e.g. `if (msg.mode === "apply") merge({}, msg.data)`).
  let containerObj = {};
  if (witness && targetRoot) {
    const keptEntries = [];
    for (const sym of Object.keys(witness)) {
      const anc = walkSymbolAncestry(sym, childToParent);
      if (anc.root !== targetRoot || anc.path.length === 0) continue;
      if (pathStartsWithPrefix(anc.path, basePath) &&
          (anc.path.length === basePath.length || isSyntheticZeroTail(anc.path, basePath.length))) {
        continue;
      }
      keptEntries.push({ path: anc.path, value: witness[sym] });
    }
    if (keptEntries.length > 0) {
      const mat = materializeNestedTree(keptEntries);
      if (mat && typeof mat === 'object' && !Array.isArray(mat)) {
        containerObj = cloneWithOwnProto(mat);
      }
    }
  } else if (targetDelivery.value && typeof targetDelivery.value === 'object' && !Array.isArray(targetDelivery.value)) {
    containerObj = cloneWithOwnProto(targetDelivery.value);
  }

  setNestedOwnPath(containerObj, basePath.concat(ppKeys), payload);
  targetDelivery.value = jsonEncoded ? JSON.stringify(containerObj) : containerObj;

  const cleaned = dedupeGenericSearchDeliveries(deliveries);
  return {
    bindings: rebuildBindingsFromDeliveries(cleaned),
    deliveries: cleaned,
    prerequisites,
    viaNote: 'prototype pollution (' + describeViaStep(pp) + ')',
  };
}

// --- Reproducer emission ---------------------------------------------------

function resolveDelivery(label, flow) {
  const sources = (flow && flow.source) || [];
  for (const s of sources) {
    if (s.label === label && s.delivery) return s.delivery;
  }
  return null;
}

// Safely splice pathname, query, and fragment into `contextUrl` while
// preserving `scheme://authority` (never wiping the hostname!), encoding
// `?`/`#` in `urlPath` and `#` in `urlSearch`, and ordering `?search` BEFORE
// `#hash` even when `contextUrl` already has a `#hash`.
function assembleVictimUrl(contextUrl, urlPath, urlSearch, urlHash) {
  const m = String(contextUrl || 'https://example.com/')
    .match(/^([a-z][a-z0-9+.-]*:\/\/[^/?#]*)([^?#]*)(\?[^#]*)?(#.*)?$/i);
  if (!m) {
    let url = String(contextUrl || 'https://example.com/');
    const hashIdx = url.indexOf('#');
    let existingHash = '';
    if (hashIdx >= 0) {
      existingHash = url.slice(hashIdx);
      url = url.slice(0, hashIdx);
    }
    if (urlSearch != null) {
      const extra = String(urlSearch).replace(/^\?/, '').replace(/#/g, '%23');
      url += (url.indexOf('?') >= 0 ? '&' : '?') + extra;
    }
    if (urlHash != null) {
      url += '#' + String(urlHash).replace(/^#/, '');
    } else if (existingHash) {
      url += existingHash;
    }
    return url;
  }
  const origin = m[1];
  let pathname = m[2] || '/';
  let search = m[3] || '';
  let hash = m[4] || '';

  if (urlPath != null) {
    const safePath = String(urlPath)
      .replace(/^\/+/, '')
      .replace(/\?/g, '%3F')
      .replace(/#/g, '%23');
    pathname = '/' + safePath;
  }
  if (urlSearch != null) {
    const extra = String(urlSearch).replace(/^\?/, '').replace(/#/g, '%23');
    search = search ? (search + '&' + extra) : ('?' + extra);
  }
  if (urlHash != null) {
    hash = '#' + String(urlHash).replace(/^#/, '');
  }
  return origin + pathname + search + hash;
}

function emitCommentLines(body, text) {
  const lines = String(text == null ? '' : text).split(/\r\n|[\r\n\u2028\u2029]/);
  for (let i = 0; i < lines.length; i++) {
    const line = lines[i];
    if (line.startsWith('//')) body.push('  ' + line);
    else body.push('  // ' + line);
  }
}

function buildReproducer(flow, pocRecord, db, options) {
  assertPlainOptions('taint-report.buildReproducer', options);
  if (!pocRecord || pocRecord.payload == null) return null;
  options = options || {};
  const emitters = Object.assign(Object.create(null), DEFAULT_DELIVERY_EMITTERS,
    options.deliveryEmitters || {});
  const contextUrl = options.contextUrl || 'https://example.com/';

  const setup    = [];
  const preopen  = [];
  const postload = [];
  const notes    = [];
  const lures    = [];
  let urlHash     = null;
  const urlSearchParts = [];
  let urlPath     = null;
  let urlFull     = null;
  let windowName  = null;

  function assignSingleChannel(channelName, currentVal, nextVal) {
    if (currentVal != null && currentVal !== nextVal) {
      notes.push('// NOTE: multiple `' + channelName + '` deliveries required ' +
        '(earlier: ' + jsRepr(currentVal) + ', later: ' + jsRepr(nextVal) +
        ') — a single navigation can only carry one value.');
    }
    return nextVal;
  }

  function deliver(label, value, deliveryCode, queryParam, storageKey, cookieKey) {
    if (!deliveryCode) {
      notes.push('// delivery unknown for source `' + label +
        '`: attacker must supply ' + jsRepr(value));
      return;
    }
    const emit = emitters[deliveryCode];
    if (typeof emit !== 'function') {
      notes.push('// no emitter for delivery `' + deliveryCode +
        '` (source `' + label + '`); value = ' + jsRepr(value));
      return;
    }
    const result = emit(value, {
      contextUrl,
      queryParam: queryParam || null,
      storageKey: storageKey || null,
      cookieKey:  cookieKey || null,
    });
    if (typeof result === 'string') {
      setup.push(result);
      return;
    }
    if (!result) return;
    if (result.urlHash    != null) urlHash    = assignSingleChannel('location-fragment', urlHash, result.urlHash);
    if (result.urlSearch  != null) urlSearchParts.push(String(result.urlSearch).replace(/^\?/, ''));
    if (result.urlPath    != null) urlPath    = assignSingleChannel('location-pathname', urlPath, result.urlPath);
    if (result.urlFull    != null) urlFull    = assignSingleChannel('location-href', urlFull, result.urlFull);
    if (result.windowName != null) windowName = assignSingleChannel('window-name', windowName, result.windowName);
    if (result.setup)    for (const s of result.setup)    setup.push(s);
    if (result.preopen)  for (const s of result.preopen)  preopen.push(s);
    if (result.postload) for (const s of result.postload) postload.push(s);
    if (result.note) notes.push(result.note);
    if (result.selfXssLure) lures.push(Object.assign({ label }, result.selfXssLure));
  }

  // Prerequisites FIRST.
  const prereqs = pocRecord.prerequisites || [];
  for (const p of prereqs) {
    const where = p.handlerContext && p.handlerContext.event
      ? ' (the `' + p.handlerContext.event + '` handler at ' +
        describeSite(p.handlerContext.registrationSite) + ')'
      : '';
    notes.push('// PREREQUISITE: source `' + p.label + '`' + where +
      ' must receive ' + jsRepr(p.value) +
      ' first — it sets the shared state this flow is guarded on.');
    deliver(p.label, p.value, p.delivery, p.queryParam, p.storageKey, p.cookieKey);
  }

  if (Array.isArray(pocRecord.deliveries) && pocRecord.deliveries.length > 0) {
    for (const d of pocRecord.deliveries) {
      deliver(d.label, d.value, d.delivery || resolveDelivery(d.label, flow), d.queryParam, d.storageKey, d.cookieKey);
    }
  } else {
    for (const label in pocRecord.bindings) {
      deliver(label, pocRecord.bindings[label], resolveDelivery(label, flow), null, null, null);
    }
  }

  if (lures.length > 0) {
    setup.push('// === Self-XSS lure (requires user cooperation) ===');
    setup.push('var __lure = document.createElement("div");');
    setup.push('__lure.style.cssText = "position:fixed;top:12px;right:12px;z-index:2147483647;background:#1d2024;color:#eee;padding:12px 14px;border:1px solid #e74c3c;border-radius:4px;font:13px/1.4 system-ui;max-width:360px;box-shadow:0 4px 12px rgba(0,0,0,.5)";');
    setup.push('__lure.innerHTML = ' + jsRepr(renderLureHtml(lures)) + ';');
    setup.push('document.body.appendChild(__lure);');
  }

  // Build the victim URL safely without corrupting hostname or #hash.
  const urlSearch = urlSearchParts.length > 0 ? urlSearchParts.join('&') : null;
  const hasUrlDelivery = urlHash != null || urlSearch != null || urlPath != null || urlFull != null;
  const url = urlFull != null
    ? urlFull
    : assembleVictimUrl(contextUrl, urlPath, urlSearch, urlHash);
  if (!Object.isFrozen(pocRecord)) {
    pocRecord.exploitUrl = hasUrlDelivery ? url : null;
  }

  const openCall = windowName != null
    ? 'window.open(' + jsRepr(url) + ', ' + jsRepr(windowName) + ')'
    : 'window.open(' + jsRepr(url) + ')';

  const body = [];
  body.push('(function () {');
  body.push('  // Auto-generated PoC from jsanalyze.');
  emitCommentLines(body, 'Flow: ' + describeFlow(flow));
  emitCommentLines(body, 'Attempt: ' + (pocRecord.attempt || 'direct'));
  if (flow && Array.isArray(flow.via) && flow.via.length > 0) {
    for (let vi = 0; vi < flow.via.length; vi++) {
      emitCommentLines(body, 'Via: ' + describeViaStep(flow.via[vi]));
    }
  }
  if (notes.length) {
    for (const n of notes) emitCommentLines(body, n);
  }
  if (setup.length) {
    body.push('  // Synchronous setup (storage / cookies / state):');
    for (const s of setup) body.push('  ' + s);
  }
  const needsOpener = preopen.length > 0 || postload.length > 0;
  if (needsOpener) {
    body.push('  var w = ' + openCall + ';');
    if (preopen.length) {
      for (const s of preopen) body.push('  ' + s);
    }
    if (postload.length) {
      body.push('  // Wait for the victim page to load before');
      body.push('  // delivering cross-origin postMessage inputs.');
      body.push('  setTimeout(function () {');
      for (const s of postload) body.push('  ' + s);
      body.push('  }, 1000);');
    }
  } else {
    body.push('  // Navigate the victim to the exploit URL:');
    body.push('  ' + openCall + ';');
  }
  body.push('})();');
  return body.join('\n');
}

function renderLureHtml(lures) {
  function esc(s) {
    return String(s)
      .replace(/&/g, '&amp;')
      .replace(/</g, '&lt;')
      .replace(/>/g, '&gt;')
      .replace(/"/g, '&quot;');
  }
  const rows = lures.map(function (l) {
    return '<div style="margin-top:8px"><b>' + esc(l.instruction) +
      '</b><br><pre style="background:#15181b;padding:6px 8px;margin:4px 0 0;border-radius:3px;font:11px/1.3 ui-monospace;white-space:pre-wrap;word-break:break-all">' +
      esc(l.value) +
      '</pre><small style="color:#888">source: ' + esc(l.label) +
      '  kind: ' + esc(l.kind) + '</small></div>';
  }).join('');
  return '<b>jsanalyze self-XSS PoC</b>' +
    '<div style="color:#aaa;margin-top:4px">This flow needs user cooperation to fire (the <code>ui-interaction</code> assumption). Follow the steps below on the victim page.</div>' +
    rows;
}

function describeSite(loc) {
  if (!loc || !loc.file) return 'an unknown site';
  return loc.file + (loc.line ? ':' + loc.line : '');
}

function describeFlow(flow) {
  const srcs = (flow.source || []).map(s => s.label).join(', ');
  const sinkLabel = flow.sink.prop +
    (flow.sink.elementTag ? ' on <' + flow.sink.elementTag + '>' : '');
  return srcs + ' -> ' + sinkLabel +
    (flow.sink.location && flow.sink.location.file
      ? ' (' + flow.sink.location.file +
        (flow.sink.location.line ? ':' + flow.sink.location.line : '') + ')'
      : '');
}

// --- Public API -----------------------------------------------------------

async function synthesisePocs(trace, options) {
  assertPlainOptions('taint-report.synthesisePocs', options);
  options = options || {};
  const signal = options.signal || null;
  checkAborted(signal);
  const db = options.typeDB || TDB;
  if (!trace || !trace.taintFlows || trace.taintFlows.length === 0) {
    return trace;
  }
  const schema = trace.sourceSchema || {};
  const symbolTable = trace.symbolTable || {};
  const enrichedFlows = [];
  for (const flow of trace.taintFlows) {
    checkAborted(signal);
    let poc;
    try {
      const rec = await synthesisePocForFlow(flow, db, options, schema, symbolTable);
      const reproOpts = (!options.contextUrl && trace && typeof trace.contextUrl === 'string' && trace.contextUrl)
        ? Object.assign({}, options, { contextUrl: trace.contextUrl })
        : options;
      rec.reproducer = buildReproducer(flow, rec, db, reproOpts);
      poc = Object.freeze(rec);
    } catch (err) {
      if (err && err.name === 'AbortError') throw err;
      poc = Object.freeze({
        verdict: 'unsolvable',
        payload: null,
        bindings: Object.freeze(Object.create(null)),
        deliveries: Object.freeze([]),
        prerequisites: Object.freeze([]),
        attempt: null,
        witness: null,
        reproducer: null,
        note: 'synthesis threw: ' +
          (err && err.message ? err.message : String(err)),
      });
    }
    enrichedFlows.push(Object.freeze(Object.assign({}, flow, { poc })));
  }
  return Object.freeze(Object.assign({}, trace, {
    taintFlows: Object.freeze(enrichedFlows),
  }));
}

const SEVERITY_RANK = Object.freeze({ critical: 4, high: 3, medium: 2, low: 1 });
const SINK_KIND_RANK = Object.freeze({ command: 5, html: 4, code: 3, url: 2, navigation: 2, path: 2, css: 1 });

function collectExternalFileSet(trace) {
  const ext = new Set();
  if (!trace || typeof trace !== 'object') return ext;
  const scripts = trace.htmlResources && Array.isArray(trace.htmlResources.scripts)
    ? trace.htmlResources.scripts : null;
  if (scripts) {
    for (let i = 0; i < scripts.length; i++) {
      const s = scripts[i];
      if (!s) continue;
      if (s.external || s.status === 'loaded' || s.status === 'fetched' || s.status === 'external' || s.status === 'fetch-failed') {
        if (s.resolvedUrl) ext.add(s.resolvedUrl);
        if (s.resolvedPath) ext.add(s.resolvedPath);
        if (s.src) ext.add(s.src);
        if (s.url) ext.add(s.url);
      }
    }
  }
  if (Array.isArray(trace.externalScripts)) {
    for (let i = 0; i < trace.externalScripts.length; i++) {
      const s = trace.externalScripts[i];
      if (!s) continue;
      if (typeof s === 'string') ext.add(s);
      else {
        if (s.resolvedUrl) ext.add(s.resolvedUrl);
        if (s.resolvedPath) ext.add(s.resolvedPath);
        if (s.url) ext.add(s.url);
        if (s.src) ext.add(s.src);
        if (s.file) ext.add(s.file);
      }
    }
  }
  if (Array.isArray(trace.units)) {
    for (let i = 0; i < trace.units.length; i++) {
      const u = trace.units[i];
      if (u && u.external && u.file) ext.add(u.file);
    }
  }
  return ext;
}

function isExternalFilePath(file, extSet) {
  if (!file || typeof file !== 'string') return false;
  if (extSet && extSet.has(file)) return true;
  if (/^https?:\/\//i.test(file) || file.startsWith('//')) return true;
  if (/(?:^|\/)node_modules\//.test(file)) return true;
  return false;
}

function uniqueSourceLabels(flow) {
  const out = [];
  const seen = new Set();
  for (const s of (flow && flow.source) || []) {
    if (s && s.label && !seen.has(s.label)) {
      seen.add(s.label);
      out.push(s.label);
    }
  }
  return out;
}

function summarizeMemberSink(flow) {
  return {
    id: flow.id,
    prop: (flow.sink && flow.sink.prop) || null,
    kind: (flow.sink && flow.sink.kind) || null,
    targetType: (flow.sink && flow.sink.targetType) || null,
    elementTag: (flow.sink && flow.sink.elementTag) || null,
    severity: flow.severity || 'medium',
    location: (flow.sink && flow.sink.location) || null,
    poc: flow.poc || null,
    sources: uniqueSourceLabels(flow),
  };
}

function rankRepresentativeFlow(a, b, extSet) {
  const sa = SEVERITY_RANK[a.severity] || 0;
  const sb = SEVERITY_RANK[b.severity] || 0;
  if (sa !== sb) return sb - sa;
  const pa = (a.poc && a.poc.verdict === 'synthesised') ? 1 : 0;
  const pb = (b.poc && b.poc.verdict === 'synthesised') ? 1 : 0;
  if (pa !== pb) return pb - pa;
  const ka = SINK_KIND_RANK[a.sink && a.sink.kind] || 0;
  const kb = SINK_KIND_RANK[b.sink && b.sink.kind] || 0;
  if (ka !== kb) return kb - ka;
  const ua = (a.source || []).some(s => s && s.location && s.location.file && !isExternalFilePath(s.location.file, extSet)) ? 1 : 0;
  const ub = (b.source || []).some(s => s && s.location && s.location.file && !isExternalFilePath(s.location.file, extSet)) ? 1 : 0;
  if (ua !== ub) return ub - ua;
  return (a.id || 0) - (b.id || 0);
}

// Roll up external-library sink fan-out per local caller call site while
// preserving direct user-code sinks individually. Each returned finding carries
// `flowIds`, `callSite`, `grouped`, and `sinks` (the full breakdown of every
// underlying DOM/code sink reached by that call site).
function groupFlowsByCallSite(flows, trace) {
  if (!Array.isArray(flows) || flows.length === 0) return [];
  const extSet = collectExternalFileSet(trace);
  const buckets = [];
  const byKey = new Map();

  for (let i = 0; i < flows.length; i++) {
    const f = flows[i];
    if (!f) continue;
    const sinkFile = f.sink && f.sink.location && f.sink.location.file;
    const sinkIsExternal = isExternalFilePath(sinkFile, extSet);
    let primaryCaller = null;
    if (Array.isArray(f.callSites)) {
      for (let ci = 0; ci < f.callSites.length; ci++) {
        const cs = f.callSites[ci];
        if (cs && cs.file && cs.line > 0 && !isExternalFilePath(cs.file, extSet)) {
          primaryCaller = cs;
          break;
        }
      }
    }
    if (sinkIsExternal && primaryCaller) {
      const key = primaryCaller.file + ':' + primaryCaller.line + ':' + (primaryCaller.col || 0);
      let bucket = byKey.get(key);
      if (!bucket) {
        bucket = { key, primaryCaller, members: [] };
        byKey.set(key, bucket);
        buckets.push(bucket);
      }
      bucket.members.push(f);
    } else {
      buckets.push({ key: null, primaryCaller, members: [f] });
    }
  }

  const findings = [];
  for (let bi = 0; bi < buckets.length; bi++) {
    const b = buckets[bi];
    const members = b.members;
    if (members.length === 1) {
      const m = members[0];
      findings.push(Object.assign({}, m, {
        flowIds: [m.id],
        callSite: b.primaryCaller || null,
        grouped: false,
        sinks: [summarizeMemberSink(m)],
      }));
      continue;
    }
    const sorted = members.slice().sort((x, y) => rankRepresentativeFlow(x, y, extSet));
    const primary = sorted[0];

    // Prefer user-file sources first and deduplicate per (label, delivery, param/key).
    const localSources = [];
    const extSources = [];
    for (let mi = 0; mi < sorted.length; mi++) {
      const m = sorted[mi];
      for (const s of (m.source || [])) {
        if (!s || !s.label) continue;
        if (s.location && s.location.file && !isExternalFilePath(s.location.file, extSet)) {
          localSources.push(s);
        } else {
          extSources.push(s);
        }
      }
    }
    const mergedSources = [];
    const seenSrcKeys = new Set();
    const seenLocalLabels = new Set();
    const seenLabels = new Set();
    for (let si = 0; si < localSources.length; si++) {
      const s = localSources[si];
      const sk = s.label + '|' + (s.delivery || '') + '|' + (s.queryParam || '') + '|' + (s.storageKey || '') + '|' + (s.cookieKey || '');
      if (seenSrcKeys.has(sk)) continue;
      if (!s.delivery && seenLocalLabels.has(s.label)) continue;
      seenSrcKeys.add(sk);
      seenLocalLabels.add(s.label);
      seenLabels.add(s.label);
      mergedSources.push(s);
    }
    for (let si = 0; si < extSources.length; si++) {
      const s = extSources[si];
      if (seenLocalLabels.has(s.label)) continue;
      const sk = s.label + '|' + (s.delivery || '') + '|' + (s.queryParam || '') + '|' + (s.storageKey || '') + '|' + (s.cookieKey || '');
      if (seenSrcKeys.has(sk)) continue;
      if (!s.delivery && seenLabels.has(s.label)) continue;
      seenSrcKeys.add(sk);
      seenLabels.add(s.label);
      mergedSources.push(s);
    }

    const mergedCallSites = [];
    const seenCs = new Set();
    if (b.primaryCaller) {
      const pk = b.primaryCaller.file + ':' + b.primaryCaller.line + ':' + (b.primaryCaller.col || 0);
      seenCs.add(pk);
      mergedCallSites.push(b.primaryCaller);
    }
    for (let mi = 0; mi < sorted.length; mi++) {
      const css = sorted[mi].callSites || [];
      for (let ci = 0; ci < css.length; ci++) {
        const cs = css[ci];
        if (!cs || !cs.file) continue;
        const ck = cs.file + ':' + (cs.line || 0) + ':' + (cs.col || 0);
        if (seenCs.has(ck)) continue;
        seenCs.add(ck);
        mergedCallSites.push(cs);
      }
    }

    const assumptionIdSet = new Set();
    const viaOut = [];
    const seenVia = new Set();
    let bestPoc = primary.poc || null;
    for (let mi = 0; mi < sorted.length; mi++) {
      const m = sorted[mi];
      if ((!bestPoc || bestPoc.verdict !== 'synthesised') && m.poc && m.poc.verdict === 'synthesised') {
        bestPoc = m.poc;
      }
      for (const aid of (m.assumptionIds || [])) assumptionIdSet.add(aid);
      for (const vs of (m.via || [])) {
        if (!vs) continue;
        const vk = (vs.kind || '') + '|' + (vs.target || '') + '|' + (vs.property || '') + '|' +
          (Array.isArray(vs.keyPath) ? vs.keyPath.join('.') : '');
        if (!seenVia.has(vk)) {
          seenVia.add(vk);
          viaOut.push(vs);
        }
      }
    }

    findings.push(Object.assign({}, primary, {
      flowIds: sorted.map(m => m.id),
      callSite: b.primaryCaller,
      callSites: mergedCallSites,
      source: mergedSources.length > 0 ? mergedSources : primary.source,
      assumptionIds: Array.from(assumptionIdSet),
      via: viaOut,
      poc: bestPoc,
      grouped: true,
      sinks: sorted.map(summarizeMemberSink),
    }));
  }

  return findings;
}

async function analyzeReport(inputOrTrace, options) {
  assertPlainOptions('taint-report.analyze', options);
  options = options || {};
  checkAborted(options.signal);
  const trace = await resolveTrace(inputOrTrace, options, 'taint-report.analyze');
  checkAborted(options.signal);

  const enrichedTrace = await synthesisePocs(trace, options);

  const flows = (enrichedTrace && enrichedTrace.taintFlows) || [];
  const refuted = (enrichedTrace && enrichedTrace.refutedFlows) || [];
  const findings = groupFlowsByCallSite(flows, enrichedTrace);

  const bySource = Object.create(null);
  const bySink = Object.create(null);
  const bySeverity = Object.create(null);
  const byFile = Object.create(null);
  const byCallSite = Object.create(null);

  for (const f of flows) {
    const seenSrc = new Set();
    for (const srcEntry of f.source || []) {
      const k = srcEntry.label || '<unknown>';
      if (seenSrc.has(k)) continue;
      seenSrc.add(k);
      if (!bySource[k]) bySource[k] = [];
      bySource[k].push(f);
    }
    const sinkKey = (f.sink && f.sink.prop) || '<unknown>';
    if (!bySink[sinkKey]) bySink[sinkKey] = [];
    bySink[sinkKey].push(f);
    const sev = f.severity || 'medium';
    if (!bySeverity[sev]) bySeverity[sev] = [];
    bySeverity[sev].push(f);
    const file = (f.sink && f.sink.location && f.sink.location.file) || '<anonymous>';
    if (!byFile[file]) byFile[file] = [];
    byFile[file].push(f);
  }
  for (const gf of findings) {
    const csKey = gf.callSite && gf.callSite.file
      ? gf.callSite.file + ':' + (gf.callSite.line || 0)
      : ((gf.sink && gf.sink.location && gf.sink.location.file) || '<anonymous>') +
        ':' + ((gf.sink && gf.sink.location && gf.sink.location.line) || 0);
    if (!byCallSite[csKey]) byCallSite[csKey] = [];
    byCallSite[csKey].push(gf);
  }

  // Taint escapes: tainted data that left the analysed code (an
  // unresolved callee, an external module, an object of unknown
  // origin). They are reported next to the flows but are NOT
  // findings — nothing is known about what happens to the data — so
  // they get no severity and no PoC, and `counts.total` excludes them.
  const escapes = query.taintEscapes(trace).map(e => ({
    id: e.id,
    source: e.source,
    callee: e.callee,
    expression: e.expression || null,
    role: e.role,
    argIndex: e.argIndex,
    site: e.site,
    reason: e.reason,
    assumptionId: e.assumptionId,
  }));

  let deadCode = null;
  if (options.deadCode !== false) {
    const dcOpts = (options.deadCode && typeof options.deadCode === 'object')
      ? options.deadCode
      : undefined;
    deadCode = query.deadCode(enrichedTrace, dcOpts);
  }

  let attackerSlice = null;
  if (options.attackerSlice !== false) {
    const asOpts = (options.attackerSlice && typeof options.attackerSlice === 'object')
      ? options.attackerSlice
      : undefined;
    attackerSlice = query.attackerSlice(enrichedTrace, asOpts);
  }

  const counts = {
    total:    flows.length,
    findings: findings.length,
    critical: (bySeverity.critical || []).length,
    high:     (bySeverity.high || []).length,
    medium:   (bySeverity.medium || []).length,
    low:      (bySeverity.low || []).length,
    refuted:  refuted.length,
    escapes:  escapes.length,
    deadCode: deadCode ? deadCode.summary.total : 0,
    attackSurface: attackerSlice ? attackerSlice.summary.statements : 0,
  };

  return {
    schemaVersion: '2',
    flows,
    findings,
    refuted,
    escapes,
    deadCode,
    attackerSlice,
    grouped: { bySource, bySink, bySeverity, byFile, byCallSite },
    counts,
    partial:  enrichedTrace.partial,
    warnings: enrichedTrace.warnings,
    trace: options.includeTrace ? enrichedTrace : undefined,
  };
}

function render(report, opts) {
  assertPlainOptions('taint-report.render', opts);
  opts = opts || {};
  const lines = [];
  const c = report.counts;
  lines.push('taint report: ' + c.total + ' flow(s) total' +
    (c.critical ? '  ' + c.critical + ' critical' : '') +
    (c.high     ? '  ' + c.high     + ' high'     : '') +
    (c.medium   ? '  ' + c.medium   + ' medium'   : '') +
    (c.low      ? '  ' + c.low      + ' low'      : '') +
    (c.refuted  ? '  (' + c.refuted + ' refuted by SMT)' : '') +
    (c.escapes  ? '  [' + c.escapes + ' taint escape(s) into unanalysed code]' : '') +
    (c.deadCode ? '  [' + c.deadCode + ' dead-code finding(s)]' : '') +
    (c.attackSurface ? '  [' + c.attackSurface + ' attacker-affected stmt(s)]' : ''));
  if (report.partial) lines.push('  partial trace — analysis incomplete');
  if (report.warnings && report.warnings.length) {
    for (const w of report.warnings) {
      lines.push('  ! ' + (w.severity || 'warning') + ': ' + w.message);
    }
  }
  const groupBy = opts.groupBy || 'source';
  const groupMap = {
    source:   { label: 'source',   buckets: report.grouped && report.grouped.bySource },
    sink:     { label: 'sink',     buckets: report.grouped && report.grouped.bySink },
    severity: { label: 'severity', buckets: report.grouped && report.grouped.bySeverity },
    file:     { label: 'file',     buckets: report.grouped && report.grouped.byFile },
    callSite: { label: 'callSite', buckets: report.grouped && report.grouped.byCallSite },
  };
  const chosen = Object.prototype.hasOwnProperty.call(groupMap, groupBy) ? groupMap[groupBy] : groupMap.source;
  const buckets = chosen.buckets || {};
  for (const key of Object.keys(buckets).sort()) {
    lines.push('');
    lines.push('  ' + chosen.label + ': ' + key + ' (' + buckets[key].length + ')');
    for (const f of buckets[key]) {
      const loc = f.sink && f.sink.location;
      const poc = f.poc && f.poc.payload != null ? '  payload: ' + f.poc.payload : '';
      lines.push('    ' + (loc ? loc.file + ':' + loc.line : '?') +
        '  ->  ' + ((f.sink && f.sink.prop) || '?') + poc);
      if (Array.isArray(f.via) && f.via.length > 0) {
        for (let vi = 0; vi < f.via.length; vi++) {
          lines.push('      via ' + describeViaStep(f.via[vi]));
        }
      }
    }
  }
  if (report.escapes && report.escapes.length > 0) {
    lines.push('');
    lines.push('  tainted data left the analysed code (not findings — the receiving code was not analysed):');
    for (const e of report.escapes) {
      const loc = e.site;
      const labels = (e.source || []).map(s => s.label).filter((l, i, a) => a.indexOf(l) === i).join(', ');
      const what = e.role === 'argument' ? 'argument ' + e.argIndex + ' of ' + e.callee
        : (e.role === 'receiver' ? '`this` of ' + e.callee : 'assigned to ' + e.callee);
      lines.push('    ' + (loc ? loc.file + ':' + loc.line : '?') + '  ' + labels + '  ->  ' + what +
        '  (' + e.reason + ')');
    }
  }
  return lines.join('\n');
}

module.exports = Object.freeze({
  analyze: analyzeReport,
  render,
  synthesisePocs,
  buildReproducer,
  groupFlowsByCallSite,
});
