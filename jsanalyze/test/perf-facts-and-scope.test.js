// perf-facts-and-scope.test.js — focused behavioral tests for Wave 8L-1:
//   * Bitmask + short-circuiting + WeakMap-memoized factsFromLiterals
//   * Memoized ONE_OF leq, O(1) ONE_OF/OPAQUE equals fast-paths, and frozen-map
//     valueMapEquivalentForMerge equivalence
//   * Sound precision-preserving field merging on tracked `cel:` DOM element
//     cells (collapses untainted UI branches while preserving DOM-escaper and
//     tag/URL/identity precision)
//   * Zero-allocation parentMap + lazy reverse-key link() in ast-scope.js and
//     O(N) disjoint-set nextUnclaimed point claiming in dead-code.js

'use strict';

const api = require('../src/index.js');
const taintReport = require('../consumers/taint-report.js');
const TF = require('../src/taint-facts.js');
const D = require('../src/domain.js');
const { assert, assertEqual } = require('./run.js');

const tests = [
  {
    name: 'factsFromLiterals bitmask, JS escaping, path-seg, URL states, and frozen memoization',
    async fn() {
      // Safe JS identifiers + numeric digits + path segments
      const fNum = TF.factsFromLiterals(Object.freeze(['123', '456']));
      assert(fNum && fNum.has('num') && fNum.has('path-seg') && fNum.has('shell-safe') && fNum.has('!ws') && fNum.has('!<'),
        'numeric strings must carry num, path-seg, shell-safe, !ws, !<');

      // Frozen array memoization returns identical frozen Set
      const frozenArr = Object.freeze(['alpha_1', 'beta_2']);
      const f1 = TF.factsFromLiterals(frozenArr);
      const f2 = TF.factsFromLiterals(frozenArr);
      assert(f1 === f2, 'frozen literal array must hit WeakMap memo and return identical Set');
      assert(f1.has('js-ident') && f1.has('js-bs-even') && f1.has('js-squot-esc') && f1.has('js-dquot-esc'),
        'identifier literals must satisfy all JS escaping facts');

      // Single-quote / double-quote / backslash escaping edge cases
      const fEscSq = TF.factsFromLiterals(["it\\'s", 'ok']);
      assert(fEscSq.has('js-squot-esc') && !fEscSq.has('js-bs-even'),
        "escaped single-quote must satisfy js-squot-esc but not js-bs-even");
      const fRawSq = TF.factsFromLiterals(["it's", 'ok']);
      assert(!fRawSq.has('js-squot-esc') && fRawSq.has('js-dquot-esc') && fRawSq.has('js-bs-even'),
        "unescaped single-quote without backslash must fail js-squot-esc but keep js-dquot-esc and js-bs-even");
      const fEvenBs = TF.factsFromLiterals(['a\\\\b', 'c']);
      assert(fEvenBs.has('js-bs-even') && fEvenBs.has('js-squot-esc') && fEvenBs.has('js-dquot-esc'),
        'even backslash run must satisfy js-bs-even and quote-esc facts');
      const fTrailBs = TF.factsFromLiterals(['abc\\']);
      assert(!fTrailBs.has('js-bs-even') && !fTrailBs.has('js-squot-esc') && !fTrailBs.has('js-dquot-esc'),
        'trailing backslash must falsify js-bs-even, js-squot-esc, and js-dquot-esc');

      // Path segment leading/trailing dot with surrounding whitespace
      const fDot = TF.factsFromLiterals([' .hidden ']);
      assert(!fDot.has('path-seg') && !fDot.has('!ws'),
        'whitespace-padded leading dot must reject path-seg and !ws');

      // URL state 'B' short-circuit + all-char early exit must match exact facts
      const fAll = TF.factsFromLiterals([
        'javascript:alert(1)',
        '<>"\'`&=:/\\ \t\n',
        'harmless',
      ]);
      assert(!fAll.has('!<') && !fAll.has('!>') && !fAll.has('!"') && !fAll.has("!'") &&
             !fAll.has('!&') && !fAll.has('!`') && !fAll.has('!=') && !fAll.has('!:') &&
             !fAll.has('!/') && !fAll.has('!\\') && !fAll.has('!ws') && !fAll.has('url'),
        'all-special + javascript: literals must drop all char tokens, !ws, and url');
    },
  },
  {
    name: 'ONE_OF leq memoization and OPAQUE/ONE_OF equals fast-paths preserve exact domain order',
    async fn() {
      const svgsA = Object.freeze(['<svg id="a1"/>', '<svg id="a2"/>', '<svg id="a3"/>', '<svg id="a4"/>', '<svg id="a5"/>']);
      const svgsB = Object.freeze(['<svg id="a1"/>', '<svg id="a2"/>', '<svg id="a3"/>', '<svg id="a4"/>', '<svg id="a5"/>', '<svg id="a6"/>']);
      const vA1 = D.oneOf(svgsA);
      const vA2 = D.oneOf(svgsA.slice());
      const vB = D.oneOf(svgsB);

      assert(D.leq(vA1, vB), 'subset OneOf must satisfy leq');
      assert(D.leq(vA1, vB), 'cached subset OneOf must satisfy leq');
      assert(!D.leq(vB, vA1), 'superset OneOf must not satisfy leq');
      assert(!D.leq(vB, vA1), 'cached superset OneOf must not satisfy leq');
      assert(D.equals(vA1, vA2), 'equal OneOf values with distinct wrappers must satisfy equals');
      assert(!D.equals(vA1, vB), 'different-length OneOf values must fail equals');

      // Opaque with implied notNull (via typeName:'String') vs explicit notNull:true MUST stay equal.
      const op1 = D.opaque(null, 'String');
      const op2 = Object.freeze(Object.assign({}, op1, { notNull: true }));
      assert(D.leq(op1, op2) && D.leq(op2, op1), 'String opaque implies notNull');
      assert(D.equals(op1, op2), 'equals(Opaque(String), Opaque(String, notNull:true)) must agree with leq');

      const opVal1 = Object.freeze(Object.assign({}, op1, { valId: 'v1' }));
      const opVal2 = Object.freeze(Object.assign({}, op1, { valId: 'v2' }));
      assert(!D.equals(opVal1, opVal2), 'distinct valId opaques must fail equals');
    },
  },
  {
    name: 'Tracked cel: DOM element merge preserves DOM escaper and identity/URL precision',
    async fn() {
      // 1. Untainted DOM attribute/class branches merge cleanly without losing tainted href sink.
      const r1 = await api.analyze(`
        const big = location.search === '?big';
        const el = document.createElement('a');
        el.className = big ? 'btn btn-lg' : 'btn';
        el.title = big ? 'Large button' : 'Small button';
        el.href = location.hash.slice(1);
        document.body.appendChild(el);
      `, { z3: false });
      assertEqual(r1.taintFlows.length, 1, 'tainted href on cel: element must still be reported');

      // 2. DOM escaper (`div.textContent = tainted; return div.innerHTML`) preserves HTML-text
      //    escaping (`unsolvable` in body text) even when `className` branches on the same cel: cell.
      const r2 = await taintReport.analyze(`
        function escapeHtml(s, cls) {
          const d = document.createElement('div');
          d.className = cls ? 'a' : 'b';
          d.textContent = s;
          return d.innerHTML;
        }
        document.body.innerHTML = '<div>' + escapeHtml(location.hash.slice(1), Math.random() > 0.5) + '</div>';
      `, { contextUrl: 'https://example.com/' });
      assertEqual(r2.flows.length, 1, 'DOM escaper produces 1 tracked flow');
      assertEqual(r2.flows[0].poc.verdict, 'unsolvable', 'DOM escaper through textContent -> innerHTML must stay unsolvable in body text');

      // 3. Branch-conditional tainted textContent vs innerHTML must NOT blur taint across branches.
      const r3 = await api.analyze(`
        const d = document.createElement('div');
        if (location.search === '?raw') {
          d.innerHTML = location.hash.slice(1);
        } else {
          d.innerHTML = '<b>safe</b>';
        }
        document.body.innerHTML = d.innerHTML;
      `, { z3: false });
      assert(r3.taintFlows.length >= 1, 'conditional tainted innerHTML on cel: element must report flow');
    },
  },
  {
    name: 'ast-scope lazy link() handles shorthand destructuring and deadCode O(N) counts match nested dead branches',
    async fn() {
      // Shorthand destructuring assignment `{ x } = obj` must resolve `x` as a write via reverse-key link().
      const src = 'let x = 1; ({ x } = { x: 2 }); const arr = [10, 20];';
      const ast = api.ast.parse(src, 'shorthand.js');
      const scopes = api.ast.analyzeScopes(ast);
      const bx = scopes.bindings.find(b => b.name === 'x');
      assert(bx && bx.writes === 1, 'shorthand destructuring assignment `{ x } = ...` must count as 1 write, got ' + (bx && bx.writes));
      const arrInit = ast.body[2].declarations[0].init;
      const elemLink = scopes.link(arrInit.elements[1]);
      assert(elemLink && elemLink.parent === arrInit && elemLink.key === 'elements' && elemLink.index === 1,
        'lazy link() must recover exact array parent, key, and index');
      assertEqual(scopes.parentOf(arrInit.elements[0]), arrInit, 'parentOf() must return direct parent');

      // deadCode O(N) disjoint-set point claiming across nested dead/live branches and deeply nested expressions.
      const trace = await api.analyze(`
        function live(flag) {
          let acc = 0;
          if (false) {
            acc = (1 + (2 + (3 + (4 + 5))));
            if (flag) { acc += 10; } else { acc += 20; }
          } else {
            acc = (10 + (20 + (30 + 40)));
          }
          return acc;
        }
        function neverCalled() {
          const z = 1 + 2;
          return z * 3;
        }
        live(true);
      `, { z3: false });
      const dc = api.query.deadCode(trace);
      assert(dc.unreachableFunctions.some(f => f.name === 'neverCalled'),
        'deadCode must report unreachable function neverCalled');
      assert(dc.unreachableStatements.length >= 1,
        'deadCode must report unreachable consequent of if (false)');
      assert(!dc.unreachableFunctions.some(f => f.name === 'live'),
        'deadCode must not mark called function live as unreachable');
    },
  },
  {
    name: 'liveness refinable-PHI filtering and bitset dyn-relevance stay compact while preserving nested short-circuit refinement',
    async fn() {
      const { buildModule } = require('../src/ir.js');
      const { buildDefs, computeBlockLiveIn, computeBlockDynIdxRelevance } = require('../src/worklist/liveness.js');

      // 1. Loop-heavy tokenizer with many loop-carried/multi-branch assignment PHIs
      //    must NOT dump unrelated dead loop temporaries into `_branchPhiRefRegs`.
      const loopSrc = `
        function scan(src) {
          let i = 0, n = src.length, state = 0, depth = 0, out = '';
          while (i < n) {
            const ch = src[i];
            if (state === 0) {
              if (ch === '{') { depth++; state = 1; }
              else if (ch === '[') { depth += 2; state = 2; }
              else if (ch === '"') { state = 3; }
              else { out += ch; }
            } else if (state === 1) {
              if (ch === '}') { depth--; state = depth === 0 ? 0 : 1; }
              else if (ch === ',') { out += ';'; }
            } else if (state === 2) {
              if (ch === ']') { depth -= 2; state = depth <= 0 ? 0 : 2; }
            } else {
              if (ch === '"') { state = 0; }
            }
            if (state === 0 && depth === 0 && (ch === 'a' || ch === 'b')) {
              out += '!';
            }
            i++;
          }
          return out;
        }
      `;
      const mod = buildModule(loopSrc, 'loop-scan.js');
      const scanFn = mod.functions.find(f => f.name === 'scan');
      const defs = buildDefs(scanFn);
      const live = computeBlockLiveIn(scanFn, defs);
      let maxB = 0;
      if (scanFn._branchPhiRefRegs) {
        for (const s of scanFn._branchPhiRefRegs.values()) {
          if (s.size > maxB) maxB = s.size;
        }
      }
      assert(maxB <= 16, 'loop-carried assignment PHIs must not bloat _branchPhiRefRegs, got maxB=' + maxB);
      assert(live.size === scanFn.cfg.blocks.size, 'liveAfterPhis must cover all CFG blocks');

      // Bitset computeBlockDynIdxRelevance must propagate idxObj/idxKey (respecting
      // PHI kills at loop headers) and reachability flags to entry.
      const rel = computeBlockDynIdxRelevance(scanFn, defs);
      const entryRel = rel.get(scanFn.cfg.entry);
      assert(entryRel && entryRel.canReachReturn, 'entry must reach return');
      assert(entryRel.idxObj.regs.size >= 1, 'entry must see downstream GET_INDEX object parameter');
      let anyBlockHasIdxKey = false;
      for (const r of rel.values()) {
        if (r.idxKey.regs.size >= 1) { anyBlockHasIdxKey = true; break; }
      }
      assert(anyBlockHasIdxKey, 'loop blocks must carry GET_INDEX key register before PHI kill');
      const directMod = buildModule('function lookup(o, k) { if (k) return o[k]; return null; }', 'lookup.js');
      const lookupFn = directMod.functions.find(f => f.name === 'lookup');
      const lookupRel = computeBlockDynIdxRelevance(lookupFn, buildDefs(lookupFn));
      const lookupEntry = lookupRel.get(lookupFn.cfg.entry);
      assert(lookupEntry && lookupEntry.idxObj.regs.size >= 1 && lookupEntry.idxKey.regs.size >= 1,
        'entry must see non-PHI parameter GET_INDEX object and key registers');

      // 2. Nested short-circuit predicate `a && b && (c || d)` must still refine
      //    soundly without unsoundly refuting reachable branches or missing taint.
      const rNested = await api.analyze(`
        function gate(a, b, c, d, payload) {
          if (a && b && (c === 'ok' || d === 'allow')) {
            document.body.innerHTML = payload;
          }
        }
        const h = location.hash.slice(1);
        const mode = location.search === '?x' ? 'ok' : 'no';
        gate(true, true, mode, 'deny', h);
        gate(false, true, 'ok', 'allow', h);
      `, { z3: false });
      assertEqual(rNested.taintFlows.length, 1, 'nested short-circuit predicate must preserve reachable taint flow');

      // 3. Impossible nested short-circuit must still refute cleanly (0 FP).
      const rRefute = await api.analyze(`
        function safeGate(x, payload) {
          if (x && typeof x === 'string' && (x === 'a' || x === 'b')) {
            if (x === 'c') {
              document.body.innerHTML = payload;
            }
          }
        }
        safeGate(location.hash.slice(1), location.hash.slice(1));
      `, { z3: false });
      assertEqual(rRefute.taintFlows.length, 0, 'nested short-circuit refinement must refute contradictory inner branch');
    },
  },
  {
    name: 'receiver-scoped ctrlPropScope collapses write-only builder variants while preserving direct, nested, and escaped control guards',
    async fn() {
      // 1. Write-only options builder reading `options.<k>` in guards and copying into
      //    a fresh local `opts = {}` must stay compact (no 2^N -> 16 variant explosion).
      const builderTr = await api.analyze(`
        function buildOpts(options) {
          var opts = {};
          if (options && options.accept != null) opts.accept = options.accept;
          if (options && options.smtTimeoutMs != null) opts.smtTimeoutMs = options.smtTimeoutMs;
          if (options && options.contextUrl) opts.contextUrl = options.contextUrl;
          if (options && options.fetchExternal) opts.fetchExternal = options.fetchExternal;
          if (options && typeof options.loadExternal === 'function') opts.loadExternal = options.loadExternal;
          if (options && typeof options.z3 === 'boolean') opts.z3 = options.z3;
          if (options && typeof options.platform === 'string') opts.platform = options.platform;
          if (options && options.signal) opts.signal = options.signal;
          return opts;
        }
        window.out = buildOpts(window.unknownOpts);
      `, { profile: true, z3: false });
      const bHot = builderTr.stats.hotspots.find(h => h.name === 'buildOpts');
      assert(bHot && bHot.maxVariants <= 4,
        'write-only options builder must collapse variants cleanly, got maxVariants=' + (bHot && bHot.maxVariants));

      // 2. Direct control-flow read on local object (`o.safe`) MUST keep correlated
      //    tag/payload branches separate (0 FP when `o.safe === true` guards safe value).
      const rDirect = await api.analyze(`
        function directGuard(cond, raw) {
          var o = {};
          if (cond) { o.safe = true; o.val = 'static'; }
          else { o.safe = false; o.val = raw; }
          if (o.safe) document.body.innerHTML = o.val;
        }
        directGuard(location.search === '?ok', location.hash.slice(1));
      `, { z3: false });
      assertEqual(rDirect.taintFlows.length, 0, 'direct local object ctrlProp guard must stay exact (0 FP)');

      // 3. Container-nested control-flow read (`wrap.inner.safe`) where `wrap` is
      //    constructed AFTER the branch merge MUST keep correlated branches separate (0 FP).
      const rNested = await api.analyze(`
        function nestedGuard(cond, raw) {
          var inner = {};
          if (cond) { inner.safe = true; inner.val = 'static'; }
          else { inner.safe = false; inner.val = raw; }
          var wrap = { inner: inner };
          if (wrap.inner.safe) document.body.innerHTML = wrap.inner.val;
        }
        nestedGuard(location.search === '?ok', location.hash.slice(1));
      `, { z3: false });
      assertEqual(rNested.taintFlows.length, 0, 'container-nested ctrlProp guard must stay exact (0 FP)');

      // 4. Escaped local object inspected by a helper MUST keep correlated branches separate (0 FP).
      const rEscaped = await api.analyze(`
        function isSafeObj(x) { return x.safe === true; }
        function escapedGuard(cond, raw) {
          var o = {};
          if (cond) { o.safe = true; o.val = 'static'; }
          else { o.safe = false; o.val = raw; }
          if (isSafeObj(o)) document.body.innerHTML = o.val;
        }
        escapedGuard(location.search === '?ok', location.hash.slice(1));
      `, { z3: false });
      assertEqual(rEscaped.taintFlows.length, 0, 'escaped local object ctrlProp guard must stay exact (0 FP)');

      // 5. Loop DTO builder with conditional nested arrays/objects must still preserve
      //    real taint flow through the built array without recency-permutation blowup.
      const rLoopDto = await api.analyze(`
        function mapItems(items, raw) {
          var out = [];
          for (var i = 0; i < items.length; i++) {
            var it = items[i];
            out.push({
              tags: Array.isArray(it.tags) ? it.tags.slice() : [],
              loc: it.loc ? { line: it.loc.line || 0 } : null,
              html: raw,
            });
          }
          return out;
        }
        var mapped = mapItems(window.unknownItems, location.hash.slice(1));
        if (mapped.length > 0) document.body.innerHTML = mapped[0].html;
      `, { z3: false });
      assert(rLoopDto.taintFlows.length >= 1, 'loop DTO builder must preserve taint flow through pushed object');
    },
  },
];

module.exports = { tests };
