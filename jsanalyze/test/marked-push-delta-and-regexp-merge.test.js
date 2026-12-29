// marked-push-delta-and-regexp-merge.test.js — focused behavioral tests for
// Wave 8M-2 soundness, precision, and summary-reuse improvements:
//   1. Normal summary cache requiredSiteCtx / requiredTopInLoop isolation
//   2. AUX_META_LENGTH_SHRUNK push-delta reuse vs bounds-check sensitivity
//   3. Array literal typeName consistency & widened push-delta taint tracking
//   4. Save-only field save/restore (normal, split-exit, thrown, getter)
//   5. Block-level strong-overwrite readLog elision
//   6. ECMA-262 §22.2.7.2.1 stateful /g /y RegExp no-match lastIndex reset
//   7. RX.containsKind + notMatchRe anchors vs backslash-escape anchor guard
//   8. Dynamic RegExp.exec/.match & STR_PATTERN recursion convergence
//   9. Uncaptured _finalSlotRegs pruning vs captured closure mutation
//  10. Non-negative .length intervals & tainted interval arithmetic
//  11. taintReachChecks & hitStops soundness on recursive object graphs
//  12. Mutual-recursion SCC passCache promotion & nullable param0KindSuffix
//  13. End-to-end marked-xss preset (when .corpus/marked-15.0.7.min.js exists)

'use strict';

const fs = require('fs');
const path = require('path');
const vm = require('vm');
const api = require('../index.js');
const { assert, assertEqual } = require('./run.js');

const REPO_ROOT = path.resolve(__dirname, '..', '..');

const tests = [
  {
    name: 'summary cache requiredSiteCtx isolates factory instances across top-level vs callback contexts at same callsite',
    async fn() {
      const html = `<!doctype html><html><body>
        <button id="btn">Go</button>
        <div id="out"></div>
        <script>
          function makeQueue(tag) {
            var items = [];
            return {
              add: function (v) { items.push(v); },
              drain: function (cb) {
                for (var i = 0; i < items.length; i++) cb(items[i]);
              }
            };
          }
          function makePair() {
            return { q: makeQueue('once') };
          }
          // Top-level call allocates one instance and stores attacker taint in it.
          var topPair = makePair();
          topPair.q.add(location.hash);

          // Event callback invokes the exact same helper & callsite; it must get an
          // isolated instance and MUST NOT inherit topPair's tainted queue items.
          document.getElementById('btn').addEventListener('click', function () {
            for (var k = 0; k < 4; k++) {
              var cbPair = makePair();
              cbPair.q.add('safe-constant');
              cbPair.q.drain(function (val) {
                document.getElementById('out').innerHTML = val;
              });
            }
          });
        </script>
      </body></html>`;
      const trace = await api.analyze(html, { inputType: 'html' });
      assertEqual(trace.partial, false, 'factory isolation test must complete cleanly');
      assertEqual(trace.taintFlows.length, 0,
        'callback-allocated queue must not inherit top-level queue taint via requiredSiteCtx collision');
    },
  },
  {
    name: 'AUX_META_LENGTH_SHRUNK: push-only helper reuses summary after shift() while bounds-sensitive reader stays sound',
    async fn() {
      const code = `
        function pushTok(q, tok) {
          q.push(tok);
        }
        function drainAndWrite(q) {
          var acc = '';
          while (q.length > 0) {
            var item = q.shift();
            if (item) acc += item.text;
          }
          return acc;
        }
        var q = [];
        for (var i = 0; i < 6; i++) {
          pushTok(q, { text: i === 0 ? 'safe' : 'ok' });
        }
        // shift() marks lengthShrunk on q; subsequent pushTok() must still propagate taint.
        q.shift();
        pushTok(q, { text: location.hash.slice(1) });
        document.getElementById('out').innerHTML = drainAndWrite(q);

        // Verify a bounds-checked array read after shrink does not falsely drop undefined.
        function readIdx(arr, i) {
          var len = arr.length;
          if (i < len) {
            arr.shift();
            return arr[i];
          }
          return 'oob';
        }
        var a = ['x', 'y'];
        var r1 = readIdx(a, 1);
        if (r1 === undefined) {
          document.getElementById('shrunk').innerHTML = location.search;
        }
      `;
      const trace = await api.analyze(code);
      assertEqual(trace.partial, false, 'lengthShrunk test must complete cleanly');
      assert(trace.taintFlows.some(f => f.sink && f.sink.location && f.sink.location.line === 20),
        'pushTok after shift() must still propagate taint into queue');
      assert(trace.taintFlows.some(f => f.sink && f.sink.location && f.sink.location.line === 34),
        'array shrunk before indexed read can yield undefined');
    },
  },
  {
    name: 'Array literal typeName consistency preserves Array push/join taint across empty-vs-populated merge',
    async fn() {
      const code = `
        function collect(cond, payload) {
          var out = [];
          if (cond) {
            out.push(payload);
          }
          return out;
        }
        var a = collect(Math.random() > 0.5, location.hash);
        var b = collect(Math.random() > 0.5, 'clean');
        document.getElementById('a').innerHTML = a.join(',');
        document.getElementById('b').innerHTML = b.join(',');
      `;
      const trace = await api.analyze(code);
      assertEqual(trace.partial, false, 'Array literal merge test must complete cleanly');
      assert(trace.taintFlows.some(f => f.sink && f.sink.location && f.sink.location.line === 11),
        'tainted array joined with empty literal must flow to innerHTML');
      assert(!trace.taintFlows.some(f => f.sink && f.sink.location && f.sink.location.line === 12),
        'clean array joined with empty literal must stay clean');
    },
  },
  {
    name: 'save-only field save/restore preserves normal, split-exit, thrown, and getter semantics',
    async fn() {
      const code = `
        var state = { top: true, tag: 'init' };
        function subWork(x, flag) {
          if (flag) return x + '!';
          return state.top ? 'top' : x;
        }
        function withTopFalse(x, flag) {
          var saved = state.top;
          state.top = false;
          var res = subWork(x, flag);
          state.top = saved;
          return res;
        }
        var r1 = withTopFalse(location.hash, false);
        var r2 = withTopFalse('clean', true);
        // After withTopFalse returns, state.top MUST still be true (restored).
        if (state.top) {
          document.getElementById('restored').innerHTML = r1;
        }
        document.getElementById('clean').innerHTML = r2;

        // Thrown path without finally: state.top must remain false in catch.
        function throwingWork() {
          throw new Error('boom');
        }
        function withTopFalseThrow() {
          var saved = state.top;
          state.top = false;
          throwingWork();
          state.top = saved;
        }
        try {
          withTopFalseThrow();
        } catch (e) {
          if (state.top === false) {
            document.getElementById('thrown').innerHTML = location.search;
          }
        }

        // Getter side-effect on saved property must still be observed.
        var gLeak = '';
        var gObj = {
          get p() { gLeak = location.hash; return 1; },
          set p(v) {}
        };
        function touchGetter() {
          var s = gObj.p;
          gObj.p = 2;
          gObj.p = s;
        }
        touchGetter();
        document.getElementById('getter').innerHTML = gLeak;
      `;
      const trace = await api.analyze(code);
      assertEqual(trace.partial, false, 'save-only field test must complete cleanly');
      assert(trace.taintFlows.some(f => f.sink && f.sink.location && f.sink.location.line === 18),
        'restored state.top === true branch must remain reachable and report r1 taint');
      assert(!trace.taintFlows.some(f => f.sink && f.sink.location && f.sink.location.line === 20),
        'clean call must not pick up tainted r1');
      assert(trace.taintFlows.some(f => f.sink && f.sink.location && f.sink.location.line === 36),
        'thrown path must observe un-restored state.top === false');
      assert(trace.taintFlows.some(f => f.sink && f.sink.location && f.sink.location.line === 52),
        'getter side-effect during save/restore must not be elided');
    },
  },
  {
    name: 'block-level strong-overwrite readLog elision respects freshly overwritten value and ignores stale value',
    async fn() {
      const code = `
        var box = { val: location.hash };
        function readBox() { return box.val; }
        function overwriteAndRead(nextVal) {
          box.val = nextVal;
          return readBox();
        }
        var cleanRes = overwriteAndRead('constant');
        var taintRes = overwriteAndRead(location.search);
        document.getElementById('clean').innerHTML = cleanRes;
        document.getElementById('taint').innerHTML = taintRes;
      `;
      const trace = await api.analyze(code);
      assertEqual(trace.partial, false, 'strong-overwrite test must complete cleanly');
      assert(!trace.taintFlows.some(f => f.sink && f.sink.location && f.sink.location.line === 10),
        'strong overwrite with constant must not inherit stale box.val taint');
      assert(trace.taintFlows.some(f => f.sink && f.sink.location && f.sink.location.line === 11),
        'strong overwrite with tainted value must report taint');
    },
  },
  {
    name: 'ECMA-262 §22.2.7.2.1: stateful /g and /y RegExp reset lastIndex to 0 on no-match, non-stateful and tampered do not',
    async fn() {
      const code = `
        // Stateful /g: after exec() === null, lastIndex is 0.
        var reG = /foo/g;
        reG.lastIndex = 5;
        if (reG.exec(location.hash) === null) {
          if (reG.lastIndex === 0) {
            document.getElementById('g_reset').innerHTML = location.hash;
          }
          if (reG.lastIndex === 5) {
            document.getElementById('g_stale').innerHTML = location.hash;
          }
        }

        // Stateful /y: after !test(), lastIndex is 0.
        var reY = /bar/y;
        reY.lastIndex = 3;
        if (!reY.test(location.search)) {
          if (reY.lastIndex === 0) {
            document.getElementById('y_reset').innerHTML = location.search;
          }
          if (reY.lastIndex === 3) {
            document.getElementById('y_stale').innerHTML = location.search;
          }
        }

        // Non-stateful (no g/y): lastIndex is NOT modified on no-match.
        var rePlain = /baz/;
        rePlain.lastIndex = 7;
        if (!rePlain.test(location.hash)) {
          if (rePlain.lastIndex === 7) {
            document.getElementById('plain_kept').innerHTML = location.hash;
          }
        }

        // Tampered exec: lastIndex must NOT be assumed reset to 0.
        var reTampered = /qux/g;
        reTampered.lastIndex = 9;
        reTampered.exec = function () { return null; };
        if (reTampered.exec(location.hash) === null) {
          if (reTampered.lastIndex === 9) {
            document.getElementById('tampered_kept').innerHTML = location.hash;
          }
        }
      `;
      const trace = await api.analyze(code);
      assertEqual(trace.partial, false, 'stateful RegExp lastIndex test must complete cleanly');
      assert(trace.taintFlows.some(f => f.sink && f.sink.location && f.sink.location.line === 7),
        '/g exec() === null must allow lastIndex === 0');
      assert(!trace.taintFlows.some(f => f.sink && f.sink.location && f.sink.location.line === 10),
        '/g exec() === null must refute stale lastIndex === 5');
      assert(trace.taintFlows.some(f => f.sink && f.sink.location && f.sink.location.line === 19),
        '/y !test() must allow lastIndex === 0');
      assert(!trace.taintFlows.some(f => f.sink && f.sink.location && f.sink.location.line === 22),
        '/y !test() must refute stale lastIndex === 3');
      assert(trace.taintFlows.some(f => f.sink && f.sink.location && f.sink.location.line === 31),
        'non-stateful RegExp must keep lastIndex === 7');
      assert(trace.taintFlows.some(f => f.sink && f.sink.location && f.sink.location.line === 41),
        'tampered RegExp.exec must not reset lastIndex');
    },
  },
  {
    name: 'RX.containsKind: anchored backslash-replace does not falsely sanitize while anchored notMatchRe still refutes literals',
    async fn() {
      const code = `
        var raw = location.hash.slice(1);
        // Anchored /^</g only escapes a leading '<', NOT later '<' characters!
        var partialEsc = raw.replace(/^</g, '&lt;');
        document.getElementById('anchor_replace').innerHTML = partialEsc;

        // Whole-string negated anchored regex still refutes matching literals.
        if (/^[a-z]+$/.test(raw)) {
          document.getElementById('allow_ok').innerHTML = raw;
        } else if (raw === 'hello') {
          document.getElementById('refuted_literal').innerHTML = raw;
        }
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.partial, false, 'RX.containsKind anchor test must complete cleanly');
      assert(trace.taintFlows.some(f => f.sink && f.sink.location && f.sink.location.line === 5),
        'anchored /^</g replace must NOT suppress innerHTML taint');
      assert(!trace.taintFlows.some(f => f.sink && f.sink.location && f.sink.location.line === 9),
        '/^[a-z]+$/ allowlist must suppress innerHTML taint');
      assert(!trace.taintFlows.some(f => f.sink && f.sink.location && f.sink.location.line === 11),
        'else branch of /^[a-z]+$/ must refute raw === "hello" via notMatchRe');
    },
  },
  {
    name: 'dynamic RegExp.exec and STR_PATTERN recursion converge cleanly and preserve taint precision',
    async fn() {
      const code = `
        var pat = new RegExp('^(' + '\\\\w+' + ')');
        function lex(src, out) {
          out = out || [];
          while (src) {
            var m = pat.exec(src);
            if (m) {
              src = src.slice(m[0].length);
              out.push(m[1]);
              if (src.startsWith('>')) {
                lex(src.slice(1), out);
              }
              continue;
            }
            out.push(src);
            break;
          }
          return out.join('');
        }
        var md = new URLSearchParams(location.search).get('md');
        if (md) {
          document.getElementById('safe').textContent = lex(md);
          document.getElementById('unsafe').innerHTML = lex(md);
        }
      `;
      const trace = await api.analyze(code);
      assertEqual(trace.partial, false, 'dynamic RegExp recursion must converge without timeout');
      assertEqual(trace.taintFlows.length, 1, 'expected exactly 1 taint flow (innerHTML only, 0 FP on textContent)');
      assertEqual(trace.taintFlows[0].sink.prop, 'innerHTML', 'sink must be innerHTML');
    },
  },
  {
    name: 'uncaptured slot pruning preserves captured closure mutations across helper invocations',
    async fn() {
      const code = `
        function outer(flag) {
          var captured = 'init';
          var uncaptured = { tmp: 1 };
          function mutate(v) {
            captured = v;
          }
          if (flag) {
            uncaptured = { tmp: 2 };
            mutate(location.hash);
          } else {
            uncaptured = { tmp: 3 };
          }
          return captured;
        }
        document.getElementById('out').innerHTML = outer(Math.random() > 0.5);
      `;
      const trace = await api.analyze(code);
      assertEqual(trace.partial, false, 'captured closure mutation test must complete cleanly');
      assertEqual(trace.taintFlows.length, 1, 'captured closure write must survive uncaptured slot pruning');
    },
  },
  {
    name: 'non-negative .length intervals and tainted interval arithmetic preserve lower bounds and taint labels',
    async fn() {
      const code = `
        var s = location.hash;
        var n = s.length;
        if (n < 0) {
          document.getElementById('impossible').innerHTML = s;
        }
        var plusOne = n + 1;
        if (plusOne <= 0) {
          document.getElementById('impossible2').innerHTML = s;
        }
        document.getElementById('tainted_len').innerHTML = String(plusOne);
      `;
      const trace = await api.analyze(code);
      assertEqual(trace.partial, false, 'length interval arithmetic test must complete cleanly');
      assert(!trace.taintFlows.some(f => f.sink && f.sink.location && f.sink.location.line === 5),
        's.length < 0 must be refuted');
      assert(!trace.taintFlows.some(f => f.sink && f.sink.location && f.sink.location.line === 9),
        's.length + 1 <= 0 must be refuted');
    },
  },
  {
    name: 'taintReachChecks and hitStops remain sound when nested reachable heap object gains taint across calls',
    async fn() {
      const code = `
        function walk(node, depth) {
          if (!node) return '';
          var acc = node.text || '';
          if (node.child) {
            acc += walk(node.child, depth + 1);
          }
          return acc;
        }
        var leaf = { text: 'clean', child: null };
        var root = { text: 'head:', child: leaf };
        var first = walk(root, 0);
        document.getElementById('first').innerHTML = first;

        // Mutate nested leaf with attacker taint and re-run walk(root, 0);
        // cutoff/summary taintReachChecks MUST miss and propagate taint!
        leaf.text = location.hash;
        var second = walk(root, 0);
        document.getElementById('second').innerHTML = second;
      `;
      const trace = await api.analyze(code);
      assertEqual(trace.partial, false, 'nested heap taint reachability test must complete cleanly');
      assert(!trace.taintFlows.some(f => f.sink && f.sink.location && f.sink.location.line === 13),
        'first clean walk must stay clean');
      assert(trace.taintFlows.some(f => f.sink && f.sink.location && f.sink.location.line === 19),
        'second walk after mutating nested leaf must detect taint');
    },
  },
  {
    name: 'mutual-recursion SCC passCache promotion with nullable optional parameter preserves taint precision',
    async fn() {
      const code = `
        function parseBlock(src, tokens) {
          tokens = tokens || [];
          if (!src) return tokens;
          if (src.startsWith('>')) {
            parseQuote(src.slice(1), tokens);
          } else {
            tokens.push(src);
          }
          return tokens;
        }
        function parseQuote(src, tokens) {
          parseBlock(src, tokens);
        }
        var clean = parseBlock('>hello');
        var tainted = parseBlock(location.hash);
        document.getElementById('clean').innerHTML = clean.join('');
        document.getElementById('tainted').innerHTML = tainted.join('');
      `;
      const trace = await api.analyze(code);
      assertEqual(trace.partial, false, 'mutual-recursion SCC test must complete cleanly');
      assert(!trace.taintFlows.some(f => f.sink && f.sink.location && f.sink.location.line === 17),
        'clean mutual-recursion call must stay clean');
      assert(trace.taintFlows.some(f => f.sink && f.sink.location && f.sink.location.line === 18),
        'tainted mutual-recursion call must report taint');
    },
  },
  {
    name: 'end-to-end marked-xss preset completes under default budget with 1 innerHTML flow and 0 opaque calls',
    async fn() {
      const markedPath = path.join(REPO_ROOT, 'jsanalyze', '.corpus', 'marked-15.0.7.min.js');
      const presetsPath = path.join(REPO_ROOT, 'analyzer', 'presets', 'external.js');
      if (!fs.existsSync(markedPath) || !fs.existsSync(presetsPath)) return;
      const sandbox = { globalThis: {} };
      sandbox.window = sandbox.globalThis;
      vm.runInNewContext(fs.readFileSync(presetsPath, 'utf8'), sandbox);
      const preset = sandbox.globalThis.SAN_EXTERNAL_PRESETS['marked-xss'];
      const html = preset.files[preset.primary];
      const markedSrc = fs.readFileSync(markedPath, 'utf8');
      const trace = await api.analyze(html, {
        inputType: 'html',
        loadExternal: async () => markedSrc,
      });
      assertEqual(trace.partial, false, 'marked-xss must complete within default budget');
      assertEqual((trace.warnings || []).length, 0, 'marked-xss must emit 0 warnings');
      const opaqueCalls = (trace.assumptions || []).filter(a => a.reason === 'opaque-call');
      assertEqual(opaqueCalls.length, 0, 'marked-xss must have 0 opaque-call assumptions');
      assertEqual(trace.taintFlows.length, 1, 'marked-xss must report exactly 1 taint flow (innerHTML, 0 FP on textContent)');
      assertEqual(trace.taintFlows[0].sink.prop, 'innerHTML', 'marked-xss sink must be innerHTML');
    },
  },
];

module.exports = { tests };
