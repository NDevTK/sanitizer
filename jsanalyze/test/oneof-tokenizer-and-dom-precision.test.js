// oneof-tokenizer-and-dom-precision.test.js — behavioral tests for:
//   1. Loop-header PHI truthiness narrowing (`if (!phi) break;`)
//   2. Pointwise OneOf<string> RegExp.exec + s.slice(m[0].length) & regex branch narrowing
//   3. Loop-carried match soundness control (rejects cross-iteration oneOfPairs slicing)
//   4. OneOf<string> shrinking tokenizer loops with nested for..in and exact same-bucket joins
//   5. WHATWG DOM / WebIDL detached cloneNode, collections, removeAttribute, realm singletons
//   6. String.prototype.slice/substring/substr with OneOf<number> bounds
//   7. Top-frame loop scoping for recency hoisting inside event callbacks

'use strict';

const api = require('../index.js');
const { assert } = require('./run.js');

const tests = [
  {
    name: 'refine: if (!phi) break narrows loop-header PHI by truthiness on subsequent iterations',
    async fn() {
      const code = `
        var out = [];
        var src = 'a,b';
        var matched = false;
        while (src) {
          if (!matched || /^,/.test(src)) {
            if (/^,/.test(src)) src = src.slice(1);
            out.push('SEP');
          }
          matched = false;
          var m = /^[a-z]+/.exec(src);
          if (m) {
            matched = m[0];
            out.push(matched);
            src = src.slice(matched.length);
          }
          if (!matched) break;
        }
        // Without if (!matched) break narrowing matched, iteration 2 sees matched=false
        // and pushes an extra SEP before ',' even when no comma was present.
        if (out.join('|') !== 'SEP|a|SEP|b') {
          document.body.innerHTML = location.hash;
        }
      `;
      const trace = await api.analyze(code, { platform: 'browser', z3: false });
      assert(trace.partial === false, 'loop-header PHI truthiness test must converge FULL');
      assert(trace.taintFlows.length === 0,
        'exact token sequence SEP|a|SEP|b must suppress unreachable innerHTML branch, got ' + trace.taintFlows.length);
    },
  },
  {
    name: 'OneOf<string>: stateless regex branch narrowing and pointwise s.slice(m[0].length)',
    async fn() {
      const code = `
        function splitHead(flag) {
          var s = flag ? '.alpha-tail' : '#beta-rest';
          var mDot = /^\\.[a-z]+/.exec(s);
          if (mDot) {
            // Taken branch narrows s to '.alpha-tail' and slices pointwise to '-tail'.
            var remDot = s.slice(mDot[0].length);
            if (remDot !== '-tail') document.body.innerHTML = location.hash;
          } else {
            // Not-taken branch narrows s to '#beta-rest'.
            if (s !== '#beta-rest') document.body.innerHTML = location.hash;
          }
          // Combined OneOf match + pointwise slice across two distinct match lengths (6 vs 5)
          var mAny = /^[.#][a-z]+/.exec(s);
          if (mAny) {
            var remAny = s.slice(mAny[0].length);
            // Must be OneOf['-tail', '-rest'], NOT cross-product '-tail'|'a-tail'|'-rest'|'rest'
            if (remAny !== '-tail' && remAny !== '-rest') {
              document.body.innerHTML = location.hash;
            }
          }
          // String.prototype.match(re) narrowing on both branches (including /g)
          if (s.match(/^\\./g)) {
            if (s !== '.alpha-tail') document.body.innerHTML = location.hash;
          } else {
            if (s !== '#beta-rest') document.body.innerHTML = location.hash;
          }
        }
        splitHead(Math.random() > 0.5);
      `;
      const trace = await api.analyze(code, { platform: 'browser', z3: false });
      assert(trace.partial === false, 'pointwise OneOf regex test must converge FULL');
      assert(trace.taintFlows.length === 0,
        'pointwise exec remainder and regex branch narrowing must eliminate all impossible branches, got ' + trace.taintFlows.length);
    },
  },
  {
    name: 'OneOf<string>: loop-carried match result does not unsoundly apply pointwise oneOfPairs slicing',
    async fn() {
      const code = `
        function crossIterSlice(flag) {
          var s = flag ? 'aaaa!X' : 'bb!Y';
          var re = /^[a-z]+/;
          var prevMatch = null;
          var steps = 0;
          while (steps < 2) {
            var cur = re.exec(s);
            if (prevMatch) {
              // prevMatch came from the previous iteration (length 4 or 2),
              // while s is now 'bb!Y' or 'aaaa!X' after swap below.
              var sliced = s.slice(prevMatch[0].length);
              if (sliced === '!X' || sliced === 'aa!X') {
                document.body.innerHTML = location.hash;
              }
            }
            prevMatch = cur;
            s = flag ? 'bb!Y' : 'aaaa!X';
            steps++;
          }
        }
        crossIterSlice(Math.random() > 0.5);
      `;
      const trace = await api.analyze(code, { platform: 'browser', z3: false });
      assert(trace.partial === false, 'loop-carried match control test must converge FULL');
      assert(trace.taintFlows.length >= 1,
        'loop-carried prevMatch[0].length slice must remain sound and detect reachable innerHTML taint');
    },
  },
  {
    name: 'OneOf<string> shrinkLoopStates + nested for..in converges with exact same-bucket joins',
    async fn() {
      const code = `
        var exprs = {
          ATTR: /^\\[([a-z-]+)(?:="([^"]*)")?\\]/,
          CLASS: /^\\.([a-z-]+)/,
        };
        var preFilter = {
          ATTR: function (m) { return m.slice(0, 3); },
          CLASS: function (m) { return m; },
        };
        function tokenize(sel) {
          var soFar = sel;
          var matched = false;
          var groups = [];
          var tokens;
          while (soFar) {
            if (!matched || /^\\s*,\\s*/.test(soFar)) {
              var cm = /^\\s*,\\s*/.exec(soFar);
              if (cm) soFar = soFar.slice(cm[0].length) || soFar;
              groups.push(tokens = []);
            }
            matched = false;
            for (var type in preFilter) {
              var m = exprs[type].exec(soFar);
              if (m) {
                m = preFilter[type](m);
                matched = m.shift();
                tokens.push({ type: type, value: matched });
                soFar = soFar.slice(matched.length);
              }
            }
            if (!matched) break;
          }
          return groups;
        }
        var selector = Math.random() > 0.5
          ? '[data-slide],[data-slide-to]'
          : '[data-dismiss="alert"].active';
        var res = tokenize(selector);
        if (res.length === 0) {
          document.body.innerHTML = location.hash;
        }
      `;
      const trace = await api.analyze(code, { platform: 'browser', z3: false, profile: true });
      assert(trace.partial === false, 'OneOf tokenizer loop must converge FULL');
      assert(trace.taintFlows.length === 0,
        'tokenizer must prove res.length > 0 for both selector variants, got ' + trace.taintFlows.length);
      assert(trace.stats.worklist && trace.stats.worklist.widenings === 0,
        'OneOf shrinking tokenizer with nested for..in must converge with 0 widenings, got ' +
        (trace.stats.worklist ? trace.stats.worklist.widenings : 'missing'));
    },
  },
  {
    name: 'WHATWG DOM / WebIDL: detached cloneNode checked, empty/live collections, celdoc.defaultView, closed-world props & realm narrowing',
    async fn() {
      const html = `<!doctype html><html><body>
        <div id="host"></div>
        <script>
          // 1. Detached DOMParser document defaultView === null & removeAttribute does not dirty named DOM
          var doc = new DOMParser().parseFromString('<div data-x="1"></div>', 'text/html');
          if (doc.defaultView !== null) document.body.innerHTML = location.hash;
          doc.body.firstChild.removeAttribute('data-x');
          if (typeof document.neverDefinedProp === 'function') document.neverDefinedProp();

          // 2. Detached input cloneNode(true).lastChild.checked === true
          var wrap = document.createElement('div');
          var inp = document.createElement('input');
          inp.type = 'checkbox';
          inp.checked = true;
          wrap.appendChild(inp);
          var cloned = wrap.cloneNode(true);
          if (cloned.lastChild.checked !== true) document.body.innerHTML = location.hash;

          // 3. Empty collection slice/spread/push.apply on detached element
          var emptyDiv = document.createElement('div');
          var kids1 = Array.prototype.slice.call(emptyDiv.childNodes);
          var kids2 = [...emptyDiv.children];
          var kids3 = [];
          Array.prototype.push.apply(kids3, emptyDiv.getElementsByTagName('span'));
          if (kids1.length !== 0 || kids2.length !== 0 || kids3.length !== 0) {
            document.body.innerHTML = location.hash;
          }

          // 4. Closed-world non-named HTML element & collection WebIDL properties
          var btn = document.createElement('button');
          if (btn.show !== undefined) document.body.innerHTML = location.hash;
          if (emptyDiv.childNodes.ownerDocument !== undefined) document.body.innerHTML = location.hash;

          // 5. DOM realm singleton === narrowing
          var target = Math.random() > 0.5 ? document : document.createElement('span');
          if (target === document) {
            if (target.nodeType !== 9) document.body.innerHTML = location.hash;
          } else {
            if (target === document) document.body.innerHTML = location.hash;
          }
        </script>
      </body></html>`;
      const trace = await api.analyze({ 'index.html': html }, { z3: false, profile: true });
      assert(trace.partial === false, 'DOM/WebIDL precision test must converge FULL');
      assert(trace.taintFlows.length === 0,
        'all unreachable DOM/WebIDL branches must be pruned, got ' + trace.taintFlows.length);
      assert(trace.stats.opaqueCalls.length === 0,
        'removeAttribute and closed-world WebIDL reads must yield 0 opaque calls, got ' + trace.stats.opaqueCalls.length);

      // 6. Live collection soundness: capturing childNodes before appendChild must NOT stay statically empty
      const liveCode = `
        var parent = document.createElement('div');
        var liveNodes = parent.childNodes;
        parent.appendChild(document.createElement('span'));
        if (liveNodes.length > 0) {
          document.body.innerHTML = location.hash;
        }
      `;
      const liveTrace = await api.analyze(liveCode, { platform: 'browser', z3: false });
      assert(liveTrace.partial === false, 'live childNodes soundness test must converge FULL');
      assert(liveTrace.taintFlows.length >= 1,
        'live childNodes captured before appendChild must observe non-empty length soundly');
    },
  },
  {
    name: 'String.prototype.slice/substring/substr with finite OneOf<number> indices evaluates pointwise',
    async fn() {
      const code = `
        var idx = Math.random() > 0.5 ? 1 : 3;
        var s = 'abcdef';
        var a = s.slice(idx);
        var b = s.substring(0, idx);
        var c = s.substr(idx, 2);
        if (a !== 'bcdef' && a !== 'def') document.body.innerHTML = location.hash;
        if (b !== 'a' && b !== 'abc') document.body.innerHTML = location.hash;
        if (c !== 'bc' && c !== 'de') document.body.innerHTML = location.hash;
      `;
      const trace = await api.analyze(code, { platform: 'browser', z3: false });
      assert(trace.partial === false, 'OneOf<number> string slicing must converge FULL');
      assert(trace.taintFlows.length === 0,
        'exact OneOf<string> results from slice/substring/substr must suppress unreachable branches, got ' + trace.taintFlows.length);
    },
  },
  {
    name: 'Top-frame loop scoping & DOM realm singleton arg preserve recency hoisting inside event callbacks',
    async fn() {
      const html = `<!doctype html><html><body>
        <button id="go">Go</button>
        <script>
          function runLoop(ctxDoc, items) {
            var out = [];
            for (var i = 0; i < items.length; i++) {
              var box = { val: items[i], isDoc: ctxDoc === document };
              out.push(box);
            }
            return out;
          }
          document.getElementById('go').addEventListener('click', function () {
            var res = runLoop(document, ['safe-a', 'safe-b']);
            if (res[0].val !== 'safe-a' || res[1].val !== 'safe-b' || !res[0].isDoc) {
              document.body.innerHTML = location.hash;
            }
          });
        </script>
      </body></html>`;
      const trace = await api.analyze({ 'index.html': html }, { z3: false });
      assert(trace.partial === false, 'callback inner-loop recency test must converge FULL');
      assert(trace.taintFlows.length === 0,
        'passing document singleton inside callback must preserve exact per-element recency hoisting, got ' + trace.taintFlows.length);
    },
  },
];

module.exports = { tests };
