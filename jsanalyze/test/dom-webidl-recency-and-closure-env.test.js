// dom-webidl-recency-and-closure-env.test.js — focused behavioral tests for
// Wave 8M-1 engine precision & soundness fixes:
//   1. HTML §3.1.3 / §8.1.7.2 closed-HTML Document & on* non-IDL resolution
//   2. WHATWG DOM §4.7 / §4.10 DocumentFragment & Text non-IDL resolution
//   3. WHATWG DOM nodeName/tagName/localName equality narrowing (direct & predicate)
//   4. WebIDL receiver guarding for XMLHttpRequest.open / FormData.append
//   5. WebIDL host-method throw typing (Error, non-callable) & WebIDL return/prop types
//   6. Bounded 1-closure-env (@e:) & 1-object (@t:) factory sensitivity under recursion
//   7. GET_PROP union variant pruning (Array|Arguments) & ClosureCell branch refinement
//   8. Recency (#r) exit folding across thrownHeap and thrownStates

'use strict';

const api = require('../index.js');
const { assert } = require('./run.js');

const tests = [
  {
    name: 'HTML §3.1.3: unclobbered and innerHTML-clobbered Document non-IDL and mixed-case on* properties are never callable Functions',
    async fn() {
      const html = `<!doctype html><html><body>
        <div id="out"></div>
        <script>
          var bio = new URLSearchParams(location.search).get('bio') || '';
          if (typeof document.ajaxStart === 'function') {
            document.ajaxStart();
          }
          var pre = document.onajaxError;
          if (pre && pre.apply) {
            pre.apply(document, []);
          }
          var preW = window.onajaxError;
          if (preW && preW.apply) {
            preW.apply(window, []);
          }
          document.getElementById('out').innerHTML = bio;
          if (typeof document.ajaxError === 'function') {
            document.ajaxError();
          }
          if (typeof document.onajaxError === 'function') {
            document.onajaxError();
          }
          if (typeof window.onajaxError === 'function') {
            window.onajaxError();
          }
        </script>
      </body></html>`;
      const trace = await api.analyze(html, { profile: true });
      assert(trace.stats.opaqueCalls.length === 0,
        'expected 0 opaque calls for non-IDL Document and mixed-case on* checks, got ' + trace.stats.opaqueCalls.length);
    },
  },
  {
    name: 'HTML §3.1.3: explicit own expando or Node.prototype write on Document is still observed soundly',
    async fn() {
      const html = `<!doctype html><html><body>
        <div id="out"></div>
        <script>
          var payload = location.hash;
          document.customSink = function (v) { document.getElementById('out').innerHTML = v; };
          if (typeof document.customSink === 'function') {
            document.customSink(payload);
          }
        </script>
      </body></html>`;
      const trace = await api.analyze(html);
      assert(trace.taintFlows.length >= 1, 'explicit document expando function must still be invoked and report taint');

      const protoHtml = `<!doctype html><html><body>
        <div id="out"></div>
        <script>
          var payload = location.hash;
          Node.prototype.customProtoSink = function (v) { document.getElementById('out').innerHTML = v; };
          if (typeof document.customProtoSink === 'function') {
            document.customProtoSink(payload);
          }
        </script>
      </body></html>`;
      const protoTrace = await api.analyze(protoHtml);
      assert(protoTrace.taintFlows.length >= 1, 'Node.prototype expando inherited by Document must still be observed');
    },
  },
  {
    name: 'WHATWG DOM §4.7 / §4.10: DocumentFragment and Text non-IDL properties fold to undefined while observing own expandos',
    async fn() {
      const code = `
        var frag = document.createDocumentFragment();
        var txt = document.createTextNode('hi');
        if (typeof frag.crossOrigin === 'function') frag.crossOrigin();
        if (typeof frag.type === 'function') frag.type();
        if (typeof txt.crossOrigin === 'function') txt.crossOrigin();
        frag.customFn = function (x) { document.body.innerHTML = x; };
        frag.customFn(location.hash);
      `;
      const trace = await api.analyze(code, { platform: 'browser', profile: true });
      assert(trace.stats.opaqueCalls.length === 0,
        'DocumentFragment and Text non-IDL reads must not produce opaque calls, got ' + trace.stats.opaqueCalls.length);
      assert(trace.taintFlows.length >= 1,
        'explicit expando written on DocumentFragment must still execute and report taint');
    },
  },
  {
    name: 'WHATWG DOM nodeName/tagName equality narrows Node and prunes DocumentFragment across predicate helpers',
    async fn() {
      const code = `
        function isNodeTag(el, name) {
          return el.nodeName && el.nodeName.toLowerCase() === name.toLowerCase();
        }
        var frag = document.createDocumentFragment();
        var child = document.body.firstChild;
        var cur = Math.random() > 0.5 ? frag : child;
        if (isNodeTag(cur, 'script')) {
          var co = cur.crossOrigin;
          if (typeof co === 'function') co();
          var t = (cur.type || '').slice(0, 5);
          if (t === 'modul') cur.textContent = location.hash;
        }
      `;
      const trace = await api.analyze(code, { platform: 'browser', profile: true });
      assert(trace.stats.opaqueCalls.length === 0,
        'narrowing Node|DocumentFragment via nodeName.toLowerCase() === "script" must eliminate untyped O:? reads');
      assert(trace.taintFlows.some(f => f.sink && f.sink.kind === 'code'),
        'narrowed HTMLScriptElement.textContent must be classified as a code sink');
    },
  },
  {
    name: 'WebIDL receiver guard: XMLHttpRequest.open and FormData.append do not poison DOM named-attribute dirtiness',
    async fn() {
      const html = `<!doctype html><html><body>
        <div id="out"></div>
        <script>
          var fd = new FormData();
          fd.append('k', 'v');
          var xhr = new XMLHttpRequest();
          xhr.open('POST', 'https://example.com/api');
          xhr.send(fd);
          if (typeof document.customAjaxProp === 'function') {
            document.customAjaxProp();
          }
        </script>
      </body></html>`;
      const audit = await api.security.audit(html, { profile: true });
      assert(audit.trace.stats.opaqueCalls.length === 0,
        'XMLHttpRequest.open and FormData.append must not dirty DOM attributes or trigger opaque calls');
      assert(audit.fetches.some(f => f.method === 'POST' && f.url === 'https://example.com/api'),
        'XMLHttpRequest POST URL must be traced cleanly');
    },
  },
  {
    name: 'WebIDL host-method throw typing: catch around XHR.send binds Error (non-callable) and setTimeout returns Number',
    async fn() {
      const code = `
        var xhr = new XMLHttpRequest();
        xhr.open('GET', 'https://example.com/data');
        try {
          xhr.send();
        } catch (err) {
          if (typeof err === 'function') err();
        }
        var timerId = window.setTimeout(function () {}, 10);
        if (typeof timerId !== 'number') {
          document.body.innerHTML = location.hash;
        }
      `;
      const trace = await api.analyze(code, { platform: 'browser', profile: true });
      assert(trace.stats.opaqueCalls.length === 0,
        'caught WebIDL host-method error must not be callable Function');
      assert(trace.taintFlows.length === 0,
        'setTimeout return value must be typed Number so typeof !== "number" branch is pruned');
    },
  },
  {
    name: 'Bounded 1-closure-env sensitivity keeps distinct factory callback queues isolated under mutual firing',
    async fn() {
      const code = `
        function makeQueue() {
          var list = [];
          var queue = [];
          var firing = false;
          var idx = -1;
          function flush() {
            firing = true;
            while (queue.length) {
              var item = queue.shift();
              while (++idx < list.length) {
                list[idx](item);
              }
              idx = -1;
            }
            firing = false;
          }
          return {
            add: function (fn) { list.push(fn); return this; },
            fire: function (val) {
              queue.push(val);
              if (!firing) flush();
              return this;
            },
          };
        }
        var safeQ = makeQueue();
        var unsafeQ = makeQueue();
        safeQ.add(function (v) { document.body.textContent = v; });
        unsafeQ.add(function (v) {
          safeQ.fire('constant-safe');
          document.body.innerHTML = v;
        });
        safeQ.fire(location.hash);
        unsafeQ.fire('literal-safe');
      `;
      const trace = await api.analyze(code, { platform: 'browser', profile: true });
      assert(trace.stats.opaqueCalls.length === 0,
        'ClosureCell ++idx < list.length refinement must avoid out-of-bounds undefined calls');
      assert(trace.taintFlows.length === 0,
        'safeQ (tainted -> textContent) and unsafeQ (literal -> innerHTML) must not cross-alias through shared factory closure');
    },
  },
  {
    name: 'GET_PROP union pruning narrows Disjunct[Array, Arguments] on truthy .slice check',
    async fn() {
      const code = `
        function run(flag) {
          var t = flag ? [location.hash] : arguments;
          if (t.slice) {
            var copy = t.slice();
            document.body.innerHTML = copy[0];
          }
        }
        run(Math.random() > 0.5);
      `;
      const trace = await api.analyze(code, { platform: 'browser', profile: true });
      assert(trace.stats.opaqueCalls.length === 0,
        'if (t.slice) on Array|Arguments must prune Arguments and invoke Array.prototype.slice cleanly');
      assert(trace.taintFlows.length >= 1,
        'sliced Array element must preserve taint into innerHTML');
    },
  },
  {
    name: 'Recency (#r) folds cleanly across thrownHeap and thrownStates on repeated calls with try/catch/rethrow',
    async fn() {
      const code = `
        var defaults = { global: true, tag: 'default' };
        function setup(target, overrides) {
          for (var k in defaults) target[k] = defaults[k];
          for (var k2 in overrides) target[k2] = overrides[k2];
          return target;
        }
        var leaked = [];
        function request(opts) {
          var d = setup({}, opts);
          leaked.push(d);
          try {
            var xhr = new XMLHttpRequest();
            xhr.open('GET', 'https://example.com');
            xhr.send();
          } catch (e) {
            if (Math.random() > 0.5) throw e;
          }
          if (d.global) {
            document.body.innerHTML = location.hash;
          }
        }
        for (var i = 0; i < 4; i++) {
          try { request({ global: false, tag: 'call' + i }); } catch (_e) {}
        }
      `;
      const trace = await api.analyze(code, { platform: 'browser' });
      assert(trace.taintFlows.length === 0,
        'folding #r recency across thrownHeap/thrownStates must keep d.global === false on every call');
    },
  },
  {
    name: 'Monotonic dom:pool writes and write/read-free literal #r elision preserve taint soundness and cache reuse',
    async fn() {
      const code = `
        function writeText(el, s) { el.textContent = s; }
        var a = document.getElementById('a');
        var b = document.getElementById('b');
        writeText(a, location.hash);
        writeText(b, location.search);
        // Cross-access DOM pool read must still observe tainted text written through writeText.
        document.getElementById('sink-pool').innerHTML = document.querySelector('span').textContent;

        // Write/read-free literal pushed into a queue before calling inner drain must stay sound.
        function makeBus() {
          var q = [];
          var last = 'init';
          function drain() {
            while (q.length > 0) {
              var pair = q.shift();
              last = pair[0];
            }
          }
          return {
            emit: function (v) {
              var item = [v, 'meta'];
              q.push(item);
              drain();
              return this;
            },
            get: function () { return last; },
          };
        }
        var busClean = makeBus();
        var busDirty = makeBus();
        busClean.emit('safe1').emit('safe2');
        busDirty.emit('ok').emit(location.hash);
        document.getElementById('clean-bus').innerHTML = busClean.get();
        document.getElementById('dirty-bus').innerHTML = busDirty.get();
      `;
      const trace = await api.analyze(code, { platform: 'browser', profile: true });
      assert(trace.partial === false, 'dom:pool and write-free literal test must converge full');
      assert(trace.taintFlows.length === 2, 'exactly sink-pool and dirty-bus must flow; clean-bus stays clean, got ' + trace.taintFlows.length);
    },
  },
  {
    name: 'Structural summary alpha-renames canonical $A_i roots inside taintReachChecks across recursive graphs',
    async fn() {
      const code = `
        function walk(node) {
          if (!node) return '';
          var out = node.text || '';
          if (node.next) out += walk(node.next);
          return out;
        }
        var c1 = { text: 'a', next: null };
        c1.next = c1;
        var c2 = { text: 'a', next: null };
        c2.next = c2;
        var c3 = { text: location.hash, next: null };
        c3.next = c3;
        document.getElementById('safe-walk').innerHTML = walk(c1) + walk(c2);
        document.getElementById('vuln-walk').innerHTML = walk(c3);
      `;
      const trace = await api.analyze(code, { platform: 'browser', profile: true });
      assert(trace.partial === false, 'recursive graph walk must converge full');
      assert(trace.taintFlows.length === 1, 'only cyclic tainted graph c3 must flow; c1 and c2 stay clean, got ' + trace.taintFlows.length);
      const walkHot = (trace.stats && trace.stats.hotspots || []).find(h => h.name === 'walk');
      assert(walkHot && walkHot.hitKinds && (walkHot.hitKinds.struct || 0) >= 1,
        'walk(c2) should structurally reuse walk(c1) despite recursive taintReachChecks, got ' + JSON.stringify(walkHot && walkHot.hitKinds));
    },
  },
  {
    name: 'Constructor #r recency promotion, @c reentry disambiguation, and per-slot envSnapshot pruning preserve exact headers across multi-pass callback fixpoints',
    async fn() {
      const html = `<!doctype html><html><body>
        <button id="send">Send</button>
        <div id="out"></div>
        <script>
          function isPlain(v) {
            return v && typeof v === 'object' && !Array.isArray(v);
          }
          function forEachObj(obj, fn) {
            var ks = Object.keys(obj);
            for (var i = 0; i < ks.length; i++) fn(obj[ks[i]], ks[i]);
          }
          function deepMerge() {
            var out = {};
            function assign(val, key) {
              if (isPlain(out[key]) && isPlain(val)) out[key] = deepMerge(out[key], val);
              else if (isPlain(val)) out[key] = deepMerge({}, val);
              else out[key] = val;
            }
            for (var i = 0; i < arguments.length; i++) {
              if (arguments[i]) forEachObj(arguments[i], assign);
            }
            return out;
          }
          function Bag(init) {
            if (init) this.set(init);
          }
          Bag.prototype.set = function (k, v, rewrite) {
            var self = this;
            function setOne(val, name, rw) {
              if (self[name] === undefined || rw === true) self[name] = val;
            }
            if (isPlain(k)) {
              forEachObj(k, function (val, name) { setOne(val, name, v); });
            } else {
              setOne(v, k, rewrite);
            }
            return this;
          };
          Bag.from = function (a, b) {
            var inst = new Bag(a);
            if (b) inst.set(b);
            return inst;
          };
          var defaults = { headers: { common: { Accept: 'application/json' }, post: { 'Content-Type': undefined } } };
          function dispatch(cfg) {
            var h = cfg.headers;
            var merged = deepMerge(h.common, h.post);
            ['common', 'post'].forEach(function (k) { delete h[k]; });
            cfg.headers = Bag.from(merged, h);
            cfg.headers.set('Content-Type', 'application/json', false);
            cfg.headers.set('Content-Type', 'application/x-www-form-urlencoded', false);
            var xhr = new XMLHttpRequest();
            xhr.open('POST', 'https://api.example.com/item');
            forEachObj(cfg.headers, function (val, k) {
              xhr.setRequestHeader(k, val);
            });
            xhr.send(JSON.stringify(cfg.data));
            return Promise.resolve({ cfg: cfg, html: location.hash });
          }
          document.getElementById('send').addEventListener('click', function () {
            var cfg = {
              headers: deepMerge(defaults.headers, { 'X-Client': 'demo' }),
              data: { ok: true },
            };
            dispatch(cfg).then(function (res) {
              document.getElementById('out').innerHTML = res.html;
            });
          });
        </script>
      </body></html>`;
      const trace = await api.analyze({ 'index.html': html });
      assert(trace.partial === false, 'multi-pass constructor + merge + promise callback must converge full');
      assert(trace.taintFlows.length === 1, 'expected 1 taint flow from location.hash via Promise.then, got ' + trace.taintFlows.length);
      const reqs = api.security.fetchTrace.fromTrace(trace);
      assert(reqs.length === 1, 'expected 1 XHR request, got ' + reqs.length);
      assert(reqs[0].headers['Content-Type'] === 'application/json',
        'Content-Type must stay exact application/json without fallback leak, got ' + JSON.stringify(reqs[0].headers));
      assert(reqs[0].headers['Accept'] === 'application/json',
        'Accept header must stay exact, got ' + JSON.stringify(reqs[0].headers));
      assert(reqs[0].headers['X-Client'] === 'demo',
        'X-Client header must stay exact, got ' + JSON.stringify(reqs[0].headers));
      assert(reqs[0].body === '{"ok":true}',
        'body must stay exact JSON, got ' + JSON.stringify(reqs[0].body));
    },
  },
  {
    name: 'Per-slot dead envSnapshot pruning and schedule.js rawCaptures root retention preserve post-registration mutations for escaping Promise and DOM callbacks',
    async fn() {
      const code = `
        function run() {
          var tmp = { a: 1 };
          ['a'].forEach(function (k) { delete tmp[k]; });
          var payload = 'safe';
          var p = Promise.resolve().then(function () {
            document.getElementById('out1').innerHTML = payload;
          });
          document.getElementById('btn').addEventListener('click', function () {
            document.getElementById('out2').innerHTML = payload;
          });
          payload = location.hash;
          return p;
        }
        run();
      `;
      const trace = await api.analyze(code, { platform: 'browser' });
      assert(trace.partial === false, 'per-slot envSnapshot soundness test must converge full');
      assert(trace.taintFlows.length === 2,
        'both escaping .then and click callbacks must observe post-registration mutation to payload, got ' + trace.taintFlows.length);
    },
  },
  {
    name: 'FP summary replay with clean normal exit and non-clean throw path preserves unrelated caller heap mutations and allocations',
    async fn() {
      const code = `
        var log = { err: null };
        function checkGuard(flag) {
          var tmp = { seen: flag };
          if (flag === 'boom') {
            log.err = new Error('boom');
            throw log.err;
          }
          return tmp.seen === 'ok';
        }
        function run(flag) {
          var cfg = { method: 'GET' };
          checkGuard(flag);
          cfg.method = 'POST';
          var fresh = { payload: location.hash };
          checkGuard(flag);
          document.getElementById('out').innerHTML = fresh.payload;
          var xhr = new XMLHttpRequest();
          xhr.open(cfg.method, 'https://example.com/api/submit', true);
          xhr.send('ok=1');
        }
        document.getElementById('btn').addEventListener('click', function () {
          run(window.guardFlag);
        });
      `;
      const trace = await api.analyze(code, { platform: 'browser' });
      assert(trace.partial === false, 'FP summary replay test must converge full');
      assert(trace.taintFlows.length === 1,
        'newly allocated object between two FP-cached calls must survive replay and preserve taint flow, got ' + trace.taintFlows.length);
      const reqs = api.security.fetchTrace.fromTrace(trace);
      assert(reqs.length === 1, 'expected 1 XHR request, got ' + reqs.length);
      assert(reqs[0].method === 'POST',
        'FP summary replay must not revert unrelated caller field back to GET, got ' + JSON.stringify(reqs[0].method));
    },
  },
  {
    name: 'Return-reachable #r hoisting isolates closure-capturing factory state across callback fixpoint iterations',
    async fn() {
      const code = `
        function makeEmitter() {
          var fired = false;
          var list = [];
          var apiObj = {
            add: function (fn) {
              if (list) {
                list.push(fn);
                if (fired) fn();
              }
              return apiObj;
            },
            fire: function () {
              fired = true;
              for (var i = 0; i < list.length; i++) list[i]();
              list = '';
            }
          };
          return apiObj;
        }
        function sendRequest(opts) {
          var cfg = Object.assign({ method: 'GET' }, opts);
          var em = makeEmitter();
          em.add(function () {
            document.getElementById('status').textContent = 'done';
          });
          cfg.method = opts.method || cfg.method;
          var xhr = new XMLHttpRequest();
          xhr.open(cfg.method, 'https://example.com/api/submit', true);
          xhr.onload = function () { em.fire(); };
          xhr.send('a=1');
          return em;
        }
        document.getElementById('btn').addEventListener('click', function () {
          sendRequest({ method: 'POST' });
        });
      `;
      const trace = await api.analyze(code, { platform: 'browser' });
      assert(trace.partial === false, 'closure-capturing factory test must converge full');
      const reqs = api.security.fetchTrace.fromTrace(trace);
      assert(reqs.length === 1, 'expected 1 XHR request, got ' + reqs.length);
      assert(reqs[0].method === 'POST',
        'fresh emitter #r hoisting must prevent prior-iteration fired/disabled state from throwing while cfg.method is GET, got ' + JSON.stringify(reqs[0].method));
    },
  },
  {
    name: 'Return-reachable #r hoisting isolates nested objects returned by factories across callback fixpoint iterations',
    async fn() {
      const code = `
        function makeBag(m) {
          return { meta: { method: m }, items: [m] };
        }
        function submit() {
          var bag = makeBag('POST');
          var xhr = new XMLHttpRequest();
          xhr.open(bag.meta.method, 'https://example.com/api/nested', true);
          xhr.onload = function () {
            bag.meta.method = 'GET';
            bag.items.push('old');
          };
          xhr.send('x=1');
        }
        document.getElementById('btn').addEventListener('click', function () {
          submit();
        });
      `;
      const trace = await api.analyze(code, { platform: 'browser' });
      assert(trace.partial === false, 'nested factory #r hoisting test must converge full');
      const reqs = api.security.fetchTrace.fromTrace(trace);
      assert(reqs.length === 1, 'expected 1 XHR request, got ' + reqs.length);
      assert(reqs[0].method === 'POST',
        'nested meta object returned by factory must hoist #r cleanly across callback iterations, got ' + JSON.stringify(reqs[0].method));
    },
  },
  {
    name: 'freshEnvSnapshot pruning preserves transitively captured slots across hoisted sibling closures',
    async fn() {
      const code = `
        var mod = {};
        (function (exports) {
          function entry(list, payload) {
            return applyAll(list, payload);
          }
          function applyAll(list, payload) {
            var out = '';
            list.forEach(function (k) {
              out += wrapOne(k, payload);
            });
            return out;
          }
          function wrapOne(k, payload) {
            return helper.render(k, payload);
          }
          exports.entry = entry;
          var helper = {
            render: function (k, v) { return '<p>' + k + ':' + v + '</p>'; },
          };
          var unusedLocal = 'never-captured-by-escaping-chain';
        })(mod);
        var html = mod.entry(['bio'], location.hash.slice(1));
        document.getElementById('out').innerHTML = html;
      `;
      const trace = await api.analyze(code, { platform: 'browser' });
      assert(trace.partial === false, 'transitive env-slot closure test must converge full');
      assert(trace.innerHtmlAssignments.length >= 1,
        'innerHTML assignment must be reached without throwing TypeError on pruned sibling slot');
      assert(trace.taintFlows.length >= 1,
        'tainted payload must flow through hoisted sibling chain entry -> applyAll -> wrapOne -> helper.render');
    },
  },
  {
    name: 'WHATWG DOM §4.9: Element.namespaceURI resolves exact XHTML/SVG namespaces and undefined on non-Elements',
    async fn() {
      const html = `<!doctype html><html><body>
        <div id="root"></div>
        <script>
          var r = document.getElementById('root');
          var d = document.createElement('div');
          var s = document.createElementNS('http://www.w3.org/2000/svg', 'svg');
          var txt = document.createTextNode('hi');
          if (r.namespaceURI !== 'http://www.w3.org/1999/xhtml') document.body.innerHTML = location.hash;
          if (d.namespaceURI !== 'http://www.w3.org/1999/xhtml') document.body.innerHTML = location.hash;
          if (document.body.namespaceURI !== 'http://www.w3.org/1999/xhtml') document.body.innerHTML = location.hash;
          if (s.namespaceURI !== 'http://www.w3.org/2000/svg') document.body.innerHTML = location.hash;
          if (document.namespaceURI !== undefined) document.body.innerHTML = location.hash;
          if (txt.namespaceURI !== undefined) document.body.innerHTML = location.hash;
        </script>
      </body></html>`;
      const trace = await api.analyze({ 'index.html': html }, { z3: false });
      assert(trace.partial === false, 'Element.namespaceURI test must converge FULL');
      assert(trace.taintFlows.length === 0, 'exact Element.namespaceURI resolution must suppress all unreachable branches');
    },
  },
];

module.exports = { tests };

