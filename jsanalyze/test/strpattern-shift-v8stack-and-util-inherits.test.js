// strpattern-shift-v8stack-and-util-inherits.test.js — behavioral tests for Wave 8V-b:
//   1. Single-arg String.prototype.{slice,substring} strPattern prefix/suffix shifting
//   2. String.prototype.split(nonEmptySep)[0] strPattern prefix & exact-head folding
//   3. Unknown-length Array.prototype.shift() exact index-0 precision + loop soundness
//   4. V8 Error.captureStackTrace + Error.prepareStackTrace + CallSite TypeDB
//   5. Node.js util.inherits(ctor, superCtor) + Stream/EventEmitter constructors
//   6. Negated dot-dot path segment regex guard `/(?:^|[\\/])\.\.(?:[\\/]|$)/`
//      + adversarial bypass controls (incomplete regex, direct read, resolve(), root join)

'use strict';

const api = require('../index.js');
const { assertEqual } = require('./run.js');

const tests = [
  {
    name: 'strPattern survives single-arg slice/substring, split()[0], and unknown-length shift() while staying sound under mutation',
    async fn() {
      const preserved = await api.analyze(`
        var s = 'javascript:alert(' + location.hash.slice(1) + ')@example.com';
        var noHash = s.split('#').shift();
        var m = noHash.match(/^([a-z][a-z0-9+\\-.]*):/i);
        var rest = m ? noHash.substring(m[0].length) : '';
        if (rest.slice(0, 2) === '//') {
          location.href = s;
        }
        var head = ('https://safe/' + location.hash.slice(1)).split('://')[0];
        if (head !== 'https') {
          document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assertEqual(preserved.partial, false, 'preserved should converge cleanly');
      assertEqual(preserved.taintFlows.length, 0, 'prefix-refuted branches via split/shift/substring must be pruned');

      // Soundness: repeated shift() inside a loop must still include later elements.
      const loopShift = await api.analyze(`
        var arr = ('safe:' + location.hash).split(':');
        while (arr.length > 0) {
          var item = arr.shift();
          document.body.innerHTML = item;
        }
      `, { z3: false });
      assertEqual(loopShift.partial, false, 'loopShift should converge cleanly');
      assertEqual(loopShift.taintFlows.length >= 1, true, 'loop shift() must retain taint from subsequent split segments');

      // Soundness: suffix must be dropped when slice(s0) could cut into overlapping suffix.
      const overlapSlice = await api.analyze(`
        var s = 'ab' + location.hash.slice(1) + 'bc';
        var t = s.slice(2);
        if (t.endsWith('bc')) {
          // still possible when hash is non-empty, but not guaranteed when hash === "" -> "abbc".slice(2) = "bc"
        }
        var s2 = 'a' + location.hash.slice(1) + 'ab';
        var t2 = s2.slice(2);
        if (!t2.endsWith('ab')) {
          document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assertEqual(overlapSlice.partial, false, 'overlapSlice should converge cleanly');
      assertEqual(overlapSlice.taintFlows.length >= 1, true, 'slice past prefix-overlap must not falsely guarantee suffix');
    },
  },
  {
    name: 'V8 Error.captureStackTrace populates .stack as String by default and invokes Error.prepareStackTrace with CallSite[]',
    async fn() {
      const code = `
        const fs = require('fs');
        const plain = {};
        Error.captureStackTrace(plain);
        if (typeof plain.stack !== 'string') {
          fs.readFileSync(process.argv[2]);
        }
        const origPrep = Error.prepareStackTrace;
        Error.prepareStackTrace = function (err, stack) { return stack; };
        const structured = {};
        Error.captureStackTrace(structured);
        Error.prepareStackTrace = origPrep;
        const frames = structured.stack.slice(1);
        const file = frames[0].getFileName();
        const line = frames[0].getLineNumber();
        if (typeof file === 'string' && typeof line === 'number') {
          fs.readFileSync(process.argv[2]);
        }
      `;
      const res = await api.analyze(code, { platform: 'node', z3: false });
      assertEqual(res.partial, false, 'Error.captureStackTrace should converge cleanly');
      assertEqual(res.taintFlows.length, 1, 'structured CallSite[] stack should reach guarded sink while default string stack refutes non-string branch');
      const opaque = res.assumptions.filter(a => a.reason === 'opaque-call');
      assertEqual(opaque.length, 0, 'CallSite methods must not emit opaque-call assumptions');
    },
  },
  {
    name: 'Node util.inherits sets ctor.super_ and links prototype chain for both Stream/EventEmitter and user constructors',
    async fn() {
      const code = `
        const util = require('util');
        const Stream = require('stream');
        const fs = require('fs');
        function MyStream(root) {
          Stream.call(this);
          this._root = root;
        }
        util.inherits(MyStream, Stream);
        MyStream.prototype.check = function () {
          if (this._root !== '/srv/public') {
            fs.readFileSync(process.argv[2]);
          }
          if (typeof this.listenerCount === 'function' && MyStream.super_ === Stream) {
            fs.readFileSync('/srv/public/static.txt');
          }
        };
        const ms = new MyStream('/srv/public');
        ms.check();
      `;
      const res = await api.analyze(code, { platform: 'node', z3: false });
      assertEqual(res.partial, false, 'util.inherits(MyStream, Stream) should converge cleanly');
      assertEqual(res.taintFlows.length, 0, 'Stream.call(this) must not poison this._root');
      const opaque = res.assumptions.filter(a => a.reason === 'opaque-call');
      assertEqual(opaque.length, 0, 'Stream.call(this) and util.inherits must produce 0 opaque calls');

      const userSuper = await api.analyze(`
        const util = require('util');
        const fs = require('fs');
        function Base() {}
        Base.prototype.run = function (p) { fs.readFileSync(p); };
        function Child() {}
        util.inherits(Child, Base);
        new Child().run(process.argv[2]);
      `, { platform: 'node', z3: false });
      assertEqual(userSuper.partial, false, 'userSuper should converge cleanly');
      assertEqual(userSuper.taintFlows.length, 1, 'util.inherits(Child, Base) must inherit Base.prototype methods');
    },
  },
  {
    name: 'Negated dot-dot segment regex guard allows path.join(safeRoot, p) while rejecting incomplete regexes, resolve(), root join(), and raw reads',
    async fn() {
      const safe = await api.analyze(`
        const fs = require('fs');
        const path = require('path');
        const UP = /(?:^|[\\\\/])\\.\\.(?:[\\\\/]|$)/;
        const p = path.normalize('./' + process.argv[2]);
        if (!UP.test(p)) {
          fs.createReadStream(path.normalize(path.join('/srv/public', p)));
        }
      `, { platform: 'node', z3: false });
      assertEqual(safe.partial, false, 'safe UP_PATH_REGEXP + join should converge cleanly');
      assertEqual(safe.taintFlows.length, 0, 'UP_PATH_REGEXP + path.join(safeRoot, p) must be proven safe');

      const unsafeCases = [
        ['direct-fs-without-join', "const fs=require('fs'); const UP=/(?:^|[\\\\/])\\.\\.(?:[\\\\/]|$)/; const p=process.argv[2]; if (!UP.test(p)) fs.readFileSync(p);"],
        ['resolve-instead-of-join', "const fs=require('fs'), path=require('path'); const UP=/(?:^|[\\\\/])\\.\\.(?:[\\\\/]|$)/; const p=process.argv[2]; if (!UP.test(p)) fs.readFileSync(path.resolve('/srv/public', p));"],
        ['join-with-root-slash', "const fs=require('fs'), path=require('path'); const UP=/(?:^|[\\\\/])\\.\\.(?:[\\\\/]|$)/; const p=process.argv[2]; if (!UP.test(p)) fs.readFileSync(path.join('/', p));"],
        ['incomplete-regex-misses-bare-dotdot', "const fs=require('fs'), path=require('path'); const BAD=/\\.\\.\\//; const p=process.argv[2]; if (!BAD.test(p)) fs.readFileSync(path.join('/srv/public', p));"],
        ['incomplete-regex-misses-backslash', "const fs=require('fs'), path=require('path'); const BAD=/(?:^|\\/)\\.\\.(?:\\/|$)/; const p=process.argv[2]; if (!BAD.test(p)) fs.readFileSync(path.join('/srv/public', p));"],
        ['basename-after-up-regex-keeps-backslash-risk', "const fs=require('fs'), path=require('path'); const UP=/(?:^|[\\\\/])\\.\\.(?:[\\\\/]|$)/; const p=process.argv[2]; if (!UP.test(p)) fs.readFileSync(path.basename(p));"],
      ];
      for (const [label, code] of unsafeCases) {
        const r = await api.analyze(code, { platform: 'node', z3: false });
        assertEqual(r.partial, false, label + ' should converge cleanly');
        assertEqual(r.taintFlows.length >= 1, true, label + ' must still flag path traversal');
      }
    },
  },
];

module.exports = { tests };
