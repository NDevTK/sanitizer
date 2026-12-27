// regexp-json-and-key-guards.test.js — behavioral tests for:
//   - ECMA-262 §22.2.3.1 / §22.2.6.17 RegExp() & RegExp.prototype.toString()
//   - ECMA-262 §25.5.2 JSON.stringify root wrapper holder `{ "": value }`
//   - Whole-string HTML delimiter exclusions (`W:!<`, `W:!>`, `W:!/`) across
//     untainted templates and `String.prototype.replace` callbacks
//   - Interprocedural `dynIdx` return binding, primitive Disjunct special-key
//     splitting, pure `String(x)` / `Phi(x, String(x))` key-exclusion peeling,
//     and stateful `toString()` / tampered `globalThis.String` soundness.

'use strict';

const { assertEqual } = require('./run.js');
const { analyze } = require('../src/index.js');

const tests = [
  {
    name: 'RegExp.prototype.toString() and String(new RegExp(tainted)) preserve taint and exact syntax',
    async fn() {
      const r1 = await analyze(`
        const re = new RegExp(location.hash.slice(1));
        document.getElementById('out').innerHTML = re.toString();
      `);
      assertEqual(r1.taintFlows.length, 1, 'new RegExp(tainted).toString() must preserve taint');

      const r2 = await analyze(`
        const re = new RegExp(location.hash.slice(1), 'g');
        document.getElementById('out').innerHTML = String(re);
      `);
      assertEqual(r2.taintFlows.length, 1, 'String(new RegExp(tainted, flags)) must preserve taint');

      const r3 = await analyze(`
        const re = RegExp(location.hash.slice(1));
        document.getElementById('out').innerHTML = re.toString();
      `);
      assertEqual(r3.taintFlows.length, 1, 'RegExp(tainted) without new must preserve taint');

      const r4 = await analyze(`
        const inner = new RegExp(location.hash.slice(1), 'i');
        const outer = new RegExp(inner);
        document.getElementById('out').innerHTML = outer.toString();
      `);
      assertEqual(r4.taintFlows.length, 1, 'new RegExp(existingRegExp).toString() must preserve taint');

      const r5 = await analyze(`
        const a = (/foo/i).toString();
        const b = new RegExp('').toString();
        if (a !== '/foo/i' || b !== '/(?:)/') {
          document.getElementById('out').innerHTML = location.hash;
        }
      `);
      assertEqual(r5.taintFlows.length, 0, 'concrete (/foo/i).toString() and new RegExp("").toString() must fold exactly');
    },
  },
  {
    name: 'JSON.stringify(value, replacer) binds root holder { "": value } per ECMA-262 §25.5.2',
    async fn() {
      const r1 = await analyze(`
        const root = { safe: 'ok', re: new RegExp(location.hash.slice(1)) };
        let captured = '';
        JSON.stringify(root, function (key, value) {
          const orig = this[key];
          if (key === '' && orig === root && orig.safe === 'ok') {
            captured = orig.re.toString();
          }
          return value;
        });
        document.getElementById('out').innerHTML = captured;
      `);
      assertEqual(r1.taintFlows.length, 1, 'replacer this[""] must resolve to exact root object');

      const r2 = await analyze(`
        const root = { tag: 'clean' };
        let mismatch = false;
        JSON.stringify(root, function (key, value) {
          if (key === '' && this[key] !== root) mismatch = true;
          return value;
        });
        if (mismatch) document.getElementById('out').innerHTML = location.hash;
      `);
      assertEqual(r2.taintFlows.length, 0, 'this[""] === root must hold inside JSON.stringify replacer');
    },
  },
  {
    name: 'Whole-string delimiter exclusions propagate across untainted replace callbacks into RCDATA',
    async fn() {
      const escapeHelper = `
        const ESC = { '<': '\\\\u003C', '>': '\\\\u003E', '/': '\\\\u002F' };
        function escUnsafe(s) {
          return s.replace(/[<>/]/g, function (c) { return ESC[c]; });
        }
      `;
      const rSafe = await analyze(
        escapeHelper + `
        const payload = escUnsafe(location.hash.slice(1));
        const tpl = escUnsafe('{"x":"@PLACEHOLDER@"}');
        const out = tpl.replace(/@PLACEHOLDER@/g, function () { return payload; });
        document.getElementById('out').innerHTML = '<textarea>' + out + '</textarea>';
      `);
      assertEqual(rSafe.taintFlows.length, 0, 'escaped template + escaped callback return must be safe in RCDATA');

      const rPassThrough = await analyze(
        escapeHelper + `
        const payload = escUnsafe(location.hash.slice(1));
        const tpl = escUnsafe('{"x":"@PLACEHOLDER@"}');
        const out = tpl.replace(/@(PLACEHOLDER)@/g, function (m, p1) {
          if (p1 === 'PLACEHOLDER') return payload;
          return m;
        });
        document.getElementById('out').innerHTML = '<textarea>' + out + '</textarea>';
      `);
      assertEqual(rPassThrough.taintFlows.length, 0, 'returning match unchanged on escaped template must preserve W:!<, W:!>, W:!/');

      const rVuln = await analyze(
        escapeHelper + `
        const re = new RegExp(location.hash.slice(1));
        const tpl = escUnsafe('{"re":"@PLACEHOLDER@"}');
        const out = tpl.replace(/@PLACEHOLDER@/g, function () {
          return 'new RegExp(' + JSON.stringify(re.source) + ')';
        });
        document.getElementById('out').innerHTML = '<textarea>' + out + '</textarea>';
      `);
      assertEqual(rVuln.taintFlows.length, 1, 'unescaped RegExp source inside replace callback must be flagged in RCDATA');

      const rSoundJoin = await analyze(
        escapeHelper + `
        const payload = escUnsafe(location.hash.slice(1));
        const raw = location.search.slice(1);
        const tpl = Math.random() > 0.5 ? escUnsafe('{"x":"@P@"}') : raw + '@P@';
        const out = tpl.replace(/@P@/g, function () { return payload; });
        document.getElementById('out').innerHTML = '<textarea>' + out + '</textarea>';
      `);
      assertEqual(rSoundJoin.taintFlows.length, 1, 'joining escaped template with unescaped string must not drop RCDATA risk');
    },
  },
  {
    name: 'Interprocedural dynIdx return binding + Disj(Number|String) + pure String(x) guard peeling',
    async fn() {
      const guardedLib = `
        function getShallow(obj, prop) {
          return obj[prop];
        }
        function getShallowSafely(obj, currentPath) {
          if (typeof currentPath !== 'string' && typeof currentPath !== 'number') {
            currentPath = String(currentPath);
          }
          const currentValue = getShallow(obj, currentPath);
          if (currentPath === '__proto__' || currentPath === 'prototype' ||
              (currentPath === 'constructor' && typeof currentValue === 'function')) {
            throw new Error('blocked');
          }
          return currentValue;
        }
        function setDeep(obj, path, val) {
          if (typeof path === 'string') {
            return setDeep(obj, path.split('.').map(function (p) {
              const n = parseInt(p, 10);
              return n.toString() === p ? n : p;
            }), val);
          }
          const cur = path[0];
          const curVal = getShallowSafely(obj, cur);
          if (path.length === 1) {
            obj[cur] = val;
            return curVal;
          }
          if (curVal === undefined) obj[cur] = {};
          return setDeep(obj[cur], path.slice(1), val);
        }
      `;

      const rStrSafe = await analyze(
        guardedLib + `
        setDeep({}, process.argv[2], process.argv[3]);
        const o = {};
        if (o.polluted) eval(o.polluted);
      `, { platform: 'node', z3: false });
      assertEqual(rStrSafe.taintFlows.length, 0, 'guarded Disj(Number|String) string path must not report prototype pollution');

      const rJsonSafe = await analyze(
        guardedLib + `
        setDeep({}, JSON.parse(process.argv[2]), process.argv[3]);
        const o = {};
        if (o.polluted) eval(o.polluted);
      `, { platform: 'node', z3: false });
      assertEqual(rJsonSafe.taintFlows.length, 0, 'guarded JSON.parse array path with pure String(x) coercion must not report prototype pollution');

      const rToctou = await analyze(
        guardedLib + `
        let n = 0;
        const tricky = { toString() { return n++ < 2 ? 'safe' : process.argv[2]; } };
        setDeep({}, [tricky, 'polluted'], process.argv[3]);
        const o = {};
        if (o.polluted) eval(o.polluted);
      `, { platform: 'node', z3: false });
      assertEqual(rToctou.taintFlows.length, 1, 'stateful toString() TOCTOU bypass must remain flagged');

      const rTamperedString = await analyze(
        `globalThis.String = function () { return 'safe'; };\n` +
        guardedLib + `
        setDeep({}, JSON.parse(process.argv[2]), process.argv[3]);
        const o = {};
        if (o.polluted) eval(o.polluted);
      `, { platform: 'node', z3: false });
      assertEqual(rTamperedString.taintFlows.length, 1, 'tampered globalThis.String must disable pure String(x) peeling');
    },
  },
];

module.exports = { tests };
