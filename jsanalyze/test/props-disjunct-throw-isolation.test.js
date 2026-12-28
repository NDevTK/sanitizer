// props-disjunct-throw-isolation.test.js — focused behavioral tests for
// per-variant definite-throw isolation across DISJUNCT receivers and keys in
// transfer/props (GetIndex, GetProp, SetProp, SetIndex, DeleteProp, DeleteIndex).
//
// Invariant: for any disjunctive property/index operation, a variant that
// definitely throws (all-nullish OneOf([null, undefined]), revoked Proxy,
// throwing getter/setter/trap) must NEVER poison ctx.step.instrThrew or
// state.throws.definite when at least one sibling variant succeeds; conversely,
// when EVERY variant definitely throws, the instruction must still definitely
// throw and kill the normal continuation.

'use strict';

const api = require('../src/index.js');
const { assert } = require('./run.js');

const tests = [
  {
    name: 'GetIndex on disjunct containing OneOf([null, undefined]) and array keeps normal continuation',
    async fn() {
      const code = `
        const sel = location.search;
        let x;
        if (sel === 'a') x = null;
        else if (sel === 'b') x = undefined;
        else x = ['{{', '}}'];
        const tag = x[1];
        document.body.innerHTML = location.hash + tag;
      `;
      const t = await api.analyze(code, { platform: 'browser' });
      assert(t.taintFlows.length >= 1,
        'GetIndex with OneOf([null, undefined]) | Array must not kill normal continuation');

      // Negative control: purely all-nullish OneOf([null, undefined]) must definitely throw
      const pureNullCode = `
        const x = location.search === 'a' ? null : undefined;
        const tag = x[1];
        document.body.innerHTML = location.hash + tag;
      `;
      const tNull = await api.analyze(pureNullCode, { platform: 'browser' });
      assert(tNull.taintFlows.length === 0,
        'GetIndex on purely null|undefined receiver must definitely throw and block unreachable sink');
    },
  },
  {
    name: 'GetIndex on disjunct with revoked Proxy and normal array preserves normal path',
    async fn() {
      const code = `
        const rp = Proxy.revocable(['a', 'b'], {});
        rp.revoke();
        const x = location.search === 'r' ? rp.proxy : ['ok0', 'ok1'];
        const v = x[1];
        document.body.innerHTML = location.hash + v;
      `;
      const t = await api.analyze(code, { platform: 'browser' });
      assert(t.taintFlows.length >= 1,
        'GetIndex on revoked Proxy | Array must keep normal continuation');

      const pureRevoked = `
        const rp = Proxy.revocable(['a', 'b'], {});
        rp.revoke();
        const v = rp.proxy[1];
        document.body.innerHTML = location.hash + v;
      `;
      const tRev = await api.analyze(pureRevoked, { platform: 'browser' });
      assert(tRev.taintFlows.length === 0,
        'GetIndex on purely revoked Proxy must definitely throw');
    },
  },
  {
    name: 'GetIndex on disjunct key with throwing getter and normal field keeps normal path',
    async fn() {
      const code = `
        const o = {
          get bad() { throw new Error('boom'); },
          ok: location.hash,
        };
        const k = location.search === '1' ? 'bad' : 'ok';
        const v = o[k];
        document.body.innerHTML = v;
      `;
      const t = await api.analyze(code, { platform: 'browser' });
      assert(t.taintFlows.length >= 1,
        'GetIndex with throwing-getter key | normal key must preserve normal path');
    },
  },
  {
    name: 'GetProp on disjunct receiver with throwing getter and normal object preserves normal path',
    async fn() {
      const code = `
        const bad = { get x() { throw new Error('boom'); } };
        const good = { x: location.hash };
        const o = location.search === '1' ? bad : good;
        const v = o.x;
        document.body.innerHTML = v;
      `;
      const t = await api.analyze(code, { platform: 'browser' });
      assert(t.taintFlows.length >= 1,
        'GetProp on throwing-getter obj | plain obj must preserve normal path');

      const pureThrow = `
        const bad = { get x() { throw new Error('boom'); } };
        const v = bad.x;
        document.body.innerHTML = location.hash + v;
      `;
      const tBad = await api.analyze(pureThrow, { platform: 'browser' });
      assert(tBad.taintFlows.length === 0,
        'GetProp on purely throwing getter must definitely throw');
    },
  },
  {
    name: 'SetProp on disjunct receiver with throwing setter or revoked Proxy preserves normal write',
    async fn() {
      const code = `
        const bad = { set x(v) { throw new Error('boom'); } };
        const good = {};
        const o = location.search === '1' ? bad : good;
        o.x = location.hash;
        document.body.innerHTML = good.x;
      `;
      const t = await api.analyze(code, { platform: 'browser' });
      assert(t.taintFlows.length >= 1,
        'SetProp on throwing-setter obj | plain obj must preserve write to plain obj');

      const revCode = `
        const rp = Proxy.revocable({}, {});
        rp.revoke();
        const good = {};
        const o = location.search === '1' ? rp.proxy : good;
        o.x = location.hash;
        document.body.innerHTML = good.x;
      `;
      const tRev = await api.analyze(revCode, { platform: 'browser' });
      assert(tRev.taintFlows.length >= 1,
        'SetProp on revoked Proxy | plain obj must preserve write to plain obj');
    },
  },
  {
    name: 'DeleteProp and DeleteIndex on disjunct with revoked Proxy keep normal continuation',
    async fn() {
      const code = `
        const rp = Proxy.revocable({ a: 1 }, {});
        rp.revoke();
        const good = { a: 1 };
        const o = location.search === '1' ? rp.proxy : good;
        delete o.a;
        const k = location.search;
        delete o[k];
        document.body.innerHTML = location.hash;
      `;
      const t = await api.analyze(code, { platform: 'browser' });
      assert(t.taintFlows.length >= 1,
        'DeleteProp/DeleteIndex on revoked Proxy | plain obj must preserve normal continuation');
    },
  },
  {
    name: 'copyProps from JSON.parse dynamic options into defaults reaches Function sink across env.tags[1]',
    async fn() {
      const code = `
        const defaults = { varName: 'it', tags: ['{{', '}}'], autoEscape: true, defaultFilter: false };
        function copyProps(toObj, fromObj) {
          for (var key in fromObj) {
            if (Object.prototype.hasOwnProperty.call(fromObj, key)) {
              toObj[key] = fromObj[key];
            }
          }
          return toObj;
        }
        const opts = JSON.parse(process.argv[2]);
        if (opts && typeof opts === 'object') {
          const env = {};
          copyProps(env, defaults);
          copyProps(env, opts);
          const closeTag = String(env.tags[1]);
          const fn = new Function(env.varName, 'return ' + JSON.stringify(closeTag));
          fn();
        }
      `;
      const t = await api.analyze(code, { platform: 'node' });
      assert(t.taintFlows.length >= 1,
        'JSON.parse options merged via copyProps must not abort on env.tags[1] before reaching Function sink');
    },
  },
];

module.exports = { tests };
