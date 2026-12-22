// csp-derive.test.js — consumers/csp-derive.js regression coverage.

'use strict';

const csp = require('../consumers/csp-derive.js');
const { assert, assertEqual } = require('./run.js');

const tests = [
  {
    name: 'csp: baseline clean bundle gets self for everything',
    fn: async () => {
      const policy = await csp.derive('var x = 1;');
      assert(policy['script-src'].indexOf("'self'") >= 0,
        'script-src has self');
      assert(policy['connect-src'].indexOf("'self'") >= 0);
      assert(policy['img-src'].indexOf("'self'") >= 0);
      assert(policy['style-src'].indexOf("'self'") >= 0);
      assertEqual(policy['report-unsafe-inline'], false);
      assertEqual(policy['report-unsafe-eval'], false);
    },
  },
  {
    name: 'csp: fetch call origin feeds connect-src',
    fn: async () => {
      const policy = await csp.derive(
        'fetch("https://api.example.com/users");');
      assert(policy['connect-src'].indexOf('https://api.example.com') >= 0,
        'api origin in connect-src: ' + JSON.stringify(policy['connect-src']));
    },
  },
  {
    name: 'csp: new WebSocket origin feeds connect-src',
    fn: async () => {
      const policy = await csp.derive(
        'var ws = new WebSocket("wss://live.example.com/feed");');
      assert(policy['connect-src'].some(s => s.indexOf('live.example.com') >= 0),
        'ws origin in connect-src: ' + JSON.stringify(policy['connect-src']));
    },
  },
  {
    name: 'csp: eval flags report-unsafe-eval',
    fn: async () => {
      const policy = await csp.derive('eval("1+1");');
      assertEqual(policy['report-unsafe-eval'], true);
    },
  },
  {
    name: 'csp: Function constructor flags report-unsafe-eval',
    fn: async () => {
      const policy = await csp.derive('var f = new Function("return 1");');
      assertEqual(policy['report-unsafe-eval'], true);
    },
  },
  {
    name: 'csp: setTimeout with string arg flags report-unsafe-eval',
    fn: async () => {
      const policy = await csp.derive('setTimeout("doThing()", 100);');
      assertEqual(policy['report-unsafe-eval'], true);
    },
  },
  {
    name: 'csp: setTimeout with function arg does NOT flag unsafe-eval',
    fn: async () => {
      const policy = await csp.derive(
        'setTimeout(function() { doThing(); }, 100);');
      assertEqual(policy['report-unsafe-eval'], false);
    },
  },
  {
    name: 'csp: innerHTML assignment flags report-unsafe-inline',
    fn: async () => {
      const policy = await csp.derive(
        'document.body.innerHTML = "<p>hi</p>";');
      assertEqual(policy['report-unsafe-inline'], true);
    },
  },
  {
    name: 'csp: originOf parses https URLs',
    fn: () => {
      assertEqual(csp.originOf('https://x.com/a/b'), 'https://x.com');
      assertEqual(csp.originOf('http://x.com:8080/a'), 'http://x.com:8080');
      assertEqual(csp.originOf('wss://live.x.com/feed'), 'wss://live.x.com');
    },
  },
  {
    name: 'csp: originOf handles special schemes',
    fn: () => {
      assertEqual(csp.originOf('data:text/plain,hi'), 'data:');
      assertEqual(csp.originOf('blob:https://x.com/abc'), 'blob:');
    },
  },
  {
    name: 'csp: originOf returns null for relative paths',
    fn: () => {
      assertEqual(csp.originOf('/api/users'), null);
      assertEqual(csp.originOf('users'), null);
    },
  },
  {
    name: 'csp: warns when attacker-controlled input widens script-src to * or data:',
    fn: async () => {
      const pStar = await csp.derive(
        'var s = document.createElement("script"); s.src = location.hash.slice(1); document.head.appendChild(s);'
      );
      assert(pStar['script-src'].includes('*'), 'script-src should include *');
      const wStar = (pStar.warnings || []).find(w => w.code === 'tainted-csp-directive' && w.directive === 'script-src' && w.origin === '*');
      assert(wStar && wStar.labels.includes('url'), 'expected tainted-csp-directive warning for script-src *: ' + JSON.stringify(pStar.warnings));

      const pData = await csp.derive(
        'var s = document.createElement("script"); s.src = "data:text/javascript," + location.hash.slice(1); document.head.appendChild(s);'
      );
      assert(pData['script-src'].includes('data:'), 'script-src should include data:');
      const wData = (pData.warnings || []).find(w => w.code === 'tainted-csp-directive' && w.directive === 'script-src' && w.origin === 'data:');
      assert(wData && wData.labels.includes('url'), 'expected tainted-csp-directive warning for script-src data:: ' + JSON.stringify(pData.warnings));

      const pClean = await csp.derive(
        'var s = document.createElement("script"); s.src = "https://cdn.example.com/a.js"; document.head.appendChild(s);'
      );
      assert(!(pClean.warnings || []).some(w => w.code === 'tainted-csp-directive'), 'clean static script-src must not emit tainted-csp-directive warning');
    },
  },
];

module.exports = { tests };
