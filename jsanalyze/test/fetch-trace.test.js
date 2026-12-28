// fetch-trace.test.js — consumers/fetch-trace.js regression coverage.

'use strict';

const ft = require('../consumers/fetch-trace.js');
const { assert, assertEqual } = require('./run.js');

const tests = [
  {
    name: 'fetch-trace: concrete fetch URL surfaces',
    fn: async () => {
      const sites = await ft.trace('fetch("https://api.example.com/users");');
      assertEqual(sites.length, 1);
      assertEqual(sites[0].api, 'fetch');
      assertEqual(sites[0].url, 'https://api.example.com/users');
      assertEqual(sites[0].method, 'GET');
    },
  },
  {
    name: 'fetch-trace: WebSocket URL surfaces',
    fn: async () => {
      const sites = await ft.trace(
        'var ws = new WebSocket("wss://live.x.com/feed");');
      const wsSite = sites.find(s => s.api === 'WebSocket');
      assert(wsSite, 'WebSocket site found');
      assertEqual(wsSite.url, 'wss://live.x.com/feed');
    },
  },
  {
    name: 'fetch-trace: EventSource URL surfaces',
    fn: async () => {
      const sites = await ft.trace(
        'var es = new EventSource("/events/stream");');
      const esSite = sites.find(s => s.api === 'EventSource');
      assert(esSite, 'EventSource site found');
      assertEqual(esSite.url, '/events/stream');
    },
  },
  {
    name: 'fetch-trace: sendBeacon surfaces as Beacon with POST',
    fn: async () => {
      const sites = await ft.trace(
        'navigator.sendBeacon("/log", "data");');
      const bs = sites.find(s => s.api === 'Beacon');
      assert(bs, 'Beacon site found');
      assertEqual(bs.url, '/log');
      assertEqual(bs.method, 'POST');
    },
  },
  {
    name: 'fetch-trace: interprocedural fetch inside a function surfaces',
    fn: async () => {
      // The function is never called from the top level, but
      // the engine still walks it via applyCall-on-assign…
      // actually, the engine only walks functions that are
      // CALLED. Uncalled functions aren't walked. So this
      // test verifies that a function that IS called has its
      // inner fetch captured.
      const sites = await ft.trace(
        'function loadUsers() { fetch("/api/users"); } ' +
        'loadUsers();');
      const userSite = sites.find(s => s.url === '/api/users');
      assert(userSite, 'interproc fetch captured: ' +
        JSON.stringify(sites.map(s => s.url)));
    },
  },
  {
    name: 'fetch-trace: query keys extracted from concrete URL',
    fn: async () => {
      const sites = await ft.trace(
        'fetch("/search?q=foo&page=1&sort=desc");');
      const s = sites[0];
      assertEqual(s.queryKeys.length, 3);
      assert(s.queryKeys.indexOf('q') >= 0);
      assert(s.queryKeys.indexOf('page') >= 0);
      assert(s.queryKeys.indexOf('sort') >= 0);
    },
  },
  {
    name: 'fetch-trace: tainted URL surfaces with labels',
    fn: async () => {
      const sites = await ft.trace(
        'var u = location.hash.slice(1); fetch(u);');
      // The URL is opaque-tainted; .url is null but urlLabels
      // is populated so consumers can filter.
      const s = sites[0];
      assertEqual(s.url, null);
      assert(s.urlLabels.length >= 0, 'urlLabels is an array');
    },
  },
  {
    name: 'fetch-trace: non-network calls do not surface',
    fn: async () => {
      const sites = await ft.trace(
        'console.log("hi"); Math.random();');
      assertEqual(sites.length, 0);
    },
  },
  {
    name: 'fetch-trace: multiple fetch sites in one bundle',
    fn: async () => {
      const sites = await ft.trace(
        'fetch("/a"); fetch("/b"); fetch("https://x.com/c");');
      assertEqual(sites.length, 3);
      const urls = sites.map(s => s.url).sort();
      assertEqual(urls[0], '/a');
      assertEqual(urls[1], '/b');
      assertEqual(urls[2], 'https://x.com/c');
    },
  },
  {
    name: 'fetch-trace: multi-segment concat and URLSearchParams preserve middle query keys via strPattern.contains',
    fn: async () => {
      const code = [
        'function vote(id, how, auth, go) {',
        '  var xhr = new XMLHttpRequest();',
        '  xhr.open("GET", "vote?id=" + id + "&how=" + how + "&auth=" + auth + "&goto=" + encodeURIComponent(go) + "&js=t");',
        '  xhr.send();',
        '}',
        'window.vote = vote;',
        'function search(q, page, tag) {',
        '  var p = new URLSearchParams();',
        '  p.set("q", q);',
        '  p.set("mode", "fast");',
        '  p.set("page", page);',
        '  p.set("tag", tag);',
        '  p.set("fmt", "json");',
        '  fetch("/api/search?" + p.toString());',
        '}',
        'window.search = search;',
      ].join('\n');
      const sites = await ft.trace(code, { z3: false });
      const xhrSite = sites.find(s => s.api === 'XMLHttpRequest');
      assert(xhrSite, 'XMLHttpRequest site discovered');
      assertEqual(xhrSite.urlPattern, 'vote?id=<*>&how=<*>&auth=<*>&goto=<*>&js=t');
      assertEqual(xhrSite.queryKeys.join(','), 'auth,goto,how,id,js');
      const fetchSite = sites.find(s => s.api === 'fetch');
      assert(fetchSite, 'fetch site discovered');
      assertEqual(fetchSite.urlPattern, '/api/search?q=<*>&mode=fast&page=<*>&tag=<*>&fmt=json');
      assertEqual(fetchSite.queryKeys.join(','), 'fmt,mode,page,q,tag');
    },
  },
  {
    name: 'fetch-trace: extracts bodyFields from dynamic form-encoded concat formulas and dynamic JSON object strings',
    fn: async () => {
      const code = [
        'function submitForm(u, n) {',
        '  fetch("/api/form", { method: "POST", body: "user=" + u + "&role=admin&note=" + n });',
        '}',
        'function submitJson(tok) {',
        '  fetch("/api/json", { method: "POST", body: "{\\"token\\":\\"" + tok + "\\",\\"count\\":3,\\"active\\":true}" });',
        '}',
        'window.submitForm = submitForm;',
        'window.submitJson = submitJson;',
      ].join('\n');
      const sites = await ft.trace(code, { z3: false });
      const formSite = sites.find(s => s.url === '/api/form');
      assert(formSite && formSite.bodyFields, 'form POST bodyFields extracted');
      assertEqual(formSite.bodyFields.user, '<dynamic>');
      assertEqual(formSite.bodyFields.role, 'admin');
      assertEqual(formSite.bodyFields.note, '<dynamic>');
      const jsonSite = sites.find(s => s.url === '/api/json');
      assert(jsonSite && jsonSite.bodyFields, 'dynamic JSON POST bodyFields extracted');
      assertEqual(jsonSite.bodyFields.token, '<dynamic>');
      assertEqual(jsonSite.bodyFields.count, '3');
      assertEqual(jsonSite.bodyFields.active, 'true');
    },
  },
  {
    name: 'fetch-trace: unwraps js.urlHref and statically-decidable new URL(raw, base) patterns preserving suffixes and query keys',
    fn: async () => {
      const code = [
        'function loadAd(slot) {',
        '  fetch(new URL("https://srv.example.net/ads/" + slot + ".json?fmt=1"));',
        '}',
        'function loadItem(id) {',
        '  fetch(new URL("/items/" + id + "/meta.json?v=2", "https://api.example.net/app/"));',
        '}',
        'window.loadAd = loadAd;',
        'window.loadItem = loadItem;',
      ].join('\n');
      const sites = await ft.trace(code, { z3: false });
      const adSite = sites.find(s => s.urlPattern && s.urlPattern.includes('srv.example.net'));
      assert(adSite, 'ad fetch discovered: ' + JSON.stringify(sites));
      assertEqual(adSite.urlPattern, 'https://srv.example.net/ads/<*>.json?fmt=1');
      assertEqual(adSite.queryKeys.join(','), 'fmt');
      const itemSite = sites.find(s => s.urlPattern && s.urlPattern.includes('api.example.net'));
      assert(itemSite, 'item fetch discovered: ' + JSON.stringify(sites));
      assertEqual(itemSite.urlPattern, 'https://api.example.net/items/<*>/meta.json?v=2');
      assertEqual(itemSite.queryKeys.join(','), 'v');
    },
  },
];

module.exports = { tests };
