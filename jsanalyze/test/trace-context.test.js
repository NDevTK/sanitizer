// trace-context.test.js — behavioral tests for Trace & Profiler context fields:
//   - flow.callStack, flow.phase, flow.trigger, flow.sinkValue
//   - flow.valueAssumptionIds vs flow.reachabilityAssumptionIds
//   - query.taintFlows(trace, { phase })
//   - trace.functions index (including HTML inline filename remapping)
//   - trace.partialInfo (complete vs budget-exceeded vs rejected-assumptions)
//   - trace.stats.computedWriteEvents (opt-in profiler)
//   - trace.toJSON() serialization round-trip

'use strict';

const { assert, assertEqual } = require('./run.js');
const api = require('../src/index.js');

const tests = [
  {
    name: 'trace-context: synchronous nested call populates callStack, phase=sync, sinkValue, and trace.functions',
    fn: async () => {
      const code = [
        'function sinkWrite(payload) {',
        '  document.body.innerHTML = payload;',
        '}',
        'function forward(v) {',
        '  sinkWrite(v);',
        '}',
        'forward(location.hash);',
      ].join('\n');
      const trace = await api.analyze({ 'app.js': code });
      assertEqual(trace.partial, false, 'complete trace expected');
      assertEqual(trace.partialInfo, null, 'complete trace must have partialInfo === null');
      assertEqual(trace.taintFlows.length, 1, 'expected 1 taint flow');

      const flow = trace.taintFlows[0];
      assertEqual(flow.phase, 'sync');
      assertEqual(flow.trigger, null);

      assert(Array.isArray(flow.callStack) && flow.callStack.length >= 3, 'callStack must include top, forward, sinkWrite');
      const names = flow.callStack.map(f => f.name);
      assert(names.includes('forward'), 'callStack must include forward');
      assert(names.includes('sinkWrite'), 'callStack must include sinkWrite');
      assertEqual(flow.callStack[flow.callStack.length - 1].name, 'sinkWrite', 'top of callStack must be sinkWrite');
      assertEqual(flow.callStack[flow.callStack.length - 1].fnId, flow.sink.fnId, 'top frame fnId must match sink.fnId');

      for (const frame of flow.callStack) {
        const fnMeta = trace.functions[frame.fnId];
        assert(fnMeta, 'every callStack fnId must exist in trace.functions: ' + frame.fnId);
        assertEqual(fnMeta.id, frame.fnId);
        assertEqual(fnMeta.file, 'app.js');
      }

      assert(flow.sinkValue && typeof flow.sinkValue === 'object', 'sinkValue summary must be present');
      assertEqual(flow.sinkValue.kind, 'opaque');
      assert(flow.sinkValue.labels.includes('url'), 'sinkValue.labels must contain url');
      assert(flow.sinkValue.variantCount >= 1, 'sinkValue.variantCount >= 1');
      assert(Array.isArray(flow.sinkValue.sanitizedFor), 'sinkValue.sanitizedFor must be an array');
      assert(Array.isArray(flow.sinkValue.typeNames), 'sinkValue.typeNames must be an array');
      for (const k of Object.keys(flow.sinkValue)) {
        assert(!k.startsWith('_'), 'sinkValue must not leak internal key ' + k);
      }

      assertEqual(api.query.taintFlows(trace, { phase: 'sync' }).length, 1);
      assertEqual(api.query.taintFlows(trace, { phase: 'event' }).length, 0);
    },
  },
  {
    name: 'trace-context: event, promise, callback, and entry-point phases populate flow.phase and flow.trigger',
    fn: async () => {
      const code = [
        'window.addEventListener("message", function onMsg(e) {',
        '  document.getElementById("a").innerHTML = e.data;',
        '});',
        'Promise.resolve(location.hash).then(function onThen(v) {',
        '  document.getElementById("b").innerHTML = v;',
        '});',
        'setTimeout(function onTimer() {',
        '  document.getElementById("c").innerHTML = location.search;',
        '}, 10);',
        'window.renderGlobal = function renderGlobal() {',
        '  document.getElementById("d").innerHTML = document.cookie;',
        '};',
      ].join('\n');
      const trace = await api.analyze({ 'phases.js': code });
      assertEqual(trace.taintFlows.length, 4, 'expected 4 taint flows across phases');

      const byPhase = Object.create(null);
      for (const f of trace.taintFlows) byPhase[f.phase] = f;

      assert(byPhase.event, 'expected event phase flow');
      assertEqual(byPhase.event.trigger.kind, 'event');
      assertEqual(byPhase.event.trigger.event, 'message');
      assert(byPhase.event.trigger.registrationSite && byPhase.event.trigger.registrationSite.file === 'phases.js');

      assert(byPhase.promise, 'expected promise phase flow');
      assertEqual(byPhase.promise.trigger.kind, 'promise-fulfill');
      assert(byPhase.promise.trigger.registrationSite && byPhase.promise.trigger.registrationSite.file === 'phases.js');

      assert(byPhase.callback, 'expected callback phase flow');
      assertEqual(byPhase.callback.trigger.kind, 'callback');
      assertEqual(byPhase.callback.trigger.calleeName, 'setTimeout');

      assert(byPhase['entry-point'], 'expected entry-point phase flow');
      assertEqual(byPhase['entry-point'].trigger.kind, 'entry-point');
      assert(byPhase['entry-point'].trigger.name && byPhase['entry-point'].trigger.name.includes('renderGlobal'));

      assertEqual(api.query.taintFlows(trace, { phase: 'event' }).length, 1);
      assertEqual(api.query.taintFlows(trace, { phase: 'promise' }).length, 1);
      assertEqual(api.query.taintFlows(trace, { phase: 'callback' }).length, 1);
      assertEqual(api.query.taintFlows(trace, { phase: 'entry-point' }).length, 1);
    },
  },
  {
    name: 'trace-context: valueAssumptionIds and reachabilityAssumptionIds split value vs branch provenance',
    fn: async () => {
      const code = [
        'const gate = unknownGuard();',
        'if (gate) {',
        '  const v = unknownWrap(location.hash);',
        '  document.body.innerHTML = v;',
        '}',
      ].join('\n');
      const trace = await api.analyze({ 'split.js': code });
      assertEqual(trace.taintFlows.length, 1, 'expected 1 taint flow');
      const flow = trace.taintFlows[0];
      assert(Array.isArray(flow.valueAssumptionIds) && flow.valueAssumptionIds.length > 0, 'valueAssumptionIds should be non-empty');
      assert(Array.isArray(flow.reachabilityAssumptionIds), 'reachabilityAssumptionIds must be an array');

      const byId = new Map(trace.assumptions.map(a => [a.id, a]));
      const valReasons = new Set(flow.valueAssumptionIds.map(id => byId.get(id) && byId.get(id).reason));
      assert(valReasons.has('opaque-call'), 'valueAssumptionIds should contain the opaque-call assumption on v');

      const union = new Set([...flow.valueAssumptionIds, ...flow.reachabilityAssumptionIds]);
      assertEqual(union.size, flow.assumptionIds.length, 'assumptionIds must equal union of value + reachability assumptionIds');
      for (const id of flow.assumptionIds) {
        assert(union.has(id), 'assumptionId ' + id + ' must appear in value or reachability ids');
      }
    },
  },
  {
    name: 'trace-context: HTML inline script remaps flow.callStack, flow.trigger, trace.functions, and partialInfo.budget.loc',
    fn: async () => {
      const html = [
        '<!doctype html>',
        '<html><body><div id="out"></div>',
        '<script>',
        'function paint(s) { document.getElementById("out").innerHTML = s; }',
        'window.addEventListener("message", function handle(e) { paint(e.data); });',
        '</script>',
        '</body></html>',
      ].join('\n');
      const trace = await api.analyze({ 'index.html': html });
      assertEqual(trace.taintFlows.length, 1);
      const flow = trace.taintFlows[0];
      assertEqual(flow.sink.location.file, 'index.html');
      assertEqual(flow.trigger.registrationSite.file, 'index.html');
      for (const fr of flow.callStack) {
        if (fr.location) assertEqual(fr.location.file, 'index.html', 'callStack frame must remap inline file to index.html');
        assertEqual(trace.functions[fr.fnId].file, 'index.html', 'trace.functions must remap inline file to index.html');
      }

      const partialTrace = await api.analyze({ 'index.html': html }, { budget: { worklistSteps: 1 } });
      assertEqual(partialTrace.partial, true);
      assert(partialTrace.partialInfo, 'partialInfo must be populated when budget exceeded');
      assert(partialTrace.partialInfo.reasons.includes('budget-exceeded'));
      assert(partialTrace.partialInfo.budget, 'partialInfo.budget must be populated');
      assertEqual(partialTrace.partialInfo.budget.kind, 'worklist-steps');
      assertEqual(partialTrace.partialInfo.budget.limit, 1);
      assert(partialTrace.partialInfo.budget.observed >= 1);
      if (partialTrace.partialInfo.budget.loc && partialTrace.partialInfo.budget.loc.file !== '<budget>') {
        assertEqual(partialTrace.partialInfo.budget.loc.file, 'index.html', 'budget.loc must remap inline script filename');
      }
    },
  },
  {
    name: 'trace-context: partialInfo reports rejected-assumptions when options.accept rejects a raised assumption',
    fn: async () => {
      const code = 'document.body.innerHTML = unknownHelper(location.hash);';
      const trace = await api.analyze({ 'strict.js': code }, { accept: [] });
      assertEqual(trace.partial, true);
      assert(trace.partialInfo, 'partialInfo must be populated on rejected assumptions');
      assert(trace.partialInfo.reasons.includes('rejected-assumptions'));
      assertEqual(trace.partialInfo.budget, null);
      assert(trace.partialInfo.rejectedCount > 0);
      assertEqual(trace.partialInfo.warningCount, 0);
    },
  },
  {
    name: 'trace-context: profiler records computedWriteEvents for computedWrite and untrackedWrite and serializes via toJSON',
    fn: async () => {
      const code = [
        'const bag = {};',
        'const dynKey = String(unknownKey());',
        'bag[dynKey] = location.hash;',
        'const ext = unknownObj();',
        'ext[dynKey] = location.search;',
        'document.body.innerHTML = bag.x;',
      ].join('\n');
      const unprofiled = await api.analyze({ 'cw.js': code });
      assertEqual(unprofiled.stats, null, 'stats must be null when profile is omitted');

      const trace = await api.analyze({ 'cw.js': code }, { profile: true });
      assert(trace.stats && Array.isArray(trace.stats.computedWriteEvents), 'stats.computedWriteEvents must be an array');
      const cw = trace.stats.computedWriteEvents.find(e => e.kind === 'computedWrite' && e.tainted);
      const uw = trace.stats.computedWriteEvents.find(e => e.kind === 'untrackedWrite' && e.tainted);
      assert(cw, 'expected tainted computedWrite event on bag[dynKey]');
      assertEqual(cw.file, 'cw.js');
      assert(cw.wildcardKey === true, 'expected wildcardKey on unknown dynamic key');
      assert(uw, 'expected tainted untrackedWrite event on ext[dynKey]');
      assertEqual(uw.file, 'cw.js');

      const roundTrip = JSON.parse(JSON.stringify(trace));
      assert(roundTrip.functions && Object.keys(roundTrip.functions).length > 0, 'toJSON preserves trace.functions');
      assertEqual(roundTrip.partialInfo, null, 'toJSON preserves partialInfo');
      assert(Array.isArray(roundTrip.stats.computedWriteEvents) && roundTrip.stats.computedWriteEvents.length >= 2, 'toJSON preserves computedWriteEvents');
      assert(roundTrip.taintFlows.length >= 1, 'toJSON preserves taintFlows');
      assert(Array.isArray(roundTrip.taintFlows[0].callStack), 'toJSON preserves flow.callStack');
      assertEqual(roundTrip.taintFlows[0].phase, 'sync');
      assert(roundTrip.taintFlows[0].sinkValue && Array.isArray(roundTrip.taintFlows[0].sinkValue.labels));
      assert(Array.isArray(roundTrip.taintFlows[0].valueAssumptionIds));
      assert(Array.isArray(roundTrip.taintFlows[0].reachabilityAssumptionIds));
    },
  },
];

module.exports = { tests };
