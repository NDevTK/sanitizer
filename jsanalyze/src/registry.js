// registry.js — capability-scoped module registry shared by the transfer and
// IR lowering subsystems.
//
// Each submodule registers its exported callbacks under a module name and
// receives a strictly scoped read-only Proxy view restricted to its declared
// dependency keys. Undeclared dependency accesses fail loudly at load time;
// duplicate symbol owners, unknown declared dependencies, undefined entries,
// and unresolved forward references fail in `finalize()`. `finalize()`
// returns a frozen flat symbol table plus the verified inter-submodule
// dependency graph.
//
// Zero external dependencies, strictly iterative, zero catch clauses.

'use strict';

// Compute every strongly connected component that contains a cycle
// (size > 1 or self-loop) over `moduleGraph`. Strictly iterative Tarjan SCC.
function computeModuleCycles(moduleGraph) {
  const nodes = Object.keys(moduleGraph).sort();
  let nextIdx = 0;
  const index = new Map();
  const lowlink = new Map();
  const onStack = new Set();
  const tarjanStack = [];
  const cycles = [];

  for (let ni = 0; ni < nodes.length; ni++) {
    const start = nodes[ni];
    if (index.has(start)) continue;
    const dfs = [{ u: start, edgeIdx: -1 }];
    while (dfs.length > 0) {
      const top = dfs[dfs.length - 1];
      const u = top.u;
      if (top.edgeIdx === -1) {
        index.set(u, nextIdx);
        lowlink.set(u, nextIdx);
        nextIdx++;
        tarjanStack.push(u);
        onStack.add(u);
        top.edgeIdx = 0;
      }
      const nbrs = moduleGraph[u] || [];
      if (top.edgeIdx < nbrs.length) {
        const v = nbrs[top.edgeIdx++];
        if (!index.has(v)) {
          dfs.push({ u: v, edgeIdx: -1 });
        } else if (onStack.has(v)) {
          const vi = index.get(v);
          if (vi < lowlink.get(u)) lowlink.set(u, vi);
        }
        continue;
      }
      dfs.pop();
      if (dfs.length > 0) {
        const p = dfs[dfs.length - 1].u;
        const ul = lowlink.get(u);
        if (ul < lowlink.get(p)) lowlink.set(p, ul);
      }
      if (lowlink.get(u) === index.get(u)) {
        const comp = [];
        while (true) {
          const w = tarjanStack.pop();
          onStack.delete(w);
          comp.push(w);
          if (w === u) break;
        }
        if (comp.length > 1 || (moduleGraph[comp[0]] && moduleGraph[comp[0]].includes(comp[0]))) {
          cycles.push(Object.freeze(comp.sort()));
        }
      }
    }
  }
  cycles.sort((a, b) => (a[0] < b[0] ? -1 : (a[0] > b[0] ? 1 : 0)));
  return Object.freeze(cycles);
}

function normalizeCycleList(list) {
  return list
    .map(c => c.slice().sort().join(','))
    .sort()
    .join(' | ');
}

function createScopedRegistry(registryName) {
  const label = registryName || 'ScopedRegistry';
  const table = Object.create(null);
  const owners = Object.create(null);
  const declaredDeps = Object.create(null);
  const forwardCache = Object.create(null);
  const pendingRefs = new Set();

  function lookup(prop) {
    if (Object.prototype.hasOwnProperty.call(table, prop)) {
      return table[prop];
    }
    if (!Object.prototype.hasOwnProperty.call(forwardCache, prop)) {
      pendingRefs.add(prop);
      forwardCache[prop] = function deferredRegistryCall(...args) {
        return table[prop](...args);
      };
    }
    return forwardCache[prop];
  }

  function scopedView(consumerName, allowedKeys) {
    const allowed = new Set(allowedKeys);
    declaredDeps[consumerName] = Object.freeze(allowedKeys.slice());
    return new Proxy(table, {
      get(target, prop) {
        if (typeof prop === 'symbol') return target[prop];
        if (!allowed.has(prop)) {
          throw new Error(
            label + ': module `' + consumerName +
            '` accessed undeclared dependency `' + String(prop) + '`'
          );
        }
        return lookup(prop);
      },
      has(target, prop) {
        return typeof prop === 'string' && allowed.has(prop);
      },
      ownKeys() {
        return Array.from(allowed);
      },
      getOwnPropertyDescriptor(target, prop) {
        if (typeof prop === 'string' && allowed.has(prop)) {
          return { enumerable: true, configurable: true, value: lookup(prop) };
        }
        return undefined;
      },
    });
  }

  return {
    scopedView,
    register(ownerName, entries) {
      for (const k in entries) {
        if (Object.prototype.hasOwnProperty.call(entries, k)) {
          if (Object.prototype.hasOwnProperty.call(owners, k)) {
            throw new Error(
              label + ': duplicate symbol `' + k +
              '` registered by `' + ownerName + '` (already owned by `' + owners[k] + '`)'
            );
          }
          table[k] = entries[k];
          owners[k] = ownerName;
        }
      }
      return entries;
    },
    finalize(options) {
      for (const k of pendingRefs) {
        if (typeof table[k] !== 'function') {
          throw new Error(label + ': unresolved forward reference `' + k + '`');
        }
      }
      for (const k in table) {
        if (table[k] === undefined) {
          throw new Error(label + ': undefined entry `' + k + '`');
        }
      }
      const moduleGraph = Object.create(null);
      for (const consumer in declaredDeps) {
        const deps = declaredDeps[consumer];
        const targetMods = new Set();
        for (let i = 0; i < deps.length; i++) {
          const owner = owners[deps[i]];
          if (!owner) {
            throw new Error(
              label + ': module `' + consumer +
              '` declared unknown dependency `' + deps[i] + '`'
            );
          }
          if (owner !== consumer) targetMods.add(owner);
        }
        moduleGraph[consumer] = Object.freeze(Array.from(targetMods).sort());
      }
      const frozenGraph = Object.freeze(moduleGraph);
      const cycles = computeModuleCycles(frozenGraph);
      if (options && options.allowCycles === false && cycles.length > 0) {
        throw new Error(
          label + ': unexpected dependency cycle(s): ' +
          cycles.map(c => '[' + c.join(' <-> ') + ']').join(', ')
        );
      }
      if (options && Array.isArray(options.expectedCycles)) {
        const got = normalizeCycleList(cycles);
        const exp = normalizeCycleList(options.expectedCycles);
        if (got !== exp) {
          throw new Error(
            label + ': runtime SCC cycles drifted from audited expectation (expected: ' +
            (exp || 'none') + ', got: ' + (got || 'none') + ')'
          );
        }
      }
      return {
        registry: Object.freeze(table),
        moduleGraph: frozenGraph,
        cycles,
      };
    },
  };
}

module.exports = Object.freeze({
  createScopedRegistry,
  computeModuleCycles,
});
