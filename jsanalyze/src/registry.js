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
    finalize() {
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
      return {
        registry: Object.freeze(table),
        moduleGraph: Object.freeze(moduleGraph),
      };
    },
  };
}

module.exports = Object.freeze({
  createScopedRegistry,
});
