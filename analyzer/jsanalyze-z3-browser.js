// jsanalyze-z3-browser.js
//
// Browser bootstrap for z3-solver. Exposes `JsanalyzeZ3Browser.init`
// and registers it with `Jsanalyze.z3.setZ3Init(...)` (or lets
// `analyzer/jsanalyze-bridge.js` register it once the bundle loads).
//
// This file does three things that z3-solver's browser build
// requires and doesn't do itself:
//
//   1. Shims `window.global = window`. z3-solver's browser build
//      reads `global.initZ3` as a Node-style idiom. Browsers don't
//      define `global`, so we alias it to window. The shim is a
//      no-op if something else on the page has already set it.
//
//   2. Loads `vendor/z3-solver/z3-built.js` as a classic <script>
//      tag. That file is a UMD WASM loader that declares
//      `var initZ3 = (...)();` at top level, which in classic-script
//      context becomes a `window.initZ3` property. ESM import
//      cannot be used here — top-level `var` in an ES module
//      does NOT create a window property.
//
//      z3-built.js in turn fetches z3-built.wasm relative to
//      its own URL via `document.currentScript?.src`. The
//      single canonical vendor copy sits under
//      `jsanalyze/vendor/z3-solver/`, so the wasm file is
//      resolved relative to that directory.
//
//   3. Dynamic-imports the pre-bundled ESM wrapper
//      `vendor/z3-solver/browser.esm.js`. That file was bundled
//      with esbuild at vendor time so its nested CommonJS
//      `require('./high-level')` / `require('./low-level')` calls
//      are resolved into one self-contained module. Its default
//      export is the original browser.js module, which exposes
//      `init` — the high-level entry point that z3-solver's docs
//      tell you to await.
//
//      init() reads `global.initZ3` (now aliased to
//      window.initZ3 via step 1 + 2) and wires it into the
//      low-level loader, returning { Z3, Context, Solver, ... }.
//
// After all three steps, we expose `JsanalyzeZ3Browser.init` and
// register it via `Jsanalyze.z3.setZ3Init(...)` so `src/z3.js` uses
// it cleanly without reading `globalThis`. The function is lazy —
// the bootstrap work only runs when the walker first needs Z3,
// not at page load, so an analyzer session that never hits an
// SMT path avoids the 33 MB wasm download entirely.
//
// This file is idempotent: if called twice, the second call
// returns the same cached promise.

(function () {
  'use strict';

  if (typeof window === 'undefined' || typeof document === 'undefined') {
    // Not in a browser — nothing to do. Node uses
    // require('z3-solver') directly in jsanalyze/src/z3.js's
    // _initZ3.
    return;
  }

  // Capture this script's own URL synchronously at load time so
  // relative vendor URLs resolve against analyzer/jsanalyze-z3-browser.js
  // even when the host page is served at a subpath without a trailing
  // slash (e.g. /sanitizer/analyzer).
  var SCRIPT_URL = (typeof document !== 'undefined' &&
    document.currentScript &&
    document.currentScript.src)
    ? document.currentScript.src
    : null;

  // Where the vendor files live, relative to this script's directory
  // (analyzer/). We point at the single canonical vendor copy under
  // jsanalyze/vendor/z3-solver/ so we're not duplicating the 33 MB wasm.
  var VENDOR_DIR = '../jsanalyze/vendor/z3-solver/';

  // Cached promise for the init function. Cleared on error or
  // watchdog timeout so transient failures can recover on retry.
  var _initPromise = null;

  // Latest fetched Blob of z3-built.js's source. Held in closure state
  // so that if an earlier fetch failed transiently and the watchdog
  // resets Z3, a subsequent retry populates it and the already-installed
  // window.initZ3 wrapper picks up the new Blob.
  var _z3BuiltBlob = null;

  // Baseline per-check wall-clock budget for a single Z3 `async_call`.
  // Dynamically extended via the per-runtime `onSetTimeout(ms)` callback
  // invoked by `src/z3.js` while holding the runtime lock.
  var WATCHDOG_MS = 15000;
  var _activeTimeoutMs = 0;

  function loadClassicScript(src) {
    return new Promise(function (resolve, reject) {
      var s = document.createElement('script');
      s.src = src;
      s.async = false;
      s.onload = function () { resolve(); };
      s.onerror = function () {
        reject(new Error('jsanalyze-z3-browser: failed to load ' + src + ' — is vendor/z3-solver/ populated? See README.'));
      };
      document.head.appendChild(s);
    });
  }

  // Wrap window.initZ3 so every invocation gets a Module object
  // carrying `mainScriptUrlOrBlob` (pointing at a Blob of
  // z3-built.js's source) plus a watchdog around async_call.
  //
  // Why the Blob is required
  // ------------------------
  // browser.esm.js calls `await initZ3()` with no arguments, so
  // without this wrapper Emscripten uses `_scriptName`
  // (document.currentScript.src captured at load time) as the
  // pthread worker's script URL — an http(s) URL.
  //
  // This page is cross-origin isolated, which means it is under
  // COEP. A dedicated worker booted from an http(s) script URL
  // must satisfy that policy through the script's own response
  // headers, and our statically-hosted z3-built.js carries none.
  // The worker is torn down before it runs: it fires a plain
  // `Event` on `onerror` with `message` / `filename` / `lineno` /
  // `error` all undefined, so the pthread looks like it died for
  // no reason and async_call's capability is never resolved (the
  // await hangs until the watchdog below fires).
  //
  // A `blob:` worker inherits the creating document's policies
  // instead of negotiating its own, which is exactly what we
  // want. So we hand emscripten a Blob of z3-built.js's source;
  // it calls `URL.createObjectURL` and boots the pthread from
  // the resulting `blob:` URL. `worker-src 'self' blob:`
  // in the page's CSP covers it.
  //
  // Measured, not assumed: with the Blob suppressed the pthread
  // dies on the first `solver.check()` whether or not the COI
  // service worker intercepts subresource requests, so this is
  // about the worker's own policy negotiation and NOT about the
  // service worker being in the request path.
  //
  // Why the watchdog latches per Emscripten instance & resets
  // ---------------------------------------------------------
  // A timed-out `async_call` cannot be cancelled on its existing
  // Emscripten module: the WASM call is still in flight on that
  // instance's mutex, so any further call into THAT instance
  // would collide with it. We therefore latch `instanceWedged`
  // on the dead module instance, best-effort terminate its
  // pthreads, clear `_initPromise`, and invoke
  // `Jsanalyze.z3.resetZ3Instance()` so the NEXT analysis boots
  // a fresh WASM instance rather than locking out the page.
  //
  // Idempotent via a sentinel flag.
  function installInitZ3Wrapper(z3BuiltBlob) {
    _z3BuiltBlob = z3BuiltBlob || _z3BuiltBlob;
    if (window.__jsanalyzeZ3InitWrapped) return;
    window.__jsanalyzeZ3InitWrapped = true;
    var origInitZ3 = window.initZ3;
    window.initZ3 = function (moduleArg) {
      moduleArg = moduleArg || {};
      var instanceWedged = null;
      if (_z3BuiltBlob && !moduleArg.mainScriptUrlOrBlob) {
        moduleArg.mainScriptUrlOrBlob = _z3BuiltBlob;
      }
      // Surface emscripten's own abort/assertion output — these
      // are the only signals we get when a WASM trap fires, and
      // they go to printErr before the worker onerror does. Low
      // volume; left unconditionally enabled.
      var userPrintErr = moduleArg.printErr;
      var userOnAbort  = moduleArg.onAbort;
      moduleArg.printErr = function () {
        var args = Array.prototype.slice.call(arguments);
        console.error.apply(console, ['[z3]'].concat(args));
        if (typeof userPrintErr === 'function') userPrintErr.apply(this, args);
      };
      moduleArg.onAbort = function (reason) {
        console.error('[z3] abort', reason);
        if (typeof userOnAbort === 'function') userOnAbort.call(this, reason);
      };
      var promise = origInitZ3.call(this, moduleArg);
      // Emscripten's factory assigns `moduleArg.async_call`
      // synchronously before returning the promise (see
      // z3-built.js's `Module.async_call = function (f, ...)`
      // at the top of the factory body). Wrap it now.
      if (typeof moduleArg.async_call === 'function') {
        var origAsyncCall = moduleArg.async_call;
        moduleArg.async_call = function (f) {
          var args = Array.prototype.slice.call(arguments, 1);
          if (instanceWedged) return Promise.reject(instanceWedged);
          var requestedMs = (_activeTimeoutMs > 0) ? _activeTimeoutMs : 0;
          var budgetMs = Math.max(WATCHDOG_MS, requestedMs + 10000);
          return new Promise(function (resolve, reject) {
            var watchdog = setTimeout(function () {
              instanceWedged = new Error(
                'z3 call timed out after ' +
                Math.round(budgetMs / 1000) + 's; resetting Z3 WASM worker for the next run.');
              try {
                if (moduleArg.PThread &&
                    typeof moduleArg.PThread.terminateAllThreads === 'function') {
                  moduleArg.PThread.terminateAllThreads();
                }
              } catch (_) {}
              _initPromise = null;
              if (typeof globalThis !== 'undefined' &&
                  globalThis.Jsanalyze &&
                  globalThis.Jsanalyze.z3 &&
                  typeof globalThis.Jsanalyze.z3.resetZ3Instance === 'function') {
                globalThis.Jsanalyze.z3.resetZ3Instance();
              }
              reject(instanceWedged);
            }, budgetMs);
            var inner;
            try {
              inner = origAsyncCall.apply(moduleArg, [f].concat(args));
            } catch (syncErr) {
              clearTimeout(watchdog);
              reject(syncErr);
              return;
            }
            Promise.resolve(inner).then(
              function (v) { clearTimeout(watchdog); resolve(v); },
              function (e) { clearTimeout(watchdog); reject(e); }
            );
          });
        };
      }
      return promise;
    };
  }

  // Fetch z3-built.js as a Blob so we can hand it to
  // `Module.mainScriptUrlOrBlob`. Returns null on failure
  // (caller falls back to the script-URL path, which will hit
  // the SW-interception issue again — but at least we'll see
  // the fetch-failure reason in the console).
  async function fetchZ3BuiltBlob(z3BuiltUrl) {
    try {
      var resp = await fetch(z3BuiltUrl, { credentials: 'same-origin' });
      if (!resp.ok) {
        console.warn('jsanalyze-z3-browser: fetch z3-built.js failed status=', resp.status);
        return null;
      }
      return await resp.blob();
    } catch (err) {
      console.warn('jsanalyze-z3-browser: fetch z3-built.js threw', err);
      return null;
    }
  }

  async function initZ3Browser() {
    // Step 1: alias `global` to `window`.
    if (typeof window.global === 'undefined') {
      window.global = window;
    }

    // Step 2: load z3-built.js so it populates window.initZ3.
    // Resolve against SCRIPT_URL (when captured synchronously at load
    // time) falling back to document.baseURI, so vendor URLs resolve
    // cleanly even on subpath pages served without a trailing slash.
    var baseUrl = SCRIPT_URL || document.baseURI;
    var z3BuiltUrl = new URL(VENDOR_DIR + 'z3-built.js', baseUrl).href;
    var blobPromise = fetchZ3BuiltBlob(z3BuiltUrl);
    if (typeof window.initZ3 !== 'function') {
      await loadClassicScript(z3BuiltUrl);
      if (typeof window.initZ3 !== 'function') {
        throw new Error('jsanalyze-z3-browser: z3-built.js loaded but window.initZ3 is not a function');
      }
    }
    var z3BuiltBlob = await blobPromise;
    installInitZ3Wrapper(z3BuiltBlob);

    // Step 3: dynamic-import the pre-bundled ESM wrapper.
    //
    // Dynamic import() treats its argument as a *module specifier*,
    // not a URL — which means a bare-looking string like
    // 'vendor/z3-solver/browser.esm.js' is rejected with
    // "Failed to resolve module specifier". We build an absolute
    // URL from SCRIPT_URL || document.baseURI so the path is
    // unambiguous regardless of how the page is served (subpath,
    // dev server, production, etc.).
    var esmUrl = new URL(VENDOR_DIR + 'browser.esm.js', baseUrl).href;
    var mod = await import(esmUrl);
    // The esbuild bundle uses `export default require_browser()`
    // so `mod.default` is the z3-solver browser.js module object.
    // Fall back to direct exports if a future bundle variant
    // re-exports `init` at the top level.
    var browserModule = mod.default || mod;
    if (typeof browserModule.init !== 'function') {
      throw new Error('jsanalyze-z3-browser: browser.esm.js has no init() export');
    }
    return browserModule.init;
  }

  function setActiveTimeout(ms) {
    _activeTimeoutMs = (typeof ms === 'number' && ms > 0) ? Math.floor(ms) : 0;
  }

  // Expose lazy Z3 browser bootstrapper and register it with `Jsanalyze.z3`
  // when already loaded (otherwise `jsanalyze-bridge.js` registers it on boot).
  async function lazyBrowserZ3Init() {
    if (!_initPromise) {
      _initPromise = initZ3Browser().catch(function (err) {
        _initPromise = null;
        throw err;
      });
    }
    var init = await _initPromise;
    try {
      var api = await init();
      return Object.assign({}, api, {
        onSetTimeout: setActiveTimeout,
      });
    } catch (err) {
      _initPromise = null;
      throw err;
    }
  }

  globalThis.JsanalyzeZ3Browser = Object.freeze({
    init: lazyBrowserZ3Init,
    setTimeout: setActiveTimeout,
  });
  if (globalThis.Jsanalyze &&
      globalThis.Jsanalyze.z3 &&
      typeof globalThis.Jsanalyze.z3.setZ3Init === 'function') {
    globalThis.Jsanalyze.z3.setZ3Init(lazyBrowserZ3Init);
  }
})();
