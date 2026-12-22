# Sanitizer

Whole-program JavaScript & browser DOM static analyzer and safe DOM rewriter: <https://ndevtk.github.io/sanitizer/analyzer>

- **Web Analyzer (`/analyzer`)**: In-browser Monaco IDE backed by `jsanalyze/browser-bundle.js` and vendored Z3 WASM — reports DOM-XSS / prototype-pollution taint flows with synthesized PoCs, minimal Content-Security-Policy (with taint warnings), network endpoint traces, assumption-aware dead code, and safe DOM source-to-source conversions without executing analyzed code.
- **Library (`jsanalyze/`)**: Self-contained zero-dependency core engine (`jsanalyze/core`, including `query.deadCode`, `trace.units`, unified multi-file `ast.*` queries, and opt-in `platform: 'node'` with CommonJS + `nodeTypeDB`) plus the `api.security` namespace (`audit`, `taintReport`, `cspDerive`, `domConvert`, `fetchTrace`, `htmlTemplates`, `pocOracle`). See [`jsanalyze/README.md`](jsanalyze/README.md) and [`jsanalyze/docs/API.md`](jsanalyze/docs/API.md).
