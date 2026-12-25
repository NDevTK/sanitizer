// architecture-boundary.test.js — D11.1 engine/consumer boundary invariants,
// TypeDB-driven name-matching false-positive guards, pure-Trace consumer
// contracts, and engine-level Layer 5 custom `js.*` refutation tests.

'use strict';

const fs = require('fs');
const path = require('path');
const api = require('../src/index.js');
const { analyze } = api;
const taintReport = require('../consumers/taint-report.js');
const fetchTrace = require('../consumers/fetch-trace.js');
const csp = require('../consumers/csp-derive.js');
const domConvert = require('../consumers/dom-convert.js');
const { assert, assertEqual } = require('./run.js');

const CONSUMERS_DIR = path.join(__dirname, '..', 'consumers');

const tests = [
  {
    name: 'boundary: public entry point exposes clean engine namespaces',
    fn() {
      assertEqual(typeof api.analyze, 'function');
      assertEqual(typeof api.createAnalyzer, 'function');
      assertEqual(typeof api.createZ3Solver, 'function');
      assertEqual(typeof api.extendTypeDB, 'function');
      assertEqual(typeof api.createTypeDB, 'function');
      assertEqual(typeof api.parse, 'function');
      assert(api.ast && typeof api.ast.traverse === 'function' && typeof api.ast.analyzeScopes === 'function');
      assert(api.query && typeof api.query === 'object');
      assert(api.query.value && typeof api.query.value === 'object');
      assertEqual(api.value, undefined, 'api.value legacy alias must be removed (use api.query.value)');
      assertEqual(typeof api.query.value.variants, 'function');
      assertEqual(typeof api.query.value.match, 'function');
      assertEqual(typeof api.query.value.projectValue, 'function');
      assert(api.smt && typeof api.smt.parseSmtExpr === 'function');
      assert(api.smt && typeof api.smt.serializeSmtAst === 'function');
      assert(api.smt && typeof api.smt.rewriteSmtAst === 'function');
      assert(api.smt && typeof api.smt.extractStaticPrefix === 'function');
      assert(api.smt && typeof api.smt.extractConcatPattern === 'function');
      assert(api.smt && typeof api.smt.evalSmtString === 'function');
      assertEqual(typeof api.smt.buildUrlOpAxioms, 'function');
      assertEqual(typeof api.smt.buildBrowserSourceInvariants, 'function');
      assertEqual(typeof api.smt.addSplitDelimiterGuards, 'function');
      assertEqual(typeof api.smt.addRegexCaptureGuards, 'function');
      assertEqual(typeof api.smt.addVirtualSourceGuards, 'function');
      assertEqual(typeof api.smt.buildChildToParentMap, 'function');
      assertEqual(typeof api.smt.walkSymbolAncestry, 'function');
      assertEqual(typeof api.smt.materializeNestedTree, 'function');
      assertEqual(api.smt._internals, undefined, 'api.smt must not expose private _internals');
      assert(Object.isFrozen(api.smt), 'api.smt must be frozen');
      assert(api.z3 && typeof api.z3.checkPathSat === 'function');
      assert(api.z3 && typeof api.z3.getModelWithStatus === 'function');
      assert(api.z3 && typeof api.z3.solveWitness === 'function');
      assertEqual(typeof api.z3.createZ3Solver, 'function');
      assertEqual(typeof api.z3.isSolverInterface, 'function');
      assertEqual(typeof api.z3.setZ3Init, 'function');
      assertEqual(api.z3.resolveVirtualDecoderRoots, undefined, 'resolveVirtualDecoderRoots must be folded into solveWitness');
      assertEqual(api.z3.buildUrlOpAxioms, undefined, 'pure smt-guards helpers must live only on api.smt, not api.z3');
      assertEqual(api.z3._internals, undefined, 'api.z3 must not expose private _internals');
      assertEqual(api.z3._initZ3, undefined, 'api.z3 must not expose private _initZ3');
      assert(Object.isFrozen(api.z3), 'api.z3 must be frozen');
      assertEqual(typeof api.query.serializeTrace, 'function', 'api.query.serializeTrace must be exported');
      assertEqual(typeof api.query.domMutations, 'function', 'api.query.domMutations must be exported');
      assert(api.html && typeof api.html.tokenize === 'function');
      assert(Object.isFrozen(api.html), 'api.html must be frozen');
      assert(api.external && typeof api.external.createExternalLoader === 'function' &&
        typeof api.external.resolveExternalUrl === 'function');
      assert(Object.isFrozen(api.external), 'api.external must be frozen');
      assert(api.defaultTypeDB && typeof api.defaultTypeDB === 'object');
      assert(Object.isFrozen(api.defaultTypeDB), 'defaultTypeDB must be deep-frozen');
      assert(api.nodeTypeDB && typeof api.nodeTypeDB === 'object');
      assert(Object.isFrozen(api.nodeTypeDB), 'nodeTypeDB must be deep-frozen');
      assertEqual(typeof api.resetCache, 'function');
      assertEqual(typeof api.AssumptionTracker, 'function');
      assert(api.REASONS && typeof api.REASONS === 'object');
      assert(api.DEFAULT_ACCEPT instanceof Set);
      assert(Object.isFrozen(api), 'api module exports must be frozen');
      assert(Object.isFrozen(api.ast), 'api.ast must be frozen');
      assert(Object.isFrozen(api.query), 'api.query must be frozen');
      assert(Object.isFrozen(api.query.value), 'api.query.value must be frozen');
      assert(Object.isFrozen(api.DEFAULT_ACCEPT), 'api.DEFAULT_ACCEPT must be frozen');

      // Zero private underscore-prefixed exports on any public namespace,
      // factory handle, or consumer module.
      const leaked = [];
      const checkPublicSurface = (root, label) => {
        const seen = new WeakSet();
        const stack = [[root, label, 0]];
        while (stack.length > 0) {
          const [obj, prefix, depth] = stack.pop();
          if (!obj || typeof obj !== 'object' || depth > 3 || seen.has(obj)) continue;
          seen.add(obj);
          for (const k of Object.keys(obj)) {
            if (k.startsWith('_')) leaked.push(prefix + '.' + k);
            const v = obj[k];
            if (v && typeof v === 'object' && !Array.isArray(v) && !(v instanceof Set) && !(v instanceof Map) && k !== 'defaultTypeDB' && k !== 'nodeTypeDB') {
              stack.push([v, prefix + '.' + k, depth + 1]);
            }
          }
        }
      };
      checkPublicSurface(api, 'api');
      const tmpSolver = api.createZ3Solver();
      checkPublicSurface(tmpSolver, 'createZ3Solver()');
      tmpSolver.release();
      const tmpSharedAnalyzer = api.createAnalyzer({ z3: false, isolatedSolver: false });
      checkPublicSurface(tmpSharedAnalyzer, 'createAnalyzer({isolatedSolver:false})');
      const tmpIsoAnalyzer = api.createAnalyzer({ z3: false, isolatedSolver: true });
      checkPublicSurface(tmpIsoAnalyzer, 'createAnalyzer({isolatedSolver:true})');
      tmpIsoAnalyzer.release();
      checkPublicSurface(taintReport, 'security.taintReport');
      checkPublicSurface(fetchTrace, 'security.fetchTrace');
      checkPublicSurface(csp, 'security.cspDerive');
      checkPublicSurface(domConvert, 'security.domConvert');
      const rootEntry = require('..');
      checkPublicSurface(rootEntry.security, 'root.security');
      assertEqual(leaked.length, 0, 'public surfaces must not leak underscore-prefixed internals: ' + leaked.join(', '));
    },
  },
  {
    name: 'boundary: root package entry, exports map, zero dependency cycles, zero unenforced TS, and consumer-free src/',
    async fn() {
      const rootPkg = require('..');
      assertEqual(rootPkg.analyze, api.analyze, 'require("./jsanalyze") must re-export src/index.js');
      assertEqual(typeof rootPkg.query.effects, 'function', 'query.effects() must be exported');
      assert(Object.isFrozen(rootPkg), 'root package entry must be frozen');
      assert(rootPkg.security && Object.isFrozen(rootPkg.security), 'rootPkg.security must be frozen');
      assertEqual(rootPkg.consumers, undefined, 'legacy rootPkg.consumers must not be exported');
      assertEqual(rootPkg.analysis, undefined, 'consumers unified under rootPkg.security');
      assertEqual(api.security, undefined, 'core src/index.js must remain consumer-free (no api.security)');
      assertEqual(typeof api.query.deadCode, 'function', 'api.query.deadCode must be exported');
      assert(Array.isArray(api.query.DEAD_CODE_BLOCKING_REASONS) && Object.isFrozen(api.query.DEAD_CODE_BLOCKING_REASONS),
        'api.query.DEAD_CODE_BLOCKING_REASONS must be a frozen array');
      assertEqual(typeof rootPkg.security.audit, 'function', 'rootPkg.security.audit must be exported');
      assertEqual(typeof rootPkg.security.taintReport.analyze, 'function');
      assertEqual(rootPkg.security.taintReport.analyzeDeadCode, undefined, 'dead-code lives in core query.deadCode');
      assertEqual(rootPkg.security.taintReport.deadCodeFromTrace, undefined, 'dead-code lives in core query.deadCode');
      assertEqual(typeof rootPkg.security.cspDerive.derive, 'function');
      assertEqual(typeof rootPkg.security.cspDerive.fromTrace, 'function');
      assertEqual(typeof rootPkg.security.domConvert.convertProject, 'function');
      assertEqual(typeof rootPkg.security.fetchTrace.trace, 'function');
      assertEqual(typeof rootPkg.security.fetchTrace.fromTrace, 'function');
      assertEqual(typeof rootPkg.security.htmlTemplates.extractTemplate, 'function');
      assertEqual(typeof rootPkg.security.pocOracle.payloadCanOccur, 'function');

      const pkgRoot = path.join(__dirname, '..');
      const pkgJson = JSON.parse(fs.readFileSync(path.join(pkgRoot, 'package.json'), 'utf8'));
      assertEqual(pkgJson.types, undefined, 'zero-dependency pure-JS package must not ship unenforced "types"');
      assert(pkgJson.exports && pkgJson.exports['.'], 'package.json must declare formal exports map');
      for (const [subKey, target] of Object.entries(pkgJson.exports)) {
        assertEqual(typeof target, 'string',
          'package.json exports["' + subKey + '"] must be a direct JS/JSON path string');
        assert(fs.existsSync(path.join(pkgRoot, target)),
          'missing exported module file: ' + target);
      }
      assertEqual(pkgJson.exports['./core'], './src/index.js', 'package.json must export ./core');
      assertEqual(pkgJson.exports['./security'], './security.js', 'package.json must export ./security');
      for (const sub of ['taint-report', 'csp-derive', 'dom-convert', 'fetch-trace', 'html-templates', 'poc-oracle']) {
        assertEqual(pkgJson.exports['./security/' + sub], './consumers/' + sub + '.js',
          'package.json must export ./security/' + sub);
      }

      // Enforce zero unenforced TypeScript declarations or config files outside vendor/.
      const tsFiles = [];
      const scanNoTs = (dir) => {
        const st = [dir];
        while (st.length > 0) {
          const d = st.pop();
          for (const e of fs.readdirSync(d, { withFileTypes: true })) {
            const p = path.join(d, e.name);
            if (e.isDirectory()) {
              if (p === path.join(pkgRoot, 'vendor') || e.name === 'node_modules') continue;
              st.push(p);
            } else if (/\.d\.ts$|\.ts$|^tsconfig.*\.json$|^jsconfig.*\.json$/.test(e.name)) {
              tsFiles.push(path.relative(pkgRoot, p));
            }
          }
        }
      };
      scanNoTs(pkgRoot);
      assertEqual(tsFiles.length, 0,
        'unenforced TypeScript / jsconfig files must not exist outside vendor/: ' + JSON.stringify(tsFiles));

      const tdbSrc = fs.readFileSync(path.join(pkgRoot, 'src', 'default-typedb.js'), 'utf8');
      assert(!/^\s*(?:network|csp|domConvert):\s*\{/m.test(tdbSrc),
        'default-typedb.js must use consumer-agnostic semantic `effect:` descriptors');

      const srcRoot = path.join(pkgRoot, 'src');
      assert(!fs.existsSync(path.join(srcRoot, 'html.js')), 'empty barrel src/html.js must not exist');
      assert(fs.existsSync(path.join(srcRoot, 'immutable.js')), 'expected modular src/immutable.js');
      assert(fs.existsSync(path.join(srcRoot, 'registry.js')), 'expected modular src/registry.js');
      assert(fs.existsSync(path.join(srcRoot, 'value-view.js')), 'expected modular src/value-view.js');
      assert(fs.existsSync(path.join(srcRoot, 'ast-scope.js')), 'expected modular src/ast-scope.js');
      assert(fs.existsSync(path.join(srcRoot, 'smt-guards.js')), 'expected modular src/smt-guards.js');
      for (const sub of ['entities.js', 'tokenizer.js', 'tree-builder.js', 'serialize.js']) {
        assert(fs.existsSync(path.join(srcRoot, 'html', sub)),
          'expected modular src/html/' + sub);
      }
      for (const sub of ['prepare.js', 'context.js', 'schedule.js', 'finalize.js']) {
        assert(fs.existsSync(path.join(srcRoot, 'pipeline', sub)),
          'expected modular src/pipeline/' + sub);
      }
      for (const sub of ['kinds.js', 'positional-facts.js', 'hamt.js', 'product.js', 'value-core.js', 'value-order.js', 'value.js', 'value-refine.js', 'heap.js', 'dyn-idx.js', 'state.js', 'state-merge.js']) {
        assert(fs.existsSync(path.join(srcRoot, 'domain', sub)),
          'expected modular src/domain/' + sub);
      }
      for (const sub of ['liveness.js', 'refine.js', 'variants.js', 'cfg-analysis.js', 'exit-summary.js', 'loop-exit-narrow.js']) {
        assert(fs.existsSync(path.join(srcRoot, 'worklist', sub)),
          'expected modular src/worklist/' + sub);
      }
      for (const sub of ['ops.js', 'scope.js', 'control-flow.js', 'classes-modules.js', 'expr.js']) {
        assert(fs.existsSync(path.join(srcRoot, 'ir', sub)),
          'expected modular src/ir/' + sub);
      }
      const transferDir = path.join(srcRoot, 'transfer');
      for (const sub of ['primitives.js', 'cells.js', 'effects.js', 'frame-env.js', 'eval-ops.js', 'typedb-calls.js', 'props.js', 'interproc.js', 'alloc.js', 'cast.js', 'operators.js', 'selectors.js', 'sinks.js', 'builtins.js', 'construct-es.js', 'construct-web.js', 'construct.js']) {
        assert(fs.existsSync(path.join(transferDir, sub)),
          'expected modular src/transfer/' + sub);
      }
      const builtinsDir = path.join(transferDir, 'builtins');
      for (const sub of ['core.js', 'array-helpers.js', 'array-binary.js', 'array-methods.js', 'array-iter.js', 'array-statics.js', 'object-descriptors.js', 'object-keys.js', 'object-proto.js', 'object-reflect.js', 'collections.js', 'web.js', 'string-regexp-helpers.js', 'string-replace.js', 'string-match.js', 'string-regexp.js']) {
        assert(fs.existsSync(path.join(builtinsDir, sub)),
          'expected modular src/transfer/builtins/' + sub);
      }
      const domConvertDir = path.join(CONSUMERS_DIR, 'dom-convert');
      for (const sub of ['edit-tree.js', 'runtime-helpers.js', 'html-markup.js', 'html-plan.js', 'js-emit.js', 'security-rewrites.js']) {
        assert(fs.existsSync(path.join(domConvertDir, sub)),
          'expected modular consumers/dom-convert/' + sub);
      }
      const htmlTemplatesDir = path.join(CONSUMERS_DIR, 'html-templates');
      for (const sub of ['scopes.js', 'ast-utils.js', 'accumulators.js']) {
        assert(fs.existsSync(path.join(htmlTemplatesDir, sub)),
          'expected modular consumers/html-templates/' + sub);
      }

      // Enforce ZERO circular dependencies across all src/ and consumers/ modules.
      const graphFiles = [];
      const walkAll = (dir) => {
        const st = [dir];
        while (st.length > 0) {
          const d = st.pop();
          for (const e of fs.readdirSync(d, { withFileTypes: true })) {
            const p = path.join(d, e.name);
            if (e.isDirectory()) st.push(p);
            else if (e.name.endsWith('.js')) graphFiles.push(p);
          }
        }
      };
      walkAll(srcRoot);
      walkAll(CONSUMERS_DIR);
      const edges = new Map();
      for (const f of graphFiles) {
        const rel = path.relative(pkgRoot, f);
        const s = fs.readFileSync(f, 'utf8');
        const deps = [];
        for (const m of s.matchAll(/require\(['"]([^'"]+)['"]\)/g)) {
          if (m[1].startsWith('.')) {
            deps.push(path.relative(pkgRoot, path.resolve(path.dirname(f), m[1])));
          }
        }
        edges.set(rel, deps);
      }
      // Enforce TypeDB-free abstract domain layer: no module under src/domain/ may import default-typedb.js.
      for (const [rel, deps] of edges) {
        if (rel.startsWith('src/domain/')) {
          assert(!deps.includes('src/default-typedb.js'),
            rel + ' must not depend on src/default-typedb.js (domain layer must stay TypeDB-agnostic)');
        }
      }
      const color = new Map();
      const dfsStack = [];
      const cycles = [];
      for (const start of edges.keys()) {
        if (color.get(start)) continue;
        const frames = [{ node: start, idx: 0 }];
        color.set(start, 1);
        dfsStack.push(start);
        while (frames.length > 0) {
          const top = frames[frames.length - 1];
          const outs = edges.get(top.node) || [];
          if (top.idx < outs.length) {
            const nxt = outs[top.idx++];
            if (!edges.has(nxt)) continue;
            if (color.get(nxt) === 1) {
              cycles.push(dfsStack.slice(dfsStack.indexOf(nxt)).concat(nxt));
            } else if (!color.get(nxt)) {
              color.set(nxt, 1);
              dfsStack.push(nxt);
              frames.push({ node: nxt, idx: 0 });
            }
          } else {
            frames.pop();
            dfsStack.pop();
            color.set(top.node, 2);
          }
        }
      }
      assertEqual(cycles.length, 0, 'module dependency graph must be acyclic, found cycles: ' + JSON.stringify(cycles));

      // Zero state.regs bookkeeping slots, zero colliding internal keys, zero magic sentinels/global hooks,
      // and zero ineffective Object.freeze(new Set(...)) anywhere in src/.
      const D = require('../src/domain.js');
      const IR = require('../src/ir.js');
      assertEqual(D.INTERNAL_FIELD_KEYS, undefined, 'D.INTERNAL_FIELD_KEYS must be removed');
      assertEqual(D.isInternalFieldKey, undefined, 'D.isInternalFieldKey must be removed');
      assertEqual(D.registerPositionalFacts, undefined, 'D.registerPositionalFacts global hook must be removed');
      assertEqual(IR.ACCESSOR_KEYS, undefined, 'IR.ACCESSOR_KEYS must be removed');
      assertEqual(IR.accessorFieldKey, undefined, 'IR.accessorFieldKey must be removed');
      assert(IR.irModuleGraph && Object.isFrozen(IR.irModuleGraph), 'IR.irModuleGraph must be frozen');
      for (const mod of ['scope', 'control-flow', 'classes-modules', 'expr']) {
        assert(Array.isArray(IR.irModuleGraph[mod]), 'IR.irModuleGraph must include `' + mod + '`');
      }
      const BOOKKEEPING_RE = /__pendingThrown__|__definiteThrow__|__mayThrow__|__mutationEpoch__|MUTATION_EPOCH_REG/;
      const INTERNAL_KEY_RE = /INTERNAL_FIELD_KEYS|isInternalFieldKey|ACCESSOR_KEYS|accessorFieldKey|noteReservedAccessorKey|GETTER_PREFIX|SETTER_PREFIX|ACCESSOR_SUFFIX|__tainted__|__any__|__opaqueSource__|__proxyTarget__|__proxyHandler__|__revoked__|__ctor__|__parent__|__proto_(?!_)|__priv_|__sym:|__lexical_this__|__lexical_new_target__|__import_meta__|__JSANALYZE_IMPLICIT_ERR__|__widened__|__restOmit__|__keys__|__ownerUrl__|__urlParamsBacked__|__urlMutated__|__computed_write__|__splitSource__|__splitSep__|__genCursor__|__genReturn__|__genThrown__|__peerPort__|__channelName__|__weakTarget__|__hasRules__|__blobContent__|__blobMimeKnown__|__createHTML__|__createScript__|__createScriptURL__/;
      const MAGIC_HOOK_RE = /\b__conflict\b|\bregisterPositionalFacts\b|\b_positionalFacts\b|\b_hadUnconstrainedValue\b|\b__htmldomZ3Init\b|\b__jsanalyzeResetZ3\b|\b__jsanalyzeZ3TimeoutMs\b|\b_templateRaw\b|\bisTaggedTemplateCall\b/;
      for (const f of graphFiles) {
        if (!f.startsWith(srcRoot + path.sep)) continue;
        const s = fs.readFileSync(f, 'utf8');
        const rel = path.relative(pkgRoot, f);
        assert(!BOOKKEEPING_RE.test(s),
          rel + ' must not use legacy state.regs bookkeeping slots');
        assert(!INTERNAL_KEY_RE.test(s),
          rel + ' must not use legacy colliding internal field/scope keys');
        assert(!MAGIC_HOOK_RE.test(s),
          rel + ' must not use removed global hooks, magic sentinels, or non-ESTree _templateRaw');
        // Verify no code calls Object.freeze(...) on a Set/Map literal or a
        // lexically scoped variable bound to `new Set(...)` / `new Map(...)`
        // (use freezeSet() / freezeMap() from src/immutable.js).
        const ast = api.parse(s, rel);
        const scopeStack = [new Map()]; // name -> 'Set' | 'Map' | null
        const newCollKind = (node) =>
          (node && node.type === 'NewExpression' &&
           node.callee && node.callee.type === 'Identifier' &&
           (node.callee.name === 'Set' || node.callee.name === 'Map'))
            ? node.callee.name
            : null;
        const lookupCollKind = (name) => {
          for (let i = scopeStack.length - 1; i >= 0; i--) {
            if (scopeStack[i].has(name)) return scopeStack[i].get(name);
          }
          return null;
        };
        api.ast.traverse(ast, (node) => {
          if (node.type === 'BlockStatement' ||
              node.type === 'FunctionDeclaration' ||
              node.type === 'FunctionExpression' ||
              node.type === 'ArrowFunctionExpression') {
            scopeStack.push(new Map());
          } else if (node.type === 'VariableDeclarator' && node.id && node.id.type === 'Identifier') {
            scopeStack[scopeStack.length - 1].set(node.id.name, newCollKind(node.init));
          } else if (node.type === 'AssignmentExpression' && node.left && node.left.type === 'Identifier') {
            const name = node.left.name;
            const kind = newCollKind(node.right);
            let updated = false;
            for (let i = scopeStack.length - 1; i >= 0; i--) {
              if (scopeStack[i].has(name)) { scopeStack[i].set(name, kind); updated = true; break; }
            }
            if (!updated) scopeStack[scopeStack.length - 1].set(name, kind);
          } else if (node.type === 'CallExpression' &&
              node.callee && node.callee.type === 'MemberExpression' &&
              !node.callee.computed &&
              node.callee.object && node.callee.object.type === 'Identifier' && node.callee.object.name === 'Object' &&
              node.callee.property && node.callee.property.type === 'Identifier' && node.callee.property.name === 'freeze' &&
              node.arguments && node.arguments.length >= 1) {
            const arg = node.arguments[0];
            const litKind = newCollKind(arg);
            assert(!litKind,
              rel + ' must use freeze' + litKind + '() instead of ineffective Object.freeze(new ' + litKind + '(...))');
            if (arg && arg.type === 'Identifier') {
              const varKind = lookupCollKind(arg.name);
              assert(!varKind,
                rel + ' must use freeze' + varKind + '(' + arg.name + ') instead of ineffective Object.freeze(' + arg.name + ') on a ' + varKind);
            }
          }
        }, (node) => {
          if (node.type === 'BlockStatement' ||
              node.type === 'FunctionDeclaration' ||
              node.type === 'FunctionExpression' ||
              node.type === 'ArrowFunctionExpression') {
            scopeStack.pop();
          }
        });
      }

      // AnalysisContext must have ZERO flat `ctx._*` side-channel fields: every
      // mutable slot lives on an explicit sealed subsystem object (`dedup`,
      // `gens`, `events`, `cjs`, `symbols`, `alloc`, `opaque`, `tamper`,
      // `epochs`, `caches`, `walk`, `step`, `frame`), and `ctx` itself is sealed.
      const ctxSchemaSrc = fs.readFileSync(path.join(srcRoot, 'pipeline', 'context.js'), 'utf8');
      const declaredCtxFields = new Set(Array.from(ctxSchemaSrc.matchAll(/^\s*(_[A-Za-z0-9_]+)\s*:/gm), m => m[1]));
      assertEqual(declaredCtxFields.size, 0,
        'src/pipeline/context.js must not declare flat underscore fields: ' + [...declaredCtxFields].join(', '));
      const irDirPrefix = path.join(srcRoot, 'ir') + path.sep;
      const irEntryFile = path.join(srcRoot, 'ir.js');
      const ctxSchemaFile = path.join(srcRoot, 'pipeline', 'context.js');
      const ctxFiles = Object.create(null);
      for (const sf of graphFiles) {
        if (!sf.startsWith(srcRoot + path.sep) || sf === irEntryFile || sf.startsWith(irDirPrefix) || sf === ctxSchemaFile) continue;
        ctxFiles[path.relative(pkgRoot, sf)] = fs.readFileSync(sf, 'utf8');
      }
      const ctxAccesses = api.ast.findPropertyAccesses(ctxFiles, 'ctx', { prefix: '_' });
      const usedCtxFields = [...ctxAccesses.properties.keys()];
      assertEqual(usedCtxFields.length, 0,
        'src/ must not access flat ctx._* side-channel fields: ' + usedCtxFields.join(', '));

      // Verify runtime sealing of AnalysisContext and all structured subsystem groups,
      // and 1-to-1 alignment between `ctx.frame` and `FRAME_ENV_KEYS`.
      const { createAnalysisContext } = require('../src/pipeline/context.js');
      const { FRAME_ENV_KEYS } = require('../src/transfer/frame-env.js');
      const sampleCtx = createAnalysisContext(null, {}, { assumptions: null }, () => null);
      assert(Object.isSealed(sampleCtx), 'createAnalysisContext() must return a sealed AnalysisContext');
      assert(Object.isFrozen(sampleCtx.config), 'ctx.config must be frozen');
      assert(Object.isFrozen(sampleCtx.outputs), 'ctx.outputs must be frozen');
      const sealedGroups = [
        'dedup', 'gens', 'events', 'cjs', 'symbols', 'alloc',
        'opaque', 'tamper', 'epochs', 'caches', 'walk', 'step', 'frame',
      ];
      for (const grp of sealedGroups) {
        assert(sampleCtx[grp] && Object.isSealed(sampleCtx[grp]),
          'ctx.' + grp + ' must be sealed');
      }
      const frameKeys = Object.keys(sampleCtx.frame).sort();
      const expectedFrameKeys = [...FRAME_ENV_KEYS].sort();
      assertEqual(frameKeys.join(','), expectedFrameKeys.join(','),
        'ctx.frame keys must match FRAME_ENV_KEYS 1-to-1');

      // Every ctx._* slot accessed across src/ir.js and src/ir/*.js must be declared in
      // src/ir/ops.js#createIrContext, and every declared slot must be used.
      const irOpsFile = path.join(srcRoot, 'ir', 'ops.js');
      const irOpsSrc = fs.readFileSync(irOpsFile, 'utf8');
      const irCtxMatch = irOpsSrc.match(/function createIrContext[\s\S]*?\n\}/);
      assert(irCtxMatch, 'src/ir/ops.js must define createIrContext');
      const irCtxSchema = irCtxMatch[0];
      const declaredIrCtxFields = new Set(Array.from(irCtxSchema.matchAll(/^\s*(_[A-Za-z0-9_]+)\s*:/gm), m => m[1]));
      const irFilesMap = Object.create(null);
      const irFiles = [irEntryFile]
        .concat(fs.readdirSync(path.join(srcRoot, 'ir')).filter(x => x.endsWith('.js')).map(x => path.join(srcRoot, 'ir', x)));
      for (const irFile of irFiles) {
        if (irFile === irOpsFile) continue;
        irFilesMap[path.relative(pkgRoot, irFile)] = fs.readFileSync(irFile, 'utf8');
      }
      const irAccesses = api.ast.findPropertyAccesses(irFilesMap, 'ctx', { prefix: '_' });
      const usedIrCtxFields = new Set();
      for (const [field, entry] of irAccesses.properties) {
        usedIrCtxFields.add(field);
        const firstSite = entry.sites[0];
        assert(declaredIrCtxFields.has(field),
          'src/ir/ops.js#createIrContext must declare IrBuilderContext field `' + field + '` used by ' +
            (firstSite ? firstSite.file : '<unknown>'));
      }
      const unusedIrCtxFields = [...declaredIrCtxFields].filter(f => !usedIrCtxFields.has(f));
      assertEqual(unusedIrCtxFields.length, 0,
        'src/ir/ops.js#createIrContext must not declare unused fields: ' + unusedIrCtxFields.join(', '));

      // Every declared dependency in TransferRegistry and IrRegistry must be referenced by its submodule (zero dead deps).
      const checkNoDeadRegistryDeps = (entryFile, subDir, label) => {
        const entrySrc = fs.readFileSync(entryFile, 'utf8');
        for (const m of entrySrc.matchAll(/scopedView\('([^']+)',\s*\[([\s\S]*?)\]\)/g)) {
          const mod = m[1];
          const keys = Array.from(m[2].matchAll(/'([^']+)'/g), x => x[1]);
          let modSrc = '';
          const direct = path.join(subDir, mod + '.js');
          if (fs.existsSync(direct)) modSrc += fs.readFileSync(direct, 'utf8');
          const nested = path.join(subDir, mod);
          if (fs.existsSync(nested) && fs.statSync(nested).isDirectory()) {
            for (const f of fs.readdirSync(nested)) {
              if (f.endsWith('.js')) modSrc += '\n' + fs.readFileSync(path.join(nested, f), 'utf8');
            }
          }
          const dead = keys.filter(k => !new RegExp('\\b' + k + '\\b').test(modSrc));
          assertEqual(dead.length, 0,
            label + ' module `' + mod + '` declares unused dependencies: ' + JSON.stringify(dead));
        }
      };
      checkNoDeadRegistryDeps(path.join(srcRoot, 'transfer.js'), transferDir, 'TransferRegistry');
      checkNoDeadRegistryDeps(path.join(srcRoot, 'ir.js'), path.join(srcRoot, 'ir'), 'IrRegistry');

      // Zero unused top-level `require()` bindings across `src/` + `consumers/`,
      // and zero unused destructured `deps`/`hooks` bindings in `src/transfer/` + `src/ir/`.
      const collectUsedIdents = (rootNode, skipNodes) => {
        const used = new Set();
        const stack = [{ node: rootNode, parent: null, key: null }];
        while (stack.length > 0) {
          const { node, parent, key } = stack.pop();
          if (!node || typeof node !== 'object' || skipNodes.has(node)) continue;
          if (node.type === 'Identifier') {
            if (parent && parent.type === 'MemberExpression' && key === 'property' && !parent.computed) continue;
            if (parent && parent.type === 'Property' && key === 'key' && !parent.computed && !parent.shorthand) continue;
            if (parent && parent.type === 'MethodDefinition' && key === 'key' && !parent.computed) continue;
            if (parent && (parent.type === 'LabeledStatement' || parent.type === 'BreakStatement' || parent.type === 'ContinueStatement') && key === 'label') continue;
            if (parent && (parent.type === 'FunctionDeclaration' || parent.type === 'ClassDeclaration') && key === 'id') continue;
            used.add(node.name);
            continue;
          }
          for (const k of Object.keys(node)) {
            if (k === 'start' || k === 'end' || k === 'loc' || k === 'range') continue;
            const v = node[k];
            if (Array.isArray(v)) {
              for (let i = v.length - 1; i >= 0; i--) {
                if (v[i] && typeof v[i] === 'object') stack.push({ node: v[i], parent: node, key: k });
              }
            } else if (v && typeof v === 'object' && v.type) {
              stack.push({ node: v, parent: node, key: k });
            }
          }
        }
        return used;
      };
      const ALLOWED_FREE_GLOBALS = new Set([
        'require', 'module', 'exports', '__dirname', '__filename',
        'globalThis', 'global', 'window', 'self', 'process', 'console', 'Buffer',
        'setTimeout', 'clearTimeout', 'setInterval', 'clearInterval', 'setImmediate', 'clearImmediate', 'queueMicrotask',
        'URL', 'URLSearchParams', 'TextEncoder', 'TextDecoder', 'AbortController', 'AbortSignal', 'DOMException',
        'Blob', 'File', 'FormData', 'Headers', 'Request', 'Response', 'fetch', 'atob', 'btoa', 'structuredClone',
        'Object', 'Array', 'String', 'Number', 'Boolean', 'Symbol', 'BigInt', 'Function', 'Math', 'JSON', 'Date', 'RegExp',
        'Error', 'TypeError', 'RangeError', 'SyntaxError', 'ReferenceError', 'URIError', 'EvalError', 'AggregateError',
        'Map', 'Set', 'WeakMap', 'WeakSet', 'Promise', 'Proxy', 'Reflect', 'Intl', 'Iterator',
        'ArrayBuffer', 'SharedArrayBuffer', 'DataView', 'Uint8Array', 'Int8Array', 'Uint8ClampedArray',
        'Int16Array', 'Uint16Array', 'Int32Array', 'Uint32Array', 'Float32Array', 'Float64Array',
        'BigInt64Array', 'BigUint64Array',
        'parseInt', 'parseFloat', 'isNaN', 'isFinite', 'encodeURI', 'decodeURI', 'encodeURIComponent', 'decodeURIComponent',
        'escape', 'unescape', 'Infinity', 'NaN', 'undefined', 'arguments', 'WebAssembly', 'performance', 'crypto',
      ]);
      const unusedTopRequires = [];
      const unusedFactoryDeps = [];
      const deadLocalFns = [];
      const unresolvedFreeIdents = [];
      for (const gf of graphFiles) {
        const rel = path.relative(pkgRoot, gf);
        const src = fs.readFileSync(gf, 'utf8');
        const ast = api.parse(src, rel);
        const scopeInfo = api.ast.analyzeScopes(ast);
        for (const [name] of scopeInfo.unresolved) {
          if (!ALLOWED_FREE_GLOBALS.has(name)) unresolvedFreeIdents.push(rel + '::' + name);
        }
        const reqSkip = new Set();
        const reqNames = [];
        for (const stmt of ast.body) {
          if (stmt.type !== 'VariableDeclaration') continue;
          for (const decl of stmt.declarations) {
            if (decl.init && decl.init.type === 'CallExpression' &&
                decl.init.callee && decl.init.callee.type === 'Identifier' &&
                decl.init.callee.name === 'require') {
              reqSkip.add(decl.id);
              if (decl.id.type === 'Identifier') {
                reqNames.push(decl.id.name);
              } else if (decl.id.type === 'ObjectPattern') {
                for (const prop of decl.id.properties) {
                  if (prop.type === 'Property' && prop.value && prop.value.type === 'Identifier') {
                    reqNames.push(prop.value.name);
                  }
                }
              }
            }
          }
        }
        if (reqNames.length > 0) {
          const used = collectUsedIdents(ast, reqSkip);
          for (const nm of reqNames) {
            if (!used.has(nm)) unusedTopRequires.push(rel + '::' + nm);
          }
        }
        if (rel.startsWith('src/transfer/') || rel.startsWith('src/ir/')) {
          for (const stmt of ast.body) {
            if (stmt.type !== 'FunctionDeclaration' || !stmt.body) continue;
            const params = new Set(stmt.params.filter(p => p.type === 'Identifier').map(p => p.name));
            if (!params.has('deps') && !params.has('hooks')) continue;
            const depSkip = new Set();
            const depNames = [];
            for (const s of stmt.body.body) {
              if (s.type !== 'VariableDeclaration') continue;
              for (const decl of s.declarations) {
                if (decl.id && decl.id.type === 'ObjectPattern' &&
                    decl.init && decl.init.type === 'Identifier' && params.has(decl.init.name)) {
                  depSkip.add(decl.id);
                  for (const prop of decl.id.properties) {
                    if (prop.type === 'Property' && prop.value && prop.value.type === 'Identifier') {
                      depNames.push(prop.value.name);
                    }
                  }
                }
              }
            }
            if (depNames.length > 0) {
              const used = collectUsedIdents(stmt.body, depSkip);
              for (const nm of depNames) {
                if (!used.has(nm)) unusedFactoryDeps.push(rel + '::' + nm);
              }
            }
          }
        }
        const checkDeadFns = (stmts, container) => {
          for (const s of stmts) {
            if (s.type === 'FunctionDeclaration' && s.id && s.id.name) {
              const usedOutside = collectUsedIdents(container, new Set([s]));
              if (!usedOutside.has(s.id.name)) deadLocalFns.push(rel + '::' + s.id.name);
            }
          }
        };
        checkDeadFns(ast.body, ast);
        for (const stmt of ast.body) {
          if (stmt.type === 'FunctionDeclaration' && stmt.id && /^create[A-Z]/.test(stmt.id.name) && stmt.body) {
            checkDeadFns(stmt.body.body, stmt.body);
          }
        }
      }
      assertEqual(unusedTopRequires.length, 0,
        'src/ and consumers/ must not carry unused top-level require() bindings: ' + unusedTopRequires.join(', '));
      assertEqual(unusedFactoryDeps.length, 0,
        'src/transfer/ and src/ir/ factories must not destructure unused deps/hooks: ' + unusedFactoryDeps.join(', '));
      assertEqual(deadLocalFns.length, 0,
        'src/ and consumers/ must not carry dead local function declarations: ' + deadLocalFns.join(', '));
      assertEqual(unresolvedFreeIdents.length, 0,
        'src/ and consumers/ must not carry undeclared free identifiers: ' + unresolvedFreeIdents.join(', '));

      // Zero unused internal module.exports across src/ (excluding public API re-exports).
      const publicApiKeys = new Set();
      const pubSeen = new WeakSet();
      const pubStack = [[api, 0]];
      while (pubStack.length > 0) {
        const [obj, d] = pubStack.pop();
        if (!obj || typeof obj !== 'object' || d > 2 || pubSeen.has(obj)) continue;
        pubSeen.add(obj);
        for (const k of Object.keys(obj)) {
          publicApiKeys.add(k);
          if (k !== 'defaultTypeDB') pubStack.push([obj[k], d + 1]);
        }
      }
      const corpusFiles = graphFiles.slice();
      const addDirJs = (dir) => {
        if (!fs.existsSync(dir)) return;
        for (const e of fs.readdirSync(dir, { withFileTypes: true })) {
          const p = path.join(dir, e.name);
          if (e.isDirectory()) addDirJs(p);
          else if (e.name.endsWith('.js')) corpusFiles.push(p);
        }
      };
      addDirJs(path.join(pkgRoot, 'scripts'));
      addDirJs(path.join(pkgRoot, 'test'));
      addDirJs(path.join(pkgRoot, '..', 'analyzer'));
      const corpusContents = new Map();
      for (const cf of corpusFiles) {
        if (!corpusContents.has(cf)) corpusContents.set(cf, fs.readFileSync(cf, 'utf8'));
      }
      const unusedInternalExports = [];
      const duplicateExportAliases = [];
      const consumersDomConvertDir = path.join(pkgRoot, 'consumers', 'dom-convert') + path.sep;
      const consumersHtmlTemplatesDir = path.join(pkgRoot, 'consumers', 'html-templates') + path.sep;
      const consumersSharedFile = path.join(pkgRoot, 'consumers', 'shared.js');
      for (const sf of graphFiles) {
        const isInternalSrc = sf.startsWith(srcRoot + path.sep);
        const isConsumerSub = sf.startsWith(consumersDomConvertDir) ||
          sf.startsWith(consumersHtmlTemplatesDir) ||
          sf === consumersSharedFile;
        const rel = path.relative(pkgRoot, sf);
        const mod = require(sf);
        if (!mod || typeof mod !== 'object') continue;
        // Zero duplicate export aliases (two keys pointing to the same function/object) across src/ & consumers/.
        const seenExportVal = new Map();
        for (const k of Object.keys(mod)) {
          const v = mod[k];
          if (typeof v === 'function' || (typeof v === 'object' && v !== null)) {
            if (seenExportVal.has(v)) {
              duplicateExportAliases.push(rel + '::' + seenExportVal.get(v) + '===' + k);
            } else {
              seenExportVal.set(v, k);
            }
          }
        }
        if (!isInternalSrc && !isConsumerSub) continue;
        if (rel === path.join('src', 'index.js') || rel === path.join('src', 'default-typedb.js')) continue;
        for (const k of Object.keys(mod)) {
          if (isInternalSrc && publicApiKeys.has(k)) continue;
          const re = new RegExp('\\b' + k.replace(/[.*+?^${}()|[\]\\]/g, '\\$&') + '\\b');
          let usedElsewhere = false;
          for (const [cf, txt] of corpusContents) {
            if (cf === sf) continue;
            if (re.test(txt)) { usedElsewhere = true; break; }
          }
          if (!usedElsewhere) unusedInternalExports.push(rel + '::' + k);
        }
      }
      assertEqual(duplicateExportAliases.length, 0,
        'src/ and consumers/ modules must not export duplicate aliases: ' + duplicateExportAliases.join(', '));
      assertEqual(unusedInternalExports.length, 0,
        'internal src/ and consumer submodules must not carry dead unused exports: ' + unusedInternalExports.join(', '));

      // TransferRegistry acyclic lower layers: cells, sinks, selectors, typedb-calls, and decoupled upper layers.
      const T = require('../src/transfer.js');
      assertEqual(T.transferModuleGraph.core, undefined, 'TransferRegistry must not keep a legacy `core` module');
      assertEqual(T.transferModuleGraph.sinks.join(','), 'primitives,selectors',
        'sinks must only depend on primitives and selectors');
      assertEqual(T.transferModuleGraph.cells.join(','), 'primitives,sinks',
        'cells must only depend on primitives and sinks');
      assertEqual(T.transferModuleGraph['typedb-calls'].join(','), 'cells,primitives,selectors,sinks',
        'typedb-calls must be strictly acyclic over lower layers (no props dependency)');
      assert(!T.transferModuleGraph.props.includes('builtins') && !T.transferModuleGraph.props.includes('construct'),
        'props must not depend on builtins or construct');
      const propsFacadeSrc = fs.readFileSync(path.join(transferDir, 'props.js'), 'utf8');
      assert(!/=>\s*setProp\./.test(propsFacadeSrc),
        'transfer/props.js must not wire lazy `=> setProp.` circular forwarders (keep shared leaves in props/helpers.js, props/json-closure.js, props/proto-provenance.js)');
      assert(!T.transferModuleGraph.construct.includes('props'),
        'construct must not depend on props (Proxy traversal lives in cells.js)');
      assert(!T.transferModuleGraph['eval-ops'].includes('builtins'),
        'eval-ops must not depend on builtins');
      assert(!T.transferModuleGraph.alloc.includes('builtins'),
        'alloc must not depend on builtins');
      assert(!T.transferModuleGraph.cast.includes('builtins'),
        'cast must not depend on builtins');

      // Audited runtime SCCs (Review §3): registry.js#finalize() computes Tarjan SCCs
      // and rejects undocumented cycles at boot.
      assert(Array.isArray(T.transferModuleCycles) && Object.isFrozen(T.transferModuleCycles),
        'transferModuleCycles must be a frozen array');
      assertEqual(T.transferModuleCycles.length, 1, 'TransferRegistry must have exactly 1 audited evaluation SCC');
      assertEqual(T.transferModuleCycles[0].join(','), 'alloc,builtins,construct,construct-es,construct-web,eval-ops,interproc,props',
        'TransferRegistry lower layers (primitives, selectors, sinks, cells, typedb-calls, cast) must stay outside the evaluation SCC');
      const IRMod = require('../src/ir.js');
      assert(Array.isArray(IRMod.irModuleCycles) && Object.isFrozen(IRMod.irModuleCycles),
        'irModuleCycles must be a frozen array');
      assertEqual(IRMod.irModuleCycles.length, 1, 'IrRegistry must have exactly 1 audited AST-lowering SCC');
      assertEqual(IRMod.irModuleCycles[0].join(','), 'classes-modules,control-flow,expr,scope',
        'IrRegistry audited lowering SCC must match classes-modules/control-flow/expr/scope');
      const { createScopedRegistry, computeModuleCycles } = require('../src/registry.js');
      assertEqual(computeModuleCycles({ a: ['b'], b: ['c'], c: [] }).length, 0,
        'computeModuleCycles must report 0 cycles on an acyclic DAG');
      const cycReg = createScopedRegistry('TestCyclic');
      const vA = cycReg.scopedView('a', ['fb']);
      const vB = cycReg.scopedView('b', ['fa']);
      cycReg.register('a', { fa: () => vB.fb() });
      cycReg.register('b', { fb: () => vA.fa() });
      let threwStrict = false;
      try { cycReg.finalize({ allowCycles: false }); } catch (e) { threwStrict = /unexpected dependency cycle/.test(e.message); }
      assert(threwStrict, 'finalize({ allowCycles: false }) must reject cyclic registries loudly');
      let threwDrift = false;
      try { cycReg.finalize({ expectedCycles: [] }); } catch (e) { threwDrift = /drifted from audited expectation/.test(e.message); }
      assert(threwDrift, 'finalize({ expectedCycles }) must fail loudly when cycles drift');
      const okCyc = cycReg.finalize({ expectedCycles: [['a', 'b']] });
      assertEqual(okCyc.cycles.length, 1);
      assertEqual(okCyc.cycles[0].join(','), 'a,b');

      // Consumer hygiene: zero duplicated api.smt aliases on poc-oracle and zero legacy catch shims in html-plan.
      const pocOracle = require('../consumers/poc-oracle.js');
      assertEqual(pocOracle.parseSmtTree, undefined, 'poc-oracle must not re-export api.smt.parseSmtExpr as parseSmtTree');
      assertEqual(pocOracle.evalSmtString, undefined, 'poc-oracle must not re-export api.smt.evalSmtString');
      const htmlPlanSrc = fs.readFileSync(path.join(domConvertDir, 'html-plan.js'), 'utf8');
      assert(!/older signature|src\/html\.js/.test(htmlPlanSrc),
        'dom-convert/html-plan.js must not keep legacy older-signature catch shim or stale src/html.js reference');

      // Every TypeDB `delivery` code must have a matching emitter in consumers/taint-report.js.
      const trSrc = fs.readFileSync(path.join(pkgRoot, 'consumers', 'taint-report.js'), 'utf8');
      const trAst = api.parse(trSrc, 'consumers/taint-report.js');
      const emitterKeys = new Set();
      for (const st of trAst.body) {
        if (st.type !== 'VariableDeclaration') continue;
        for (const decl of st.declarations) {
          if (decl.id && decl.id.type === 'Identifier' && decl.id.name === 'DEFAULT_DELIVERY_EMITTERS' &&
              decl.init && decl.init.type === 'ObjectExpression') {
            for (const prop of decl.init.properties) {
              if (prop.type === 'Property' && prop.key) {
                const kn = prop.key.type === 'Literal' ? String(prop.key.value)
                  : (prop.key.type === 'Identifier' ? prop.key.name : null);
                if (kn) emitterKeys.add(kn);
              }
            }
          }
        }
      }
      assert(emitterKeys.size >= 10, 'must discover DEFAULT_DELIVERY_EMITTERS keys in taint-report.js');
      const missingDeliveries = [];
      const dbTypes = api.defaultTypeDB.types || {};
      for (const tn of Object.keys(dbTypes)) {
        const td = dbTypes[tn];
        if (!td || typeof td !== 'object') continue;
        if (typeof td.delivery === 'string' && !emitterKeys.has(td.delivery)) {
          missingDeliveries.push(tn + '->' + td.delivery);
        }
        for (const group of ['props', 'methods']) {
          const map = td[group];
          if (!map || typeof map !== 'object') continue;
          for (const mn of Object.keys(map)) {
            const d = map[mn];
            if (d && typeof d.delivery === 'string' && !emitterKeys.has(d.delivery)) {
              missingDeliveries.push(tn + '.' + mn + '->' + d.delivery);
            }
          }
        }
      }
      assertEqual(missingDeliveries.length, 0,
        'every defaultTypeDB delivery code must have an emitter in taint-report.js: ' + missingDeliveries.join(', '));

      // Zero mutable process-global TypeDB / IR / InlineCode state or ctx shims in src/
      const taintFactsSrc = fs.readFileSync(path.join(srcRoot, 'taint-facts.js'), 'utf8');
      assert(!/\b_lastDb\b/.test(taintFactsSrc), 'src/taint-facts.js must not hold module-global _lastDb');
      assert(!/Object\.defineProperty\s*\(\s*db\b/.test(taintFactsSrc),
        'src/taint-facts.js must not mutate caller TypeDB objects');
      const irScopeSrc = fs.readFileSync(path.join(srcRoot, 'ir', 'scope.js'), 'utf8');
      assert(!/\b_fallbackFrameId\b/.test(irScopeSrc), 'src/ir/scope.js must not hold module-global _fallbackFrameId');
      const inlineCodeSrc = fs.readFileSync(path.join(srcRoot, 'inline-code.js'), 'utf8');
      assert(!/\bconst\s+session\s*=/.test(inlineCodeSrc), 'src/inline-code.js must not hold global session state');
      const sinksSrc = fs.readFileSync(path.join(transferDir, 'sinks.js'), 'utf8');
      assert(!/typeDB\._tagByType/.test(sinksSrc), 'src/transfer/sinks.js must not mutate caller TypeDB');
      const typedbCallsSrc = fs.readFileSync(path.join(transferDir, 'typedb-calls.js'), 'utf8');
      assert(!/Object\.create\s*\(\s*ctx\s*\)/.test(typedbCallsSrc),
        'src/transfer/typedb-calls.js must use pure attributeTaintSources instead of Object.create(ctx) shim');
      const domainHeapSrc = fs.readFileSync(path.join(srcRoot, 'domain', 'heap.js'), 'utf8');
      assert(!/\bbindLattice\b/.test(domainHeapSrc), 'src/domain/heap.js must import domain/value.js directly without bindLattice');

      // AST-first SMT formulas carry structural `.ast` nodes directly.
      const f = api.smt.mkConcat(api.smt.mkSym('x', 'String'), api.smt.mkConst('!'));
      assert(f.ast && f.ast.op === 'str.++' && f.ast.args.length === 2, 'SMT formulas must be AST-first');
      assertEqual(api.smt.astOf(f), f.ast, 'astOf(formula) must return formula.ast in O(1)');
      assertEqual(f.expr, '(str.++ |x| "!")', 'lazy .expr must serialize canonical SMT-LIB');

      const trace = await analyze('fetch("https://api.example/x"); eval(location.hash); document.body.innerHTML = "<b>hi</b>";');
      assertEqual(typeof trace.solveWitness, 'function', 'Trace must expose trace.solveWitness()');
      assertEqual(trace.getRewriteData, undefined, 'core Trace must stay free of dom-convert rewrite plumbing');
      assertEqual(trace.htmlSites, undefined, 'core Trace must not carry dom-convert htmlSites');
      assertEqual(trace.htmlCallSites, undefined, 'core Trace must not carry dom-convert htmlCallSites');

      const netCalls = rootPkg.query.effects(trace, 'network-request');
      assertEqual(netCalls.length, 1, 'query.effects(trace, "network-request") must find fetch');
      const evalCalls = rootPkg.query.effects(trace, { kind: 'code-eval', form: 'eval' });
      assertEqual(evalCalls.length, 1, 'query.effects(trace, { kind, form }) must find eval');
      const typedCalls = rootPkg.query.calls(trace, { effect: 'code-eval', excludeUserClosures: true });
      assertEqual(typedCalls.length, 1, 'query.calls supports semantic effect filters');
    },
  },
  {
    name: 'boundary: consumers (recursively) import only src/index.js (no internal engine modules or duplicate parsers)',
    fn() {
      const walkJs = (dir, prefix) => {
        const res = [];
        const stack = [{ dir, prefix: prefix || '' }];
        while (stack.length > 0) {
          const cur = stack.pop();
          for (const f of fs.readdirSync(cur.dir).sort()) {
            const full = path.join(cur.dir, f);
            const st = fs.statSync(full);
            if (st.isDirectory()) stack.push({ dir: full, prefix: cur.prefix + f + '/' });
            else if (f.endsWith('.js')) res.push({ rel: cur.prefix + f, full, depth: cur.prefix.split('/').filter(Boolean).length });
          }
        }
        return res;
      };
      const files = walkJs(CONSUMERS_DIR, '');
      assert(files.length >= 10, 'expected modular consumer files');
      for (const f of files) {
        const src = fs.readFileSync(f.full, 'utf8');
        const expectedPrefix = '../'.repeat(f.depth + 1) + 'src/index.js';
        const reqs = src.match(/require\(['"][^'"]*\/src\/[^'"]+['"]\)/g) || [];
        for (const r of reqs) {
          assertEqual(r, "require('" + expectedPrefix + "')",
            'consumers/' + f.rel + ' must only import ' + expectedPrefix + ', found ' + r);
        }
        assert(!/\bfunction\s+parseSmtStrConcatPattern\b/.test(src),
          'consumers/' + f.rel + ' must not duplicate SMT parser parseSmtStrConcatPattern');
        assert(!/\bfunction\s+parseTerm\b/.test(src),
          'consumers/' + f.rel + ' must not duplicate SMT parser parseTerm');
        assert(!/\bfunction\s+solveWith(?:UrlProtocolAxioms|StringNormalizers|DecoderReduction)\b/.test(src),
          'consumers/' + f.rel + ' must not duplicate engine Z3 custom-op solver reductions');
        if (f.rel.startsWith('dom-convert/') && f.rel !== 'dom-convert/runtime-helpers.js') {
          assert(!/javascript\|vbscript/.test(src),
            'consumers/' + f.rel + ' must not duplicate the URL scheme blocklist outside runtime-helpers.js');
        }
      }

      const dcFiles = files.filter(f => f.rel === 'dom-convert.js' || f.rel.startsWith('dom-convert/'));
      for (const f of dcFiles) {
        const dcSrc = fs.readFileSync(f.full, 'utf8');
        assert(!/\bsplitTopLevelCall\b/.test(dcSrc),
          'consumers/' + f.rel + ' must use AST syntax spans via ./html-templates.js, not splitTopLevelCall');
        assert(!/\bsplitTopLevelAssign\b/.test(dcSrc),
          'consumers/' + f.rel + ' must use AST syntax spans via ./html-templates.js, not splitTopLevelAssign');
      }
      assert(!fs.existsSync(path.join(__dirname, '..', 'src', 'html-templates.js')),
        'html-templates.js is consumer-side DOM-rewriting logic and must live in consumers/, not src/');

      const cspSrc = fs.readFileSync(path.join(CONSUMERS_DIR, 'csp-derive.js'), 'utf8');
      assert(!/\bHTML\.tokenize\b/.test(cspSrc),
        'csp-derive.js must read trace.htmlResources instead of re-tokenizing HTML');
      assert(!/\bcollectHtmlInputFiles\b/.test(cspSrc),
        'csp-derive.js must not re-scan raw input HTML files');
      assert(!/\.props\s*\|\|\s*[a-zA-Z0-9_]+\.fields\b/.test(cspSrc),
        'csp-derive.js must read object properties via query.value.prop/props, not raw .props || .fields');

      const ftSrc = fs.readFileSync(path.join(CONSUMERS_DIR, 'fetch-trace.js'), 'utf8');
      assert(!/['"]h:['"]/.test(ftSrc) && !/['"]f:['"]/.test(ftSrc),
        'fetch-trace.js must read clean .entries snapshots, not internal h:/f: heap keys');
      assert(!/\.props\s*\|\|\s*[a-zA-Z0-9_]+\.fields\b/.test(ftSrc),
        'fetch-trace.js must read object properties via query.value.prop/props, not raw .props || .fields');

      const trSrc = fs.readFileSync(path.join(CONSUMERS_DIR, 'taint-report.js'), 'utf8');
      assert(!/\bZ3\.(?:addRegexCaptureGuards|addSplitDelimiterGuards|addVirtualSourceGuards|buildChildToParentMap|walkSymbolAncestry|materializeNestedTree)\b/.test(trSrc),
        'taint-report.js must consume pure SMT guard & symbol-graph utilities via api.smt, not api.z3');
    },
  },
  {
    name: 'boundary: zero acorn dependency across engine, consumers, analyzer, and vendor',
    fn() {
      const vendorDir = path.join(__dirname, '..', 'vendor');
      const vendorFiles = fs.readdirSync(vendorDir);
      for (const vf of vendorFiles) {
        assert(!/acorn/i.test(vf), 'vendored acorn file must be removed: ' + vf);
      }
      const srcDir = path.join(__dirname, '..', 'src');
      const walkJs = (dir, prefix) => {
        const res = [];
        const stack = [{ dir, prefix: prefix || '' }];
        while (stack.length > 0) {
          const cur = stack.pop();
          for (const f of fs.readdirSync(cur.dir).sort()) {
            const full = path.join(cur.dir, f);
            const st = fs.statSync(full);
            if (st.isDirectory()) stack.push({ dir: full, prefix: cur.prefix + f + '/' });
            else if (f.endsWith('.js')) res.push({ rel: cur.prefix + f, full });
          }
        }
        return res;
      };
      for (const f of walkJs(srcDir, 'src/')) {
        const s = fs.readFileSync(f.full, 'utf8');
        assert(!/\bacorn\b/i.test(s), f.rel + ' must not reference acorn');
      }
      for (const f of walkJs(CONSUMERS_DIR, 'consumers/')) {
        const s = fs.readFileSync(f.full, 'utf8');
        assert(!/\bacorn\b/i.test(s), f.rel + ' must not reference acorn');
      }
      const analyzerDir = path.join(__dirname, '..', '..', 'analyzer');
      for (const f of fs.readdirSync(analyzerDir).filter(x => x.endsWith('.js'))) {
        const s = fs.readFileSync(path.join(analyzerDir, f), 'utf8');
        assert(!/\bacorn\b/i.test(s), 'analyzer/' + f + ' must not reference acorn');
      }
    },
  },
  {
    name: 'no-FP: shadowed globals (fetch, Request, eval, setTimeout, Worker, importScripts) produce zero false positives',
    async fn() {
      const code = `
        function fetch(u) { return u; }
        function Request(u) { this.url = u; }
        function eval(x) { return x; }
        function setTimeout(fn, ms) { return 1; }
        function Worker(u) { this.u = u; }
        function importScripts(u) { return u; }

        fetch('https://fake-fetch.example/api');
        new Request('https://fake-req.example/api');
        eval(location.hash);
        setTimeout(location.hash, 10);
        new Worker('https://fake-worker.example/w.js');
        importScripts('https://fake-script.example/s.js');
      `;
      const tr = await taintReport.analyze(code);
      assertEqual(tr.flows.length, 0, 'shadowed eval/setTimeout must produce 0 taint flows');

      const ft = await fetchTrace.trace(code);
      assertEqual(ft.length, 0, 'shadowed fetch/Request must produce 0 network requests');

      const policy = await csp.derive(code);
      assertEqual(policy['report-unsafe-eval'], false, 'shadowed eval/setTimeout must not flag unsafe-eval');
      assert(!policy['connect-src'].includes('https://fake-fetch.example'), 'shadowed fetch must not pollute connect-src');
      assert(!policy['connect-src'].includes('https://fake-req.example'), 'shadowed Request must not pollute connect-src');
      assert(!policy['worker-src'].includes('https://fake-worker.example'), 'shadowed Worker must not pollute worker-src');
      assert(!policy['script-src'].includes('https://fake-script.example'), 'shadowed importScripts must not pollute script-src');

      const conv = await domConvert.convertProject({ 'app.js': code });
      assertEqual(conv['app.js'], undefined, 'dom-convert must leave shadowed eval/setTimeout untouched');
    },
  },
  {
    name: 'no-FP: plain JS objects with DOM/network method names produce zero false positives',
    async fn() {
      const code = `
        const store = {
          setAttribute(k, v) { this[k] = v; },
          setAttributeNS(ns, k, v) { this[k] = v; },
          insertAdjacentHTML(p, s) { this.buf = s; },
          setHTMLUnsafe(s) { this.buf = s; },
          createContextualFragment(s) { return s; },
          write(s) { this.buf = s; },
          writeln(s) { this.buf = s; },
          open(m, u) { this.url = u; },
          send(b) { this.body = b; },
          sendBeacon(u, b) { this.url = u; },
        };
        store.setAttribute('onclick', location.hash);
        store.setAttributeNS(null, 'href', location.hash);
        store.insertAdjacentHTML('beforeend', '<b>' + location.hash + '</b>');
        store.setHTMLUnsafe('<i>hi</i>');
        store.createContextualFragment('<span>hi</span>');
        store.write('<b>hi</b>');
        store.writeln(location.hash);
        store.open('POST', 'https://fake-xhr.example/x');
        store.send('data');
        store.sendBeacon('https://fake-beacon.example/b', 'x');

        function uncalledHelper() {
          const localPlain = {
            insertAdjacentHTML(p, s) {},
            setHTMLUnsafe(s) {},
            innerHTML: '',
          };
          localPlain.insertAdjacentHTML('beforeend', '<b>nope</b>');
          localPlain.setHTMLUnsafe('<i>nope</i>');
          localPlain.innerHTML = '<p>nope</p>';
        }
      `;
      const tr = await taintReport.analyze(code);
      assertEqual(tr.flows.length, 0, 'plain-object methods must produce 0 taint flows');

      const ft = await fetchTrace.trace(code);
      assertEqual(ft.length, 0, 'plain-object open/send/sendBeacon must produce 0 requests');

      const policy = await csp.derive(code);
      assertEqual(policy['report-unsafe-inline'], false, 'plain-object HTML methods must not flag unsafe-inline');
      assert(!policy['connect-src'].includes('https://fake-xhr.example'), 'plain-object open must not pollute connect-src');
      assert(!policy['connect-src'].includes('https://fake-beacon.example'), 'plain-object sendBeacon must not pollute connect-src');

      const conv = await domConvert.convertProject({ 'app.js': code });
      assertEqual(conv['app.js'], undefined, 'dom-convert must leave plain-object methods untouched');
    },
  },
  {
    name: 'positive: genuine DOM/Web APIs and unannotated helper DOM params still resolve and convert cleanly',
    async fn() {
      const code = `
        fetch('https://real-api.example/v1');
        new Worker('https://real-worker.example/w.js');
        document.body.setHTMLUnsafe('<b>hello</b>');
        const frag = document.createRange().createContextualFragment('<i>world</i>');
        document.write('<span>doc</span>');
        function renderParam(el) {
          el.insertAdjacentHTML('beforeend', '<em>param</em>');
        }
      `;
      const ft = await fetchTrace.trace(code);
      assertEqual(ft.length, 1);
      assertEqual(ft[0].url, 'https://real-api.example/v1');

      const policy = await csp.derive(code);
      assert(policy['connect-src'].includes('https://real-api.example'));
      assert(policy['worker-src'].includes('https://real-worker.example'));

      const conv = await domConvert.convertProject({ 'app.js': code });
      const out = conv['app.js'];
      assert(typeof out === 'string', 'dom-convert must rewrite genuine DOM sinks');
      assert(!out.includes('setHTMLUnsafe'), 'setHTMLUnsafe must be converted');
      assert(!out.includes('createContextualFragment'), 'createContextualFragment must be converted');
      assert(!out.includes('document.write'), 'document.write must be converted');
      assert(!out.includes('insertAdjacentHTML'), 'unannotated param insertAdjacentHTML must be converted');
    },
  },
  {
    name: 'engine Layer 5: refutes impossible custom js.* branches across all consumers without false refutations',
    async fn() {
      const deadCode = `
        const s = location.hash.slice(1);
        if (s.toLowerCase() === 'ADMIN') {
          fetch('https://dead-branch.example/secret');
          document.body.innerHTML = s;
        }
        if (s.toUpperCase() === 'admin') {
          document.body.innerHTML = s;
        }
        if (s.trim().startsWith(' ')) {
          document.body.innerHTML = s;
        }
        if (s.trimEnd().endsWith('\\t')) {
          document.body.innerHTML = s;
        }
        if (encodeURIComponent(s) === '<script>') {
          document.body.innerHTML = s;
        }
        if (s.startsWith('javascript:') && new URL(s).protocol === 'https:') {
          location.href = s;
        }
      `;
      const trace = await analyze(deadCode);
      assertEqual(trace.taintFlows.length, 0, 'all 6 impossible js.* branches must be refuted at Layer 5');

      const ft = await fetchTrace.trace(deadCode, { trace });
      assertEqual(ft.length, 0, 'fetch inside refuted js.toLowerCase branch must be pruned');

      const policy = await csp.derive(deadCode, { trace });
      assert(!policy['connect-src'].includes('https://dead-branch.example'),
        'dead branch origin must not leak into CSP');

      // Soundness check: mixed-case satisfiable conjunction MUST NOT be falsely refuted.
      const liveCode = `
        if (location.hash.startsWith('#A') && location.hash.slice(1).toLowerCase() === 'a') {
          document.body.innerHTML = location.hash;
        }
      `;
      const liveTrace = await analyze(liveCode);
      assertEqual(liveTrace.taintFlows.length, 1,
        'satisfiable mixed-case guard must NOT be falsely refuted');
    },
  },
  {
    name: 'pure-Trace contract: csp.derive(null, { trace }) derives full HTML & CSS CSP from trace.htmlResources',
    async fn() {
      const files = {
        'index.html': `<!doctype html>
          <html>
            <head>
              <base href="https://base.example/">
              <link rel="stylesheet" href="https://styles.example/app.css">
              <link rel="preload" as="font" href="https://fonts.example/f.woff2">
              <script src="https://scripts.example/app.js"></script>
              <style>body { background: url(https://css-img.example/bg.png); }</style>
            </head>
            <body>
              <img src="https://img.example/a.png">
              <iframe src="https://frame.example/f"></iframe>
              <form action="https://form.example/submit"></form>
              <button onclick="doIt()">Click</button>
            </body>
          </html>`,
        'extra.css': '@import url("https://imported-css.example/reset.css"); .icon { background: url("https://ext-img.example/i.svg"); }',
      };
      const trace = await analyze(files);
      assert(trace.htmlResources && trace.htmlResources.hasInlineHandler, 'trace.htmlResources must capture inline handler');
      assert(trace.htmlResources.hasInlineStyle, 'trace.htmlResources must capture inline style');

      // Pass `null` as input — csp.derive MUST derive everything strictly from `trace`.
      const policy = await csp.derive(null, { trace });
      assert(policy['script-src'].includes('https://scripts.example'));
      assert(policy['style-src'].includes('https://styles.example'));
      assert(policy['style-src'].includes('https://imported-css.example'));
      assert(policy['font-src'].includes('https://fonts.example'));
      assert(policy['img-src'].includes('https://img.example'));
      assert(policy['img-src'].includes('https://css-img.example'));
      assert(policy['img-src'].includes('https://ext-img.example'));
      assert(policy['frame-src'].includes('https://frame.example'));
      assert(policy['form-action'].includes('https://form.example'));
      assert(policy['base-uri'].includes('https://base.example'));
      assertEqual(policy['report-unsafe-inline'], true);
    },
  },
  {
    name: 'default-typedb contains only standard ECMAScript/WHATWG/W3C platform globals (no third-party library shortcuts)',
    fn() {
      const DEFAULT_TYPEDB = require('../src/default-typedb.js');
      const banned = ['DOMPurify', 'jQuery', '$', 'axios', 'marked', '_', 'lodash', 'React', 'Vue', 'Angular', 'sanitizeHtml'];
      for (const name of banned) {
        assert(!Object.prototype.hasOwnProperty.call(DEFAULT_TYPEDB.roots, name),
          'DEFAULT_TYPEDB.roots must not contain third-party library global: ' + name);
        assert(!Object.prototype.hasOwnProperty.call(DEFAULT_TYPEDB.types, name),
          'DEFAULT_TYPEDB.types must not contain third-party library type: ' + name);
      }
    },
  },
  {
    name: 'isolation: createAnalyzer({ cacheModules }) keys by typeDB, clears per-run IR caches, and is deterministic across runs',
    async fn() {
      const dbWithSink = api.extendTypeDB({
        roots: { customSink: 'CustomSinkFn' },
        types: {
          CustomSinkFn: {
            call: {
              returnType: 'undefined',
              sink: { kind: 'html', arg: 0, severity: 'high' },
            },
          },
        },
      });
      const dbWithoutSink = api.extendTypeDB({
        roots: { customSink: 'CustomSafeFn' },
        types: {
          CustomSafeFn: {
            call: { returnType: 'undefined' },
          },
        },
      });
      const code = `
        class Box {
          constructor(v) { this.v = v; }
          get() { return this.v; }
        }
        function forward(a, unused) { return a.get(); }
        const b = new Box(location.hash);
        customSink(forward(b, 1));
        document.body.innerHTML = forward(b, 2);
      `;
      const analyzer = api.createAnalyzer({ cacheModules: true, z3: false, profile: true });
      try {
        const r1 = await analyzer.analyze(code, { typeDB: dbWithSink });
        assertEqual(r1.taintFlows.length, 2, 'dbWithSink must flag both customSink and innerHTML');
        assertEqual(r1.stats.cache.moduleMisses, 1);

        const r2 = await analyzer.analyze(code, { typeDB: dbWithoutSink });
        assertEqual(r2.taintFlows.length, 1, 'dbWithoutSink must not reuse dbWithSink cached module');
        assertEqual(r2.stats.cache.moduleMisses, 1, 'distinct typeDB must miss module cache');

        const r3 = await analyzer.analyze(code, { typeDB: dbWithSink });
        assertEqual(r3.taintFlows.length, 2, 're-running dbWithSink must still report both flows');
        assertEqual(r3.stats.cache.moduleHits, 1, 'same typeDB must hit module cache');

        // Zero process-global counter drift: two serialized traces for the same
        // input + typeDB must be byte-for-byte identical (ignoring wall-clock stats).
        const s1 = Object.assign({}, api.query.serializeTrace(r1), { stats: null });
        const s3 = Object.assign({}, api.query.serializeTrace(r3), { stats: null });
        assertEqual(JSON.stringify(s1), JSON.stringify(s3),
          'repeated analyses must produce deterministic serialized traces with zero counter drift');
      } finally {
        analyzer.release();
      }
    },
  },
];

module.exports = { tests };
