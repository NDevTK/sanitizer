// ir/classes-modules.js — Classes, functions, `this`/`super`, and ES module lowering
//
// Handles ClassDeclaration / ClassExpression desugaring (static & instance fields,
// private members, `super` resolution), function entry/exit & mapped arguments,
// and ES module pre-registration, live ClosureCell exports, and import/export lowering.

'use strict';

const { locFromNode } = require('../parse.js');
const { childKeys } = require('../ast-keys.js');
const { REASONS } = require('../assumptions.js');
const { parseJsonSafe } = require('../json-safe.js');
const {
  isHttpUrl, resolveExternalUrl, resolveDirectoryEntryInMemory,
  resolveNodePackageInMemory, resolvePackageImportsInMemory,
} = require('../external.js');
const {
  OP, BIND, isAccessorKind,
  createFunction, createBlock, newRegister, emit, addEdge,
  isLiveOpenBlock, emitUndefinedConst,
} = require('./ops.js');
const {
  createScopeMap, pushFunctionFrame, popFrame, frameBinding, setFrameBinding,
  makeBinding, nearestFunctionFrame, defineHoisted, defineLexical,
  emitAllocBox, emitReadBox, bindOrWriteBox,
  hasParamExpressions, hasUseStrictDirective,
  lookupName, lookupBinding, snapshotScope,
  recordDyingFrameSlots, recordFinalSlotRegs, snapshotFinalBindings,
  collectPatternIdentifiers, recordCallInstr, tryCaptureFromOuterScope,
} = require('./scope.js');

function isMjsFilename(fname) {
  return typeof fname === 'string' && /\.mjs(?:$|[?#])/i.test(fname);
}

function exportNameOf(node) {
  if (!node) return null;
  if (node.type === 'Identifier') return node.name;
  if (node.type === 'Literal' && node.value != null) return String(node.value);
  return null;
}

// Pre-register ES module export tables and ClosureCells before any module
// body runs so cyclic/forward imports, top-level reassignments after export,
// and forward-declared `export { x }; const x = ...` share live ClosureCells
// instead of falling back to OP.OPAQUE or stale registers.
function preRegisterEsModules(ctx, parsedFiles) {
  const fileIndex = new Map();
  for (let i = 0; i < parsedFiles.length; i++) {
    const { fname } = parsedFiles[i];
    fileIndex.set(fname, i);
    if (!ctx._moduleExports.has(fname)) ctx._moduleExports.set(fname, Object.create(null));
    if (!ctx._moduleExportBoxed.has(fname)) ctx._moduleExportBoxed.set(fname, new Set());
  }
  ctx._preAllocatedModuleCells = new Map();
  ctx._preAllocatedModuleDefaultCell = new Map();
  ctx._preAllocatedModuleExportCells = new Map();

  // Collect per-module export/re-export metadata and detect forward/cyclic targets.
  const metaByFile = new Map();
  const forwardImported = new Set();
  const depEdges = new Map(); // fname -> Set<targetFile> from re-exports
  for (let i = 0; i < parsedFiles.length; i++) {
    const { fname, ast } = parsedFiles[i];
    const localExports = []; // { exportName, localName, isSpecifier, isDefaultExpr }
    const reExports = [];    // { targetFile, localName, exportName }
    const exportAlls = [];   // { targetFile, exportName: string | null }
    const reExportDeps = new Set();
    const noteTarget = (spec, isReExport) => {
      if (typeof spec !== 'string') return null;
      const target = resolveRelativeModulePath(fname, spec, ctx._projectFileSet, ctx._importMap, ctx._moduleResolveOpts);
      if (!target) return null;
      const j = fileIndex.get(target);
      if (j != null && j >= i) forwardImported.add(target);
      if (isReExport) reExportDeps.add(target);
      return target;
    };
    for (const stmt of (ast && ast.body) || []) {
      if (!stmt) continue;
      if (stmt.type === 'ImportDeclaration') {
        noteTarget(stmt.source && stmt.source.value, false);
      } else if (stmt.type === 'ExportNamedDeclaration') {
        if (stmt.source && typeof stmt.source.value === 'string') {
          const targetFile = noteTarget(stmt.source.value, true);
          if (targetFile) {
            for (const s of stmt.specifiers || []) {
              const localName = exportNameOf(s && s.local);
              const exportName = exportNameOf(s && s.exported);
              if (localName != null && exportName != null) {
                reExports.push({ targetFile, localName, exportName });
              }
            }
          }
        } else if (stmt.declaration) {
          const d = stmt.declaration;
          if ((d.type === 'FunctionDeclaration' || d.type === 'ClassDeclaration') && d.id && d.id.name) {
            localExports.push({ exportName: d.id.name, localName: d.id.name, isSpecifier: false, isDefaultExpr: false });
          } else if (d.type === 'VariableDeclaration') {
            const names = new Set();
            for (const vd of d.declarations || []) {
              if (vd && vd.id) collectPatternIdentifiers(vd.id, names);
            }
            for (const nm of names) {
              localExports.push({ exportName: nm, localName: nm, isSpecifier: false, isDefaultExpr: false });
            }
          }
        } else {
          for (const s of stmt.specifiers || []) {
            const localName = exportNameOf(s && s.local);
            const exportName = exportNameOf(s && s.exported);
            if (localName != null && exportName != null) {
              localExports.push({ exportName, localName, isSpecifier: true, isDefaultExpr: false });
            }
          }
        }
      } else if (stmt.type === 'ExportDefaultDeclaration' && stmt.declaration) {
        const d = stmt.declaration;
        if ((d.type === 'FunctionDeclaration' || d.type === 'ClassDeclaration') && d.id && d.id.name) {
          localExports.push({ exportName: 'default', localName: d.id.name, isSpecifier: false, isDefaultExpr: false });
        } else {
          localExports.push({ exportName: 'default', localName: null, isSpecifier: false, isDefaultExpr: true });
        }
      } else if (stmt.type === 'ExportAllDeclaration') {
        const targetFile = noteTarget(stmt.source && stmt.source.value, true);
        if (targetFile) {
          exportAlls.push({ targetFile, exportName: exportNameOf(stmt.exported) });
        }
      }
    }
    metaByFile.set(fname, { ast, localExports, reExports, exportAlls });
    depEdges.set(fname, reExportDeps);
  }

  // Propagate forwardImported transitively through re-export chains (iterative).
  const fwdWork = Array.from(forwardImported);
  while (fwdWork.length > 0) {
    const f = fwdWork.pop();
    const deps = depEdges.get(f);
    if (!deps) continue;
    for (const d of deps) {
      if (!forwardImported.has(d)) {
        forwardImported.add(d);
        fwdWork.push(d);
      }
    }
  }

  const ensureBoxedInAst = (ast, name) => {
    if (!ctx._boxedByScope) ctx._boxedByScope = new Map();
    let set = ctx._boxedByScope.get(ast);
    if (!set) { set = new Set(); ctx._boxedByScope.set(ast, set); }
    set.add(name);
  };

  const allocPreCell = () => {
    const undefReg = newRegister(ctx.module);
    emit(ctx.module, ctx.currentBlock, { op: OP.CONST, dest: undefReg, value: undefined }, null);
    return emitAllocBox(ctx, undefReg, null);
  };

  // Allocate ClosureCells for local exports that are boxed, specifier-exported,
  // or belong to a forward/cyclic module.
  for (const { fname, ast } of parsedFiles) {
    const meta = metaByFile.get(fname);
    if (!meta) continue;
    const isForward = forwardImported.has(fname);
    const boxedInAst = ctx._boxedByScope ? ctx._boxedByScope.get(ast) : null;
    const exportsMap = ctx._moduleExports.get(fname);
    const boxedSet = ctx._moduleExportBoxed.get(fname);
    const localCells = new Map();
    const expCells = new Map();

    for (const ex of meta.localExports) {
      if (ex.isDefaultExpr) {
        if (isForward) {
          const cellReg = allocPreCell();
          ctx._preAllocatedModuleDefaultCell.set(fname, cellReg);
          exportsMap['default'] = cellReg;
          boxedSet.add('default');
        }
        continue;
      }
      const needsPreBox = isForward || ex.isSpecifier || !!(boxedInAst && boxedInAst.has(ex.localName));
      if (!needsPreBox) continue;
      ensureBoxedInAst(ast, ex.localName);
      let cellReg = localCells.get(ex.localName);
      if (cellReg == null) {
        cellReg = allocPreCell();
        localCells.set(ex.localName, cellReg);
      }
      exportsMap[ex.exportName] = cellReg;
      boxedSet.add(ex.exportName);
    }
    if (isForward) {
      for (const ea of meta.exportAlls) {
        if (ea.exportName != null && exportsMap[ea.exportName] == null) {
          const cellReg = allocPreCell();
          expCells.set(ea.exportName, cellReg);
          exportsMap[ea.exportName] = cellReg;
          boxedSet.add(ea.exportName);
        }
      }
    }
    if (localCells.size > 0) ctx._preAllocatedModuleCells.set(fname, localCells);
    if (expCells.size > 0) ctx._preAllocatedModuleExportCells.set(fname, expCells);
  }

  // Fixed-point propagation of pre-allocated cells through re-exports so cyclic
  // imports through barrel modules also receive live ClosureCells.
  let changed = true;
  let guard = parsedFiles.length + 2;
  while (changed && guard-- > 0) {
    changed = false;
    for (const { fname } of parsedFiles) {
      const meta = metaByFile.get(fname);
      if (!meta) continue;
      const exportsMap = ctx._moduleExports.get(fname);
      const boxedSet = ctx._moduleExportBoxed.get(fname);
      for (const re of meta.reExports) {
        const depExports = ctx._moduleExports.get(re.targetFile);
        const depBoxed = ctx._moduleExportBoxed.get(re.targetFile);
        if (depExports && depExports[re.localName] != null && exportsMap[re.exportName] == null) {
          exportsMap[re.exportName] = depExports[re.localName];
          if (depBoxed && depBoxed.has(re.localName)) boxedSet.add(re.exportName);
          changed = true;
        }
      }
      for (const ea of meta.exportAlls) {
        if (ea.exportName != null) continue;
        const depExports = ctx._moduleExports.get(ea.targetFile);
        const depBoxed = ctx._moduleExportBoxed.get(ea.targetFile);
        if (!depExports) continue;
        for (const k in depExports) {
          if (k === 'default' || depExports[k] == null) continue;
          if (exportsMap[k] == null) {
            exportsMap[k] = depExports[k];
            if (depBoxed && depBoxed.has(k)) boxedSet.add(k);
            changed = true;
          }
        }
      }
    }
  }
}

// Apply WHATWG Import Map `scopes` (longest prefix match on `fromFile`) and
// top-level `imports` (exact match, then longest trailing-`/` prefix match).
function applyImportMap(fromFile, specifier, importMap) {
  if (!importMap || !specifier) return specifier;
  const matchTable = (table, spec) => {
    if (!table || typeof table !== 'object') return null;
    if (Object.prototype.hasOwnProperty.call(table, spec) && typeof table[spec] === 'string') {
      return table[spec];
    }
    let bestPrefix = null;
    for (const k in table) {
      if (k.endsWith('/') && spec.startsWith(k) && typeof table[k] === 'string') {
        if (bestPrefix === null || k.length > bestPrefix.length) bestPrefix = k;
      }
    }
    if (bestPrefix !== null) {
      return table[bestPrefix] + spec.slice(bestPrefix.length);
    }
    return null;
  };
  const normFrom = String(fromFile || '').replace(/\\/g, '/').replace(/^\/+/, '');
  if (importMap.scopes && typeof importMap.scopes === 'object') {
    const scopeKeys = Object.keys(importMap.scopes).sort((a, b) => b.length - a.length);
    for (let i = 0; i < scopeKeys.length; i++) {
      const sk = scopeKeys[i];
      const normSk = sk.replace(/^\/+/, '');
      if (normFrom === normSk || (normSk.endsWith('/') && normFrom.startsWith(normSk))) {
        const hit = matchTable(importMap.scopes[sk], specifier);
        if (hit !== null) return hit;
      }
    }
  }
  const topHit = matchTable(importMap.imports, specifier);
  return topHit !== null ? topHit : specifier;
}

// Pure path resolution for local ES module relative/root-relative specifiers,
// HTML `<script type="importmap">` mappings, and fetched remote URL modules.
// Returns the matching key in `fileSet` (a Set or plain Object) or null.
function resolveRelativeModulePath(fromFile, specifier, fileSet, importMap, opts) {
  if (!specifier || !fileSet) return null;
  let cleaned = String(specifier).trim();
  if (!cleaned) return null;
  const hasFile = (k) => (fileSet instanceof Set ? fileSet.has(k) : Object.prototype.hasOwnProperty.call(fileSet, k));

  // Explicit specifier -> target path mapping populated by external loaders
  // (`loadExternal` / Node disk `fetchExternal`) during preparation.
  if (opts && opts.resolvedSpecifiers) {
    const mappedKey = opts.resolvedSpecifiers.get((fromFile || '') + '\0' + cleaned);
    if (mappedKey && hasFile(mappedKey)) return mappedKey;
  }

  // Direct hit (e.g. a fetched external URL `https://cdn.example/lib.js`
  // or custom-loaded package specifier already present in `fileSet`).
  if (hasFile(cleaned)) return cleaned;

  // Apply `<script type="importmap">` mappings (normalized project paths or URLs).
  if (importMap) {
    const mapped = applyImportMap(fromFile, cleaned, importMap);
    if (mapped && mapped !== cleaned) {
      cleaned = mapped.trim();
      if (opts && opts.resolvedSpecifiers) {
        const mappedExtKey = opts.resolvedSpecifiers.get((fromFile || '') + '\0' + cleaned);
        if (mappedExtKey && hasFile(mappedExtKey)) return mappedExtKey;
      }
      if (hasFile(cleaned)) return cleaned;
    }
  }

  // Remote URL or relative import inside a fetched remote URL module.
  if (isHttpUrl(cleaned) || cleaned.startsWith('//') || isHttpUrl(fromFile)) {
    const resolvedUrl = resolveExternalUrl(cleaned, fromFile, null, 'es-import');
    if (resolvedUrl && hasFile(resolvedUrl)) return resolvedUrl;
    if (!cleaned.startsWith('./') && !cleaned.startsWith('../') && !cleaned.startsWith('/')) {
      return null;
    }
  }

  const readJson = (opts && (opts.jsonFiles || !(fileSet instanceof Set)))
    ? (jsonPath) => {
        let raw = null;
        if (opts.jsonFiles && Object.prototype.hasOwnProperty.call(opts.jsonFiles, jsonPath)) {
          raw = opts.jsonFiles[jsonPath];
        } else if (!(fileSet instanceof Set) && Object.prototype.hasOwnProperty.call(fileSet, jsonPath) &&
                   typeof fileSet[jsonPath] === 'string') {
          raw = fileSet[jsonPath];
        }
        if (typeof raw !== 'string') return null;
        const parsed = parseJsonSafe(raw);
        return (parsed.ok && parsed.value && typeof parsed.value === 'object' && !Array.isArray(parsed.value))
          ? parsed.value
          : null;
      }
    : null;

  // Private `#subpath` package imports (`package.json#imports`) and bare package
  // specifiers (`"pkg"`, `"@scope/pkg/sub"`): resolve via Node rules when enabled.
  if (cleaned.startsWith('#')) {
    if (opts && opts.nodeModules) {
      return resolvePackageImportsInMemory(fromFile, cleaned, hasFile, readJson, opts);
    }
    return null;
  }
  if (!cleaned.startsWith('./') && !cleaned.startsWith('../') && !cleaned.startsWith('/')) {
    if (opts && opts.nodeModules) {
      return resolveNodePackageInMemory(fromFile, cleaned, hasFile, readJson, opts);
    }
    return null;
  }
  const qIdx = cleaned.indexOf('?');
  if (qIdx >= 0) cleaned = cleaned.slice(0, qIdx);
  const hIdx = cleaned.indexOf('#');
  if (hIdx >= 0) cleaned = cleaned.slice(0, hIdx);
  if (!cleaned || /\.node$/i.test(cleaned)) return null;
  const isRootRel = cleaned.startsWith('/');
  const baseParts = isRootRel
    ? []
    : String(fromFile || '').replace(/\\/g, '/').split('/').slice(0, -1);
  const relParts = cleaned.replace(/\\/g, '/').split('/');
  const out = baseParts.slice();
  for (const seg of relParts) {
    if (!seg || seg === '.') continue;
    if (seg === '..') {
      if (out.length > 0) out.pop();
    } else {
      out.push(seg);
    }
  }
  const base = out.join('/');
  if (!base) return null;
  const fileCandidates = [
    base,
    base + '.js',
    base + '.mjs',
    base + '.cjs',
  ];
  if (opts && opts.allowJson) fileCandidates.push(base + '.json');
  for (const c of fileCandidates) {
    if (hasFile(c)) return c;
  }
  if (opts && opts.nodeModules) {
    return resolveDirectoryEntryInMemory(base, hasFile, readJson, opts);
  }
  const dirCandidates = [
    base + '/index.js',
    base + '/index.mjs',
    base + '/index.cjs',
  ];
  if (opts && opts.allowJson) dirCandidates.push(base + '/index.json');
  for (const c of dirCandidates) {
    if (hasFile(c)) return c;
  }
  return null;
}

function ensureModuleExports(ctx, fname) {
  if (!ctx._moduleExports) ctx._moduleExports = new Map();
  let map = ctx._moduleExports.get(fname);
  if (!map) {
    map = Object.create(null);
    ctx._moduleExports.set(fname, map);
  }
  return map;
}

function emitBoxReadGetter(ctx, cellReg, loc) {
  const fn = createFunction(ctx.module, null, []);
  fn.parentId = ctx.fn ? ctx.fn.id : null;
  fn.location = loc;
  fn._strict = true;
  const entry = createBlock(ctx.module);
  fn.cfg = { entry: entry.id, exit: entry.id, blocks: new Map([[entry.id, entry]]) };
  const innerCellReg = newRegister(ctx.module);
  const valReg = newRegister(ctx.module);
  emit(ctx.module, entry, {
    op: OP.GET_PROP, dest: valReg, object: innerCellReg, propName: 'v',
  }, loc);
  emit(ctx.module, entry, { op: OP.RETURN, value: valReg }, loc);
  fn.returns.push(valReg);
  fn.captures = [{
    name: '<ns_cell>',
    slotKey: null,
    frameId: null,
    outerReg: cellReg,
    innerReg: innerCellReg,
    definingFn: ctx.module.top,
    tdzAtCapture: false,
    boxed: false,
  }];
  const dest = newRegister(ctx.module);
  const funcInstr = {
    op: OP.FUNC,
    dest,
    functionId: fn.id,
    captures: [],
    _emitScope: null,
  };
  emit(ctx.module, ctx.currentBlock, funcInstr, loc);
  fn._funcInstr = funcInstr;
  fn._funcInstrs.push(funcInstr);
  return dest;
}

function allocNamespaceObjectReg(ctx, depExports, depBoxed, loc) {
  const dest = newRegister(ctx.module);
  const fields = new Map();
  const getters = new Map();
  for (const k in depExports) {
    if (depExports[k] == null) continue;
    if (depBoxed && depBoxed.has(k)) {
      const getterReg = emitBoxReadGetter(ctx, depExports[k], loc);
      getters.set(k, getterReg);
    } else {
      fields.set(k, depExports[k]);
    }
  }
  const allocInstr = { op: OP.ALLOC, dest, kind: 'Object', fields };
  if (getters.size > 0) allocInstr.getters = getters;
  emit(ctx.module, ctx.currentBlock, allocInstr, loc);
  return dest;
}

// --- Class lowering -----------------------------------------------------
//
// A class desugars into:
//   1. A heap-allocated Class object (`classObjReg`) storing:
//        meta.ctor           — constructor closure
//        meta.parent         — parent class register (when `extends` is present)
//        protoFields/Getters/Setters/Symbols/Privates — instance members
//                              (installed root-to-leaf on instances by applyNew
//                              and resolved by `super.m`)
//        fields/getters/setters/privates — static methods & static fields
//   2. A constructor function whose body runs instance field
//      initializers (placed after top-level `super(...)` when
//      present) and the user constructor body.
//   3. Static initialization blocks (`static { ... }`) invoked in
//      source order with `this` bound to `classObjReg`.

// Helper: detect whether a constructor body contains an explicit
// `super(...)` call (stopping at nested function boundaries),
// and return the top-level statement index of the first one (or -1).
function findSuperCallInfo(stmts) {
  let hasSuper = false;
  let firstTopIdx = -1;
  for (let idx = 0; idx < stmts.length; idx++) {
    const stack = [stmts[idx]];
    let foundHere = false;
    while (stack.length > 0) {
      const n = stack.pop();
      if (!n || typeof n !== 'object') continue;
      if (n.type === 'FunctionDeclaration' || n.type === 'FunctionExpression' ||
          n.type === 'ArrowFunctionExpression' || n.type === 'ClassDeclaration' ||
          n.type === 'ClassExpression') {
        continue;
      }
      if (n.type === 'CallExpression' && n.callee && n.callee.type === 'Super') {
        foundHere = true;
        break;
      }
      const keys = childKeys(n);
      for (let ki = 0; ki < keys.length; ki++) {
        const v = n[keys[ki]];
        if (!v || typeof v !== 'object') continue;
        if (Array.isArray(v)) {
          for (let i = v.length - 1; i >= 0; i--) {
            if (v[i] && typeof v[i] === 'object') stack.push(v[i]);
          }
        } else {
          stack.push(v);
        }
      }
    }
    if (foundHere) {
      hasSuper = true;
      if (firstTopIdx === -1) firstTopIdx = idx;
    }
  }
  return { hasSuper, firstTopIdx };
}

function resolvePropTarget(ctx, propName) {
  if (typeof propName !== 'string' || !propName.startsWith('#')) {
    return { propName, propKind: undefined };
  }
  const stack = ctx._privateScopeStack;
  if (stack) {
    for (let i = stack.length - 1; i >= 0; i--) {
      if (stack[i] && stack[i].names && stack[i].names.has(propName)) {
        return { propName: stack[i].id + ':' + propName, propKind: 'private' };
      }
    }
  }
  return { propName, propKind: 'private' };
}

function isPrivateMemberKey(m) {
  return !!(m && !m.computed && m.key && m.key.type === 'Identifier' &&
    typeof m.key.name === 'string' && m.key.name.startsWith('#'));
}

// Resolve a class member with a static key into its disjoint compartment
// target `{ propName, propKind }` so instance/static methods, accessors,
// fields, and private members never collide with ordinary page properties.
function resolveClassMemberTarget(ctx, m, keyName, isInstance) {
  const isPriv = isPrivateMemberKey(m);
  const accKind = (m.type === 'MethodDefinition' && isAccessorKind(m.kind)) ? m.kind : null;
  if (isPriv) {
    const resolved = resolvePropTarget(ctx, keyName);
    if (isInstance) {
      return {
        propName: resolved.propName,
        propKind: accKind === 'get' ? 'protoPrivateGetter'
          : (accKind === 'set' ? 'protoPrivateSetter' : 'protoPrivate'),
      };
    }
    return {
      propName: resolved.propName,
      propKind: accKind === 'get' ? 'privateGetter'
        : (accKind === 'set' ? 'privateSetter' : 'private'),
    };
  }
  if (isInstance) {
    return {
      propName: keyName,
      propKind: accKind === 'get' ? 'protoGetter'
        : (accKind === 'set' ? 'protoSetter' : 'proto'),
    };
  }
  return {
    propName: keyName,
    propKind: accKind === 'get' ? 'getter'
      : (accKind === 'set' ? 'setter' : undefined),
  };
}

function staticKeyNameOf(m) {
  if (!m || !m.key || m.computed) return null;
  if (m.key.type === 'Identifier') return m.key.name;
  if (m.key.type === 'Literal') return String(m.key.value);
  return null;
}

// Synthesis helpers for the class desugaring — build tiny AST
// snippets that mirror `this.key = value;`. Because the class
// desugaring creates nodes programmatically, we leave `loc` as
// null: locFromNode returns a safe `{file: filename, line: 0,
// ...}` placeholder when loc is absent.
function mkExprStmt(expr) {
  return {
    type: 'ExpressionStatement',
    expression: expr,
    loc: null,
    start: 0, end: 0,
  };
}

function mkAssignThis(key, valueNode /*, loc */) {
  return {
    type: 'AssignmentExpression',
    operator: '=',
    isDefineField: true,
    left: {
      type: 'MemberExpression',
      object: { type: 'ThisExpression', loc: null, start: 0, end: 0 },
      property: { type: 'Identifier', name: key, loc: null, start: 0, end: 0 },
      computed: false,
      optional: false,
      loc: null, start: 0, end: 0,
    },
    right: valueNode,
    loc: null, start: 0, end: 0,
  };
}

function mkAssignThisComputed(keyExpr, valueNode) {
  return {
    type: 'AssignmentExpression',
    operator: '=',
    isDefineField: true,
    left: {
      type: 'MemberExpression',
      object: { type: 'ThisExpression', loc: null, start: 0, end: 0 },
      property: keyExpr,
      computed: true,
      optional: false,
      loc: null, start: 0, end: 0,
    },
    right: valueNode,
    loc: null, start: 0, end: 0,
  };
}

// createHoistedFunctionShell — creates the function record + CFG
// entry + reserved destination register WITHOUT pushing body tasks.
// Used by hoist_decls so FunctionDeclaration bodies are lowered
// later at their source-order declaration point (inside enclosing
// block-scoped let/const frames).
function createHoistedFunctionShell(ctx, node, loc) {
  const params = (node.params || []).map(p =>
    p && p.type === 'Identifier' ? p.name : null
  );
  const fn = createFunction(ctx.module, node.id && node.id.name, params);
  fn.parentId = ctx.fn ? ctx.fn.id : null;
  fn.paramNodes = (node.params || []).slice();
  fn.isAsync = !!node.async;
  fn.isGenerator = !!node.generator;
  fn.location = loc;
  fn._astNode = node;
  if (ctx._analyzedFnNodes && ctx._analyzedFnNodes.has(node) &&
      !(ctx._fnsWithInnerFn && ctx._fnsWithInnerFn.has(node))) {
    fn._noInnerFn = true;
  }
  // Strictness is lexical, except for dynamically compiled code (`new Function`,
  // string timers, indirect eval) which per ECMA-262 §11.2.2 / §20.2.1.1.1
  // never inherits caller strictness and is strict only via its own prologue.
  fn._strict = (!node._nonInheritingStrict && !!ctx._strict) ||
    !!(node.body && node.body.type === 'BlockStatement' && hasUseStrictDirective(node.body.body));
  const fnEntry = createBlock(ctx.module);
  fn.cfg = { entry: fnEntry.id, exit: null, blocks: new Map([[fnEntry.id, fnEntry]]) };
  const dest = newRegister(ctx.module);
  return { fn, dest, bodyLowered: false };
}

function enqueueFunctionBody(ctx, fn, node) {
  ctx._work.push({ kind: 'leave_function', fn });
  if (node.body && node.body.type === 'BlockStatement') {
    for (let i = node.body.body.length - 1; i >= 0; i--) {
      ctx._work.push({ kind: 'after_stmt' });
      ctx._work.push({ kind: 'lower_stmt', node: node.body.body[i] });
    }
    ctx._work.push({ kind: 'hoist_decls', bodyNodes: node.body.body });
  }
  ctx._work.push({ kind: 'enter_function', fn });
}

function reserveFunctionShell(ctx, node, loc) {
  const shell = createHoistedFunctionShell(ctx, node, loc);
  shell.bodyLowered = true;
  enqueueFunctionBody(ctx, shell.fn, node);
  return shell;
}

// Resolve `this` inside a regular function (OP.GET_THIS) or an
// arrow function (lexical `this` captured from the nearest
// enclosing non-arrow function's `thisReg`).
function emitThisExpr(ctx, loc) {
  if (ctx.fn && ctx.fn.isArrow && ctx._funcStack && ctx._funcStack.length > 0) {
    let hostIdx = -1;
    for (let i = ctx._funcStack.length - 1; i >= 0; i--) {
      if (!ctx._funcStack[i].fn.isArrow) {
        hostIdx = i;
        break;
      }
    }
    if (hostIdx >= 0 && ctx._funcStack[hostIdx].fn !== ctx.module.top) {
      const hostFn = ctx._funcStack[hostIdx].fn;
      const hostScope = ctx._funcStack[hostIdx].scope;
      if (hostFn.thisReg == null) {
        hostFn.thisReg = newRegister(ctx.module);
      }
      if (lookupBinding(hostScope, '<lexical_this>') == null) {
        defineHoisted(hostScope, '<lexical_this>', hostFn.thisReg, BIND.CONST);
      }
      const capReg = tryCaptureFromOuterScope(ctx, '<lexical_this>', loc);
      if (capReg != null) return capReg;
    }
  }
  const dest = newRegister(ctx.module);
  emit(ctx.module, ctx.currentBlock, { op: OP.GET_THIS, dest }, loc);
  return dest;
}

// Resolve `new.target` inside a regular function/constructor
// (OP.GET_THIS with isNewTarget: true) or lexically from an enclosing
// non-arrow function when referenced inside an arrow function.
function emitNewTargetExpr(ctx, loc) {
  if (ctx.fn && ctx.fn.isArrow && ctx._funcStack && ctx._funcStack.length > 0) {
    let hostIdx = -1;
    for (let i = ctx._funcStack.length - 1; i >= 0; i--) {
      if (!ctx._funcStack[i].fn.isArrow) {
        hostIdx = i;
        break;
      }
    }
    if (hostIdx >= 0 && ctx._funcStack[hostIdx].fn !== ctx.module.top) {
      const hostFn = ctx._funcStack[hostIdx].fn;
      const hostScope = ctx._funcStack[hostIdx].scope;
      if (hostFn.newTargetReg == null) {
        hostFn.newTargetReg = newRegister(ctx.module);
      }
      if (lookupBinding(hostScope, '<lexical_new_target>') == null) {
        defineHoisted(hostScope, '<lexical_new_target>', hostFn.newTargetReg, BIND.CONST);
      }
      const capReg = tryCaptureFromOuterScope(ctx, '<lexical_new_target>', loc);
      if (capReg != null) return capReg;
    }
  }
  const dest = newRegister(ctx.module);
  emit(ctx.module, ctx.currentBlock, { op: OP.GET_THIS, dest, isNewTarget: true }, loc);
  return dest;
}

// Find the enclosing non-arrow function (or current function) that carries
// `_superBindingName` (for class constructors, methods, static blocks, and
// field initializers).
function findSuperOwnerFn(ctx) {
  if (ctx.fn && ctx.fn._superBindingName) return ctx.fn;
  if (ctx.fn && !ctx.fn.isArrow) return null;
  if (ctx._funcStack) {
    for (let i = ctx._funcStack.length - 1; i >= 0; i--) {
      const f = ctx._funcStack[i].fn;
      if (f && f._superBindingName) return f;
      if (f && !f.isArrow) break;
    }
  }
  return null;
}

// Resolve `super` for either a class constructor/method (`isProtoObj: false`,
// returning the parent class object register), a static class member/field/block
// (`isProtoObj: true`, reading static properties directly on the parent class),
// or an object-literal method (`isProtoObj: true`, reading `[[HomeObject]].__proto__`
// per ECMA-262 §13.3.7.1, falling back to `this.__proto__` if unavailable).
function resolveSuperTarget(ctx, loc) {
  const owner = findSuperOwnerFn(ctx);
  if (owner) {
    const superClassReg = resolveSuperClassReg(ctx, loc);
    if (superClassReg != null) {
      return { reg: superClassReg, isProtoObj: !!owner._isStaticMember };
    }
  }
  let objMethodFn = (ctx.fn && ctx.fn._isObjectMethod) ? ctx.fn : null;
  if (!objMethodFn && ctx.fn && ctx.fn.isArrow && ctx._funcStack) {
    for (let i = ctx._funcStack.length - 1; i >= 0; i--) {
      const f = ctx._funcStack[i].fn;
      if (f && f._isObjectMethod) { objMethodFn = f; break; }
      if (f && !f.isArrow) break;
    }
  }
  if (objMethodFn) {
    let baseObjReg = null;
    if (objMethodFn._homeObjectBindingName) {
      let b = lookupBinding(ctx.scope, objMethodFn._homeObjectBindingName);
      if (b && b.reg != null) {
        baseObjReg = b.boxed ? emitReadBox(ctx, b, loc) : b.reg;
      } else {
        const capReg = tryCaptureFromOuterScope(ctx, objMethodFn._homeObjectBindingName, loc);
        if (capReg != null) {
          b = lookupBinding(ctx.scope, objMethodFn._homeObjectBindingName);
          baseObjReg = (b && b.boxed) ? emitReadBox(ctx, b, loc) : capReg;
        }
      }
    }
    if (baseObjReg == null) baseObjReg = emitThisExpr(ctx, loc);
    const protoReg = newRegister(ctx.module);
    emit(ctx.module, ctx.currentBlock, {
      op: OP.GET_PROP, dest: protoReg, object: baseObjReg, propName: '__proto__',
    }, loc);
    return { reg: protoReg, isProtoObj: true };
  }
  return null;
}

// Resolve the parent class register for `super` / `super.method`
// inside a class constructor or method (walking enclosing arrow
// functions if `super` is referenced inside an arrow inside a method).
function resolveSuperClassReg(ctx, loc) {
  const owner = findSuperOwnerFn(ctx);
  const superName = owner ? owner._superBindingName : null;
  if (!superName) return null;
  const existing = lookupName(ctx.scope, superName);
  if (existing != null) return existing;
  return tryCaptureFromOuterScope(ctx, superName, loc);
}

function createClassesModules(hooks) {
  function lowerImportDeclaration(ctx, node, loc) {
    const spec = node.source && typeof node.source.value === 'string' ? node.source.value : '';
    const targetFile = resolveRelativeModulePath(ctx.filename, spec, ctx._projectFileSet, ctx._importMap, ctx._moduleResolveOpts);
    const cjsExpReg = (targetFile && ctx._cjsModuleExportsReg) ? ctx._cjsModuleExportsReg.get(targetFile) : null;
    const specs = node.specifiers || [];
    if (cjsExpReg != null) {
      for (const s of specs) {
        if (!s || !s.local || !s.local.name) continue;
        if (s.type === 'ImportDefaultSpecifier') {
          defineLexical(ctx.scope, s.local.name, cjsExpReg, BIND.CONST);
        } else if (s.type === 'ImportNamespaceSpecifier') {
          const nsReg = newRegister(ctx.module);
          emit(ctx.module, ctx.currentBlock, {
            op: OP.ALLOC,
            dest: nsReg,
            kind: 'Object',
            fields: new Map([['default', cjsExpReg]]),
            spreads: [cjsExpReg],
            entries: [
              { kind: 'spread', reg: cjsExpReg },
              { kind: 'prop', key: 'default', valReg: cjsExpReg },
            ],
          }, loc);
          defineLexical(ctx.scope, s.local.name, nsReg, BIND.CONST);
        } else if (s.type === 'ImportSpecifier') {
          const impName = exportNameOf(s.imported) || s.local.name;
          if (impName === 'default') {
            defineLexical(ctx.scope, s.local.name, cjsExpReg, BIND.CONST);
          } else {
            const propDest = newRegister(ctx.module);
            emit(ctx.module, ctx.currentBlock, {
              op: OP.GET_PROP,
              dest: propDest,
              object: cjsExpReg,
              propName: impName,
            }, loc);
            defineLexical(ctx.scope, s.local.name, propDest, BIND.CONST);
          }
        }
      }
      return;
    }
    const depExports = (targetFile && ctx._moduleExports) ? ctx._moduleExports.get(targetFile) : null;
    if (!depExports) {
      // External or unbundled module import: emit an explicit soundness
      // assumption so callers see the boundary, and bind each imported
      // identifier to an Opaque register so downstream code still walks.
      const baseDest = newRegister(ctx.module);
      emit(ctx.module, ctx.currentBlock, {
        op: OP.OPAQUE,
        dest: baseDest,
        reason: REASONS.UNIMPLEMENTED,
        details: 'unresolved external module import: ' + JSON.stringify(spec),
        affects: null,
        moduleSpecifier: spec,
      }, loc);
      for (const s of specs) {
        if (!s || !s.local || !s.local.name) continue;
        if (s.type === 'ImportSpecifier') {
          const impName = (s.imported && s.imported.type === 'Identifier')
            ? s.imported.name
            : (s.imported && s.imported.type === 'Literal' ? String(s.imported.value) : s.local.name);
          const propDest = newRegister(ctx.module);
          emit(ctx.module, ctx.currentBlock, {
            op: OP.GET_PROP,
            dest: propDest,
            object: baseDest,
            propName: impName,
          }, loc);
          defineLexical(ctx.scope, s.local.name, propDest, BIND.CONST);
        } else {
          defineLexical(ctx.scope, s.local.name, baseDest, BIND.CONST);
        }
      }
      return;
    }
    const depBoxed = (targetFile && ctx._moduleExportBoxed) ? ctx._moduleExportBoxed.get(targetFile) : null;
    for (const s of specs) {
      if (!s || !s.local || !s.local.name) continue;
      if (s.type === 'ImportNamespaceSpecifier') {
        const nsReg = allocNamespaceObjectReg(ctx, depExports, depBoxed, loc);
        defineLexical(ctx.scope, s.local.name, nsReg, BIND.CONST);
      } else if (s.type === 'ImportDefaultSpecifier') {
        let reg = depExports['default'];
        const isBoxed = !!(depBoxed && depBoxed.has('default'));
        if (reg == null) {
          reg = newRegister(ctx.module);
          emit(ctx.module, ctx.currentBlock, {
            op: OP.CONST, dest: reg, value: undefined,
          }, loc);
        }
        defineLexical(ctx.scope, s.local.name, reg, BIND.CONST, isBoxed);
      } else if (s.type === 'ImportSpecifier') {
        const impName = exportNameOf(s.imported) || s.local.name;
        let reg = depExports[impName];
        const isBoxed = !!(depBoxed && depBoxed.has(impName));
        if (reg == null) {
          reg = newRegister(ctx.module);
          emit(ctx.module, ctx.currentBlock, {
            op: OP.CONST, dest: reg, value: undefined,
          }, loc);
        }
        defineLexical(ctx.scope, s.local.name, reg, BIND.CONST, isBoxed);
      }
    }
  }

  function lowerExportNamedDeclaration(ctx, node, loc) {
    const exportsMap = ensureModuleExports(ctx, ctx.filename);
    const boxedSet = ctx._moduleExportBoxed ? ctx._moduleExportBoxed.get(ctx.filename) : null;
    if (node.declaration) {
      ctx._work.push({ kind: 'record_named_export_decl', decl: node.declaration, fname: ctx.filename });
      ctx._work.push({ kind: 'lower_stmt', node: node.declaration });
      return;
    }
    const specs = node.specifiers || [];
    if (node.source && typeof node.source.value === 'string') {
      const targetFile = resolveRelativeModulePath(ctx.filename, node.source.value, ctx._projectFileSet, ctx._importMap, ctx._moduleResolveOpts);
      const cjsExpReg = (targetFile && ctx._cjsModuleExportsReg) ? ctx._cjsModuleExportsReg.get(targetFile) : null;
      if (cjsExpReg != null) {
        for (const s of specs) {
          const localName = exportNameOf(s && s.local);
          const expName = exportNameOf(s && s.exported);
          if (localName == null || expName == null) continue;
          if (localName === 'default') {
            exportsMap[expName] = cjsExpReg;
          } else {
            const propDest = newRegister(ctx.module);
            emit(ctx.module, ctx.currentBlock, {
              op: OP.GET_PROP, dest: propDest, object: cjsExpReg, propName: localName,
            }, loc);
            exportsMap[expName] = propDest;
          }
        }
        return;
      }
      const depExports = (targetFile && ctx._moduleExports) ? ctx._moduleExports.get(targetFile) : null;
      if (!depExports) {
        const dest = newRegister(ctx.module);
        emit(ctx.module, ctx.currentBlock, {
          op: OP.OPAQUE,
          dest,
          reason: REASONS.UNIMPLEMENTED,
          details: 'unresolved external module re-export: ' + JSON.stringify(node.source.value),
          affects: null,
        }, loc);
        for (const s of specs) {
          const expName = exportNameOf(s && s.exported);
          if (expName != null) exportsMap[expName] = dest;
        }
        return;
      }
      const depBoxed = (targetFile && ctx._moduleExportBoxed) ? ctx._moduleExportBoxed.get(targetFile) : null;
      for (const s of specs) {
        const localName = exportNameOf(s && s.local);
        const expName = exportNameOf(s && s.exported);
        if (localName == null || expName == null) continue;
        if (depExports[localName] != null) {
          exportsMap[expName] = depExports[localName];
          if (depBoxed && depBoxed.has(localName) && boxedSet) {
            boxedSet.add(expName);
          }
        }
      }
      return;
    }
    for (const s of specs) {
      const localName = exportNameOf(s && s.local);
      const expName = exportNameOf(s && s.exported);
      if (localName == null || expName == null) continue;
      const b = lookupBinding(ctx.scope, localName);
      if (b && b.reg != null) {
        exportsMap[expName] = b.reg;
        if (b.boxed && boxedSet) boxedSet.add(expName);
      }
    }
  }

  function lowerExportDefaultDeclaration(ctx, node, loc) {
    const exportsMap = ensureModuleExports(ctx, ctx.filename);
    const decl = node.declaration;
    if (!decl) return;
    if ((decl.type === 'FunctionDeclaration' || decl.type === 'ClassDeclaration') &&
        decl.id && decl.id.name) {
      ctx._work.push({ kind: 'record_default_export_decl', name: decl.id.name, fname: ctx.filename });
      ctx._work.push({ kind: 'lower_stmt', node: decl });
      return;
    }
    const reg = hooks.lowerExpression(ctx, decl);
    const preDefaultCell = ctx._preAllocatedModuleDefaultCell && ctx._preAllocatedModuleDefaultCell.get(ctx.filename);
    if (preDefaultCell != null) {
      emit(ctx.module, ctx.currentBlock, {
        op: OP.SET_PROP, object: preDefaultCell, propName: 'v', value: reg,
      }, loc);
      exportsMap['default'] = preDefaultCell;
      const boxedSet = ctx._moduleExportBoxed ? ctx._moduleExportBoxed.get(ctx.filename) : null;
      if (boxedSet) boxedSet.add('default');
    } else {
      exportsMap['default'] = reg;
    }
  }

  function lowerExportAllDeclaration(ctx, node, loc) {
    const exportsMap = ensureModuleExports(ctx, ctx.filename);
    const boxedSet = ctx._moduleExportBoxed ? ctx._moduleExportBoxed.get(ctx.filename) : null;
    const spec = node.source && typeof node.source.value === 'string' ? node.source.value : '';
    const targetFile = resolveRelativeModulePath(ctx.filename, spec, ctx._projectFileSet, ctx._importMap, ctx._moduleResolveOpts);
    const depExports = (targetFile && ctx._moduleExports) ? ctx._moduleExports.get(targetFile) : null;
    if (!depExports) {
      const dest = newRegister(ctx.module);
      emit(ctx.module, ctx.currentBlock, {
        op: OP.OPAQUE,
        dest,
        reason: REASONS.UNIMPLEMENTED,
        details: 'unresolved external module export *: ' + JSON.stringify(spec),
        affects: null,
      }, loc);
      const expName = exportNameOf(node.exported);
      if (expName != null) exportsMap[expName] = dest;
      return;
    }
    const depBoxed = (targetFile && ctx._moduleExportBoxed) ? ctx._moduleExportBoxed.get(targetFile) : null;
    const expName = exportNameOf(node.exported);
    if (expName != null) {
      const nsReg = allocNamespaceObjectReg(ctx, depExports, depBoxed, loc);
      const preExpCells = ctx._preAllocatedModuleExportCells && ctx._preAllocatedModuleExportCells.get(ctx.filename);
      const preCell = preExpCells ? preExpCells.get(expName) : null;
      if (preCell != null) {
        emit(ctx.module, ctx.currentBlock, {
          op: OP.SET_PROP, object: preCell, propName: 'v', value: nsReg,
        }, loc);
        exportsMap[expName] = preCell;
        if (boxedSet) boxedSet.add(expName);
      } else {
        exportsMap[expName] = nsReg;
      }
      return;
    }
    for (const k in depExports) {
      if (k === 'default') continue;
      exportsMap[k] = depExports[k];
      if (depBoxed && depBoxed.has(k) && boxedSet) boxedSet.add(k);
    }
  }

  function moduleEnterStep(ctx, task) {
    ctx.filename = task.fname;
    ctx._strict = true;   // module code is always strict
    pushFunctionFrame(ctx.scope, ctx.module, task.astNode || null);
    if (ctx._moduleExports && !ctx._moduleExports.has(task.fname)) {
      ctx._moduleExports.set(task.fname, Object.create(null));
    }
    if (ctx._moduleExportBoxed && !ctx._moduleExportBoxed.has(task.fname)) {
      ctx._moduleExportBoxed.set(task.fname, new Set());
    }
    const preCells = ctx._preAllocatedModuleCells && ctx._preAllocatedModuleCells.get(task.fname);
    if (preCells && preCells.size > 0) {
      const modIdx = ctx.scope.frames.length - 1;
      const modFrame = ctx.scope.frames[modIdx];
      for (const [localName, cellReg] of preCells) {
        setFrameBinding(ctx.scope, modIdx, localName, {
          reg: cellReg, kind: BIND.VAR, frameId: modFrame.id, boxed: true, tdz: true, preBoxed: true,
        });
      }
    }
    hooks.hoistDeclarationsStep(ctx, { bodyNodes: task.bodyNodes });
  }

  function moduleExitStep(ctx) {
    if (ctx.scope.frames.length > 0) {
      const dying = ctx.scope.frames[ctx.scope.frames.length - 1];
      hooks.emitDisposeForFrame(ctx, dying);
      if (ctx.fn) recordDyingFrameSlots(ctx.fn, dying);
    }
    popFrame(ctx.scope);
  }

  function recordNamedExportDeclStep(ctx, task) {
    const exportsMap = ensureModuleExports(ctx, task.fname);
    const boxedSet = ctx._moduleExportBoxed ? ctx._moduleExportBoxed.get(task.fname) : null;
    const decl = task.decl;
    if (decl && (decl.type === 'FunctionDeclaration' || decl.type === 'ClassDeclaration') &&
        decl.id && decl.id.name) {
      const b = lookupBinding(ctx.scope, decl.id.name);
      if (b && b.reg != null) {
        exportsMap[decl.id.name] = b.reg;
        if (b.boxed && boxedSet) boxedSet.add(decl.id.name);
      }
    } else if (decl && decl.type === 'VariableDeclaration') {
      const names = new Set();
      for (const d of decl.declarations || []) {
        if (d && d.id) collectPatternIdentifiers(d.id, names);
      }
      for (const nm of names) {
        const b = lookupBinding(ctx.scope, nm);
        if (b && b.reg != null) {
          exportsMap[nm] = b.reg;
          if (b.boxed && boxedSet) boxedSet.add(nm);
        }
      }
    }
  }

  function recordDefaultExportDeclStep(ctx, task) {
    const exportsMap = ensureModuleExports(ctx, task.fname);
    const boxedSet = ctx._moduleExportBoxed ? ctx._moduleExportBoxed.get(task.fname) : null;
    const b = lookupBinding(ctx.scope, task.name);
    if (b && b.reg != null) {
      exportsMap['default'] = b.reg;
      if (b.boxed && boxedSet) boxedSet.add('default');
    }
  }

  // Lower a class body once its optional `parentReg` has already
  // been evaluated (used by both ClassDeclaration and iterative
  // ClassExpression lowering). Returns `classObjReg`.
  function emitClassFromParent(ctx, node, parentReg, loc) {
    const className = node.id && node.id.name;
    const isDecl = node.type === 'ClassDeclaration';

    // If `extends` is present, bind a synthetic local holding the
    // parent class register so methods and constructor can capture
    // it for `super(...)` and `super.method(...)`.
    let superBindingName = null;
    if (parentReg != null) {
      superBindingName = '<super_class_' + (ctx._nextSuperId++) + '>';
      defineLexical(ctx.scope, superBindingName, parentReg, BIND.CONST);
    }

    const members = (node.body && node.body.body) || [];
    let ctorDef = null;
    const instanceMethods = [];
    const instanceFields = [];
    const staticItems = [];
    const privateNames = new Set();
    for (const m of members) {
      if (!m) continue;
      const rawKey = staticKeyNameOf(m);
      if (rawKey && isPrivateMemberKey(m)) privateNames.add(rawKey);
      if (m.type === 'MethodDefinition' && m.kind === 'constructor') {
        ctorDef = m;
        continue;
      }
      if (m.type === 'StaticBlock') {
        staticItems.push({ kind: 'block', m });
        continue;
      }
      if (m.type === 'MethodDefinition') {
        if (m.static) staticItems.push({ kind: 'member', m });
        else instanceMethods.push(m);
        continue;
      }
      if (m.type === 'PropertyDefinition') {
        if (m.static) staticItems.push({ kind: 'member', m });
        else instanceFields.push(m);
        continue;
      }
      if (m.type === 'UnimplementedClassMember') {
        ctx.assumptions.raise(
          REASONS.UNIMPLEMENTED,
          'class member kind `' + m.kind + '` not yet modeled',
          loc
        );
        continue;
      }
    }

    let privateScope = null;
    if (privateNames.size > 0) {
      ctx._nextPrivateClassId = (ctx._nextPrivateClassId || 0) + 1;
      privateScope = { id: 'c' + ctx._nextPrivateClassId, names: privateNames };
    }
    const outerPrivStack = ctx._privateScopeStack ? ctx._privateScopeStack.slice() : [];
    const classPrivStack = privateScope ? outerPrivStack.concat([privateScope]) : outerPrivStack;
    const savedPrivStack = ctx._privateScopeStack;
    ctx._privateScopeStack = classPrivStack;
    // All parts of a class are strict mode code.
    const savedStrict = ctx._strict;
    ctx._strict = true;

    // Build synthetic instance field assignments (`this.field = init`
    // or `this[computedKey] = init`). Instance methods live on
    // `classObjReg` in `protoFields`/`protoGetters`/`protoSetters`/
    // `protoSymbols`/`protoPrivates` and are installed onto instances
    // root-to-leaf by `applyNew` before constructors run.
    //
    // ClassDefinitionEvaluation evaluates every computed member key ONCE,
    // in source order, while the class is being defined — before any
    // static field initialiser or static block runs and long before a
    // constructor does. Each key is therefore lowered here into a
    // register; an instance field's key is additionally bound to a hidden
    // lexical so the constructor reads the definition-time value instead
    // of re-evaluating the key expression per instance.
    const computedKeyRegs = new Map();
    const instanceFieldKeyNames = new Map();
    for (const m of members) {
      if (!m || !m.computed || !m.key) continue;
      if (m.type !== 'MethodDefinition' && m.type !== 'PropertyDefinition') continue;
      const keyReg = hooks.lowerExpression(ctx, m.key);
      computedKeyRegs.set(m, keyReg);
      if (m.type === 'PropertyDefinition' && !m.static) {
        const hiddenKeyName = '<class_field_key_' + (ctx._nextSuperId++) + '>';
        defineLexical(ctx.scope, hiddenKeyName, keyReg, BIND.CONST);
        instanceFieldKeyNames.set(m, hiddenKeyName);
      }
    }

    const instanceFieldAssigns = [];
    for (const m of instanceFields) {
      const valueNode = m.value || { type: 'Literal', value: undefined };
      const keyName = staticKeyNameOf(m);
      if (keyName != null) {
        if (!isPrivateMemberKey(m) && keyName.startsWith('#')) {
          instanceFieldAssigns.push(mkExprStmt(mkAssignThisComputed(
            { type: 'Literal', value: keyName, loc: null, start: 0, end: 0 },
            valueNode
          )));
        } else {
          instanceFieldAssigns.push(mkExprStmt(mkAssignThis(keyName, valueNode, loc)));
        }
      } else if (instanceFieldKeyNames.has(m)) {
        const keyRef = {
          type: 'Identifier', name: instanceFieldKeyNames.get(m), loc: null, start: 0, end: 0,
        };
        instanceFieldAssigns.push(mkExprStmt(mkAssignThisComputed(keyRef, valueNode)));
      }
    }

    const origCtorBody = ctorDef && ctorDef.value && ctorDef.value.body
      && ctorDef.value.body.body
      ? ctorDef.value.body.body
      : [];
    const ctorParams = ctorDef && ctorDef.value ? ctorDef.value.params : [];
    const superInfo = parentReg != null
      ? findSuperCallInfo(origCtorBody)
      : { hasSuper: false, firstTopIdx: -1 };

    const syntheticBody = {
      type: 'BlockStatement',
      body: origCtorBody,
      loc: node.body ? node.body.loc : null,
      start: node.start || 0,
      end: node.end || 0,
    };

    const syntheticDecl = {
      type: 'FunctionDeclaration',
      id: className ? { type: 'Identifier', name: className, loc: node.id ? node.id.loc : null, start: node.id ? node.id.start : 0, end: node.id ? node.id.end : 0 } : null,
      params: ctorParams,
      body: syntheticBody,
      async: false,
      generator: false,
      loc: node.loc,
      start: node.start || 0,
      end: node.end || 0,
    };

    // Allocate the class object FIRST and bind `className` immediately
    // so methods/static blocks inside the class capture `classObjReg`.
    const classObjReg = newRegister(ctx.module);
    emit(ctx.module, ctx.currentBlock, {
      op: OP.ALLOC,
      dest: classObjReg,
      kind: 'Class',
      className: className || null,
      fields: new Map(),   // populated via SetProp below
    }, loc);

    // For ClassDeclaration, bind in the current lexical frame (or
    // update pre-bound TDZ slot). For named ClassExpression, store
    // the class object under a hidden synthetic binding and inject
    // `className` only into the class's own methods/ctor/static blocks
    // so outer scope is never polluted and `const C = class Foo {}`
    // binds `C` in the right frame.
    let classExprSelf = null;
    if (className) {
      if (isDecl) {
        bindOrWriteBox(ctx, ctx.scope.frames.length - 1, className, classObjReg, BIND.LET, loc);
      } else {
        const hiddenName = '<class_expr_' + (ctx._nextSuperId++) + '>';
        defineLexical(ctx.scope, hiddenName, classObjReg, BIND.CONST);
        classExprSelf = { name: className, hiddenName };
      }
    }

    // Instance field initializers evaluate in the class's enclosing lexical
    // scope (NOT inside the constructor's parameter/local scope) with `this`
    // bound to the newly created instance, `super`, `classExprSelf`, and
    // private names in scope. The constructor invokes this helper either at
    // entry (base class / default derived ctor) or right after `super(...)`.
    let initFieldsBindingName = null;
    if (instanceFieldAssigns.length > 0) {
      const initFieldsDecl = {
        type: 'FunctionDeclaration',
        id: null,
        params: [],
        body: {
          type: 'BlockStatement',
          body: instanceFieldAssigns,
          loc: node.body ? node.body.loc : null,
          start: node.start || 0,
          end: node.end || 0,
        },
        async: false,
        generator: false,
        loc: node.loc,
        start: node.start || 0,
        end: node.end || 0,
      };
      const initFieldsFnReg = lowerFunctionDecl(ctx, initFieldsDecl, loc, {
        bindOuter: false,
        superBindingName,
        classExprSelf,
        privateScopeStack: classPrivStack,
      });
      initFieldsBindingName = '<class_init_fields_' + (ctx._nextSuperId++) + '>';
      defineLexical(ctx.scope, initFieldsBindingName, initFieldsFnReg, BIND.CONST);
    }

    const ctorReg = lowerFunctionDecl(ctx, syntheticDecl, loc, {
      bindOuter: false,
      superBindingName,
      hasExplicitSuper: superInfo.hasSuper,
      classExprSelf,
      privateScopeStack: classPrivStack,
      origNode: ctorDef ? ctorDef.value : null,
      initFieldsBindingName,
      initFieldsAfterSuper: !!(parentReg != null && superInfo.hasSuper),
    });

    emit(ctx.module, ctx.currentBlock, {
      op: OP.SET_PROP,
      object: classObjReg,
      propName: 'ctor',
      propKind: 'meta',
      value: ctorReg,
    }, loc);
    if (parentReg != null) {
      emit(ctx.module, ctx.currentBlock, {
        op: OP.SET_PROP,
        object: classObjReg,
        propName: 'parent',
        propKind: 'meta',
        value: parentReg,
      }, loc);
    }

    // Emit instance methods (both static-key and computed-key, including
    // `[Symbol.iterator]()` and `get [k]()`) onto `classObjReg` in its
    // disjoint prototype compartments at class-definition time so `applyNew`
    // installs them root-to-leaf and `super` resolves ancestor methods cleanly.
    for (const m of instanceMethods) {
      if (!m.value) continue;
      const methodLoc = locFromNode(m, ctx.filename);
      const keyName = staticKeyNameOf(m);
      if (keyName != null) {
        const target = resolveClassMemberTarget(ctx, m, keyName, true);
        const methodReg = lowerFunctionExprNode(ctx, m.value, methodLoc, {
          superBindingName,
          classExprSelf,
          privateScopeStack: classPrivStack,
        });
        emit(ctx.module, ctx.currentBlock, {
          op: OP.SET_PROP,
          object: classObjReg,
          propName: target.propName,
          propKind: target.propKind,
          value: methodReg,
        }, methodLoc);
      } else if (computedKeyRegs.has(m)) {
        const methodReg = lowerFunctionExprNode(ctx, m.value, methodLoc, {
          superBindingName,
          classExprSelf,
          privateScopeStack: classPrivStack,
        });
        emit(ctx.module, ctx.currentBlock, {
          op: OP.SET_INDEX,
          object: classObjReg,
          key: computedKeyRegs.get(m),
          value: methodReg,
          isProtoMethod: true,
          accessorKind: isAccessorKind(m.kind) ? m.kind : null,
        }, methodLoc);
      }
    }

    // Static methods and accessors are defined together with the instance
    // methods, before any static field initialiser or static block runs,
    // so `static a = A.later(); static later() {}` sees `later`.
    const emitStaticMember = (m, valueReg, itemLoc, isField) => {
      const keyName = staticKeyNameOf(m);
      if (keyName != null) {
        const target = resolveClassMemberTarget(ctx, m, keyName, false);
        const sp = {
          op: OP.SET_PROP,
          object: classObjReg,
          propName: target.propName,
          value: valueReg,
        };
        if (target.propKind) sp.propKind = target.propKind;
        if (isField && !target.propKind) sp.isDefineField = true;
        emit(ctx.module, ctx.currentBlock, sp, itemLoc);
      } else if (computedKeyRegs.has(m)) {
        const si = {
          op: OP.SET_INDEX,
          object: classObjReg,
          key: computedKeyRegs.get(m),
          value: valueReg,
          accessorKind: isAccessorKind(m.kind) ? m.kind : null,
        };
        if (isField) si.isDefineField = true;
        emit(ctx.module, ctx.currentBlock, si, itemLoc);
      }
    };
    for (const item of staticItems) {
      const m = item.m;
      if (item.kind !== 'member' || m.type !== 'MethodDefinition') continue;
      const itemLoc = locFromNode(m, ctx.filename);
      const valueReg = lowerFunctionExprNode(ctx, m.value, itemLoc, {
        superBindingName,
        classExprSelf,
        privateScopeStack: classPrivStack,
        isStaticMember: true,
      });
      emitStaticMember(m, valueReg, itemLoc, false);
    }

    // Then static fields and `static { ... }` blocks run in source order.
    for (const item of staticItems) {
      const m = item.m;
      if (item.kind === 'member' && m.type === 'MethodDefinition') continue;
      const itemLoc = locFromNode(m, ctx.filename);
      if (item.kind === 'block') {
        const staticBlockDecl = {
          type: 'FunctionDeclaration',
          id: null,
          params: [],
          body: {
            type: 'BlockStatement',
            body: m.body || [],
            loc: m.loc || loc,
            start: m.start || 0,
            end: m.end || 0,
          },
          async: false,
          generator: false,
          loc: m.loc || loc,
          start: m.start || 0,
          end: m.end || 0,
        };
        const blockFnReg = lowerFunctionDecl(ctx, staticBlockDecl, itemLoc, {
          bindOuter: false,
          superBindingName,
          classExprSelf,
          privateScopeStack: classPrivStack,
          isStaticMember: true,
          origNode: m,
        });
        const callDest = newRegister(ctx.module);
        const callInstr = {
          op: OP.CALL,
          dest: callDest,
          callee: blockFnReg,
          args: [],
          thisArg: classObjReg,
          methodName: null,
          calleeName: null,
          spreadAt: null,
        };
        emit(ctx.module, ctx.currentBlock, callInstr, itemLoc);
        recordCallInstr(ctx, callInstr);
        hooks.emitTryThrowCheck(ctx, itemLoc);
        continue;
      }

      let valueReg;
      if (m.value) {
        const staticFieldDecl = {
          type: 'FunctionDeclaration',
          id: null,
          params: [],
          body: {
            type: 'BlockStatement',
            body: [{
              type: 'ReturnStatement',
              argument: m.value,
              loc: m.value.loc || itemLoc,
              start: m.value.start || 0,
              end: m.value.end || 0,
            }],
            loc: m.loc || loc,
            start: m.start || 0,
            end: m.end || 0,
          },
          async: false,
          generator: false,
          loc: m.loc || loc,
          start: m.start || 0,
          end: m.end || 0,
        };
        const fieldFnReg = lowerFunctionDecl(ctx, staticFieldDecl, itemLoc, {
          bindOuter: false,
          superBindingName,
          classExprSelf,
          privateScopeStack: classPrivStack,
          isStaticMember: true,
          origNode: m,
        });
        valueReg = newRegister(ctx.module);
        const callInstr = {
          op: OP.CALL,
          dest: valueReg,
          callee: fieldFnReg,
          args: [],
          thisArg: classObjReg,
          methodName: null,
          calleeName: null,
          spreadAt: null,
        };
        emit(ctx.module, ctx.currentBlock, callInstr, itemLoc);
        recordCallInstr(ctx, callInstr);
        hooks.emitTryThrowCheck(ctx, itemLoc);
      } else {
        valueReg = emitUndefinedConst(ctx, itemLoc);
      }
      emitStaticMember(m, valueReg, itemLoc, true);
    }

    ctx._privateScopeStack = savedPrivStack;
    ctx._strict = savedStrict;
    return classObjReg;
  }

  function lowerClassDeclaration(ctx, node, loc) {
    let parentReg = null;
    if (node.superClass) {
      parentReg = hooks.lowerExpression(ctx, node.superClass);
    }
    emitClassFromParent(ctx, node, parentReg, loc);
  }

  // After `super(...)` returns in a derived class constructor (or an arrow
  // inside one), initialize the subclass's instance fields on `this` in
  // the class's enclosing lexical scope.
  function emitInitFieldsAfterSuper(ctx, thisReg, loc) {
    if (!isLiveOpenBlock(ctx.currentBlock)) return;
    let initName = null;
    if (ctx.fn && ctx.fn._initFieldsAfterSuper && ctx.fn._initFieldsBindingName) {
      initName = ctx.fn._initFieldsBindingName;
    } else if (ctx.fn && ctx.fn.isArrow && ctx._funcStack) {
      for (let i = ctx._funcStack.length - 1; i >= 0; i--) {
        const f = ctx._funcStack[i].fn;
        if (f && f._initFieldsAfterSuper && f._initFieldsBindingName) {
          initName = f._initFieldsBindingName;
          break;
        }
        if (f && !f.isArrow) break;
      }
    }
    if (!initName) return;
    const initFnReg = lookupName(ctx.scope, initName) ||
      tryCaptureFromOuterScope(ctx, initName, loc);
    if (initFnReg == null) return;
    const initDest = newRegister(ctx.module);
    const initCall = {
      op: OP.CALL,
      dest: initDest,
      callee: initFnReg,
      args: [],
      thisArg: thisReg,
      methodName: null,
      calleeName: null,
      spreadAt: null,
    };
    emit(ctx.module, ctx.currentBlock, initCall, loc);
    recordCallInstr(ctx, initCall);
    hooks.emitTryThrowCheck(ctx, loc);
  }

  function lowerFunctionDecl(ctx, node, loc, opts) {
    let fn, dest;
    if (!opts && ctx._hoistedFnNodes && ctx._hoistedFnNodes.has(node)) {
      // The declaration was instantiated when its scope was entered (see
      // "Hoisting"); reaching the statement does not bind its name again.
      const shell = ctx._hoistedFnNodes.get(node);
      fn = shell.fn;
      dest = shell.dest;
      const name = node.id && node.id.name;
      let frameIdx = -1;
      for (let i = ctx.scope.frames.length - 1; i >= 0; i--) {
        if (ctx.scope.frames[i].id === shell.frameId) { frameIdx = i; break; }
      }
      const own = (name && frameIdx >= 0) ? frameBinding(ctx.scope.frames[frameIdx], name) : null;
      if (own && !own.boxed && own.reg === shell.dest) {
        // The name still holds exactly the closure created at scope entry.
        // Re-create that same closure here — same function, same function
        // object — so its capture snapshot sees the outer bindings that
        // were initialised between scope entry and this point. This is a
        // refresh of the closure VALUE only; it is skipped whenever the
        // name may hold anything else (a reassignment, a later duplicate
        // declaration, a merge of the two).
        dest = newRegister(ctx.module);
        const funcInstr = {
          op: OP.FUNC,
          dest,
          functionId: fn.id,
          captures: [],
          _emitScope: snapshotScope(ctx.scope),
        };
        emit(ctx.module, ctx.currentBlock, funcInstr, loc);
        fn._funcInstr = funcInstr;
        fn._funcInstrs.push(funcInstr);
        setFrameBinding(ctx.scope, frameIdx, name, makeBinding(dest, own.kind, own.frameId, false));
      }
      if (shell.blockLevel && own && ctx._annexBFnNodes && ctx._annexBFnNodes.has(node)) {
        // Annex B.3.3: evaluating a block-level function declaration
        // stores the block-scoped binding's CURRENT value (which an
        // earlier statement of the block may have reassigned) into the
        // var-scoped binding of the same name.
        const cur = frameBinding(ctx.scope.frames[frameIdx], name);
        const valReg = cur.boxed ? emitReadBox(ctx, cur, loc) : cur.reg;
        const fnIdx = nearestFunctionFrame(ctx.scope);
        const outer = frameBinding(ctx.scope.frames[fnIdx], name);
        bindOrWriteBox(ctx, fnIdx, name, valReg, outer ? outer.kind : BIND.VAR, loc);
      }
      if (!shell.bodyLowered) {
        shell.bodyLowered = true;
        enqueueFunctionBody(ctx, fn, node);
      }
      return dest;
    }

    const shell = createHoistedFunctionShell(ctx, node, loc);
    fn = shell.fn;
    dest = shell.dest;
    if (opts) {
      if (opts.origNode) {
        fn._astNode = opts.origNode;
        fn._noInnerFn = !!(ctx._analyzedFnNodes && ctx._analyzedFnNodes.has(opts.origNode) &&
          !(ctx._fnsWithInnerFn && ctx._fnsWithInnerFn.has(opts.origNode)));
      }
      if (opts.isArrow) fn.isArrow = true;
      if (opts.isNamedExpr) fn._isNamedExpr = true;
      if (opts.superBindingName) fn._superBindingName = opts.superBindingName;
      if (opts.hasExplicitSuper) fn.hasExplicitSuper = true;
      if (opts.classExprSelf) fn._classExprSelf = opts.classExprSelf;
      if (opts.privateScopeStack) fn._privateScopeStack = opts.privateScopeStack;
      if (opts.isObjectMethod) fn._isObjectMethod = true;
      if (opts.homeObjectBindingName) fn._homeObjectBindingName = opts.homeObjectBindingName;
      if (opts.isStaticMember) fn._isStaticMember = true;
      if (opts.initFieldsBindingName) fn._initFieldsBindingName = opts.initFieldsBindingName;
      if (opts.initFieldsAfterSuper) fn._initFieldsAfterSuper = true;
    }
    if (!fn._privateScopeStack && ctx._privateScopeStack && ctx._privateScopeStack.length > 0) {
      fn._privateScopeStack = ctx._privateScopeStack.slice();
    }
    const funcInstr = {
      op: OP.FUNC,
      dest,
      functionId: fn.id,
      captures: [],
      _emitScope: snapshotScope(ctx.scope),
    };
    emit(ctx.module, ctx.currentBlock, funcInstr, loc);
    fn._funcInstr = funcInstr;
    fn._funcInstrs.push(funcInstr);
    if (node.id && (!opts || opts.bindOuter !== false)) {
      bindOrWriteBox(ctx, nearestFunctionFrame(ctx.scope), node.id.name, dest, BIND.FUNCTION, loc);
    }
    shell.bodyLowered = true;
    enqueueFunctionBody(ctx, fn, node);
    return dest;
  }

  function lowerFunctionExprNode(ctx, node, loc, extraOpts) {
    const isArrow = node.type === 'ArrowFunctionExpression';
    const isNamedExpr = node.type === 'FunctionExpression' && !!(node.id && node.id.name);
    const syntheticDecl = {
      type: 'FunctionDeclaration',
      id: isNamedExpr ? node.id : null,
      params: node.params || [],
      body: node.body && node.body.type === 'BlockStatement'
        ? node.body
        : {
            type: 'BlockStatement',
            body: [{
              type: 'ReturnStatement',
              argument: node.body,
              loc: node.loc,
              start: node.start,
              end: node.end,
            }],
            loc: node.loc,
            start: node.start,
            end: node.end,
          },
      async: !!node.async,
      generator: !!node.generator,
      _nonInheritingStrict: !!node._nonInheritingStrict,
      loc: node.loc,
      start: node.start,
      end: node.end,
    };
    const opts = Object.assign({
      bindOuter: false,
      isArrow,
      isNamedExpr,
      origNode: node,
    }, extraOpts || {});
    return lowerFunctionDecl(ctx, syntheticDecl, loc, opts);
  }

  // enter_function — snapshots ALL per-function ctx state (including
  // _catchStack, _loopStack, _finallyStack, _pendingLabels) and
  // installs the new function's scope and formal parameter bindings.
  function enterFunctionStep(ctx, task) {
    if (!ctx._funcStack) ctx._funcStack = [];
    ctx._funcStack.push({
      fn: ctx.fn,
      scope: ctx.scope,
      blocks: ctx.blocks,
      currentBlock: ctx.currentBlock,
      _catchStack: ctx._catchStack,
      _loopStack: ctx._loopStack,
      _finallyStack: ctx._finallyStack,
      _pendingLabels: ctx._pendingLabels,
      _privateScopeStack: ctx._privateScopeStack,
      _withStack: ctx._withStack,
      _outerWiths: ctx._outerWiths,
      _strict: ctx._strict,
    });
    // `with` statements enclosing this function, innermost first: the ones
    // open in the enclosing function right now, then the ones it inherited.
    // `level` is the _funcStack index of the function that owns the `with`.
    const outerWiths = [];
    const enclosingWiths = ctx._withStack || [];
    for (let i = enclosingWiths.length - 1; i >= 0; i--) {
      outerWiths.push({
        hiddenName: enclosingWiths[i].hiddenName,
        chainHiddenName: enclosingWiths[i].chainHiddenName,
        pairHiddenName: enclosingWiths[i].pairHiddenName || null,
        level: ctx._funcStack.length - 1,
        scopeDepth: enclosingWiths[i].scopeDepth,
      });
    }
    for (const w of ctx._outerWiths || []) outerWiths.push(w);
    const fn = task.fn;
    ctx.fn = fn;
    ctx.scope = createScopeMap(ctx.module, fn._astNode || null);
    ctx.blocks = fn.cfg.blocks;
    ctx.currentBlock = fn.cfg.blocks.get(fn.cfg.entry);
    ctx._catchStack = [];
    ctx._loopStack = [];
    ctx._finallyStack = [];
    ctx._pendingLabels = null;
    ctx._privateScopeStack = fn._privateScopeStack ? fn._privateScopeStack.slice() : null;
    ctx._withStack = [];
    ctx._outerWiths = outerWiths;
    ctx._strict = !!fn._strict;

    // Named FunctionExpression: bind its own name inside its own
    // scope (BEFORE formal params so params shadow it per JS spec).
    if (fn._isNamedExpr && fn.name) {
      const selfReg = newRegister(ctx.module);
      fn.selfReg = selfReg;
      // Conceptually this binding lives in a scope of its own just outside
      // the function, so a parameter, `var` or function declaration of the
      // same name replaces it (`selfName` lets hoisting tell them apart).
      setFrameBinding(ctx.scope, 0, fn.name, {
        reg: selfReg, kind: BIND.CONST, frameId: ctx.scope.frames[0].id, selfName: true,
      });
    }

    // Named ClassExpression method/ctor/static-block: capture the
    // hidden outer class binding and expose it under the class name.
    if (fn._classExprSelf) {
      const capReg = tryCaptureFromOuterScope(ctx, fn._classExprSelf.hiddenName, fn.location);
      if (capReg != null) {
        setFrameBinding(ctx.scope, 0, fn._classExprSelf.name, {
          reg: capReg, kind: BIND.CONST, frameId: ctx.scope.frames[0].id, selfName: true,
        });
      }
    }

    // The `arguments` object is created once, on entry, before the
    // parameters are initialised — every reference in the body (and in
    // arrow functions inside it, which capture this binding) denotes the
    // same object.
    const paramNodes = fn.paramNodes || [];
    const argsInfo = (!fn.isArrow && ctx._argumentsInfo) ? ctx._argumentsInfo.get(fn._astNode) : null;
    let mappedArgs = null;
    if (argsInfo && argsInfo.referenced) {
      fn.usesArguments = true;
      const argsReg = newRegister(ctx.module);
      emit(ctx.module, ctx.currentBlock, { op: OP.GET_ARGS, dest: argsReg }, fn.location);
      const frameId = ctx.scope.frames[0].id;
      bindOrWriteBox(ctx, 0, 'arguments', argsReg, BIND.VAR, fn.location);
      // Sloppy function with a simple parameter list: `arguments[i]` and
      // the i-th parameter are ONE variable (a "mapped" arguments object).
      // When the body can observe that — it may store into the object or
      // let it escape, or it assigns a parameter and reads elements — the
      // parameters are bound as fields of the arguments object, so both
      // spellings read and write the same heap slot. Otherwise the alias
      // is unobservable and parameters stay plain SSA registers.
      const simpleParams = paramNodes.length > 0 && paramNodes.every(p => p && p.type === 'Identifier');
      if (!fn._strict && simpleParams &&
          (argsInfo.nonPure || (argsInfo.paramAssigned && argsInfo.elementRead))) {
        const lenReg = newRegister(ctx.module);
        emit(ctx.module, ctx.currentBlock, {
          op: OP.GET_PROP, dest: lenReg, object: argsReg, propName: 'length',
        }, fn.location);
        mappedArgs = { reg: argsReg, lenReg, frameId };
        fn.hasMappedArguments = true;
      }
    }

    // Bind formal parameters in the function frame.
    for (let i = 0; i < paramNodes.length; i++) {
      const p = paramNodes[i];
      const paramReg = newRegister(ctx.module);
      fn.params.push(paramReg);
      if (!p) continue;
      if (mappedArgs) {
        const cellReg = emitMappedParamCell(ctx, mappedArgs, i, paramReg, fn.location);
        setFrameBinding(ctx.scope, 0, p.name,
          makeBinding(cellReg, BIND.PARAM, mappedArgs.frameId, true, String(i)));
        continue;
      }
      if (p.type === 'Identifier') {
        bindOrWriteBox(ctx, nearestFunctionFrame(ctx.scope), p.name, paramReg, BIND.PARAM, fn.location);
        continue;
      }
      if (p.type === 'RestElement') {
        fn.restParamIndex = i;
        hooks.bindDestructuringTarget(ctx, p.argument, paramReg, BIND.PARAM, fn.location);
        continue;
      }
      hooks.bindDestructuringTarget(ctx, p, paramReg, BIND.PARAM, fn.location);
    }

    // Base class / default derived ctor: evaluate instance field initializers
    // in the class's enclosing lexical scope (never shadowed by ctor params/locals).
    if (fn._initFieldsBindingName && !fn._initFieldsAfterSuper && isLiveOpenBlock(ctx.currentBlock)) {
      const initFnReg = lookupName(ctx.scope, fn._initFieldsBindingName) ||
        tryCaptureFromOuterScope(ctx, fn._initFieldsBindingName, fn.location);
      if (initFnReg != null) {
        const thisReg = emitThisExpr(ctx, fn.location);
        const initDest = newRegister(ctx.module);
        const initCall = {
          op: OP.CALL,
          dest: initDest,
          callee: initFnReg,
          args: [],
          thisArg: thisReg,
          methodName: null,
          calleeName: null,
          spreadAt: null,
        };
        emit(ctx.module, ctx.currentBlock, initCall, fn.location);
        recordCallInstr(ctx, initCall);
        hooks.emitTryThrowCheck(ctx, fn.location);
      }
    }

    // Per ECMA-262 §10.2.11, when a function has parameter expressions
    // (default initializers or computed pattern keys), body `var` declarations
    // live in a separate function frame so closures created in parameter
    // defaults capture the parameter frame rather than body `var` reassignments.
    if (hasParamExpressions(paramNodes) && fn._astNode &&
        fn._astNode.body && fn._astNode.body.type === 'BlockStatement') {
      fn._hasSeparateParamScope = true;
      pushFunctionFrame(ctx.scope, ctx.module, fn._astNode.body);
    }
  }

  // The heap cell holding formal parameter `index` of a function with a
  // mapped arguments object. Only the parameters that received an argument
  // are mapped: for `index < arguments.length` the cell IS the arguments
  // object (field `index`), otherwise the parameter is an ordinary variable,
  // given a private cell with the same field name so every later access is
  // spelled the same way. The private cell starts from the parameter
  // register (`undefined` when no argument was passed), which also keeps
  // the caller-supplied value reachable when the engine cannot tell how
  // many arguments an invocation has.
  function emitMappedParamCell(ctx, mappedArgs, index, paramReg, loc) {
    const predBlock = ctx.currentBlock;
    const idxReg = newRegister(ctx.module);
    emit(ctx.module, predBlock, { op: OP.CONST, dest: idxReg, value: index }, loc);
    const isMappedReg = newRegister(ctx.module);
    emit(ctx.module, predBlock, {
      op: OP.BIN_OP, dest: isMappedReg, operator: '<', left: idxReg, right: mappedArgs.lenReg,
    }, loc);
    const ownBlock = createBlock(ctx.module);
    const mergeBlock = createBlock(ctx.module);
    ctx.blocks.set(ownBlock.id, ownBlock);
    ctx.blocks.set(mergeBlock.id, mergeBlock);
    emit(ctx.module, predBlock, {
      op: OP.BRANCH, cond: isMappedReg, trueTarget: mergeBlock.id, falseTarget: ownBlock.id,
    }, loc);
    addEdge(predBlock, mergeBlock);
    addEdge(predBlock, ownBlock);
    const ownCellReg = newRegister(ctx.module);
    emit(ctx.module, ownBlock, {
      op: OP.ALLOC, dest: ownCellReg, kind: 'ClosureCell', fields: new Map([[String(index), paramReg]]),
    }, loc);
    emit(ctx.module, ownBlock, { op: OP.JUMP, target: mergeBlock.id }, loc);
    addEdge(ownBlock, mergeBlock);
    const cellReg = newRegister(ctx.module);
    emit(ctx.module, mergeBlock, {
      op: OP.PHI, dest: cellReg,
      incoming: [{ pred: predBlock.id, value: mappedArgs.reg }, { pred: ownBlock.id, value: ownCellReg }],
    }, loc);
    ctx.currentBlock = mergeBlock;
    return cellReg;
  }

  // leave_function — adds the implicit `return undefined` if control
  // can fall off the end of the body, snapshots final slot registers,
  // and restores the outer function's ctx state.
  function leaveFunctionStep(ctx, task) {
    const fn = task.fn;
    hooks.emitDisposeDownToDepth(ctx, 0);
    if (isLiveOpenBlock(ctx.currentBlock)) {
      const undefReg = newRegister(ctx.module);
      emit(ctx.module, ctx.currentBlock, {
        op: OP.CONST, dest: undefReg, value: undefined,
      }, null);
      emit(ctx.module, ctx.currentBlock, {
        op: OP.RETURN, value: undefReg,
      }, null);
      fn.returns.push(undefReg);
    }
    fn.cfg.exit = ctx.currentBlock ? ctx.currentBlock.id : fn.cfg.entry;
    recordFinalSlotRegs(fn, ctx.scope);
    fn._finalScope = snapshotFinalBindings(ctx.scope);
    if (!ctx._funcStack || ctx._funcStack.length === 0) {
      throw new Error('ir: leave_function with empty _funcStack');
    }
    const saved = ctx._funcStack.pop();
    ctx.fn = saved.fn;
    ctx.scope = saved.scope;
    ctx.blocks = saved.blocks;
    ctx.currentBlock = saved.currentBlock;
    ctx._catchStack = saved._catchStack;
    ctx._loopStack = saved._loopStack;
    ctx._finallyStack = saved._finallyStack;
    ctx._pendingLabels = saved._pendingLabels;
    ctx._privateScopeStack = saved._privateScopeStack;
    ctx._withStack = saved._withStack;
    ctx._outerWiths = saved._outerWiths;
    ctx._strict = saved._strict;
  }

  return {
    isMjsFilename,
    exportNameOf,
    resolveRelativeModulePath,
    preRegisterEsModules,
    ensureModuleExports,
    emitBoxReadGetter,
    allocNamespaceObjectReg,
    lowerImportDeclaration,
    lowerExportNamedDeclaration,
    lowerExportDefaultDeclaration,
    lowerExportAllDeclaration,
    moduleEnterStep,
    moduleExitStep,
    recordNamedExportDeclStep,
    recordDefaultExportDeclStep,
    findSuperCallInfo,
    resolvePropTarget,
    isPrivateMemberKey,
    resolveClassMemberTarget,
    staticKeyNameOf,
    emitClassFromParent,
    lowerClassDeclaration,
    createHoistedFunctionShell,
    enqueueFunctionBody,
    reserveFunctionShell,
    lowerFunctionDecl,
    lowerFunctionExprNode,
    enterFunctionStep,
    emitMappedParamCell,
    leaveFunctionStep,
    emitThisExpr,
    emitNewTargetExpr,
    findSuperOwnerFn,
    resolveSuperClassReg,
    resolveSuperTarget,
    emitInitFieldsAfterSuper,
  };
}

module.exports = {
  isMjsFilename,
  applyImportMap,
  resolveRelativeModulePath,
  preRegisterEsModules,
  resolvePropTarget,
  createHoistedFunctionShell,
  enqueueFunctionBody,
  emitThisExpr,
  emitNewTargetExpr,
  resolveSuperClassReg,
  resolveSuperTarget,
  createClassesModules,
};
