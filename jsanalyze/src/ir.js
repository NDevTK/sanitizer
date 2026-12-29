// ir.js — SSA intermediate representation and AST→IR builder
//
// The rest of the engine operates on the IR, not the AST.
// Every analysis pass dispatches on IR instruction kinds.
//
// Design constraints:
//  - SSA: every register is written exactly once
//  - Iterative builder: no recursion; a worklist walks AST nodes
//  - All source locations preserved via sourceMap
//  - Unimplemented AST kinds raise an `unimplemented` assumption
//    and emit an `Opaque` instruction — the IR is always valid

'use strict';

const { parseModule, tryParse, locFromNode, hydrateRegExpLiterals } = require('./parse.js');
const { REASONS } = require('./assumptions.js');
const { aliasGlobalObjectVars } = require('./global-alias.js');   // [engine-model E8]
const { inlineLiteralCode } = require('./inline-code.js');        // [engine-model E11]
const { createScopedRegistry } = require('./registry.js');

const {
  OP,
  TERMINATOR_KINDS,
  IMPLICIT_ERR_SENTINEL,
  createModule,
  createIrContext,
  createFunction,
  createBlock,
  newRegister,
  emit,
  addEdge,
  lowerUnimplementedStmt,
  validateModule,
} = require('./ir/ops.js');
const {
  createScopeMap,
  pushBlockFrame,
  popFrame,
  nearestFunctionFrame,
  analyzeScopes,
  isStrictProgram,
  hoistProjectDeclarationsStep,
  prebindDirectLexicals,
  recordCallInstr,
  recordDyingFrameSlots,
  recordFinalSlotRegs,
  hasActiveLoop,
  runCaptureFixup,
  snapshotFinalBindings,
  createScopeLowering,
} = require('./ir/scope.js');
const { createControlFlow } = require('./ir/control-flow.js');
const {
  isMjsFilename,
  applyImportMap,
  resolveRelativeModulePath,
  preRegisterEsModules,
  createHoistedFunctionShell,
  enqueueFunctionBody,
  createClassesModules,
} = require('./ir/classes-modules.js');
const { createExpr } = require('./ir/expr.js');

// --- Capability-Scoped Frozen IrRegistry ----------------------------------
//
// Each IR lowering submodule registers its callbacks under a module name and
// receives a strictly scoped read-only Proxy view restricted to its declared
// dependency keys. Undeclared hook accesses throw, duplicate owners or
// unresolved forward references fail in `finalize()`, and `irModuleGraph`
// exposes the verified IR submodule dependency graph.
const _irReg = createScopedRegistry('IrRegistry');
const scopeLowering = _irReg.register('scope', createScopeLowering(_irReg.scopedView('scope', [
  'createHoistedFunctionShell', 'emitTryThrowCheck',
])));
const controlFlow = _irReg.register('control-flow', createControlFlow(_irReg.scopedView('control-flow', [
  'assignDestructuringTarget', 'bindDestructuringTarget', 'emitDisposeForFrame',
  'exprToPattern', 'hoistFunctionDecls', 'lowerExpression',
])));
const classesModules = _irReg.register('classes-modules', createClassesModules(_irReg.scopedView('classes-modules', [
  'bindDestructuringTarget', 'emitDisposeDownToDepth', 'emitDisposeForFrame',
  'emitTryThrowCheck', 'hoistDeclarationsStep', 'lowerExpression',
])));
const exprLowering = _irReg.register('expr', createExpr(_irReg.scopedView('expr', [
  'emitClassFromParent', 'emitInitFieldsAfterSuper', 'emitNewTargetExpr',
  'emitThisExpr', 'emitTryThrowCheck', 'lowerFunctionExprNode',
  'resolvePropTarget', 'resolveSuperClassReg', 'resolveSuperTarget',
  'withOwnerFnAst',
])));
const {
  registry: hooks,
  moduleGraph: irModuleGraph,
  cycles: irModuleCycles,
} = _irReg.finalize({
  expectedCycles: [['classes-modules', 'control-flow', 'expr', 'scope']],
});

const { lowerExpression } = exprLowering;

// --- Iterative AST walker -----------------------------------------------
//
// The builder drives a work stack of tasks. Each task is either:
//   { kind: 'stmt', node, block }    — lower a statement into `block`
//   { kind: 'expr', node, block,
//     resume: (reg, block) => void } — lower an expression, then call
//                                      resume with the resulting register
//                                      and the block the expression ended in
//   { kind: 'resume', fn, args }     — call a deferred resume fn
//
// Using a work stack keeps the builder non-recursive so deeply nested
// source cannot blow the call stack. All recursion in the builder
// bottoms out via tasks pushed onto `_work`.

function takeCachedAst(parsedAstCache, fname, src, sourceType) {
  if (!parsedAstCache || !fname) return null;
  const hit = parsedAstCache.get(fname);
  if (!hit || hit.src !== src || hit.sourceType !== sourceType || !hit.ast) return null;
  parsedAstCache.delete(fname);
  if (hit.regexpLiterals && hit.regexpLiterals.length > 0) {
    hydrateRegExpLiterals(fname, hit.regexpLiterals);
  }
  return hit.ast;
}

function buildModule(source, filename, opts) {
  const isEsMod = !!(opts && opts.sourceType === 'module') || isMjsFilename(filename);
  const targetSourceType = isEsMod ? 'module' : 'script';
  const ast = takeCachedAst(opts && opts.parsedAstCache, filename, source, targetSourceType) ||
    parseModule(source, filename, { sourceType: targetSourceType });
  const module = createModule(filename || '<anon>');
  // [engine-model E11] `eval("…")` / `setTimeout("…")` / `Function("…")` of a string literal is code.
  module._inlinedCodeSites = inlineLiteralCode([ast], {
    enabled: !opts || opts.inlineLiterals !== false,
    stats: opts && opts.inlineStats ? opts.inlineStats : null,
  });
  // [engine-model E8] `window.g` ≡ `g` for top-level `var` / function declarations.
  module._globalVarNames = aliasGlobalObjectVars([ast]);
  const inlinedMut = module._inlinedCodeSites && module._inlinedCodeSites.mutatedAsts;
  if (!(inlinedMut && inlinedMut.has(ast))) {
    module._cleanParsedAsts = [{ source, sourceType: targetSourceType, ast }];
  }

  // Top-level program = an implicit function with no params.
  const topFn = createFunction(module, '<top>', []);
  module.top = topFn;

  const topScopeKey = { _topScope: true };
  const scopeFacts = analyzeScopes([ast], topScopeKey, false);

  const scope = createScopeMap(module, topScopeKey);
  const entry = createBlock(module);
  topFn.cfg = { entry: entry.id, exit: null, blocks: new Map([[entry.id, entry]]) };

  const ctx = createIrContext(module, filename, topFn, scope, entry, {
    boxedByScope: scopeFacts.boxedByScope,
    argumentsInfo: scopeFacts.argumentsInfo,
    analyzedFnNodes: scopeFacts.analyzedFnNodes,
    fnsWithInnerFn: scopeFacts.fnsWithInnerFn,
    importMap: (opts && opts.importMap) || null,
    strict: isEsMod || isStrictProgram(ast.body),
  });
  module._implicitCallSink = (instr) => { if (!ctx.fn || !ctx.fn._noInnerFn) recordCallInstr(ctx, instr); };   // [engine-model E19]

  lowerProgram(ctx, ast);
  const outMod = finalizeModule(module, ctx, entry);
  if (module._globalVarNames && typeof module._globalVarNames.restore === 'function') {
    module._globalVarNames.restore();
  }
  return outMod;
}

// buildProjectModule(files, orderedNames, moduleName)
//
// Lowers a set of JavaScript files into ONE module whose top
// function's body is the concatenation of the files' top-level
// statements in the given order. Declarations in earlier files
// are visible to later files (shared module-level scope),
// matching the way a browser evaluates multiple `<script src>`
// tags into the same global scope.
//
// Each file is parsed independently so per-statement source
// locations (loc.file + loc.pos + loc.endPos) reference the
// ORIGINATING file, not a concatenated virtual source. The
// ctx.filename is switched per file before lowering its
// statements so `locFromNode(n, ctx.filename)` attributes each
// instruction to the right file.
//
// Files whose parse or lowering fails don't abort the whole
// module; the boundary catch in src/index.js already handles
// per-file errors. `buildProjectModule` itself is synchronous
// and throws on any parse error, matching `buildModule`'s
// semantics; the caller runs it inside its existing try/catch.
//
// Arguments:
//   files         — { [filename]: source } map
//   orderedNames  — Array<string> of filenames to lower, in order
//   moduleName    — display name for the module (the first
//                   filename in the list by default)
function buildProjectModule(files, orderedNames, moduleName, opts) {
  opts = opts || {};
  const module = createModule(moduleName || orderedNames[0] || '<project>');
  const topFn = createFunction(module, '<top>', []);
  module.top = topFn;

  const topScopeKey = { _topScope: true };
  const scope = createScopeMap(module, topScopeKey);
  const entry = createBlock(module);
  topFn.cfg = { entry: entry.id, exit: null, blocks: new Map([[entry.id, entry]]) };

  const moduleResolveOpts = (opts.nodeModules || opts.resolvedSpecifiers || opts.jsonFiles)
    ? Object.freeze({
        nodeModules: !!opts.nodeModules,
        jsonFiles: opts.jsonFiles || null,
        resolvedSpecifiers: opts.resolvedSpecifiers || null,
        condition: opts.isCjsModuleGroup ? 'require' : 'import',
      })
    : null;

  const ctx = createIrContext(
    module,
    moduleName || orderedNames[0] || '<project>',
    topFn,
    scope,
    entry,
    {
      moduleExports: new Map(),
      moduleExportBoxed: new Map(),
      projectFileSet: new Set(orderedNames),
      importMap: opts.importMap || null,
      moduleResolveOpts,
      strict: false,
    }
  );
  module._implicitCallSink = (instr) => { if (!ctx.fn || !ctx.fn._noInnerFn) recordCallInstr(ctx, instr); };   // [engine-model E19]

  // Parse all files first so cross-file top-level declarations
  // (var, let, const, class, function) share a single hoisted
  // top-level scope for classic scripts, or isolated per-module
  // frames with explicit import/export wiring for ES modules.
  const isCjsGroup = !!opts.isCjsModuleGroup;
  const cjsFileSet = (!isCjsGroup && Array.isArray(opts.cjsFiles) && opts.cjsFiles.length > 0)
    ? new Set(opts.cjsFiles)
    : null;
  const wrapCjsAst = (ast) => {
    const zeroLoc = { start: { line: 1, column: 0 }, end: { line: 1, column: 0 } };
    const wrapperNode = {
      type: 'FunctionExpression',
      id: null,
      params: ['exports', 'require', 'module', '__filename', '__dirname'].map(name => ({
        type: 'Identifier',
        name,
        start: 0,
        end: 0,
        loc: zeroLoc,
      })),
      body: {
        type: 'BlockStatement',
        body: ast.body,
        start: ast.start,
        end: ast.end,
        loc: ast.loc,
      },
      async: false,
      generator: false,
      start: ast.start,
      end: ast.end,
      loc: ast.loc,
    };
    const syntheticProg = {
      type: 'Program',
      body: [{ type: 'ExpressionStatement', expression: wrapperNode, start: ast.start, end: ast.end, loc: ast.loc }],
      start: ast.start,
      end: ast.end,
      loc: ast.loc,
    };
    if (ast._hasInlineCandidate !== undefined) {
      syntheticProg._hasInlineCandidate = ast._hasInlineCandidate;
    }
    return { wrapperNode, syntheticProg };
  };
  const parsedFiles = [];
  for (const fname of orderedNames) {
    const src = files[fname];
    if (src == null) continue;
    const fileIsCjs = isCjsGroup || !!(cjsFileSet && cjsFileSet.has(fname));
    const isEsMod = !fileIsCjs && (!!opts.isEsModuleGroup || isMjsFilename(fname));
    const targetSourceType = isEsMod ? 'module' : 'script';
    const ast = takeCachedAst(opts.parsedAstCache, fname, src, targetSourceType) ||
      parseModule(src, fname, { sourceType: targetSourceType });
    if (fileIsCjs) {
      const wrapped = wrapCjsAst(ast);
      parsedFiles.push({ fname, src, isEsMod: false, ast, isCjs: true, wrapperNode: wrapped.wrapperNode, syntheticProg: wrapped.syntheticProg });
    } else {
      parsedFiles.push({ fname, src, isEsMod, ast, isCjs: false });
    }
  }
  const analysisAsts = parsedFiles.map(pf => (pf.isCjs ? pf.syntheticProg : pf.ast));
  // [engine-model E11] `eval("…")` / `setTimeout("…")` / `Function("…")` of a string literal is code.
  module._inlinedCodeSites = inlineLiteralCode(analysisAsts, {
    enabled: opts.inlineLiterals !== false,
    stats: opts.inlineStats || null,
  });
  // [engine-model E8] `window.g` ≡ `g` for top-level `var` / function declarations
  // (classic browser scripts only — ES modules and CommonJS modules are file-scoped).
  if (!opts.isEsModuleGroup && !isCjsGroup) {
    module._globalVarNames = aliasGlobalObjectVars(analysisAsts);
  }
  const inlinedMut = module._inlinedCodeSites && module._inlinedCodeSites.mutatedAsts;
  const cleanAsts = [];
  for (let i = 0; i < parsedFiles.length; i++) {
    const pf = parsedFiles[i];
    const checkedAst = pf.isCjs ? pf.syntheticProg : pf.ast;
    if (!(inlinedMut && inlinedMut.has(checkedAst))) {
      cleanAsts.push({ source: pf.src, sourceType: pf.isEsMod ? 'module' : 'script', ast: pf.ast });
    }
  }
  if (cleanAsts.length > 0) module._cleanParsedAsts = cleanAsts;
  const scopeFacts = analyzeScopes(
    analysisAsts, topScopeKey, !!opts.isEsModuleGroup
  );
  ctx._boxedByScope = scopeFacts.boxedByScope;
  ctx._argumentsInfo = scopeFacts.argumentsInfo;
  ctx._analyzedFnNodes = scopeFacts.analyzedFnNodes;
  ctx._fnsWithInnerFn = scopeFacts.fnsWithInnerFn;

  const lowerCjsFilesIntoModule = (cjsParsed) => {
    module._cjsModules = new Map();
    module._cjsModulesSet = new Set();
    module._cjsJsonFiles = opts.jsonFiles || null;
    module._nodeModules = !!opts.nodeModules;
    module._resolvedSpecifiers = opts.resolvedSpecifiers || null;
    const savedFilename = ctx.filename;
    for (let fi = 0; fi < cjsParsed.length; fi++) {
      const { fname, ast, wrapperNode } = cjsParsed[fi];
      ctx.filename = fname;
      const shell = createHoistedFunctionShell(ctx, wrapperNode, locFromNode(ast, fname));
      shell.fn.name = '<cjs:' + fname + '>';
      module._cjsModules.set(fname, shell.fn);
      module._cjsModulesSet.add(fname);
      enqueueFunctionBody(ctx, shell.fn, wrapperNode);
      drainWork(ctx);
    }
    ctx.filename = savedFilename;
  };

  ctx._work = [];
  if (isCjsGroup) {
    lowerCjsFilesIntoModule(parsedFiles);
    const entries = (Array.isArray(opts.entries) && opts.entries.length > 0)
      ? opts.entries.filter(e => module._cjsModules.has(e))
      : (parsedFiles.length > 0 ? [parsedFiles[0].fname] : []);
    module._cjsEntries = entries;
    if (entries.length > 0) {
      const reqReg = newRegister(module);
      emit(module, ctx.currentBlock, {
        op: OP.GET_GLOBAL,
        dest: reqReg,
        name: 'require',
      }, null);
      for (let ei = 0; ei < entries.length; ei++) {
        const entryFile = entries[ei];
        const entryLoc = { file: entryFile, line: 1, col: 0, pos: 0, endPos: 0 };
        const specReg = newRegister(module);
        emit(module, ctx.currentBlock, {
          op: OP.CONST,
          dest: specReg,
          value: entryFile,
        }, entryLoc);
        const resReg = newRegister(module);
        emit(module, ctx.currentBlock, {
          op: OP.CALL,
          dest: resReg,
          callee: reqReg,
          args: [specReg],
          calleeName: 'require',
        }, entryLoc);
      }
    }
  } else if (opts.isEsModuleGroup) {
    const esmParsed = cjsFileSet ? parsedFiles.filter(pf => !pf.isCjs) : parsedFiles;
    if (cjsFileSet) {
      const cjsParsed = parsedFiles.filter(pf => pf.isCjs);
      lowerCjsFilesIntoModule(cjsParsed);
      ctx._cjsModuleExportsReg = new Map();
      const esmImportedSet = Array.isArray(opts.esmImportedCjs) && opts.esmImportedCjs.length > 0
        ? new Set(opts.esmImportedCjs)
        : null;
      const toRequire = esmImportedSet
        ? cjsParsed.filter(pf => esmImportedSet.has(pf.fname))
        : cjsParsed;
      if (toRequire.length > 0) {
        const reqReg = newRegister(module);
        emit(module, ctx.currentBlock, {
          op: OP.GET_GLOBAL,
          dest: reqReg,
          name: 'require',
        }, null);
        for (let ci = 0; ci < toRequire.length; ci++) {
          const cjsFile = toRequire[ci].fname;
          const cjsLoc = { file: cjsFile, line: 1, col: 0, pos: 0, endPos: 0 };
          const specReg = newRegister(module);
          emit(module, ctx.currentBlock, {
            op: OP.CONST,
            dest: specReg,
            value: cjsFile,
          }, cjsLoc);
          const resReg = newRegister(module);
          emit(module, ctx.currentBlock, {
            op: OP.CALL,
            dest: resReg,
            callee: reqReg,
            args: [specReg],
            calleeName: 'require',
          }, cjsLoc);
          ctx._cjsModuleExportsReg.set(cjsFile, resReg);
        }
      }
    }
    preRegisterEsModules(ctx, esmParsed);
    for (let fi = esmParsed.length - 1; fi >= 0; fi--) {
      const { fname, ast } = esmParsed[fi];
      ctx._work.push({ kind: 'module_exit', fname });
      for (let i = ast.body.length - 1; i >= 0; i--) {
        ctx._work.push({ kind: 'prog_after_stmt' });
        ctx._work.push({ kind: 'lower_stmt', node: ast.body[i] });
      }
      ctx._work.push({ kind: 'module_enter', fname, bodyNodes: ast.body, astNode: ast });
    }
    drainWork(ctx);
  } else {
    for (let fi = parsedFiles.length - 1; fi >= 0; fi--) {
      const { fname, ast } = parsedFiles[fi];
      ctx._work.push({ kind: 'script_enter', filename: fname, bodyNodes: ast.body });
    }
    ctx._work.push({ kind: 'hoist_project_decls', parsedFiles });
    drainWork(ctx);
  }

  if (ctx.fn) {
    recordFinalSlotRegs(ctx.fn, ctx.scope);
    ctx.fn._finalScope = snapshotFinalBindings(ctx.scope);
  }

  return finalizeModule(module, ctx, entry);
}

// finalizeModule — shared tail logic between buildModule and
// buildProjectModule. Ensures the top function has an exit
// block, runs the closure-capture fixup, and returns the
// module for downstream analysis.
function finalizeModule(module, ctx, entry) {
  const topFn = module.top;

  // Ensure any hoisted FunctionDeclaration whose body wasn't
  // reached during statement lowering (e.g. inside a skipped
  // construct) still has a valid terminated CFG.
  if (ctx._hoistedFnNodes) {
    for (const [fnNode, shell] of ctx._hoistedFnNodes) {
      if (!shell.bodyLowered) {
        shell.bodyLowered = true;
        ctx._work = [];
        enqueueFunctionBody(ctx, shell.fn, fnNode);
        drainWork(ctx);
      }
    }
  }

  // Dispose any top-level `using` / `await using` resources before program exit.
  hooks.emitDisposeDownToDepth(ctx, 0);

  // Ensure the top-level function has an exit block: any fall-through
  // at the end of the program becomes an implicit `Return(undefined)`.
  if (ctx.currentBlock && !ctx.currentBlock.terminator) {
    const undefReg = newRegister(module);
    emit(module, ctx.currentBlock, {
      op: OP.CONST, dest: undefReg, value: undefined,
    }, null);
    emit(module, ctx.currentBlock, {
      op: OP.RETURN, value: undefReg,
    }, null);
  }
  topFn.cfg.exit = ctx.currentBlock ? ctx.currentBlock.id : entry.id;
  recordFinalSlotRegs(topFn, ctx.scope);
  topFn._finalScope = snapshotFinalBindings(ctx.scope);
  if (ctx._moduleExports) module._moduleExports = ctx._moduleExports;
  if (ctx._moduleExportBoxed) module._moduleExportBoxed = ctx._moduleExportBoxed;
  if (ctx._projectFileSet) module._projectFileSet = ctx._projectFileSet;
  if (ctx._importMap) module._importMap = ctx._importMap;
  if (ctx._moduleResolveOpts) module._moduleResolveOpts = ctx._moduleResolveOpts;

  // Ensure every reachable or dead block across every function
  // has a terminator (blocks created by afterStmtStep after the
  // last statement of a function/program can be left empty).
  for (const fn of module.functions) {
    if (!fn.cfg) continue;
    for (const [, block] of fn.cfg.blocks) {
      if (!block.terminator) {
        emit(module, block, { op: OP.UNREACHABLE }, null);
      }
    }
  }

  // Fixup closure captures and call-site live-slot maps.
  delete module._implicitCallSink;   // [engine-model E19] recording is over
  runCaptureFixup(module, ctx);

  // Pure ECMAScript SSA algebraic simplification: a PHI `p` whose every
  // incoming value is `!q_pred` for a sibling PHI `q` in the same block is
  // mathematically identical to `UnOp('!', q.dest)` (LogicalNOT is total and
  // side-effect-free on every JS value). Removing the redundant PHI cuts
  // coupled boolean control-register pairs (`r`, `!r`) at merge points.
  simplifyDerivedNotPhis(module);

  validateModule(module);
  if (module._globalVarNames && typeof module._globalVarNames.restore === 'function') {
    module._globalVarNames.restore();
  }
  return module;
}

function simplifyDerivedNotPhis(module) {
  if (!module || !Array.isArray(module.functions)) return;
  for (let fi = 0; fi < module.functions.length; fi++) {
    const fn = module.functions[fi];
    if (!fn || !fn.cfg || !fn.cfg.blocks) continue;
    let hasMultiPhi = false;
    for (const [, block] of fn.cfg.blocks) {
      const ins = block && block.instructions;
      if (Array.isArray(ins) && ins.length >= 2 && ins[0].op === OP.PHI && ins[1].op === OP.PHI) {
        hasMultiPhi = true;
        break;
      }
    }
    if (!hasMultiPhi) continue;
    const notArgOf = new Map();
    const constValOf = new Map();
    for (const [, block] of fn.cfg.blocks) {
      const ins = block && block.instructions;
      if (!Array.isArray(ins)) continue;
      for (let i = 0; i < ins.length; i++) {
        const it = ins[i];
        if (!it || !it.dest) continue;
        if (it.op === OP.UN_OP && it.operator === '!' && it.operand) {
          notArgOf.set(it.dest, it.operand);
        } else if (it.op === OP.CONST) {
          constValOf.set(it.dest, it.value);
        }
      }
    }
    if (notArgOf.size === 0 && constValOf.size === 0) continue;
    for (const [, block] of fn.cfg.blocks) {
      const ins = block && block.instructions;
      if (!Array.isArray(ins) || ins.length < 2 || ins[0].op !== OP.PHI || ins[1].op !== OP.PHI) continue;
      let phiEnd = 0;
      while (phiEnd < ins.length && ins[phiEnd].op === OP.PHI) phiEnd++;
      if (phiEnd < 2) continue;
      const phis = ins.slice(0, phiEnd);
      const phiMaps = new Array(phiEnd);
      for (let pi = 0; pi < phiEnd; pi++) {
        const inc = phis[pi].incoming;
        if (!Array.isArray(inc) || inc.length < 2) { phiMaps[pi] = null; continue; }
        let m = new Map();
        for (let ei = 0; ei < inc.length; ei++) {
          const pred = inc[ei].pred;
          if (m.has(pred)) { m = null; break; }
          m.set(pred, inc[ei].value);
        }
        phiMaps[pi] = m;
      }
      const replaced = new Map(); // phiIdx -> baseDestReg
      const referencedAsBase = new Set(); // phiIdx kept as base of a rewrite
      for (let pi = 0; pi < phiEnd; pi++) {
        if (referencedAsBase.has(pi)) continue;
        const pm = phiMaps[pi];
        if (!pm) continue;
        let candidate = false;
        for (const [, pReg] of pm) {
          if (notArgOf.has(pReg) || (constValOf.has(pReg) && typeof constValOf.get(pReg) === 'boolean')) {
            candidate = true;
          } else {
            candidate = false;
            break;
          }
        }
        if (!candidate) continue;
        for (let qi = 0; qi < phiEnd; qi++) {
          if (qi === pi || replaced.has(qi)) continue;
          const qm = phiMaps[qi];
          if (!qm || qm.size !== pm.size) continue;
          let matched = true;
          for (const [pred, pReg] of pm) {
            if (!qm.has(pred)) { matched = false; break; }
            const qReg = qm.get(pred);
            if (notArgOf.get(pReg) === qReg) continue;
            if (constValOf.has(pReg) && typeof constValOf.get(pReg) === 'boolean' &&
                constValOf.has(qReg)) {
              const qv = constValOf.get(qReg);
              if ((qv === null || (typeof qv !== 'object' && typeof qv !== 'function')) &&
                  (!qv) === constValOf.get(pReg)) {
                continue;
              }
            }
            matched = false;
            break;
          }
          if (matched) {
            replaced.set(pi, phis[qi].dest);
            referencedAsBase.add(qi);
            break;
          }
        }
      }
      if (replaced.size === 0) continue;
      const keptPhis = [];
      const insertedNot = [];
      for (let pi = 0; pi < phiEnd; pi++) {
        const baseDest = replaced.get(pi);
        if (baseDest !== undefined) {
          const oldPhi = phis[pi];
          const newId = module.nextInstrId++;
          const unop = { _id: newId, op: OP.UN_OP, operator: '!', operand: baseDest, dest: oldPhi.dest };
          if (module.sourceMap && oldPhi._id !== undefined && module.sourceMap.has(oldPhi._id)) {
            module.sourceMap.set(newId, module.sourceMap.get(oldPhi._id));
          }
          insertedNot.push(unop);
        } else {
          keptPhis.push(phis[pi]);
        }
      }
      const nextIns = keptPhis.concat(insertedNot, ins.slice(phiEnd));
      block.instructions = nextIns;
    }
  }
}

// --- Statement lowering (iterative) -------------------------------------
//
// The statement lowerer is driven by an explicit work stack on
// ctx._work. Each task is `{ kind, ... }` and maps to a step in the
// statement's lowering state machine. No lowering function recurses
// into another — they all push tasks instead.
//
// Tasks:
//   lower_stmt(node)         — dispatch a single statement node.
//   after_stmt               — post-statement bookkeeping (kill dead blocks).
//   block_enter              — push a scope frame for a block.
//   block_exit               — pop the scope frame.
//   if_after_then(ctx)       — resume an if-statement after the consequent.
//   if_after_else(ctx)       — resume an if-statement after the alternate.
//   if_merge(ctx)            — emit phi nodes at the merge block.
//   prog_after_stmt          — top-level post-statement dead-block handling.

function lowerProgram(ctx, programNode) {
  // Seed the work stack with a lower_stmt task for each top-level
  // statement, in reverse order so the bottom of the stack is the
  // first statement (LIFO: last pushed = first popped).
  ctx._work = [];
  for (let i = programNode.body.length - 1; i >= 0; i--) {
    ctx._work.push({ kind: 'prog_after_stmt' });
    ctx._work.push({ kind: 'lower_stmt', node: programNode.body[i] });
  }
  // Hoist var and function declarations at the program level so
  // they are visible to any earlier reference (matches JS's
  // hoisting semantics: `f(); function f(){}` and `x = 1; var x`
  // both work). The hoist task runs first because it's at the
  // bottom of the LIFO stack.
  ctx._work.push({ kind: 'hoist_decls', bodyNodes: programNode.body });
  drainWork(ctx);
  // Snapshot the top-level function's final scope so the
  // capture fixup pass can resolve module-level names.
  if (ctx.fn) {
    recordFinalSlotRegs(ctx.fn, ctx.scope);
    ctx.fn._finalScope = snapshotFinalBindings(ctx.scope);
  }
}

// drainWork — the central dispatch loop. Pops tasks from ctx._work
// and runs each; tasks may push more tasks. Terminates when the
// stack is empty.
function drainWork(ctx) {
  while (ctx._work.length > 0) {
    const task = ctx._work.pop();
    stepStmtTask(ctx, task);
  }
}

function stepStmtTask(ctx, task) {
  switch (task.kind) {
    case 'lower_stmt':           return lowerStatement(ctx, task.node);
    case 'block_enter': {
      pushBlockFrame(ctx.scope, ctx.module, task.scopeNode || null);
      if (task.bodyNodes) {
        prebindDirectLexicals(ctx, task.bodyNodes);
        hooks.hoistFunctionDecls(ctx, task.bodyNodes, ctx.scope.frames.length - 1, true);
      }
      return;
    }
    case 'block_exit': {
      if (ctx.scope.frames.length > 0) {
        const dying = ctx.scope.frames[ctx.scope.frames.length - 1];
        hooks.emitDisposeForFrame(ctx, dying);
        if (ctx.fn) recordDyingFrameSlots(ctx.fn, dying, null, hasActiveLoop(ctx));
      }
      popFrame(ctx.scope);
      return;
    }
    case 'script_enter': {
      // A classic script starts: its own function declarations are
      // instantiated now (their names were bound by hoist_project_decls).
      ctx.filename = task.filename;
      ctx._strict = isStrictProgram(task.bodyNodes);
      hooks.hoistFunctionDecls(ctx, task.bodyNodes, nearestFunctionFrame(ctx.scope), false);
      hooks.beginScriptRegion(ctx, task.bodyNodes);
      return;
    }
    case 'module_enter':             return hooks.moduleEnterStep(ctx, task);
    case 'module_exit':              return hooks.moduleExitStep(ctx, task);
    case 'record_named_export_decl': return hooks.recordNamedExportDeclStep(ctx, task);
    case 'record_default_export_decl': return hooks.recordDefaultExportDeclStep(ctx, task);
    case 'after_stmt':           return hooks.afterStmtStep(ctx);
    case 'prog_after_stmt':      return hooks.progAfterStmtStep(ctx);
    case 'if_after_then':        return hooks.ifAfterThenStep(ctx, task);
    case 'if_after_else':        return hooks.ifAfterElseStep(ctx, task);
    case 'if_merge':             return hooks.ifMergeStep(ctx, task);
    case 'set_block':            ctx.currentBlock = task.block; return;
    case 'enter_function':       return hooks.enterFunctionStep(ctx, task);
    case 'leave_function':       return hooks.leaveFunctionStep(ctx, task);
    case 'hoist_decls':          return hooks.hoistDeclarationsStep(ctx, task);
    case 'hoist_project_decls':  return hoistProjectDeclarationsStep(ctx, task);
    case 'finish_loop_body':     return hooks.finishLoopBodyStep(ctx, task);
    case 'finish_do_while_cond': return hooks.finishDoWhileCondStep(ctx, task);
    case 'finish_labeled_stmt':  return hooks.finishLabeledStmtStep(ctx, task);
    case 'finish_try_body':      return hooks.finishTryBodyStep(ctx, task);
    case 'finish_try_catch':     return hooks.finishTryCatchStep(ctx, task);
    case 'finish_try_finally':   return hooks.finishTryFinallyStep(ctx, task);
    case 'leave_with':
      if (ctx._withStack && ctx._withStack.length > 0) ctx._withStack.pop();
      return;
    case 'begin_switch_case':    return hooks.beginSwitchCaseStep(ctx, task);
    case 'finish_switch':        return hooks.finishSwitchStep(ctx, task);
    case 'finish_switch_case':   return hooks.finishSwitchCaseStep(ctx, task);
    case 'abrupt_step':            return hooks.abruptStep(ctx, task);
    default:
      throw new Error('ir: unknown statement task ' + task.kind);
  }
}

// lowerStatement now dispatches one statement and returns without
// recursing into child statements. Children are queued as tasks.
function lowerStatement(ctx, node) {
  if (!node) return;
  const loc = locFromNode(node, ctx.filename);
  switch (node.type) {
    case 'VariableDeclaration': return hooks.lowerVarDecl(ctx, node, loc);
    case 'ExpressionStatement': {
      hooks.lowerExpression(ctx, node.expression);
      return;
    }
    case 'BlockStatement':      return hooks.enqueueBlock(ctx, node);
    case 'IfStatement':         return hooks.beginIf(ctx, node, loc);
    case 'ReturnStatement':     return hooks.lowerReturn(ctx, node, loc);
    case 'FunctionDeclaration': {
      // Hoist_decls pre-reserved the function shell (fn record +
      // hoisted OP.FUNC). At the source-order declaration point
      // we emit a fresh OP.FUNC capturing post-init outer values
      // and enqueue the function's body lowering inside the
      // enclosing lexical block scope.
      return hooks.lowerFunctionDecl(ctx, node, loc);
    }
    case 'ClassDeclaration':
    case 'ClassExpression':    return hooks.lowerClassDeclaration(ctx, node, loc);
    case 'LabeledStatement':   return hooks.beginLabeled(ctx, node, loc);
    case 'WhileStatement':     return hooks.beginWhile(ctx, node, loc);
    case 'DoWhileStatement':   return hooks.beginDoWhile(ctx, node, loc);
    case 'ForStatement':       return hooks.beginFor(ctx, node, loc);
    case 'ForOfStatement':
    case 'ForInStatement':     return hooks.beginForInOf(ctx, node, loc);
    case 'BreakStatement':     return hooks.lowerBreak(ctx, node, loc);
    case 'ContinueStatement':  return hooks.lowerContinue(ctx, node, loc);
    case 'TryStatement':       return hooks.beginTry(ctx, node, loc);
    case 'ThrowStatement':     return hooks.lowerThrow(ctx, node, loc);
    case 'WithStatement':      return hooks.lowerWith(ctx, node, loc);
    case 'SwitchStatement':    return hooks.beginSwitch(ctx, node, loc);
    case 'ImportDeclaration':  return hooks.lowerImportDeclaration(ctx, node, loc);
    case 'ExportNamedDeclaration':   return hooks.lowerExportNamedDeclaration(ctx, node, loc);
    case 'ExportDefaultDeclaration': return hooks.lowerExportDefaultDeclaration(ctx, node, loc);
    case 'ExportAllDeclaration':     return hooks.lowerExportAllDeclaration(ctx, node, loc);
    case 'EmptyStatement':      return;
    case 'UnimplementedStatement': {
      const dest = newRegister(ctx.module);
      emit(ctx.module, ctx.currentBlock, {
        op: OP.OPAQUE,
        dest,
        reason: REASONS.UNIMPLEMENTED,
        details: 'statement kind not yet implemented: ' + (node.kind || 'unknown'),
        affects: null,
      }, loc);
      return;
    }
    default:
      return lowerUnimplementedStmt(ctx, node, loc);
  }
}

// ECMA-262 §20.2.1.1.1 (`CreateDynamicFunction`): parse and lower a dynamic
// `Function` / `AsyncFunction` / `GeneratorFunction` / `AsyncGeneratorFunction`
// whose parameter strings and body string are statically concrete at analysis
// time. Validates formal parameters independently via `tryParse` before parsing
// the full function expression (rejecting parameter-escape syntax errors), then
// lowers directly into disjoint function/block/register IDs and appends the
// resulting IR functions to `targetModule`.
function compileDynamicFunction(targetModule, kind, paramStrs, bodyStr, filename, originLoc) {
  if (!targetModule) return null;
  const prefix = kind === 'AsyncFunction' ? 'async function'
    : kind === 'GeneratorFunction' ? 'function*'
    : kind === 'AsyncGeneratorFunction' ? 'async function*'
    : 'function';
  const paramSrc = Array.isArray(paramStrs) && paramStrs.length > 0 ? paramStrs.join(',') : '';
  const fname = filename || '<dynamic-function>';
  const isSingleFnExpr = (ast) => !!(
    ast && Array.isArray(ast.body) && ast.body.length === 1 &&
    ast.body[0] && ast.body[0].type === 'ExpressionStatement' &&
    ast.body[0].expression && ast.body[0].expression.type === 'FunctionExpression'
  );
  const paramAst = tryParse('(' + prefix + '(' + paramSrc + '\n){})', fname, { sourceType: 'script' });
  if (!isSingleFnExpr(paramAst)) return { syntaxError: true, fn: null };
  const body = typeof bodyStr === 'string' ? bodyStr : '';
  const fullAst = tryParse('(' + prefix + '(' + paramSrc + '\n){\n' + body + '\n})', fname, { sourceType: 'script' });
  if (!isSingleFnExpr(fullAst)) return { syntaxError: true, fn: null };

  const subMod = createModule(fname);
  subMod.nextInstrId = targetModule.nextInstrId;
  subMod.nextBlockId = targetModule.nextBlockId;
  subMod.nextFunctionId = targetModule.nextFunctionId;
  subMod.nextRegister = targetModule.nextRegister;
  subMod.nextFrameId = targetModule.nextFrameId;

  const topFn = createFunction(subMod, '<dyn-top>', []);
  subMod.top = topFn;
  const topScopeKey = { _topScope: true };
  const scopeFacts = analyzeScopes([fullAst], topScopeKey, false);
  const scope = createScopeMap(subMod, topScopeKey);
  const entry = createBlock(subMod);
  topFn.cfg = { entry: entry.id, exit: null, blocks: new Map([[entry.id, entry]]) };
  const irCtx = createIrContext(subMod, fname, topFn, scope, entry, {
    boxedByScope: scopeFacts.boxedByScope,
    argumentsInfo: scopeFacts.argumentsInfo,
    strict: false,
  });
  subMod._implicitCallSink = (instr) => recordCallInstr(irCtx, instr);
  lowerProgram(irCtx, fullAst);
  finalizeModule(subMod, irCtx, entry);

  targetModule.nextInstrId = subMod.nextInstrId;
  targetModule.nextBlockId = subMod.nextBlockId;
  targetModule.nextFunctionId = subMod.nextFunctionId;
  targetModule.nextRegister = subMod.nextRegister;
  targetModule.nextFrameId = subMod.nextFrameId;
  if (subMod.sourceMap && targetModule.sourceMap) {
    for (const [iid, l] of subMod.sourceMap) targetModule.sourceMap.set(iid, l);
  }
  const dynFn = subMod.functions.length >= 2 ? subMod.functions[1] : null;
  if (!dynFn) return { syntaxError: true, fn: null };
  dynFn.name = 'anonymous';
  const normOrigin = originLoc && originLoc.file ? originLoc : null;
  for (let i = 1; i < subMod.functions.length; i++) {
    if (normOrigin) subMod.functions[i].dynamicOrigin = normOrigin;
    targetModule.functions.push(subMod.functions[i]);
  }
  return { syntaxError: false, fn: dynFn };
}

module.exports = Object.freeze({
  OP,
  TERMINATOR_KINDS,
  IMPLICIT_ERR_SENTINEL,
  buildModule,
  buildProjectModule,
  compileDynamicFunction,
  applyImportMap,
  resolveRelativeModulePath,
  createModule,
  createFunction,
  createBlock,
  newRegister,
  emit,
  addEdge,
  validateModule,
  irModuleGraph,
  irModuleCycles,
  // Exposed for tests
  lowerExpression,
  lowerStatement,
});
