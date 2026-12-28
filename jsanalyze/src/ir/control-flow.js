// ir/control-flow.js — Iterative statement & control-flow lowering
//
// Lowers blocks, if/else, labeled statements, while/do-while/for/for-in/for-of,
// switch, try/catch/finally, throw/return/break/continue abrupt unwinding,
// variable declarations, and `with` scope chains.

'use strict';

const { parseModule } = require('../parse.js');
const { REASONS } = require('../assumptions.js');
const {
  OP, BIND, IMPLICIT_ERR_SENTINEL, createBlock, newRegister, emit, addEdge,
  isLiveOpenBlock, lowerUnimplementedStmt,
} = require('./ops.js');
const {
  pushBlockFrame, popFrame, frameBinding, addFrameDisposable,
  nearestFunctionFrame, defineLexical, lookupBinding, updateName,
  snapshotScope, restoreScope, lookupInSnapshot,
  trimSnapshotToDepth, trimScopeInPlace, emitScopePhis,
  recordDyingFrameSlots, snapshotReturnSlotRegs, hasActiveLoop, asBranchStatement, prebindDirectLexicals,
  collectPatternIdentifiers, collectPatternAssignedNames,
  collectAssignedNames, collectAssignedNamesFromExpression,
  enclosingWithChainEntry, emitIdentStore,
} = require('./scope.js');

// A classic script is its own job: an exception that escapes its top
// level ends THAT script, and the page carries on with the next one
// (and with every callback registered so far). Each script of a project
// is therefore lowered as the protected region of a handler that does
// nothing — exactly `try { <script> } catch {}` without the block scope,
// so the script's declarations stay in the shared top-level frame. The
// state reaching the next script is the join of normal completion and
// every point the script can throw from.
const SCRIPT_BOUNDARY_HANDLER = Object.freeze({
  type: 'CatchClause',
  param: null,
  body: Object.freeze({ type: 'BlockStatement', body: Object.freeze([]), loc: null, start: 0, end: 0 }),
  loc: null, start: 0, end: 0,
});

// --- with scope chains ---------------------------------------------------
//
// Inside N nested `with` statements an identifier must be looked up in N
// scope objects. Testing them one by one at every reference makes the IR
// grow with (references × nesting depth). Instead each nested `with`
// builds, once, a CHAIN object: a Proxy over `{ inner, outer }` whose
// has / get / set / deleteProperty traps answer for `inner` (this
// statement's scope object) and then defer to `outer` (the enclosing
// chain, itself a scope object or another such Proxy). A reference then
// needs a single `name in chain` test however deep the nesting is, and
// the engine's ordinary Proxy semantics walk the chain.
//
// The traps are lowered from this source. `in` inside them is a
// with-lookup test (`isWithCheck`), so a scope object the analysis
// cannot see is skipped exactly as it is for an un-nested `with`.
const WITH_CHAIN_HANDLER_SOURCE =
  '({' +
  ' has(t, k) { return (k in t.inner) || (k in t.outer); },' +
  ' get(t, k) { return (k in t.inner) ? t.inner[k] : t.outer[k]; },' +
  ' set(t, k, v) { if (k in t.inner) { t.inner[k] = v; } else { t.outer[k] = v; } return true; },' +
  ' deleteProperty(t, k) { if (k in t.inner) { return delete t.inner[k]; } return delete t.outer[k]; }' +
  ' })';
const WITH_OWNER_FN_SOURCE =
  '(function(p, k) { while (p) { if (k in p.inner) return p.inner; if (!p.outerPair) return p.outer; p = p.outerPair; } })';
let _withChainHandlerAst = null;
let _withOwnerFnAst = null;
function stripSyntheticWithAst(expr) {
  const stack = [expr];
  const nodes = [];
  while (stack.length > 0) {
    const n = stack.pop();
    if (!n || typeof n !== 'object') continue;
    nodes.push(n);
    if (Array.isArray(n)) {
      for (const c of n) stack.push(c);
      continue;
    }
    if (typeof n.type !== 'string') continue;
    for (const k of Object.keys(n)) {
      if (k !== 'loc' && n[k] && typeof n[k] === 'object') stack.push(n[k]);
    }
    n.loc = null;
    n.start = 0;
    n.end = 0;
    if (n.type === 'BinaryExpression' && n.operator === 'in') n._isWithCheck = true;
  }
  for (let i = nodes.length - 1; i >= 0; i--) Object.freeze(nodes[i]);
  return expr;
}
function withChainHandlerAst() {
  if (_withChainHandlerAst) return _withChainHandlerAst;
  const expr = parseModule(WITH_CHAIN_HANDLER_SOURCE, '<with-chain>', { sourceType: 'script' }).body[0].expression;
  _withChainHandlerAst = stripSyntheticWithAst(expr);
  return _withChainHandlerAst;
}
function withOwnerFnAst() {
  if (_withOwnerFnAst) return _withOwnerFnAst;
  const expr = parseModule(WITH_OWNER_FN_SOURCE, '<with-owner>', { sourceType: 'script' }).body[0].expression;
  _withOwnerFnAst = stripSyntheticWithAst(expr);
  return _withOwnerFnAst;
}

function createControlFlow(hooks) {
  function afterStmtStep(ctx) {
    if (ctx.currentBlock && isLiveOpenBlock(ctx.currentBlock) && ctx.currentBlock._hasMayThrow) {
      emitTryThrowCheck(ctx, null);
    }
    if (ctx.currentBlock && ctx.currentBlock.terminator) {
      const dead = createBlock(ctx.module);
      dead._dead = true;
      ctx.blocks.set(dead.id, dead);
      ctx.currentBlock = dead;
    }
  }

  function progAfterStmtStep(ctx) {
    afterStmtStep(ctx);
  }

  // Enqueue a BlockStatement's body: push block_enter (with direct
  // lexical pre-binding), then each statement in reverse order
  // (each followed by after_stmt), then block_exit at the bottom.
  function enqueueBlock(ctx, node) {
    // LIFO order: we want the first body stmt to run first, so push
    // block_exit first, then each stmt in reverse with after_stmt.
    ctx._work.push({ kind: 'block_exit' });
    for (let i = node.body.length - 1; i >= 0; i--) {
      ctx._work.push({ kind: 'after_stmt' });
      ctx._work.push({ kind: 'lower_stmt', node: node.body[i] });
    }
    ctx._work.push({ kind: 'block_enter', bodyNodes: node.body, scopeNode: node });
  }

  // --- If statement -------------------------------------------------------
  //
  // Lowering produces: predBlock (Branch), thenBlock, elseBlock?,
  // mergeBlock. The consequent and alternate are lowered as child
  // statement tasks that run in between the phase transitions.

  function beginIf(ctx, node, loc) {
    const condReg = hooks.lowerExpression(ctx, node.test);
    if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) emitTryThrowCheck(ctx, loc);
    const predBlock = ctx.currentBlock;
    const predLive = isLiveOpenBlock(predBlock);

    const thenBlock = createBlock(ctx.module);
    ctx.blocks.set(thenBlock.id, thenBlock);

    const elseBlock = node.alternate ? createBlock(ctx.module) : null;
    if (elseBlock) {
      ctx.blocks.set(elseBlock.id, elseBlock);
    }

    const mergeBlock = createBlock(ctx.module);
    ctx.blocks.set(mergeBlock.id, mergeBlock);

    if (predLive) {
      addEdge(predBlock, thenBlock);
      if (elseBlock) addEdge(predBlock, elseBlock);
      else addEdge(predBlock, mergeBlock);
      emit(ctx.module, predBlock, {
        op: OP.BRANCH,
        cond: condReg,
        trueTarget: thenBlock.id,
        falseTarget: elseBlock ? elseBlock.id : mergeBlock.id,
      }, loc);
    } else {
      thenBlock._dead = true;
      if (elseBlock) elseBlock._dead = true;
      mergeBlock._dead = true;
    }

    // Snapshot the scope for phi generation at the merge.
    const entryScope = snapshotScope(ctx.scope);

    const ifCtx = {
      startLoc: loc,
      predBlock,
      thenBlock,
      elseBlock,
      mergeBlock,
      entryScope,
      thenExitBlock: null,
      thenScope: null,
      elseExitBlock: null,
      elseScope: null,
    };

    ctx._work.push({ kind: 'if_merge', ifCtx });
    if (elseBlock) {
      ctx._work.push({ kind: 'if_after_else', ifCtx });
      ctx._work.push({ kind: 'after_stmt' });
      ctx._work.push({ kind: 'lower_stmt', node: asBranchStatement(node.alternate) });
      ctx._work.push({ kind: 'if_after_then', ifCtx, hasElse: true });
    } else {
      ctx._work.push({ kind: 'if_after_then', ifCtx, hasElse: false });
    }
    ctx._work.push({ kind: 'after_stmt' });
    ctx._work.push({ kind: 'lower_stmt', node: asBranchStatement(node.consequent) });
    ctx.currentBlock = thenBlock;
  }

  function ifAfterThenStep(ctx, task) {
    const c = task.ifCtx;
    c.thenExitBlock = ctx.currentBlock;
    c.thenScope = snapshotScope(ctx.scope);
    restoreScope(ctx.scope, c.entryScope);
    if (isLiveOpenBlock(c.thenExitBlock)) {
      emit(ctx.module, c.thenExitBlock, {
        op: OP.JUMP, target: c.mergeBlock.id,
      }, null);
      addEdge(c.thenExitBlock, c.mergeBlock);
    }
    if (task.hasElse) {
      ctx.currentBlock = c.elseBlock;
    } else {
      ctx.currentBlock = c.mergeBlock;
    }
  }

  function ifAfterElseStep(ctx, task) {
    const c = task.ifCtx;
    c.elseExitBlock = ctx.currentBlock;
    c.elseScope = snapshotScope(ctx.scope);
    restoreScope(ctx.scope, c.entryScope);
    if (isLiveOpenBlock(c.elseExitBlock)) {
      emit(ctx.module, c.elseExitBlock, {
        op: OP.JUMP, target: c.mergeBlock.id,
      }, null);
      addEdge(c.elseExitBlock, c.mergeBlock);
    }
    ctx.currentBlock = c.mergeBlock;
  }

  function ifMergeStep(ctx, task) {
    const c = task.ifCtx;
    const loc = c.startLoc;
    // Determine which predecessor scopes actually reach the merge block
    // (excluding branches that terminated via return/throw/break/continue).
    const rawPhiBlocks = c.elseExitBlock
      ? [[c.thenExitBlock, c.thenScope], [c.elseExitBlock, c.elseScope]]
      : [[c.thenExitBlock, c.thenScope], [c.predBlock, c.entryScope]];
    const phiBlocks = rawPhiBlocks.filter(
      ([exitBlock]) => exitBlock && exitBlock.succs.includes(c.mergeBlock.id)
    );
    if (phiBlocks.length === 0) {
      c.mergeBlock._dead = true;
      return;
    }

    emitScopePhis(ctx, c.mergeBlock, phiBlocks.map(([block, scope]) => ({ block, scope })), loc);
  }

  // --- Labeled statements -------------------------------------------------
  //
  // `a: b: stmt`: collect stacked labels iteratively. If the inner
  // statement is a loop or `switch`, pass the labels to its entry on
  // `ctx._loopStack`. Otherwise push a labeled-block break target
  // onto `ctx._loopStack` and reconcile `break <label>` at its exit.
  function beginLabeled(ctx, node, loc) {
    const labels = [];
    let cur = node;
    while (cur && cur.type === 'LabeledStatement') {
      if (cur.label && cur.label.name) labels.push(cur.label.name);
      cur = cur.body;
    }
    if (!cur) return;
    if (cur.type === 'WhileStatement' || cur.type === 'DoWhileStatement' ||
        cur.type === 'ForStatement' || cur.type === 'ForInStatement' ||
        cur.type === 'ForOfStatement' || cur.type === 'SwitchStatement') {
      ctx._pendingLabels = labels;
      ctx._work.push({ kind: 'lower_stmt', node: cur });
      return;
    }
    const exitBlock = createBlock(ctx.module);
    ctx.blocks.set(exitBlock.id, exitBlock);
    const entryScope = snapshotScope(ctx.scope);
    const exitScopeDepth = ctx.scope.frames.length;
    if (!ctx._loopStack) ctx._loopStack = [];
    ctx._loopStack.push({
      isLabeledBlock: true,
      labels,
      exitBlock,
      continueTarget: null,
      breakSources: [],
      exitScopeDepth,
      finallyDepth: ctx._finallyStack ? ctx._finallyStack.length : 0,
      catchDepth: ctx._catchStack ? ctx._catchStack.length : 0,
    });
    ctx._work.push({
      kind: 'finish_labeled_stmt',
      exitBlock,
      entryScope,
      exitScopeDepth,
      loc,
    });
    ctx._work.push({ kind: 'after_stmt' });
    ctx._work.push({ kind: 'lower_stmt', node: cur });
  }

  function finishLabeledStmtStep(ctx, task) {
    const entry = ctx._loopStack.pop();
    const bodyExitBlock = ctx.currentBlock;
    const bodyExitScope = trimSnapshotToDepth(snapshotScope(ctx.scope), task.exitScopeDepth);
    const preds = [];
    if (isLiveOpenBlock(bodyExitBlock)) {
      emit(ctx.module, bodyExitBlock, {
        op: OP.JUMP, target: task.exitBlock.id,
      }, task.loc);
      addEdge(bodyExitBlock, task.exitBlock);
      preds.push({ block: bodyExitBlock, scope: bodyExitScope });
    }
    for (const src of entry.breakSources || []) {
      preds.push({
        block: src.block,
        scope: trimSnapshotToDepth(src.scope, task.exitScopeDepth),
      });
    }
    ctx.currentBlock = task.exitBlock;
    restoreScope(ctx.scope, task.entryScope);
    if (preds.length > 0) {
      emitScopePhis(ctx, task.exitBlock, preds, task.loc);
    } else {
      task.exitBlock._dead = true;
    }
  }

  // --- Loop lowering ------------------------------------------------------
  //
  // All loop forms share the same CFG backbone:
  //
  //   predBlock (falls through) → headerBlock (branch on cond)
  //     condExitBlock.trueTarget  = bodyBlock
  //     condExitBlock.falseTarget = exitBlock
  //   bodyBlock → ... → headerBlock  (back edge)
  //
  // Phi nodes at the header merge the pre-loop values with the
  // body's output values. To insert them correctly we have to
  // precompute which names the body assigns — we walk the body
  // AST and collect written identifier names (stopping at
  // nested function boundaries).
  //
  // `break` and `continue` jump to the loop's exitBlock and
  // continueTarget respectively. We track these on a
  // ctx._loopStack so nested loops and labeled targets work.
  //
  // The worklist's monotone fixpoint handles loop convergence:
  // each back edge re-enqueues the header with the joined state,
  // and the finite-height Value lattice guarantees termination.
  // No iteration cap is needed — divergence would be a lattice
  // bug that should surface as a hang rather than silent
  // imprecision.

  function beginWhile(ctx, node, loc) {
    const labels = ctx._pendingLabels || null;
    ctx._pendingLabels = null;
    const predBlock = ctx.currentBlock;
    const exitScopeDepth = ctx.scope.frames.length;

    // Pre-scan the body AND test AST for names that get assigned inside
    // (not counting inner functions).
    const loopDefs = new Set();
    collectAssignedNames([node.body], loopDefs);
    if (node.test) collectAssignedNamesFromExpression(node.test, loopDefs);

    // Allocate header, body, and exit blocks.
    const headerBlock = createBlock(ctx.module);
    ctx.blocks.set(headerBlock.id, headerBlock);
    if (isLiveOpenBlock(predBlock)) {
      addEdge(predBlock, headerBlock);
      emit(ctx.module, predBlock, {
        op: OP.JUMP, target: headerBlock.id,
      }, loc);
    } else {
      headerBlock._dead = true;
    }

    const bodyBlock = createBlock(ctx.module);
    ctx.blocks.set(bodyBlock.id, bodyBlock);

    const exitBlock = createBlock(ctx.module);
    ctx.blocks.set(exitBlock.id, exitBlock);

    // Emit a Phi at the header for each loop-def name, with one
    // incoming entry (from predBlock) for now. Back-edge incomings
    // are appended in finishLoopBodyStep.
    const phis = [];  // { name, destReg, instr }
    for (const name of loopDefs) {
      const b = lookupBinding(ctx.scope, name);
      if (!b || b.reg == null || b.boxed) continue;
      const currentReg = b.reg;
      const destReg = newRegister(ctx.module);
      const phiInstr = {
        op: OP.PHI,
        dest: destReg,
        incoming: isLiveOpenBlock(predBlock) || predBlock.succs.includes(headerBlock.id)
          ? [{ pred: predBlock.id, value: currentReg }]
          : [],
      };
      emit(ctx.module, headerBlock, phiInstr, loc);
      updateName(ctx.scope, name, destReg);
      phis.push({ name, destReg, instr: phiInstr });
    }

    // Lower the condition starting at headerBlock. Note that
    // ternary/logical expressions inside `node.test` may advance
    // `ctx.currentBlock` to a new merge block (`condExitBlock`).
    ctx.currentBlock = headerBlock;
    const condReg = hooks.lowerExpression(ctx, node.test);
    if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) emitTryThrowCheck(ctx, loc);
    const condExitBlock = ctx.currentBlock;
    const headerExitScope = snapshotScope(ctx.scope);
    if (isLiveOpenBlock(condExitBlock)) {
      emit(ctx.module, condExitBlock, {
        op: OP.BRANCH,
        cond: condReg,
        trueTarget: bodyBlock.id,
        falseTarget: exitBlock.id,
      }, loc);
      addEdge(condExitBlock, bodyBlock);
      addEdge(condExitBlock, exitBlock);
    } else {
      bodyBlock._dead = true;
    }

    if (!ctx._loopStack) ctx._loopStack = [];
    ctx._loopStack.push({
      labels,
      headerBlock,
      condExitBlock,
      headerExitScope,
      bodyBlock,
      exitBlock,
      continueTarget: headerBlock,
      phis,
      hasLexicalFrame: false,
      bodyScopeDepth: exitScopeDepth,
      exitScopeDepth,
      finallyDepth: ctx._finallyStack ? ctx._finallyStack.length : 0,
      catchDepth: ctx._catchStack ? ctx._catchStack.length : 0,
    });

    // Switch to the body block and queue body lowering + finish.
    ctx.currentBlock = bodyBlock;
    ctx._work.push({ kind: 'finish_loop_body', loc });
    ctx._work.push({ kind: 'after_stmt' });
    ctx._work.push({ kind: 'lower_stmt', node: node.body });
  }

  // beginForInOf — lower `for (LEFT of RIGHT) BODY` and
  // `for (LEFT in RIGHT) BODY`.
  function beginForInOf(ctx, node, loc) {
    const labels = ctx._pendingLabels || null;
    ctx._pendingLabels = null;
    const isOf = node.type === 'ForOfStatement';
    const exitScopeDepth = ctx.scope.frames.length;

    // Annex B.3.5: `for (var x = init in obj)` evaluates `init` and binds `x`
    // BEFORE evaluating `obj` (so `init` runs even when `obj` has 0 keys).
    if (!isOf && node.left && node.left.type === 'VariableDeclaration' &&
        node.left.kind === 'var' && node.left.declarations) {
      for (const decl of node.left.declarations) {
        if (decl && decl.init) {
          const initReg = hooks.lowerExpression(ctx, decl.init);
          if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) emitTryThrowCheck(ctx, loc);
          hooks.bindDestructuringTarget(ctx, decl.id, initReg, BIND.VAR, loc);
        }
      }
    }

    // Evaluate the iterable ONCE, in the pred block.
    const iterReg = hooks.lowerExpression(ctx, node.right);
    if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) emitTryThrowCheck(ctx, loc);
    let predExitBlock = ctx.currentBlock;

    const leftKind = node.left && node.left.type === 'VariableDeclaration' ? node.left.kind : null;
    const isLexicalDecl = leftKind === 'let' || leftKind === 'const' ||
      leftKind === 'using' || leftKind === 'await using';
    const isUsingForOf = leftKind === 'using' || leftKind === 'await using';
    if (isLexicalDecl) {
      pushBlockFrame(ctx.scope, ctx.module, node);
    }
    const bodyScopeDepth = ctx.scope.frames.length;

    // Names assigned in the body (and bare/var loop targets, plus defaults/computed
    // keys in destructuring targets) need header phis. Do NOT emit header phis for
    // names shadowed by this loop's own lexical `let`/`const`/`using` target binding!
    const loopDefs = new Set();
    collectAssignedNames([node.body], loopDefs);
    if (node.left && node.left.type !== 'VariableDeclaration') {
      collectPatternAssignedNames(node.left, loopDefs);
    } else if (node.left && node.left.type === 'VariableDeclaration') {
      for (const d of node.left.declarations || []) {
        if (d && d.id) collectPatternAssignedNames(d.id, loopDefs);
      }
      if (isLexicalDecl) {
        const lexTargetNames = new Set();
        for (const d of node.left.declarations || []) {
          if (d && d.id) collectPatternIdentifiers(d.id, lexTargetNames);
        }
        for (const nm of lexTargetNames) loopDefs.delete(nm);
      }
    }

    const headerBlock = createBlock(ctx.module);
    ctx.blocks.set(headerBlock.id, headerBlock);

    // Lower both `for (k in obj)` (`forInKeys`) and `for (v of iterable)`
    // (`forOfItems`) to an indexed loop over the materialized key/element array
    // so concrete objects/arrays/sets/maps/entries preserve exact per-iteration
    // bindings and closure captures, while dynamic/opaque iterables fall back
    // soundly to an opaque length and over-approximated element.
    let forInMeta = null;
    let updateBlock = null;
    if (isLiveOpenBlock(predExitBlock)) {
      const keysReg = newRegister(ctx.module);
      const lenReg = newRegister(ctx.module);
      const zeroReg = newRegister(ctx.module);
      const oneReg = newRegister(ctx.module);
      emit(ctx.module, predExitBlock, {
        op: OP.CAST,
        castKind: isOf ? 'forOfItems' : 'forInKeys',
        dest: keysReg,
        source: iterReg,
        forAwait: !!(isOf && node.await),
      }, loc);
      if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) emitTryThrowCheck(ctx, loc);
      predExitBlock = ctx.currentBlock;
      if (isLiveOpenBlock(predExitBlock)) {
        emit(ctx.module, predExitBlock, {
          op: OP.GET_PROP, dest: lenReg, object: keysReg, propName: 'length',
        }, loc);
        emit(ctx.module, predExitBlock, { op: OP.CONST, dest: zeroReg, value: 0 }, loc);
        emit(ctx.module, predExitBlock, { op: OP.CONST, dest: oneReg, value: 1 }, loc);
        updateBlock = createBlock(ctx.module);
        ctx.blocks.set(updateBlock.id, updateBlock);
        forInMeta = { keysReg, lenReg, zeroReg, oneReg, idxReg: null, idxPhi: null, isForOf: isOf, forAwait: !!(isOf && node.await) };
      }
    }

    if (isLiveOpenBlock(predExitBlock)) {
      addEdge(predExitBlock, headerBlock);
      emit(ctx.module, predExitBlock, {
        op: OP.JUMP, target: headerBlock.id,
      }, loc);
    } else {
      headerBlock._dead = true;
    }

    const bodyBlock = createBlock(ctx.module);
    ctx.blocks.set(bodyBlock.id, bodyBlock);

    const exitBlock = createBlock(ctx.module);
    ctx.blocks.set(exitBlock.id, exitBlock);

    if (forInMeta) {
      const idxReg = newRegister(ctx.module);
      const idxPhi = {
        op: OP.PHI,
        dest: idxReg,
        incoming: predExitBlock.succs.includes(headerBlock.id)
          ? [{ pred: predExitBlock.id, value: forInMeta.zeroReg }]
          : [],
      };
      emit(ctx.module, headerBlock, idxPhi, loc);
      headerBlock._exactForInIdx = {
        idxReg,
        lenReg: forInMeta.lenReg,
        keysReg: forInMeta.keysReg,
        isForOf: !!forInMeta.isForOf,
      };
      forInMeta.idxReg = idxReg;
      forInMeta.idxPhi = idxPhi;
    }

    const phis = [];
    for (const name of loopDefs) {
      const b = lookupBinding(ctx.scope, name);
      if (!b || b.reg == null || b.boxed) continue;
      const currentReg = b.reg;
      const destReg = newRegister(ctx.module);
      const phiInstr = {
        op: OP.PHI,
        dest: destReg,
        incoming: predExitBlock.succs.includes(headerBlock.id)
          ? [{ pred: predExitBlock.id, value: currentReg }]
          : [],
      };
      emit(ctx.module, headerBlock, phiInstr, loc);
      updateName(ctx.scope, name, destReg);
      phis.push({ name, destReg, instr: phiInstr });
    }

    const headerExitScope = snapshotScope(ctx.scope);

    // Header: branch on whether another element remains.
    ctx.currentBlock = headerBlock;
    if (isLiveOpenBlock(headerBlock)) {
      const condReg = newRegister(ctx.module);
      if (forInMeta) {
        emit(ctx.module, headerBlock, {
          op: OP.BIN_OP, dest: condReg, operator: '<',
          left: forInMeta.idxReg, right: forInMeta.lenReg,
        }, loc);
      } else {
        emit(ctx.module, headerBlock, {
          op: OP.OPAQUE,
          dest: condReg,
          reason: REASONS.UNIMPLEMENTED,
          details: 'for-' + (isOf ? 'of' : 'in') +
            ' trip count is not derived from the iterable; the body is ' +
            'analysed as may-execute, so the loop is entered and exited ' +
            'without a bound',
          affects: null,
        }, loc);
      }
      emit(ctx.module, headerBlock, {
        op: OP.BRANCH,
        cond: condReg,
        trueTarget: bodyBlock.id,
        falseTarget: exitBlock.id,
      }, loc);
      addEdge(headerBlock, bodyBlock);
      addEdge(headerBlock, exitBlock);
    } else {
      bodyBlock._dead = true;
    }

    // Body: bind LEFT, then lower the user's body into the same block.
    ctx.currentBlock = bodyBlock;
    let boundReg;
    if (forInMeta) {
      boundReg = newRegister(ctx.module);
      emit(ctx.module, bodyBlock, {
        op: OP.GET_INDEX, dest: boundReg, object: forInMeta.keysReg, key: forInMeta.idxReg,
      }, loc);
    } else {
      const keyReg = newRegister(ctx.module);
      emit(ctx.module, bodyBlock, {
        op: OP.OPAQUE,
        dest: keyReg,
        reason: REASONS.UNIMPLEMENTED,
        details: isOf
          ? 'for-of element position is not tracked per iteration'
          : 'for-in enumerates property names the analysis does not list',
        affects: null,
      }, loc);

      if (isOf) {
        boundReg = newRegister(ctx.module);
        emit(ctx.module, bodyBlock, {
          op: OP.GET_INDEX, dest: boundReg, object: iterReg, key: keyReg,
        }, loc);
      } else {
        boundReg = keyReg;
      }
    }
    bindForTarget(ctx, node.left, boundReg, loc);

    if (!ctx._loopStack) ctx._loopStack = [];
    ctx._loopStack.push({
      labels,
      headerBlock,
      condExitBlock: headerBlock,
      headerExitScope,
      bodyBlock,
      updateBlock,
      exitBlock,
      continueTarget: updateBlock || headerBlock,
      phis,
      forInMeta,
      hasLexicalFrame: isLexicalDecl,
      isUsingForOf,
      bodyScopeDepth,
      exitScopeDepth,
      finallyDepth: ctx._finallyStack ? ctx._finallyStack.length : 0,
      catchDepth: ctx._catchStack ? ctx._catchStack.length : 0,
    });

    ctx._work.push({ kind: 'finish_loop_body', loc });
    ctx._work.push({ kind: 'after_stmt' });
    ctx._work.push({ kind: 'lower_stmt', node: node.body });
  }

  // bindForTarget — bind a for-in / for-of loop target to the
  // register holding this iteration's value.
  function bindForTarget(ctx, left, valueReg, loc) {
    if (!left) return;
    if (left.type === 'VariableDeclaration') {
      const declKind = left.kind || 'var';
      const isUsing = declKind === 'using' || declKind === 'await using';
      const bindingKind = declKind === 'let' ? BIND.LET
        : (declKind === 'const' || isUsing) ? BIND.CONST
        : BIND.VAR;
      const decl = left.declarations && left.declarations[0];
      if (decl) hooks.bindDestructuringTarget(ctx, decl.id, valueReg, bindingKind, loc);
      if (isUsing && ctx.scope.frames.length > 0) {
        addFrameDisposable(ctx.scope, { reg: valueReg, isAsync: declKind === 'await using', loc });
      }
      return;
    }
    if (left.type === 'Identifier') {
      emitIdentStore(ctx, left.name, valueReg, loc);
      return;
    }
    // ObjectPattern / ArrayPattern / MemberExpression in the bare form.
    hooks.assignDestructuringTarget(ctx, hooks.exprToPattern(left), valueReg, loc);
  }

  function beginDoWhile(ctx, node, loc) {
    const labels = ctx._pendingLabels || null;
    ctx._pendingLabels = null;
    const predBlock = ctx.currentBlock;
    const exitScopeDepth = ctx.scope.frames.length;

    const loopDefs = new Set();
    collectAssignedNames([node.body], loopDefs);
    if (node.test) collectAssignedNamesFromExpression(node.test, loopDefs);

    const bodyBlock = createBlock(ctx.module);
    ctx.blocks.set(bodyBlock.id, bodyBlock);
    if (isLiveOpenBlock(predBlock)) {
      addEdge(predBlock, bodyBlock);
      emit(ctx.module, predBlock, {
        op: OP.JUMP, target: bodyBlock.id,
      }, loc);
    } else {
      bodyBlock._dead = true;
    }

    const condBlock = createBlock(ctx.module);
    ctx.blocks.set(condBlock.id, condBlock);

    const exitBlock = createBlock(ctx.module);
    ctx.blocks.set(exitBlock.id, exitBlock);

    // Phis at bodyBlock: pre-loop entry + back edge from condExitBlock.
    const phis = [];
    for (const name of loopDefs) {
      const b = lookupBinding(ctx.scope, name);
      if (!b || b.reg == null || b.boxed) continue;
      const currentReg = b.reg;
      const destReg = newRegister(ctx.module);
      const phiInstr = {
        op: OP.PHI,
        dest: destReg,
        incoming: predBlock.succs.includes(bodyBlock.id)
          ? [{ pred: predBlock.id, value: currentReg }]
          : [],
      };
      emit(ctx.module, bodyBlock, phiInstr, loc);
      updateName(ctx.scope, name, destReg);
      phis.push({ name, destReg, instr: phiInstr });
    }
    const entryScope = snapshotScope(ctx.scope);

    if (!ctx._loopStack) ctx._loopStack = [];
    ctx._loopStack.push({
      labels,
      headerBlock: bodyBlock,
      bodyBlock,
      exitBlock,
      condBlock,
      continueTarget: condBlock,
      entryScope,
      phis,
      isDoWhile: true,
      testNode: node.test,
      hasLexicalFrame: false,
      bodyScopeDepth: exitScopeDepth,
      exitScopeDepth,
      finallyDepth: ctx._finallyStack ? ctx._finallyStack.length : 0,
      catchDepth: ctx._catchStack ? ctx._catchStack.length : 0,
    });

    ctx.currentBlock = bodyBlock;
    ctx._work.push({ kind: 'finish_do_while_cond', loc });
    ctx._work.push({ kind: 'after_stmt' });
    ctx._work.push({ kind: 'lower_stmt', node: node.body });
  }

  function beginFor(ctx, node, loc) {
    const labels = ctx._pendingLabels || null;
    ctx._pendingLabels = null;
    const exitScopeDepth = ctx.scope.frames.length;

    const initKind = node.init && node.init.type === 'VariableDeclaration' ? node.init.kind : null;
    const isLexicalInit = initKind === 'let' || initKind === 'const' ||
      initKind === 'using' || initKind === 'await using';
    const isUsingInit = initKind === 'using' || initKind === 'await using';
    if (isLexicalInit) {
      pushBlockFrame(ctx.scope, ctx.module, node);
    }
    const bodyScopeDepth = ctx.scope.frames.length;

    // Lower init (if any) directly into the current block.
    if (node.init) {
      if (node.init.type === 'VariableDeclaration') {
        lowerVarDecl(ctx, node.init, loc);
      } else {
        hooks.lowerExpression(ctx, node.init);
      }
      if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) emitTryThrowCheck(ctx, loc);
    }
    const initExitBlock = ctx.currentBlock;

    // Collect names assigned inside body, test, OR update.
    const loopDefs = new Set();
    collectAssignedNames([node.body], loopDefs);
    if (node.test) collectAssignedNamesFromExpression(node.test, loopDefs);
    if (node.update) collectAssignedNamesFromExpression(node.update, loopDefs);

    const headerBlock = createBlock(ctx.module);
    ctx.blocks.set(headerBlock.id, headerBlock);
    if (isLiveOpenBlock(initExitBlock)) {
      addEdge(initExitBlock, headerBlock);
      emit(ctx.module, initExitBlock, {
        op: OP.JUMP, target: headerBlock.id,
      }, loc);
    } else {
      headerBlock._dead = true;
    }

    const bodyBlock = createBlock(ctx.module);
    ctx.blocks.set(bodyBlock.id, bodyBlock);

    const updateBlock = createBlock(ctx.module);
    ctx.blocks.set(updateBlock.id, updateBlock);

    const exitBlock = createBlock(ctx.module);
    ctx.blocks.set(exitBlock.id, exitBlock);

    // Phis at header: incoming from init-exit + update-exit.
    const phis = [];
    for (const name of loopDefs) {
      const b = lookupBinding(ctx.scope, name);
      if (!b || b.reg == null || b.boxed) continue;
      const currentReg = b.reg;
      const destReg = newRegister(ctx.module);
      const phiInstr = {
        op: OP.PHI,
        dest: destReg,
        incoming: initExitBlock.succs.includes(headerBlock.id)
          ? [{ pred: initExitBlock.id, value: currentReg }]
          : [],
      };
      emit(ctx.module, headerBlock, phiInstr, loc);
      updateName(ctx.scope, name, destReg);
      phis.push({ name, destReg, instr: phiInstr });
    }

    // Lower test starting at headerBlock (ternary/logical in test may
    // advance ctx.currentBlock to a merge block `condExitBlock`).
    ctx.currentBlock = headerBlock;
    let condReg;
    if (node.test) {
      condReg = hooks.lowerExpression(ctx, node.test);
      if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) emitTryThrowCheck(ctx, loc);
    } else {
      condReg = newRegister(ctx.module);
      emit(ctx.module, headerBlock, {
        op: OP.CONST, dest: condReg, value: true,
      }, loc);
    }
    const condExitBlock = ctx.currentBlock;
    const headerExitScope = snapshotScope(ctx.scope);
    let normalExitBlock = condExitBlock;
    let normalExitScope = headerExitScope;
    if (isLiveOpenBlock(condExitBlock)) {
      if (isUsingInit) {
        const dispBlock = createBlock(ctx.module);
        ctx.blocks.set(dispBlock.id, dispBlock);
        emit(ctx.module, condExitBlock, {
          op: OP.BRANCH,
          cond: condReg,
          trueTarget: bodyBlock.id,
          falseTarget: dispBlock.id,
        }, loc);
        addEdge(condExitBlock, bodyBlock);
        addEdge(condExitBlock, dispBlock);
        ctx.currentBlock = dispBlock;
        hooks.emitDisposeForFrame(ctx, ctx.scope.frames[ctx.scope.frames.length - 1]);
        normalExitBlock = ctx.currentBlock;
        normalExitScope = snapshotScope(ctx.scope);
        if (isLiveOpenBlock(normalExitBlock)) {
          emit(ctx.module, normalExitBlock, { op: OP.JUMP, target: exitBlock.id }, loc);
          addEdge(normalExitBlock, exitBlock);
        }
        restoreScope(ctx.scope, headerExitScope);
      } else {
        emit(ctx.module, condExitBlock, {
          op: OP.BRANCH,
          cond: condReg,
          trueTarget: bodyBlock.id,
          falseTarget: exitBlock.id,
        }, loc);
        addEdge(condExitBlock, bodyBlock);
        addEdge(condExitBlock, exitBlock);
      }
    } else {
      bodyBlock._dead = true;
    }

    if (!ctx._loopStack) ctx._loopStack = [];
    ctx._loopStack.push({
      labels,
      headerBlock,
      condExitBlock: normalExitBlock,
      normalExitScope,
      headerExitScope,
      bodyBlock,
      updateBlock,       // where `continue` lands (runs update then header)
      exitBlock,
      continueTarget: updateBlock,
      phis,
      updateNode: node.update,
      hasLexicalFrame: isLexicalInit,
      bodyScopeDepth,
      exitScopeDepth,
      finallyDepth: ctx._finallyStack ? ctx._finallyStack.length : 0,
      catchDepth: ctx._catchStack ? ctx._catchStack.length : 0,
    });

    ctx.currentBlock = bodyBlock;
    ctx._work.push({ kind: 'finish_loop_body', loc });
    ctx._work.push({ kind: 'after_stmt' });
    ctx._work.push({ kind: 'lower_stmt', node: node.body });
  }

  // finish_loop_body — runs after the body has been lowered for
  // while / for / for-in / for-of loops. Closes the back edge,
  // merges continue-source Phis (in updateBlock for `for` loops or
  // headerBlock for `while`), completes header Phis, pops any
  // loop-lexical frame, and reconciles exit Phis from `condExitBlock`
  // (headerExitScope) and `breakSources`.
  function finishLoopBodyStep(ctx, task) {
    const loop = ctx._loopStack.pop();
    const bodyExitBlock = ctx.currentBlock;
    const bodyExitScope = trimSnapshotToDepth(snapshotScope(ctx.scope), loop.bodyScopeDepth);
    const bodyFellThrough = isLiveOpenBlock(bodyExitBlock);

    let backEdgeSource = bodyExitBlock;
    let backEdgeScope = bodyExitScope;
    let hasBackEdge = false;

    if (loop.updateBlock) {
      const updatePreds = [];
      if (bodyFellThrough) {
        emit(ctx.module, bodyExitBlock, {
          op: OP.JUMP, target: loop.updateBlock.id,
        }, task.loc);
        addEdge(bodyExitBlock, loop.updateBlock);
        updatePreds.push({ block: bodyExitBlock, scope: bodyExitScope });
      }
      for (const src of loop.continueSources || []) {
        updatePreds.push({
          block: src.block,
          scope: trimSnapshotToDepth(src.scope, loop.bodyScopeDepth),
        });
      }
      ctx.currentBlock = loop.updateBlock;
      restoreScope(ctx.scope, loop.headerExitScope);
      if (updatePreds.length > 0) {
        emitScopePhis(ctx, loop.updateBlock, updatePreds, task.loc);
        if (loop.isUsingForOf && loop.hasLexicalFrame && loop.bodyScopeDepth > 0) {
          hooks.emitDisposeForFrame(ctx, ctx.scope.frames[loop.bodyScopeDepth - 1]);
        }
        if (loop.updateNode && isLiveOpenBlock(ctx.currentBlock)) {
          hooks.lowerExpression(ctx, loop.updateNode);
          if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) emitTryThrowCheck(ctx, task.loc);
        }
        let nextForInIdxReg = null;
        if (loop.forInMeta && isLiveOpenBlock(ctx.currentBlock)) {
          nextForInIdxReg = newRegister(ctx.module);
          emit(ctx.module, ctx.currentBlock, {
            op: OP.BIN_OP, dest: nextForInIdxReg, operator: '+',
            left: loop.forInMeta.idxReg, right: loop.forInMeta.oneReg,
          }, task.loc);
        }
        backEdgeSource = ctx.currentBlock;
        backEdgeScope = trimSnapshotToDepth(snapshotScope(ctx.scope), loop.bodyScopeDepth);
        if (isLiveOpenBlock(backEdgeSource)) {
          emit(ctx.module, backEdgeSource, {
            op: OP.JUMP, target: loop.headerBlock.id,
          }, task.loc);
          addEdge(backEdgeSource, loop.headerBlock);
          if (loop.forInMeta && nextForInIdxReg != null) {
            loop.forInMeta.idxPhi.incoming.push({ pred: backEdgeSource.id, value: nextForInIdxReg });
          }
          hasBackEdge = true;
        }
      } else {
        loop.updateBlock._dead = true;
        emit(ctx.module, loop.updateBlock, { op: OP.UNREACHABLE }, task.loc);
      }
    } else {
      if (bodyFellThrough) {
        emit(ctx.module, bodyExitBlock, {
          op: OP.JUMP, target: loop.headerBlock.id,
        }, task.loc);
        addEdge(bodyExitBlock, loop.headerBlock);
        hasBackEdge = true;
      }
    }

    // --- Header phi completion ---
    for (const phi of loop.phis) {
      if (hasBackEdge) {
        const finalReg = lookupInSnapshot(backEdgeScope, phi.name);
        if (finalReg != null) {
          phi.instr.incoming.push({ pred: backEdgeSource.id, value: finalReg });
        }
      }
      if (!loop.updateBlock && loop.continueSources) {
        for (const src of loop.continueSources) {
          const reg = lookupInSnapshot(
            trimSnapshotToDepth(src.scope, loop.bodyScopeDepth),
            phi.name
          );
          if (reg != null) {
            phi.instr.incoming.push({ pred: src.block.id, value: reg });
          }
        }
      }
    }

    // Restore scope to the header-exit snapshot, then pop any
    // `for (let/const/using ...)` lexical frame so outer variables of
    // the same name are never clobbered.
    restoreScope(ctx.scope, loop.headerExitScope);
    if (loop.hasLexicalFrame) {
      if (ctx.fn && ctx.scope.frames.length > 0) {
        // ECMA-262 §14.7.4.3 (CreatePerIterationEnvironment): a `for (let/const)`
        // loop variable updated across iterations (present in `loop.phis`) gets a
        // fresh lexical binding per iteration. Its header-phi register is refined
        // by the negated loop test on exit (`!(i < N)`), which no loop-body
        // closure ever observed — omit those phi slots from `_finalSlotRegs` so
        // escaped closures read their creation-time per-iteration `c.value`.
        let skipPhiNames = null;
        if (loop.phis && loop.phis.length > 0) {
          skipPhiNames = new Set();
          for (let pi = 0; pi < loop.phis.length; pi++) skipPhiNames.add(loop.phis[pi].name);
        }
        recordDyingFrameSlots(ctx.fn, ctx.scope.frames[ctx.scope.frames.length - 1], skipPhiNames, true);
      }
      popFrame(ctx.scope);
    }

    // --- Exit block phi nodes ---
    const exitPreds = [];
    if (loop.condExitBlock && loop.condExitBlock.succs.includes(loop.exitBlock.id)) {
      exitPreds.push({
        block: loop.condExitBlock,
        scope: trimSnapshotToDepth(loop.normalExitScope || loop.headerExitScope, loop.exitScopeDepth),
      });
    }
    for (const src of loop.breakSources || []) {
      exitPreds.push({
        block: src.block,
        scope: trimSnapshotToDepth(src.scope, loop.exitScopeDepth),
      });
    }

    ctx.currentBlock = loop.exitBlock;
    if (exitPreds.length > 0) {
      emitScopePhis(ctx, loop.exitBlock, exitPreds, task.loc);
    } else {
      loop.exitBlock._dead = true;
    }
  }

  // finish_do_while_cond — runs after a do-while's body has been
  // lowered. Merges body-exit + continueSources at condBlock,
  // evaluates the test (handling ternaries/logicals), emits the
  // Branch on condExitBlock, completes header Phis, and reconciles
  // exit Phis from condExitBlock + breakSources.
  function finishDoWhileCondStep(ctx, task) {
    const loop = ctx._loopStack.pop();
    const bodyExitBlock = ctx.currentBlock;
    const bodyExitScope = trimSnapshotToDepth(snapshotScope(ctx.scope), loop.bodyScopeDepth);
    const bodyFellThrough = isLiveOpenBlock(bodyExitBlock);

    const condPreds = [];
    if (bodyFellThrough) {
      emit(ctx.module, bodyExitBlock, {
        op: OP.JUMP, target: loop.condBlock.id,
      }, task.loc);
      addEdge(bodyExitBlock, loop.condBlock);
      condPreds.push({ block: bodyExitBlock, scope: bodyExitScope });
    }
    for (const src of loop.continueSources || []) {
      condPreds.push({
        block: src.block,
        scope: trimSnapshotToDepth(src.scope, loop.bodyScopeDepth),
      });
    }

    ctx.currentBlock = loop.condBlock;
    restoreScope(ctx.scope, loop.entryScope);
    let condExitBlock = null;
    let condExitScope = null;

    if (condPreds.length > 0) {
      emitScopePhis(ctx, loop.condBlock, condPreds, task.loc);
      const condReg = hooks.lowerExpression(ctx, loop.testNode);
      if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) emitTryThrowCheck(ctx, task.loc);
      condExitBlock = ctx.currentBlock;
      condExitScope = trimSnapshotToDepth(snapshotScope(ctx.scope), loop.bodyScopeDepth);
      if (isLiveOpenBlock(condExitBlock)) {
        emit(ctx.module, condExitBlock, {
          op: OP.BRANCH,
          cond: condReg,
          trueTarget: loop.bodyBlock.id,    // back edge
          falseTarget: loop.exitBlock.id,
        }, task.loc);
        addEdge(condExitBlock, loop.bodyBlock);
        addEdge(condExitBlock, loop.exitBlock);
        // Complete bodyBlock header phis with the condExitBlock back edge.
        for (const phi of loop.phis) {
          const finalReg = lookupInSnapshot(condExitScope, phi.name);
          if (finalReg != null) {
            phi.instr.incoming.push({ pred: condExitBlock.id, value: finalReg });
          }
        }
      }
    } else {
      loop.condBlock._dead = true;
      emit(ctx.module, loop.condBlock, { op: OP.UNREACHABLE }, task.loc);
    }

    // Exit block phi reconciliation (condExitBlock false edge + breakSources).
    const exitPreds = [];
    if (condExitBlock && condExitBlock.succs.includes(loop.exitBlock.id)) {
      exitPreds.push({
        block: condExitBlock,
        scope: trimSnapshotToDepth(condExitScope, loop.exitScopeDepth),
      });
    }
    for (const src of loop.breakSources || []) {
      exitPreds.push({
        block: src.block,
        scope: trimSnapshotToDepth(src.scope, loop.exitScopeDepth),
      });
    }

    ctx.currentBlock = loop.exitBlock;
    restoreScope(ctx.scope, loop.entryScope);
    if (exitPreds.length > 0) {
      emitScopePhis(ctx, loop.exitBlock, exitPreds, task.loc);
    } else {
      loop.exitBlock._dead = true;
    }
  }

  function activeDirectCatch(ctx, minDepth) {
    const floor = minDepth || 0;
    if (!ctx._catchStack || ctx._catchStack.length <= floor) return null;
    const entry = ctx._catchStack[ctx._catchStack.length - 1];
    if (!entry || !entry.isCatch || !entry.block) return null;
    const finDepth = ctx._finallyStack ? ctx._finallyStack.length : 0;
    if (finDepth > (entry.finallyDepth || 0)) return null;
    return entry;
  }

  function activeDirectFinally(ctx) {
    if (!ctx._finallyStack || ctx._finallyStack.length === 0) return null;
    const entry = ctx._finallyStack[ctx._finallyStack.length - 1];
    if (!entry || !entry.finallyBlock) return null;
    // Only route directly to `finally` when it is strictly inside any active `catch`.
    const catchEntry = (ctx._catchStack && ctx._catchStack.length > 0)
      ? ctx._catchStack[ctx._catchStack.length - 1]
      : null;
    if (catchEntry && catchEntry.isCatch && ctx._finallyStack.length <= (catchEntry.finallyDepth || 0)) {
      return null;
    }
    return entry;
  }

  // Emit a dynamic exception check right after potentially-throwing IR ops
  // inside a `try` block. The worklist evaluates `isTryThrowCheck`:
  //   * no throw / mayThrow -> folds to `false` (catch never visited)
  //   * definite throw      -> folds to `true`  (continuation pruned)
  //   * possible throw      -> opaque boolean   (both catch & continuation visited)
  function emitTryThrowCheck(ctx, loc, minCatchDepth) {
    if (!isLiveOpenBlock(ctx.currentBlock)) return;
    if (!ctx.currentBlock._hasMayThrow) return;
    const catchEntry = activeDirectCatch(ctx, minCatchDepth);
    if (catchEntry) {
      const preBlock = ctx.currentBlock;
      const contBlock = createBlock(ctx.module);
      ctx.blocks.set(contBlock.id, contBlock);
      const condReg = newRegister(ctx.module);
      emit(ctx.module, preBlock, {
        op: OP.OPAQUE,
        dest: condReg,
        isTryThrowCheck: true,
        affects: null,
      }, loc);
      emit(ctx.module, preBlock, {
        op: OP.BRANCH,
        cond: condReg,
        trueTarget: catchEntry.block.id,
        falseTarget: contBlock.id,
      }, loc);
      addEdge(preBlock, catchEntry.block);
      addEdge(preBlock, contBlock);
      catchEntry.implicitCatchSources.push({
        block: preBlock,
        scope: snapshotScope(ctx.scope),
      });
      ctx.currentBlock = contBlock;
      emit(ctx.module, contBlock, {
        op: OP.OPAQUE,
        dest: newRegister(ctx.module),
        isCatchParam: true,
        catchClearOnly: true,
        affects: null,
      }, loc);
      return;
    }
    const finEntry = activeDirectFinally(ctx);
    if (finEntry) {
      const preBlock = ctx.currentBlock;
      const contBlock = createBlock(ctx.module);
      ctx.blocks.set(contBlock.id, contBlock);
      const condReg = newRegister(ctx.module);
      emit(ctx.module, preBlock, {
        op: OP.OPAQUE,
        dest: condReg,
        isFinallyThrowCheck: true,
        affects: null,
      }, loc);
      emit(ctx.module, preBlock, {
        op: OP.BRANCH,
        cond: condReg,
        trueTarget: finEntry.finallyBlock.id,
        falseTarget: contBlock.id,
      }, loc);
      addEdge(preBlock, finEntry.finallyBlock);
      addEdge(preBlock, contBlock);
      finEntry.throwExitPreds.push({
        block: preBlock,
        scope: snapshotScope(ctx.scope),
      });
      ctx.currentBlock = contBlock;
    }
  }

  // Emit a dynamic exception check before an abrupt completion (`return`,
  // `break`, `continue`) leaves its `try` body if the current block has
  // un-checked potentially-throwing instructions.
  function emitPreAbruptCatchFork(ctx, loc, targetCatchDepth) {
    emitTryThrowCheck(ctx, loc, targetCatchDepth);
  }

  function findBreakTarget(ctx, labelName) {
    if (!ctx._loopStack || ctx._loopStack.length === 0) return null;
    for (let i = ctx._loopStack.length - 1; i >= 0; i--) {
      const entry = ctx._loopStack[i];
      if (labelName) {
        if (entry.labels && entry.labels.includes(labelName)) return entry;
      } else {
        if (!entry.isLabeledBlock) return entry;
      }
    }
    return null;
  }

  function findContinueTarget(ctx, labelName) {
    if (!ctx._loopStack || ctx._loopStack.length === 0) return null;
    for (let i = ctx._loopStack.length - 1; i >= 0; i--) {
      const entry = ctx._loopStack[i];
      if (!entry.continueTarget) continue;
      if (labelName) {
        if (entry.labels && entry.labels.includes(labelName)) return entry;
      } else {
        return entry;
      }
    }
    return null;
  }

  function emitIteratorCloses(ctx, targetLoopDepth, poppedLoops, loc) {
    if (!ctx._loopStack) return;
    while (ctx._loopStack.length > targetLoopDepth) {
      const lp = ctx._loopStack.pop();
      poppedLoops.push(lp);
      if (lp && lp.forInMeta && lp.forInMeta.isForOf && lp.forInMeta.keysReg != null &&
          isLiveOpenBlock(ctx.currentBlock)) {
        emit(ctx.module, ctx.currentBlock, {
          op: OP.CAST,
          castKind: 'closeIterator',
          dest: newRegister(ctx.module),
          source: lp.forInMeta.keysReg,
          forAwait: !!lp.forInMeta.forAwait,
        }, loc || null);
      }
    }
  }

  // Step-by-step abrupt completion unwinding (return / break / continue / throw):
  //   * Pops ONE `finally` frame at a time so an abrupt exit from an inner
  //     `finally` still unwinds outer `finally` blocks on `_finallyStack`.
  //   * Pops any sibling/inner `catch` frames (down to `fin.catchDepth`) and
  //     inner `with` frames (down to `fin.withDepth`) before lowering `finally`,
  //     so throws inside `finally` never enter their own sibling `catch`.
  //   * Trims `ctx.scope` to `fin.outerScopeDepth` before lowering `finally` so
  //     inner block lexicals cannot shadow outer bindings inside `finally`.
  //   * Interleaves `using` / `await using` disposal and `for-of` `IteratorClose`
  //     inner-to-outer with crossed `catch` and `finally` boundaries.
  function startAbruptUnwind(ctx, unwind) {
    if (!ctx._finallyStack) ctx._finallyStack = [];
    if (!ctx._catchStack) ctx._catchStack = [];
    if (!ctx._withStack) ctx._withStack = [];
    if (!ctx._loopStack) ctx._loopStack = [];
    if (!isLiveOpenBlock(ctx.currentBlock)) return;
    const targetCatchDepth = unwind.targetCatchDepth != null ? unwind.targetCatchDepth : 0;
    const targetLoopDepth = unwind.targetLoopDepth != null ? unwind.targetLoopDepth : ctx._loopStack.length;
    if (ctx._finallyStack.length > unwind.targetFinallyDepth) {
      unwind.savedScope = snapshotScope(ctx.scope);
      unwind.targetLoopDepth = targetLoopDepth;
      unwind.poppedFinallies = [];
      unwind.poppedCatches = [];
      unwind.poppedWiths = [];
      unwind.poppedLoops = [];
      ctx._work.push({ kind: 'abrupt_step', unwind });
      return;
    }
    // No crossed `finally` blocks: dispose exited frames inner-to-outer,
    // close exited `for-of` iterators, then emit abrupt exit.
    const poppedCatches = [];
    const poppedLoops = [];
    for (let i = ctx.scope.frames.length - 1; i >= unwind.targetScopeDepth; i--) {
      while (ctx._catchStack.length > targetCatchDepth &&
             ctx._catchStack[ctx._catchStack.length - 1].outerScopeDepth > i) {
        poppedCatches.push(ctx._catchStack.pop());
      }
      hooks.emitDisposeForFrame(ctx, ctx.scope.frames[i]);
      if (!isLiveOpenBlock(ctx.currentBlock)) break;
    }
    if (isLiveOpenBlock(ctx.currentBlock)) {
      emitIteratorCloses(ctx, targetLoopDepth, poppedLoops, unwind.loc);
    }
    while (poppedLoops.length > 0) ctx._loopStack.push(poppedLoops.pop());
    while (poppedCatches.length > 0) ctx._catchStack.push(poppedCatches.pop());
    if (isLiveOpenBlock(ctx.currentBlock)) {
      unwind.complete(ctx);
    }
  }

  function abruptStep(ctx, task) {
    const u = task.unwind;
    const targetCatchDepth = u.targetCatchDepth != null ? u.targetCatchDepth : 0;
    const targetLoopDepth = u.targetLoopDepth != null ? u.targetLoopDepth : ctx._loopStack.length;
    const restoreStacks = () => {
      while (u.poppedLoops.length > 0) ctx._loopStack.push(u.poppedLoops.pop());
      while (u.poppedWiths.length > 0) ctx._withStack.push(u.poppedWiths.pop());
      while (u.poppedCatches.length > 0) ctx._catchStack.push(u.poppedCatches.pop());
      while (u.poppedFinallies.length > 0) ctx._finallyStack.push(u.poppedFinallies.pop());
      restoreScope(ctx.scope, u.savedScope);
    };

    if (!isLiveOpenBlock(ctx.currentBlock) || ctx._finallyStack.length <= u.targetFinallyDepth) {
      if (isLiveOpenBlock(ctx.currentBlock)) {
        for (let i = ctx.scope.frames.length - 1; i >= u.targetScopeDepth; i--) {
          while (ctx._catchStack.length > targetCatchDepth &&
                 ctx._catchStack[ctx._catchStack.length - 1].outerScopeDepth > i) {
            u.poppedCatches.push(ctx._catchStack.pop());
          }
          hooks.emitDisposeForFrame(ctx, ctx.scope.frames[i]);
          if (!isLiveOpenBlock(ctx.currentBlock)) break;
        }
      }
      if (isLiveOpenBlock(ctx.currentBlock)) {
        emitIteratorCloses(ctx, targetLoopDepth, u.poppedLoops, u.loc);
      }
      if (isLiveOpenBlock(ctx.currentBlock)) {
        u.complete(ctx);
      }
      restoreStacks();
      return;
    }

    const fin = ctx._finallyStack[ctx._finallyStack.length - 1];
    const finScopeDepth = fin.outerScopeDepth != null ? fin.outerScopeDepth : ctx.scope.frames.length;
    const finCatchDepth = fin.catchDepth != null ? fin.catchDepth : ctx._catchStack.length;
    const finLoopDepth = fin.loopDepth != null ? fin.loopDepth : ctx._loopStack.length;
    for (let i = ctx.scope.frames.length - 1; i >= finScopeDepth; i--) {
      while (ctx._catchStack.length > finCatchDepth &&
             ctx._catchStack[ctx._catchStack.length - 1].outerScopeDepth > i) {
        u.poppedCatches.push(ctx._catchStack.pop());
      }
      hooks.emitDisposeForFrame(ctx, ctx.scope.frames[i]);
      if (!isLiveOpenBlock(ctx.currentBlock)) {
        restoreStacks();
        return;
      }
    }
    emitIteratorCloses(ctx, finLoopDepth, u.poppedLoops, u.loc);

    // Pop ONE `finally`, its sibling `catch` (if still active), and any inner `with`.
    ctx._finallyStack.pop();
    u.poppedFinallies.push(fin);
    while (ctx._catchStack.length > finCatchDepth) {
      u.poppedCatches.push(ctx._catchStack.pop());
    }
    const finWithDepth = fin.withDepth != null ? fin.withDepth : ctx._withStack.length;
    while (ctx._withStack.length > finWithDepth) {
      u.poppedWiths.push(ctx._withStack.pop());
    }
    trimScopeInPlace(ctx.scope, finScopeDepth);

    ctx._work.push({ kind: 'abrupt_step', unwind: u });
    ctx._work.push({ kind: 'after_stmt' });
    ctx._work.push({ kind: 'lower_stmt', node: fin.finalizer });
  }

  function lowerBreak(ctx, node, loc) {
    const labelName = node.label ? node.label.name : null;
    const target = findBreakTarget(ctx, labelName);
    if (!target) {
      lowerUnimplementedStmt(ctx, node, loc);
      return;
    }
    const targetCatchDepth = target.catchDepth != null ? target.catchDepth : 0;
    const targetFinallyDepth = target.finallyDepth != null ? target.finallyDepth : 0;
    const targetScopeDepth = target.exitScopeDepth != null ? target.exitScopeDepth : 0;
    const targetIdx = ctx._loopStack ? ctx._loopStack.indexOf(target) : -1;
    const targetLoopDepth = targetIdx >= 0 ? targetIdx : 0;
    emitPreAbruptCatchFork(ctx, loc, targetCatchDepth);

    startAbruptUnwind(ctx, {
      targetFinallyDepth,
      targetCatchDepth,
      targetScopeDepth,
      targetLoopDepth,
      loc,
      complete: (c) => emitBreakJump(c, target, loc),
    });
  }

  function emitBreakJump(ctx, target, loc) {
    if (!isLiveOpenBlock(ctx.currentBlock)) return;
    emit(ctx.module, ctx.currentBlock, {
      op: OP.JUMP, target: target.exitBlock.id,
    }, loc);
    addEdge(ctx.currentBlock, target.exitBlock);
    if (!target.breakSources) target.breakSources = [];
    target.breakSources.push({
      block: ctx.currentBlock,
      scope: snapshotScope(ctx.scope),
    });
  }

  function lowerContinue(ctx, node, loc) {
    const labelName = node.label ? node.label.name : null;
    const target = findContinueTarget(ctx, labelName);
    if (!target) {
      lowerUnimplementedStmt(ctx, node, loc);
      return;
    }
    const targetCatchDepth = target.catchDepth != null ? target.catchDepth : 0;
    const targetFinallyDepth = target.finallyDepth != null ? target.finallyDepth : 0;
    const targetScopeDepth = target.bodyScopeDepth != null
      ? target.bodyScopeDepth
      : (target.exitScopeDepth != null ? target.exitScopeDepth : 0);
    const targetIdx = ctx._loopStack ? ctx._loopStack.indexOf(target) : -1;
    const targetLoopDepth = targetIdx >= 0 ? (targetIdx + 1) : (ctx._loopStack ? ctx._loopStack.length : 0);
    emitPreAbruptCatchFork(ctx, loc, targetCatchDepth);

    startAbruptUnwind(ctx, {
      targetFinallyDepth,
      targetCatchDepth,
      targetScopeDepth,
      targetLoopDepth,
      loc,
      complete: (c) => emitContinueJump(c, target, loc),
    });
  }

  function emitContinueJump(ctx, target, loc) {
    if (!isLiveOpenBlock(ctx.currentBlock)) return;
    const destBlock = target.continueTarget;
    emit(ctx.module, ctx.currentBlock, {
      op: OP.JUMP, target: destBlock.id,
    }, loc);
    addEdge(ctx.currentBlock, destBlock);
    if (!target.continueSources) target.continueSources = [];
    target.continueSources.push({
      block: ctx.currentBlock,
      scope: snapshotScope(ctx.scope),
    });
  }

  // --- try / catch / finally lowering -------------------------------------
  //
  // Sound exception-flow lowering:
  //   * If `catch` exists, `try` entry may throw immediately (carrying
  //     pre-try `entryScope`), `try` normal exit may throw (carrying
  //     `tryExitScope`), abrupt exits (`return`/`break`/`continue`)
  //     fork a may-throw edge (carrying pre-abrupt scope), and explicit
  //     `throw expr` jumps directly to `catchBlock` (carrying `expr`
  //     and throw-point scope). `catchBlock` emits scope Phis over ALL
  //     active incoming edges AND a catch-param Phi over thrown values.
  //   * If `finally` exists, it is pushed onto `ctx._finallyStack` for
  //     the duration of `try` and `catch`. Normal completion flows into
  //     `finallyBlock -> mergeBlock`. Any abrupt exit (`return`, `break`,
  //     `continue`, uncaught or re-thrown `throw`) inlines the crossed
  //     `finally` body BEFORE completing the abrupt exit — so `finally`
  //     always executes on every path, and `try { throw ... } finally {}`
  //     leaves post-try code cleanly unreachable.

  function tryStartsWithPureThrow(blockNode) {
    if (!blockNode || !blockNode.body || blockNode.body.length === 0) return false;
    const first = blockNode.body[0];
    return !!(first && first.type === 'ThrowStatement');
  }

  function beginTry(ctx, node, loc) {
    beginTryRegion(ctx, node.handler, node.finalizer, loc, () => {
      ctx._work.push({ kind: 'after_stmt' });
      ctx._work.push({ kind: 'lower_stmt', node: node.block });
    });
  }

  function beginScriptRegion(ctx, bodyNodes) {
    beginTryRegion(ctx, SCRIPT_BOUNDARY_HANDLER, null, null, () => {
      for (let i = bodyNodes.length - 1; i >= 0; i--) {
        ctx._work.push({ kind: 'prog_after_stmt' });
        ctx._work.push({ kind: 'lower_stmt', node: bodyNodes[i] });
      }
    });
  }

  // Shared by `try` statements and script boundaries. `pushBodyTasks`
  // queues the lowering of the protected region; it runs after the
  // `finish_try_body` task has been queued beneath it.
  function beginTryRegion(ctx, handler, finalizer, loc, pushBodyTasks) {
    const predBlock = ctx.currentBlock;
    const outerScopeDepth = ctx.scope.frames.length;
    const entryScope = snapshotScope(ctx.scope);

    const tryBlock = createBlock(ctx.module);
    ctx.blocks.set(tryBlock.id, tryBlock);

    const catchBlock = handler ? createBlock(ctx.module) : null;
    if (catchBlock) ctx.blocks.set(catchBlock.id, catchBlock);

    const finallyBlock = finalizer ? createBlock(ctx.module) : null;
    if (finallyBlock) ctx.blocks.set(finallyBlock.id, finallyBlock);

    const mergeBlock = createBlock(ctx.module);
    ctx.blocks.set(mergeBlock.id, mergeBlock);

    if (handler === SCRIPT_BOUNDARY_HANDLER && ctx.fn) {
      if (!ctx.fn.scriptRegions) ctx.fn.scriptRegions = [];
      ctx.fn.scriptRegions.push({
        filename: ctx.filename || '<script>',
        entryBlockId: tryBlock.id,
        catchBlockId: catchBlock ? catchBlock.id : null,
        afterBlockId: mergeBlock.id,
      });
    }

    // Define a zero-assumption sentinel register in `predBlock` for
    // implicit catch Phi edges; `applyOpaqueInstr(isCatchParam)` resolves
    // actual runtime/interprocedural thrown values from `state.throws.pending`
    // and only introduces an `Opaque('Error')` if the catch edge is taken.
    let implicitErrReg = null;
    const predBranchedToCatch = false;
    if (isLiveOpenBlock(predBlock)) {
      if (catchBlock) {
        implicitErrReg = newRegister(ctx.module);
        emit(ctx.module, predBlock, {
          op: OP.CONST,
          dest: implicitErrReg,
          value: IMPLICIT_ERR_SENTINEL,
        }, loc);
      }
      emit(ctx.module, predBlock, {
        op: OP.JUMP, target: tryBlock.id,
      }, loc);
      addEdge(predBlock, tryBlock);
    } else {
      tryBlock._dead = true;
    }

    // Push `finally` BEFORE `catch` so `catchEntry.finallyDepth`
    // records that throws caught by THIS `catch` do NOT leave this
    // `try`'s `finally` (the `finally` runs after `catch` instead).
    if (!ctx._finallyStack) ctx._finallyStack = [];
    if (!ctx._catchStack) ctx._catchStack = [];
    const outerCatchDepth = ctx._catchStack.length;
    const outerWithDepth = ctx._withStack ? ctx._withStack.length : 0;
    const outerLoopDepth = ctx._loopStack ? ctx._loopStack.length : 0;
    if (finalizer) {
      ctx._finallyStack.push({
        finalizer,
        finallyBlock,
        throwExitPreds: [],
        loc,
        outerScopeDepth,
        catchDepth: outerCatchDepth,
        withDepth: outerWithDepth,
        loopDepth: outerLoopDepth,
      });
    }
    const tryFinallyDepth = ctx._finallyStack.length;

    // Only push onto `_catchStack` when there IS a `catch` handler.
    // For `try { ... } finally { ... }` without `catch`, `throw`
    // crosses `finally` and propagates to any outer `catch` or
    // terminates with `OP.THROW`.
    if (catchBlock) {
      ctx._catchStack.push({
        block: catchBlock,
        isCatch: true,
        scope: entryScope,
        throwSources: [],
        implicitCatchSources: [],
        finallyDepth: tryFinallyDepth,
        outerScopeDepth,
        loopDepth: outerLoopDepth,
      });
    }

    ctx.currentBlock = tryBlock;
    if (catchBlock && isLiveOpenBlock(tryBlock)) {
      emit(ctx.module, tryBlock, {
        op: OP.OPAQUE,
        dest: newRegister(ctx.module),
        isCatchParam: true,
        catchClearOnly: true,
        affects: null,
      }, loc);
    }
    ctx._work.push({
      kind: 'finish_try_body',
      loc,
      predBlock,
      predBranchedToCatch,
      implicitErrReg,
      tryBlock,
      catchBlock,
      finallyBlock,
      mergeBlock,
      entryScope,
      outerScopeDepth,
      handler,
      finalizer,
    });
    pushBodyTasks();
  }

  function finishTryBodyStep(ctx, task) {
    const tryExitBlock = ctx.currentBlock;
    const tryExitScope = trimSnapshotToDepth(snapshotScope(ctx.scope), task.outerScopeDepth);
    const tryFellThrough = isLiveOpenBlock(tryExitBlock);

    let throwSources = [];
    let implicitCatchSources = [];
    if (task.catchBlock && ctx._catchStack && ctx._catchStack.length > 0) {
      const popped = ctx._catchStack.pop();
      throwSources = popped.throwSources || [];
      implicitCatchSources = popped.implicitCatchSources || [];
    }

    const normalTarget = task.finallyBlock || task.mergeBlock;
    let tryExitBranchedToCatch = false;
    let tryNormalPred = tryExitBlock;
    if (tryFellThrough) {
      if (task.catchBlock && tryExitBlock._hasMayThrow) {
        const tryNormalBlock = createBlock(ctx.module);
        ctx.blocks.set(tryNormalBlock.id, tryNormalBlock);
        const condReg = newRegister(ctx.module);
        emit(ctx.module, tryExitBlock, {
          op: OP.OPAQUE,
          dest: condReg,
          isTryThrowCheck: true,
          affects: null,
        }, task.loc);
        emit(ctx.module, tryExitBlock, {
          op: OP.BRANCH,
          cond: condReg,
          trueTarget: task.catchBlock.id,
          falseTarget: tryNormalBlock.id,
        }, task.loc);
        addEdge(tryExitBlock, task.catchBlock);
        addEdge(tryExitBlock, tryNormalBlock);
        // On the non-throwing fall-through path, clear `state.throws` so
        // an exception that was caught or didn't happen cannot leak past this try/catch.
        emit(ctx.module, tryNormalBlock, {
          op: OP.OPAQUE,
          dest: newRegister(ctx.module),
          isCatchParam: true,
          catchClearOnly: true,
          affects: null,
        }, task.loc);
        emit(ctx.module, tryNormalBlock, {
          op: OP.JUMP, target: normalTarget.id,
        }, task.loc);
        addEdge(tryNormalBlock, normalTarget);
        tryNormalPred = tryNormalBlock;
        tryExitBranchedToCatch = true;
      } else {
        if (task.catchBlock) {
          emit(ctx.module, tryExitBlock, {
            op: OP.OPAQUE,
            dest: newRegister(ctx.module),
            isCatchParam: true,
            catchClearOnly: true,
            affects: null,
          }, task.loc);
        }
        emit(ctx.module, tryExitBlock, {
          op: OP.JUMP, target: normalTarget.id,
        }, task.loc);
        addEdge(tryExitBlock, normalTarget);
      }
    }

    if (task.catchBlock && task.handler) {
      // Collect ALL predecessors that actually reach catchBlock.
      const catchPreds = [];
      const implicitParamPreds = [];
      if (task.predBranchedToCatch) {
        catchPreds.push({ block: task.predBlock, scope: task.entryScope });
        implicitParamPreds.push(task.predBlock);
      }
      if (tryExitBranchedToCatch) {
        catchPreds.push({ block: tryExitBlock, scope: tryExitScope });
        implicitParamPreds.push(tryExitBlock);
      }
      for (const imp of implicitCatchSources) {
        catchPreds.push({
          block: imp.block,
          scope: trimSnapshotToDepth(imp.scope, task.outerScopeDepth),
        });
        implicitParamPreds.push(imp.block);
      }
      for (const ts of throwSources) {
        catchPreds.push({
          block: ts.block,
          scope: trimSnapshotToDepth(ts.scope, task.outerScopeDepth),
        });
      }

      ctx.currentBlock = task.catchBlock;
      restoreScope(ctx.scope, task.entryScope);

      // Emit scope Phis first (all PHIs must precede non-PHI instructions).
      if (catchPreds.length > 0) {
        emitScopePhis(ctx, task.catchBlock, catchPreds, task.loc);
      } else {
        task.catchBlock._dead = true;
      }

      // Bind the catch parameter in its own lexical block frame.
      pushBlockFrame(ctx.scope, ctx.module, task.handler);
      if (task.handler.param) {
        let paramReg;
        if (throwSources.length === 0) {
          paramReg = newRegister(ctx.module);
          emit(ctx.module, task.catchBlock, {
            op: OP.OPAQUE, dest: paramReg,
            reason: REASONS.ENVIRONMENTAL,
            isCatchParam: true,
            details: 'catch parameter binds an implicit runtime or interprocedural error',
            affects: null,
          }, task.loc);
        } else if (implicitParamPreds.length === 0 && throwSources.length === 1) {
          paramReg = throwSources[0].reg;
        } else {
          // Emit a Phi joining explicit throws and any implicit catch edges.
          const paramIncoming = [];
          const seenParamPreds = new Set();
          for (const ts of throwSources) {
            if (seenParamPreds.has(ts.block.id)) continue;
            seenParamPreds.add(ts.block.id);
            paramIncoming.push({ pred: ts.block.id, value: ts.reg });
          }
          if (implicitParamPreds.length > 0) {
            const errReg = task.implicitErrReg != null ? task.implicitErrReg : newRegister(ctx.module);
            for (const impBlock of implicitParamPreds) {
              if (seenParamPreds.has(impBlock.id)) continue;
              seenParamPreds.add(impBlock.id);
              paramIncoming.push({ pred: impBlock.id, value: errReg });
            }
          }
          let phiReg;
          if (paramIncoming.length === 1) {
            phiReg = paramIncoming[0].value;
          } else {
            phiReg = newRegister(ctx.module);
            emit(ctx.module, task.catchBlock, {
              op: OP.PHI,
              dest: phiReg,
              incoming: paramIncoming,
            }, task.loc);
          }
          if (implicitParamPreds.length > 0) {
            paramReg = newRegister(ctx.module);
            emit(ctx.module, task.catchBlock, {
              op: OP.OPAQUE,
              dest: paramReg,
              reason: REASONS.ENVIRONMENTAL,
              isCatchParam: true,
              catchFallbackReg: phiReg,
              details: 'catch parameter joins explicit and interprocedural throws',
              affects: null,
            }, task.loc);
          } else {
            paramReg = phiReg;
          }
        }
        hooks.bindDestructuringTarget(ctx, task.handler.param, paramReg, BIND.LET, task.loc);
      } else {
        // Parameterless `catch {}`: clear any pending interprocedural throw so it
        // does not leak out of the catch block to an enclosing try/catch.
        emit(ctx.module, task.catchBlock, {
          op: OP.OPAQUE,
          dest: newRegister(ctx.module),
          isCatchParam: true,
          catchClearOnly: true,
          affects: null,
        }, task.loc);
      }

      ctx._work.push({
        kind: 'finish_try_catch',
        loc: task.loc,
        catchBlock: task.catchBlock,
        finallyBlock: task.finallyBlock,
        mergeBlock: task.mergeBlock,
        tryExitScope,
        tryExitBlock: tryNormalPred,
        tryFellThrough,
        finalizer: task.finalizer,
        entryScope: task.entryScope,
        outerScopeDepth: task.outerScopeDepth,
      });
      ctx._work.push({ kind: 'after_stmt' });
      ctx._work.push({ kind: 'lower_stmt', node: task.handler.body });
      return;
    }

    // No catch — pop this try's finally from _finallyStack before
    // lowering the normal finally body (so statements inside finally
    // don't re-enter this same finally).
    let poppedFinally = null;
    if (task.finalizer && ctx._finallyStack && ctx._finallyStack.length > 0) {
      poppedFinally = ctx._finallyStack.pop();
    }

    if (task.finallyBlock) {
      const finPreds = [];
      if (tryFellThrough) {
        finPreds.push({ block: tryExitBlock, scope: tryExitScope });
      }
      if (poppedFinally && poppedFinally.throwExitPreds && poppedFinally.throwExitPreds.length > 0) {
        for (const tp of poppedFinally.throwExitPreds) {
          finPreds.push({
            block: tp.block,
            scope: trimSnapshotToDepth(tp.scope, task.outerScopeDepth),
          });
        }
      }
      ctx.currentBlock = task.finallyBlock;
      restoreScope(ctx.scope, tryFellThrough ? tryExitScope : task.entryScope);
      if (finPreds.length === 0) {
        // Try never completes normally (e.g. unconditional throw/return
        // whose abrupt exit already inlined `finally`). Mark normal
        // finallyBlock & mergeBlock unreachable so post-try code is dead.
        task.finallyBlock._dead = true;
        emit(ctx.module, task.finallyBlock, { op: OP.UNREACHABLE }, task.loc);
        task.mergeBlock._dead = true;
        ctx.currentBlock = task.mergeBlock;
        return;
      }
      emitScopePhis(ctx, task.finallyBlock, finPreds, task.loc);
      let savedThrowReg = null;
      let savedDefReg = null;
      if (poppedFinally && poppedFinally.throwExitPreds && poppedFinally.throwExitPreds.length > 0) {
        savedThrowReg = newRegister(ctx.module);
        emit(ctx.module, task.finallyBlock, {
          op: OP.OPAQUE,
          dest: savedThrowReg,
          isFinallySaveThrow: true,
          affects: null,
        }, task.loc);
        savedDefReg = newRegister(ctx.module);
        emit(ctx.module, task.finallyBlock, {
          op: OP.OPAQUE,
          dest: savedDefReg,
          isFinallySaveDef: true,
          affects: null,
        }, task.loc);
      }
      ctx._work.push({
        kind: 'finish_try_finally',
        loc: task.loc,
        finallyBlock: task.finallyBlock,
        mergeBlock: task.mergeBlock,
        savedThrowReg,
        savedDefReg,
      });
      ctx._work.push({ kind: 'after_stmt' });
      ctx._work.push({ kind: 'lower_stmt', node: task.finalizer });
      return;
    }

    ctx.currentBlock = task.mergeBlock;
    if (!tryFellThrough) {
      task.mergeBlock._dead = true;
    }
  }

  function finishTryCatchStep(ctx, task) {
    if (ctx.scope.frames.length > 0) {
      const dying = ctx.scope.frames[ctx.scope.frames.length - 1];
      hooks.emitDisposeForFrame(ctx, dying);
      if (ctx.fn) recordDyingFrameSlots(ctx.fn, dying, null, hasActiveLoop(ctx));
    }
    const catchExitBlock = ctx.currentBlock;
    const catchFellThrough = isLiveOpenBlock(catchExitBlock);
    popFrame(ctx.scope);  // pop the block frame we pushed for catch param
    const catchExitScope = trimSnapshotToDepth(snapshotScope(ctx.scope), task.outerScopeDepth);

    // Pop this try's finally from _finallyStack before entering normal finally.
    let poppedFinally = null;
    if (task.finalizer && ctx._finallyStack && ctx._finallyStack.length > 0) {
      poppedFinally = ctx._finallyStack.pop();
    }

    const afterCatchTarget = task.finallyBlock || task.mergeBlock;
    if (catchFellThrough) {
      emit(ctx.module, catchExitBlock, {
        op: OP.JUMP, target: afterCatchTarget.id,
      }, task.loc);
      addEdge(catchExitBlock, afterCatchTarget);
    }

    const normalPreds = [];
    if (task.tryFellThrough) {
      normalPreds.push({ block: task.tryExitBlock, scope: task.tryExitScope });
    }
    if (catchFellThrough) {
      normalPreds.push({ block: catchExitBlock, scope: catchExitScope });
    }

    if (task.finallyBlock) {
      const finPreds = normalPreds.slice();
      const hasThrowExits = !!(poppedFinally && poppedFinally.throwExitPreds &&
        poppedFinally.throwExitPreds.length > 0);
      if (hasThrowExits) {
        for (const tp of poppedFinally.throwExitPreds) {
          finPreds.push({
            block: tp.block,
            scope: trimSnapshotToDepth(tp.scope, task.outerScopeDepth),
          });
        }
      }
      ctx.currentBlock = task.finallyBlock;
      restoreScope(ctx.scope, task.entryScope);
      if (finPreds.length === 0) {
        task.finallyBlock._dead = true;
        emit(ctx.module, task.finallyBlock, { op: OP.UNREACHABLE }, task.loc);
        task.mergeBlock._dead = true;
        ctx.currentBlock = task.mergeBlock;
        return;
      }
      emitScopePhis(ctx, task.finallyBlock, finPreds, task.loc);
      let savedThrowReg = null;
      let savedDefReg = null;
      if (hasThrowExits) {
        savedThrowReg = newRegister(ctx.module);
        emit(ctx.module, task.finallyBlock, {
          op: OP.OPAQUE,
          dest: savedThrowReg,
          isFinallySaveThrow: true,
          affects: null,
        }, task.loc);
        savedDefReg = newRegister(ctx.module);
        emit(ctx.module, task.finallyBlock, {
          op: OP.OPAQUE,
          dest: savedDefReg,
          isFinallySaveDef: true,
          affects: null,
        }, task.loc);
      }
      ctx._work.push({
        kind: 'finish_try_finally',
        loc: task.loc,
        finallyBlock: task.finallyBlock,
        mergeBlock: task.mergeBlock,
        savedThrowReg,
        savedDefReg,
      });
      ctx._work.push({ kind: 'after_stmt' });
      ctx._work.push({ kind: 'lower_stmt', node: task.finalizer });
      return;
    }

    ctx.currentBlock = task.mergeBlock;
    restoreScope(ctx.scope, task.entryScope);
    if (normalPreds.length > 0) {
      emitScopePhis(ctx, task.mergeBlock, normalPreds, task.loc);
    } else {
      task.mergeBlock._dead = true;
    }
  }

  function finishTryFinallyStep(ctx, task) {
    const finallyExitBlock = ctx.currentBlock;
    if (isLiveOpenBlock(finallyExitBlock)) {
      if (task.savedThrowReg != null) {
        const outerCatch = activeDirectCatch(ctx);
        const outerFin = !outerCatch ? activeDirectFinally(ctx) : null;
        const condReg = newRegister(ctx.module);
        emit(ctx.module, finallyExitBlock, {
          op: OP.OPAQUE,
          dest: condReg,
          isPostFinallyThrowCheck: true,
          savedThrowReg: task.savedThrowReg,
          savedDefReg: task.savedDefReg,
          toOuterCatch: !!outerCatch,
          affects: null,
        }, task.loc);
        if (outerCatch) {
          emit(ctx.module, finallyExitBlock, {
            op: OP.BRANCH,
            cond: condReg,
            trueTarget: outerCatch.block.id,
            falseTarget: task.mergeBlock.id,
          }, task.loc);
          addEdge(finallyExitBlock, outerCatch.block);
          addEdge(finallyExitBlock, task.mergeBlock);
          outerCatch.implicitCatchSources.push({
            block: finallyExitBlock,
            scope: snapshotScope(ctx.scope),
          });
        } else if (outerFin) {
          emit(ctx.module, finallyExitBlock, {
            op: OP.BRANCH,
            cond: condReg,
            trueTarget: outerFin.finallyBlock.id,
            falseTarget: task.mergeBlock.id,
          }, task.loc);
          addEdge(finallyExitBlock, outerFin.finallyBlock);
          addEdge(finallyExitBlock, task.mergeBlock);
          outerFin.throwExitPreds.push({
            block: finallyExitBlock,
            scope: snapshotScope(ctx.scope),
          });
        } else {
          const rethrowBlock = createBlock(ctx.module);
          ctx.blocks.set(rethrowBlock.id, rethrowBlock);
          emit(ctx.module, finallyExitBlock, {
            op: OP.BRANCH,
            cond: condReg,
            trueTarget: rethrowBlock.id,
            falseTarget: task.mergeBlock.id,
          }, task.loc);
          addEdge(finallyExitBlock, rethrowBlock);
          addEdge(finallyExitBlock, task.mergeBlock);
          const rethrowVal = newRegister(ctx.module);
          emit(ctx.module, rethrowBlock, {
            op: OP.OPAQUE,
            dest: rethrowVal,
            isRethrowValue: true,
            savedThrowReg: task.savedThrowReg,
            affects: null,
          }, task.loc);
          emit(ctx.module, rethrowBlock, {
            op: OP.THROW,
            value: rethrowVal,
          }, task.loc);
        }
      } else {
        emit(ctx.module, finallyExitBlock, {
          op: OP.JUMP, target: task.mergeBlock.id,
        }, task.loc);
        addEdge(finallyExitBlock, task.mergeBlock);
      }
    } else {
      task.mergeBlock._dead = true;
    }
    ctx.currentBlock = task.mergeBlock;
  }

  // --- switch statement lowering ----------------------------------------
  //
  // `switch (disc) { case v1: body1; case v2: body2; default: bodyD; }`
  //
  // Each case restores its pre-case dispatch scope (merging via Phis
  // with any fall-through from the preceding case), runs inside a
  // switch-scoped block frame (for `let`/`const`), and `finish_switch`
  // emits exit Phis across all `breakSources`, final fall-through, and
  // the no-default miss edge.
  function beginSwitch(ctx, node, loc) {
    const labels = ctx._pendingLabels || null;
    ctx._pendingLabels = null;

    const discReg = hooks.lowerExpression(ctx, node.discriminant);
    if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) emitTryThrowCheck(ctx, loc);
    const predBlock = ctx.currentBlock;
    const outerScopeDepth = ctx.scope.frames.length;
    const preSwitchScope = snapshotScope(ctx.scope);

    const bodyBlocks = node.cases.map(() => {
      const b = createBlock(ctx.module);
      ctx.blocks.set(b.id, b);
      return b;
    });
    const exitBlock = createBlock(ctx.module);
    ctx.blocks.set(exitBlock.id, exitBlock);

    let defaultIndex = -1;
    for (let i = 0; i < node.cases.length; i++) {
      if (node.cases[i].test == null) { defaultIndex = i; break; }
    }

    const testIndices = [];
    for (let i = 0; i < node.cases.length; i++) {
      if (node.cases[i].test != null) testIndices.push(i);
    }
    const finalFallback = defaultIndex >= 0
      ? bodyBlocks[defaultIndex]
      : exitBlock;

    if (node.cases.length === 0) {
      if (isLiveOpenBlock(predBlock)) {
        emit(ctx.module, predBlock, {
          op: OP.JUMP, target: exitBlock.id,
        }, loc);
        addEdge(predBlock, exitBlock);
      } else {
        exitBlock._dead = true;
      }
      ctx.currentBlock = exitBlock;
      return;
    }

    // Push a block frame for the switch body so `let`/`const` declared
    // inside cases are scoped to the switch block.
    pushBlockFrame(ctx.scope, ctx.module, node);
    const switchBodyStmts = [];
    for (const c of node.cases) {
      if (c && c.consequent) {
        for (const s of c.consequent) switchBodyStmts.push(s);
      }
    }
    prebindDirectLexicals(ctx, switchBodyStmts);
    hooks.hoistFunctionDecls(ctx, switchBodyStmts, ctx.scope.frames.length - 1, true);
    const switchScopeDepth = ctx.scope.frames.length;
    const switchEntryScope = snapshotScope(ctx.scope);

    const testBlocks = new Array(node.cases.length).fill(null);
    const testScopes = new Array(node.cases.length).fill(null);
    let missBlock = null;
    let missScope = null;

    if (!isLiveOpenBlock(predBlock)) {
      for (const b of bodyBlocks) b._dead = true;
      exitBlock._dead = true;
    } else if (testIndices.length === 0) {
      // Only `default:`
      emit(ctx.module, predBlock, {
        op: OP.JUMP, target: finalFallback.id,
      }, loc);
      addEdge(predBlock, finalFallback);
      testBlocks[defaultIndex] = predBlock;
      testScopes[defaultIndex] = snapshotScope(ctx.scope);
    } else {
      let curTestBlock = predBlock;
      for (let k = 0; k < testIndices.length; k++) {
        const i = testIndices[k];
        const caseNode = node.cases[i];
        ctx.currentBlock = curTestBlock;
        const caseValReg = hooks.lowerExpression(ctx, caseNode.test);
        if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) emitTryThrowCheck(ctx, loc);
        const eqReg = newRegister(ctx.module);
        const nextTestBlock = (k + 1 < testIndices.length)
          ? (() => {
              const b = createBlock(ctx.module);
              ctx.blocks.set(b.id, b);
              return b;
            })()
          : finalFallback;
        const dispatchBlock = ctx.currentBlock;
        const dispatchScope = snapshotScope(ctx.scope);
        if (isLiveOpenBlock(dispatchBlock)) {
          emit(ctx.module, dispatchBlock, {
            op: OP.BIN_OP,
            dest: eqReg,
            operator: '===',
            left: discReg,
            right: caseValReg,
          }, loc);
          emit(ctx.module, dispatchBlock, {
            op: OP.BRANCH,
            cond: eqReg,
            trueTarget: bodyBlocks[i].id,
            falseTarget: nextTestBlock.id,
          }, loc);
          addEdge(dispatchBlock, bodyBlocks[i]);
          addEdge(dispatchBlock, nextTestBlock);
          testBlocks[i] = dispatchBlock;
          testScopes[i] = dispatchScope;
          if (k + 1 === testIndices.length) {
            if (defaultIndex >= 0) {
              testBlocks[defaultIndex] = dispatchBlock;
              testScopes[defaultIndex] = dispatchScope;
            } else {
              missBlock = dispatchBlock;
              missScope = dispatchScope;
            }
          }
        }
        curTestBlock = nextTestBlock;
      }
    }

    if (!ctx._loopStack) ctx._loopStack = [];
    const loopEntry = {
      labels,
      headerBlock: predBlock,
      bodyBlock: null,
      exitBlock,
      continueTarget: null,
      phis: [],
      breakSources: [],
      exitScopeDepth: outerScopeDepth,
      finallyDepth: ctx._finallyStack ? ctx._finallyStack.length : 0,
      catchDepth: ctx._catchStack ? ctx._catchStack.length : 0,
    };
    ctx._loopStack.push(loopEntry);

    const switchCtx = {
      loc,
      exitBlock,
      bodyBlocks,
      cases: node.cases,
      preSwitchScope,
      switchEntryScope,
      outerScopeDepth,
      switchScopeDepth,
      testBlocks,
      testScopes,
      missBlock,
      missScope,
      prevFallthrough: null,
      lastFallthrough: null,
      loopEntry,
    };

    ctx._work.push({ kind: 'finish_switch', switchCtx });
    for (let i = node.cases.length - 1; i >= 0; i--) {
      const caseNode = node.cases[i];
      const nextBody = (i + 1 < node.cases.length)
        ? bodyBlocks[i + 1]
        : exitBlock;
      ctx._work.push({
        kind: 'finish_switch_case',
        switchCtx,
        caseIdx: i,
        bodyBlock: bodyBlocks[i],
        nextBody,
        exitBlock,
        loc,
      });
      for (let j = caseNode.consequent.length - 1; j >= 0; j--) {
        ctx._work.push({ kind: 'after_stmt' });
        ctx._work.push({ kind: 'lower_stmt', node: caseNode.consequent[j] });
      }
      ctx._work.push({
        kind: 'begin_switch_case',
        switchCtx,
        caseIdx: i,
        loc,
      });
    }
  }

  function beginSwitchCaseStep(ctx, task) {
    const sc = task.switchCtx;
    const i = task.caseIdx;
    const bodyBlock = sc.bodyBlocks[i];
    const directBlock = sc.testBlocks[i];
    const directScope = sc.testScopes[i] || sc.switchEntryScope;

    ctx.currentBlock = bodyBlock;
    restoreScope(ctx.scope, directScope);

    const preds = [];
    if (directBlock && directBlock.succs.includes(bodyBlock.id)) {
      preds.push({ block: directBlock, scope: directScope });
    }
    if (sc.prevFallthrough) {
      preds.push(sc.prevFallthrough);
    }
    sc.prevFallthrough = null;

    if (preds.length > 0) {
      emitScopePhis(ctx, bodyBlock, preds, task.loc);
    } else {
      bodyBlock._dead = true;
    }
  }

  function finishSwitchCaseStep(ctx, task) {
    const sc = task.switchCtx;
    if (isLiveOpenBlock(ctx.currentBlock)) {
      if (task.caseIdx === sc.cases.length - 1 && sc.switchScopeDepth > 0) {
        hooks.emitDisposeForFrame(ctx, ctx.scope.frames[sc.switchScopeDepth - 1]);
      }
      const curBlock = ctx.currentBlock;
      if (isLiveOpenBlock(curBlock)) {
        emit(ctx.module, curBlock, {
          op: OP.JUMP, target: task.nextBody.id,
        }, task.loc);
        addEdge(curBlock, task.nextBody);
        const ft = {
          block: curBlock,
          scope: trimSnapshotToDepth(snapshotScope(ctx.scope), sc.switchScopeDepth),
        };
        sc.prevFallthrough = ft;
        if (task.caseIdx === sc.cases.length - 1) {
          sc.lastFallthrough = ft;
        }
      } else {
        sc.prevFallthrough = null;
      }
    } else {
      sc.prevFallthrough = null;
    }
  }

  function finishSwitchStep(ctx, task) {
    const sc = task.switchCtx;
    if (ctx._loopStack && ctx._loopStack.length > 0) {
      ctx._loopStack.pop();
    }
    if (ctx.fn && ctx.scope.frames.length > 0) {
      recordDyingFrameSlots(ctx.fn, ctx.scope.frames[ctx.scope.frames.length - 1], null, hasActiveLoop(ctx));
    }
    popFrame(ctx.scope);

    const exitPreds = [];
    if (sc.missBlock && sc.missBlock.succs.includes(sc.exitBlock.id)) {
      exitPreds.push({
        block: sc.missBlock,
        scope: trimSnapshotToDepth(sc.missScope, sc.outerScopeDepth),
      });
    }
    if (sc.lastFallthrough) {
      exitPreds.push({
        block: sc.lastFallthrough.block,
        scope: trimSnapshotToDepth(sc.lastFallthrough.scope, sc.outerScopeDepth),
      });
    }
    for (const src of sc.loopEntry.breakSources || []) {
      exitPreds.push({
        block: src.block,
        scope: trimSnapshotToDepth(src.scope, sc.outerScopeDepth),
      });
    }

    ctx.currentBlock = sc.exitBlock;
    restoreScope(ctx.scope, sc.preSwitchScope);
    if (exitPreds.length > 0) {
      emitScopePhis(ctx, sc.exitBlock, exitPreds, sc.loc);
    } else {
      sc.exitBlock._dead = true;
    }
  }

  function lowerWith(ctx, node, loc) {
    let withObjReg = null;
    if (node.object) {
      const rawObjReg = hooks.lowerExpression(ctx, node.object);
      withObjReg = newRegister(ctx.module);
      emit(ctx.module, ctx.currentBlock, {
        op: OP.CAST, castKind: 'withScope', dest: withObjReg, source: rawObjReg,
      }, loc);
      if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) emitTryThrowCheck(ctx, loc);
    }
    if (node.body) {
      if (!ctx._withStack) ctx._withStack = [];
      if (withObjReg != null) {
        // The scope object is also a (hidden) lexical binding, so functions
        // created inside the `with` body can capture it: their free
        // identifiers are resolved against it too.
        const id = ctx._nextSuperId++;
        const hiddenName = '<with:' + id + '>';
        defineLexical(ctx.scope, hiddenName, withObjReg, BIND.CONST);
        // The scope CHAIN seen from inside this statement: the object
        // itself, or — nested in another `with` — one object that answers
        // for this scope object and then for the enclosing chain.
        const built = emitWithChain(ctx, withObjReg, loc);
        const chainReg = built.chainReg;
        const pairReg = built.pairReg;
        const chainHiddenName = chainReg === withObjReg ? hiddenName : '<withchain:' + id + '>';
        if (chainReg !== withObjReg) defineLexical(ctx.scope, chainHiddenName, chainReg, BIND.CONST);
        const pairHiddenName = pairReg != null ? '<withpair:' + id + '>' : null;
        if (pairReg != null) defineLexical(ctx.scope, pairHiddenName, pairReg, BIND.CONST);
        ctx._withStack.push({
          objReg: withObjReg, chainReg, pairReg, scopeDepth: ctx.scope.frames.length,
          hiddenName, chainHiddenName, pairHiddenName,
        });
        ctx._work.push({ kind: 'leave_with' });
      }
      ctx._work.push({ kind: 'after_stmt' });
      ctx._work.push({ kind: 'lower_stmt', node: node.body });
    }
  }

  function emitWithChain(ctx, withObjReg, loc) {
    if (!isLiveOpenBlock(ctx.currentBlock)) return { chainReg: withObjReg, pairReg: null };
    const outer = enclosingWithChainEntry(ctx, loc);
    if (outer == null) return { chainReg: withObjReg, pairReg: null };
    const pairFields = new Map([['inner', withObjReg], ['outer', outer.chainReg]]);
    if (outer.pairReg != null) pairFields.set('outerPair', outer.pairReg);
    const pairReg = newRegister(ctx.module);
    emit(ctx.module, ctx.currentBlock, {
      op: OP.ALLOC, dest: pairReg, kind: 'Object',
      fields: pairFields,
    }, loc);
    const handlerReg = hooks.lowerExpression(ctx, withChainHandlerAst());
    const chainReg = newRegister(ctx.module);
    emit(ctx.module, ctx.currentBlock, {
      op: OP.ALLOC, dest: chainReg, kind: 'Proxy',
      fields: new Map(),
      meta: new Map([['proxyTarget', pairReg], ['proxyHandler', handlerReg]]),
    }, loc);
    return { chainReg, pairReg };
  }

  function lowerThrow(ctx, node, loc) {
    let argReg = null;
    if (node.argument) {
      argReg = hooks.lowerExpression(ctx, node.argument);
      if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) emitTryThrowCheck(ctx, loc);
    } else {
      argReg = newRegister(ctx.module);
      emit(ctx.module, ctx.currentBlock, {
        op: OP.CONST, dest: argReg, value: undefined,
      }, loc);
    }
    const catchEntry = (ctx._catchStack && ctx._catchStack.length > 0)
      ? ctx._catchStack[ctx._catchStack.length - 1]
      : null;
    const targetFinallyDepth = catchEntry && catchEntry.finallyDepth != null
      ? catchEntry.finallyDepth
      : 0;
    const targetCatchDepth = catchEntry ? ctx._catchStack.length : 0;
    const targetScopeDepth = catchEntry && catchEntry.outerScopeDepth != null
      ? catchEntry.outerScopeDepth
      : 0;
    const targetLoopDepth = catchEntry && catchEntry.loopDepth != null
      ? catchEntry.loopDepth
      : 0;

    startAbruptUnwind(ctx, {
      targetFinallyDepth,
      targetCatchDepth,
      targetScopeDepth,
      targetLoopDepth,
      loc,
      complete: (c) => emitThrowTransfer(c, argReg, catchEntry, loc),
    });
  }

  function emitThrowTransfer(ctx, argReg, catchEntry, loc) {
    if (!isLiveOpenBlock(ctx.currentBlock)) return;
    if (catchEntry && catchEntry.block) {
      catchEntry.throwSources.push({
        block: ctx.currentBlock,
        reg: argReg,
        scope: snapshotScope(ctx.scope),
      });
      emit(ctx.module, ctx.currentBlock, {
        op: OP.JUMP, target: catchEntry.block.id,
      }, loc);
      addEdge(ctx.currentBlock, catchEntry.block);
      return;
    }
    emit(ctx.module, ctx.currentBlock, {
      op: OP.THROW, value: argReg,
    }, loc);
  }

  function lowerVarDecl(ctx, node, loc) {
    const declKind = node.kind || 'var';
    const isUsing = declKind === 'using' || declKind === 'await using';
    const bindingKind = (declKind === 'const' || isUsing) ? BIND.CONST
      : declKind === 'let' ? BIND.LET
      : BIND.VAR;

    for (const decl of node.declarations) {
      if (!decl.init && declKind === 'var' && decl.id && decl.id.type === 'Identifier') {
        // Bare `var x;` without an initializer is a no-op if `x` is
        // already bound in the current function frame (e.g. a formal
        // parameter `function f(x) { var x; return x; }` or a prior
        // `var x = value; var x;`).
        const fnIdx = nearestFunctionFrame(ctx.scope);
        const existing = frameBinding(ctx.scope.frames[fnIdx], decl.id.name);
        if (existing && !existing.tdz) continue;
      }
      let reg;
      if (decl.init) {
        reg = hooks.lowerExpression(ctx, decl.init);
        if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) emitTryThrowCheck(ctx, loc);
      } else {
        reg = newRegister(ctx.module);
        emit(ctx.module, ctx.currentBlock, {
          op: OP.CONST, dest: reg, value: undefined,
        }, loc);
      }
      hooks.bindDestructuringTarget(ctx, decl.id, reg, bindingKind, loc);
      if (isUsing && ctx.scope.frames.length > 0) {
        addFrameDisposable(ctx.scope, { reg, isAsync: declKind === 'await using', loc });
      }
    }
  }

  function lowerReturn(ctx, node, loc) {
    let reg = null;
    if (node.argument) {
      reg = hooks.lowerExpression(ctx, node.argument);
      if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) emitTryThrowCheck(ctx, loc);
    } else {
      reg = newRegister(ctx.module);
      emit(ctx.module, ctx.currentBlock, {
        op: OP.CONST, dest: reg, value: undefined,
      }, loc);
    }
    // If inside a `try` with a `catch`, fork a conservative may-throw
    // edge before returning so pre-return assignments reach `catch`.
    emitPreAbruptCatchFork(ctx, loc, 0);

    startAbruptUnwind(ctx, {
      targetFinallyDepth: 0,
      targetCatchDepth: 0,
      targetScopeDepth: 0,
      targetLoopDepth: 0,
      loc,
      complete: (c) => emitReturnInstr(c, reg, loc),
    });
  }

  function emitReturnInstr(ctx, reg, loc) {
    if (!isLiveOpenBlock(ctx.currentBlock)) return;
    const term = { op: OP.RETURN, value: reg };
    const retSlots = snapshotReturnSlotRegs(ctx.fn, ctx.scope);
    if (retSlots) term._returnSlotRegs = retSlots;
    emit(ctx.module, ctx.currentBlock, term, loc);
    ctx.fn.returns.push(reg);
  }

  return {
    afterStmtStep,
    progAfterStmtStep,
    enqueueBlock,
    beginIf,
    ifAfterThenStep,
    ifAfterElseStep,
    ifMergeStep,
    beginLabeled,
    finishLabeledStmtStep,
    beginWhile,
    beginForInOf,
    bindForTarget,
    beginDoWhile,
    beginFor,
    finishLoopBodyStep,
    finishDoWhileCondStep,
    activeDirectCatch,
    activeDirectFinally,
    emitTryThrowCheck,
    emitPreAbruptCatchFork,
    findBreakTarget,
    findContinueTarget,
    startAbruptUnwind,
    abruptStep,
    lowerBreak,
    emitBreakJump,
    lowerContinue,
    emitContinueJump,
    lowerReturn,
    emitReturnInstr,
    lowerThrow,
    emitThrowTransfer,
    tryStartsWithPureThrow,
    beginTry,
    beginScriptRegion,
    beginTryRegion,
    finishTryBodyStep,
    finishTryCatchStep,
    finishTryFinallyStep,
    beginSwitch,
    beginSwitchCaseStep,
    finishSwitchCaseStep,
    finishSwitchStep,
    lowerWith,
    withChainHandlerAst,
    withOwnerFnAst,
    emitWithChain,
    lowerVarDecl,
  };
}

module.exports = {
  withOwnerFnAst,
  createControlFlow,
};
