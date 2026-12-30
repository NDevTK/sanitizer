// ir/expr.js — Iterative expression & destructuring lowering
//
// Lowers all JS expressions using an explicit heap work stack (O(1) call-stack
// depth), plus iterative destructuring patterns, default initializers, optional
// chaining, and numeric updates.

'use strict';

const { locFromNode } = require('../parse.js');
const { childKeys } = require('../ast-keys.js');
const { REASONS } = require('../assumptions.js');
const {
  OP, BIND, isAccessorKind,
  GLOBAL_ORIGIN, createBlock, newRegister, emit, addEdge,
  isLiveOpenBlock, emitUndefinedConst, lowerUnimplementedExpr,
} = require('./ops.js');
const {
  nearestFunctionFrame, defineLexical, emitAllocBox, bindOrWriteBox, lookupBinding,
  snapshotScope, restoreScope, emitScopePhis,
  recordCallInstr, emitIdentStore,
  activeWithEntries, activeWithObjects, findBindingOrigin, resolveOuterIdent,
} = require('./scope.js');

// Strictly iterative check: true iff an object-literal method/accessor body
// references `super` (stopping at nested non-arrow functions/classes).
function methodUsesSuper(fnNode) {
  if (!fnNode || typeof fnNode !== 'object') return false;
  const stack = [];
  if (fnNode.body) stack.push(fnNode.body);
  if (Array.isArray(fnNode.params)) {
    for (let i = fnNode.params.length - 1; i >= 0; i--) stack.push(fnNode.params[i]);
  }
  while (stack.length > 0) {
    const n = stack.pop();
    if (!n || typeof n !== 'object') continue;
    if (n.type === 'Super') return true;
    if (n.type === 'FunctionDeclaration' || n.type === 'FunctionExpression' ||
        n.type === 'ClassDeclaration' || n.type === 'ClassExpression') {
      continue;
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
  return false;
}

// exprToPattern — iteratively convert ArrayExpression / ObjectExpression /
// AssignmentExpression trees into ArrayPattern / ObjectPattern /
// AssignmentPattern trees for destructuring assignment without growing
// the JS call stack.
function exprToPattern(root) {
  if (!root) return root;
  const converted = new Map();
  const stack = [{ node: root, visited: false }];
  while (stack.length > 0) {
    const item = stack.pop();
    const n = item.node;
    if (!n) continue;
    if (n.type === 'ArrayPattern' || n.type === 'ObjectPattern' ||
        n.type === 'Identifier' || n.type === 'MemberExpression' ||
        n.type === 'RestElement') {
      converted.set(n, n);
      continue;
    }
    if (n.type === 'AssignmentPattern' ||
        (n.type === 'AssignmentExpression' && n.operator === '=')) {
      if (!item.visited) {
        stack.push({ node: n, visited: true });
        if (n.left) stack.push({ node: n.left, visited: false });
      } else {
        const leftConv = converted.get(n.left) || n.left;
        if (n.type === 'AssignmentPattern' && leftConv === n.left) {
          converted.set(n, n);
        } else {
          converted.set(n, {
            type: 'AssignmentPattern',
            left: leftConv,
            right: n.right,
            loc: n.loc, start: n.start, end: n.end,
          });
        }
      }
      continue;
    }
    if (n.type === 'ArrayExpression') {
      if (!item.visited) {
        stack.push({ node: n, visited: true });
        for (let i = n.elements.length - 1; i >= 0; i--) {
          const e = n.elements[i];
          if (!e) continue;
          if (e.type === 'SpreadElement') stack.push({ node: e.argument, visited: false });
          else stack.push({ node: e, visited: false });
        }
      } else {
        const elems = n.elements.map(e => {
          if (e == null) return null;
          if (e.type === 'SpreadElement') {
            return {
              type: 'RestElement',
              argument: converted.get(e.argument) || e.argument,
              loc: e.loc, start: e.start, end: e.end,
            };
          }
          return converted.get(e) || e;
        });
        converted.set(n, {
          type: 'ArrayPattern',
          elements: elems,
          loc: n.loc, start: n.start, end: n.end,
        });
      }
      continue;
    }
    if (n.type === 'ObjectExpression') {
      if (!item.visited) {
        stack.push({ node: n, visited: true });
        for (let i = n.properties.length - 1; i >= 0; i--) {
          const p = n.properties[i];
          if (!p) continue;
          if (p.type === 'SpreadElement') stack.push({ node: p.argument, visited: false });
          else if (p.value) stack.push({ node: p.value, visited: false });
        }
      } else {
        const props = n.properties.map(p => {
          if (p.type === 'SpreadElement') {
            return {
              type: 'RestElement',
              argument: converted.get(p.argument) || p.argument,
              loc: p.loc, start: p.start, end: p.end,
            };
          }
          return {
            type: 'Property',
            key: p.key,
            value: converted.get(p.value) || p.value,
            kind: 'init',
            shorthand: !!p.shorthand,
            computed: !!p.computed,
            method: false,
            loc: p.loc, start: p.start, end: p.end,
          };
        });
        converted.set(n, {
          type: 'ObjectPattern',
          properties: props,
          loc: n.loc, start: n.start, end: n.end,
        });
      }
      continue;
    }
    converted.set(n, n);
  }
  return converted.get(root) || root;
}

// The expression whose value receives a write through the member
// reference `memberNode`. `super.x = v` performs the [[Set]] with
// `this` as the receiver, so (absent an inherited setter) the property
// lands on `this` — never on the parent class object that a `super`
// READ resolves against.
function assignTargetBase(memberNode) {
  const obj = memberNode.object;
  if (obj && obj.type === 'Super') {
    return { type: 'ThisExpression', loc: obj.loc, start: obj.start, end: obj.end };
  }
  return obj;
}

// Unwind an optional chain (`a?.b.c(x)?.[k]`) iteratively into its base
// expression and ordered link list. Returns null if no link is optional.
//
// A chain with no optional link is lowered link by link, and each inner
// link is itself asked this question when it is visited. Every link of
// such a chain is remembered in `_plainChainLinks`, so the chain is
// walked once in total rather than once per link.
const _plainChainLinks = new WeakSet();
function unwindOptionalChain(node) {
  if (node._hasOptional === false) return null;
  if (_plainChainLinks.has(node)) return null;
  const links = [];
  let hasOpt = false;
  let cur = node;
  while (cur && (cur.type === 'MemberExpression' || cur.type === 'CallExpression')) {
    if (cur.optional) hasOpt = true;
    else if (!hasOpt && _plainChainLinks.has(cur)) break;   // the rest is known to be plain
    links.push(cur);
    const next = cur.type === 'MemberExpression' ? cur.object : cur.callee;
    if (next && next._paren) {
      cur = next;
      break;
    }
    cur = next;
  }
  if (!hasOpt) {
    for (const link of links) _plainChainLinks.add(link);
    return null;
  }
  links.reverse();
  return { root: cur, links };
}

function createExpr(hooks) {
  // Shared iterative destructuring engine used by BOTH
  // `bindDestructuringTarget` (declaration) and
  // `assignDestructuringTarget` (reassignment). Supports arbitrarily
  // deep nested patterns in O(1) JS stack, computed property keys
  // (`const { [k]: v } = o`), rest elements, and defaults.
  function destructureTargetIter(ctx, rootTarget, rootSrcReg, isAssign, bindKind, loc) {
    if (!rootTarget) return;
    const work = [{ kind: 'node', target: rootTarget, srcReg: rootSrcReg, ref: null }];

    // DestructuringAssignmentEvaluation evaluates a non-pattern target's
    // REFERENCE (base object, then computed key) BEFORE reading the value
    // it will receive from the source, so `({ p: o.x } = src)` stores into
    // the object `o` named before `src.p` (possibly a getter) ran.
    const preEvalRef = (target) => {
      if (!isAssign || !target) return null;
      const t = target.type === 'AssignmentPattern' ? target.left : target;
      if (!t || t.type !== 'MemberExpression') return null;
      const objReg = lowerExpression(ctx, assignTargetBase(t));
      const keyReg = t.computed ? lowerExpression(ctx, t.property) : null;
      return { objReg, keyReg };
    };

    while (work.length > 0) {
      const item = work.pop();
      if (item.kind === 'obj_prop') {
        const { prop, srcReg, namedKeys } = item;
        if (prop.type === 'RestElement') {
          const ref = preEvalRef(prop.argument);
          const restReg = newRegister(ctx.module);
          emit(ctx.module, ctx.currentBlock, {
            op: OP.ALLOC,
            dest: restReg,
            kind: 'Object',
            fields: new Map(),
            restSource: srcReg,
            restOmit: namedKeys.slice(),
          }, loc);
          work.push({ kind: 'node', target: prop.argument, srcReg: restReg, ref });
          continue;
        }
        if (prop.type !== 'Property') continue;
        let elemReg;
        let ref;
        if (prop.computed && prop.key) {
          const keyReg = lowerExpression(ctx, prop.key);
          ref = preEvalRef(prop.value);
          elemReg = newRegister(ctx.module);
          emit(ctx.module, ctx.currentBlock, {
            op: OP.GET_INDEX, dest: elemReg, object: srcReg, key: keyReg,
          }, loc);
        } else {
          const keyName = prop.key && prop.key.type === 'Identifier' ? prop.key.name
            : prop.key && prop.key.type === 'Literal' ? String(prop.key.value) : null;
          if (keyName == null) continue;
          ref = preEvalRef(prop.value);
          elemReg = newRegister(ctx.module);
          emit(ctx.module, ctx.currentBlock, {
            op: OP.GET_PROP, dest: elemReg, object: srcReg, propName: keyName,
          }, loc);
        }
        work.push({ kind: 'node', target: prop.value, srcReg: elemReg, ref });
        continue;
      }

      if (item.kind === 'arr_elem') {
        const { elem, index, srcReg } = item;
        if (elem.type === 'RestElement') {
          const ref = preEvalRef(elem.argument);
          const restReg = newRegister(ctx.module);
          emit(ctx.module, ctx.currentBlock, {
            op: OP.ALLOC,
            dest: restReg,
            kind: 'Array',
            fields: new Map(),
            restSource: srcReg,
            restSliceFrom: index,
          }, loc);
          work.push({ kind: 'node', target: elem.argument, srcReg: restReg, ref });
          continue;
        }
        const ref = preEvalRef(elem);
        const idxReg = newRegister(ctx.module);
        emit(ctx.module, ctx.currentBlock, {
          op: OP.CONST, dest: idxReg, value: index,
        }, loc);
        const elemReg = newRegister(ctx.module);
        emit(ctx.module, ctx.currentBlock, {
          op: OP.GET_INDEX, dest: elemReg, object: srcReg, key: idxReg,
        }, loc);
        work.push({ kind: 'node', target: elem, srcReg: elemReg, ref });
        continue;
      }

      const { target, srcReg } = item;
      if (!target) continue;

      if (target.type === 'Identifier') {
        if (isAssign) {
          emitIdentStore(ctx, target.name, srcReg, loc);
        } else if (bindKind === BIND.VAR || bindKind === BIND.PARAM) {
          bindOrWriteBox(ctx, nearestFunctionFrame(ctx.scope), target.name, srcReg, bindKind, loc);
        } else {
          bindOrWriteBox(ctx, ctx.scope.frames.length - 1, target.name, srcReg, bindKind, loc);
        }
        continue;
      }

      if (target.type === 'AssignmentPattern') {
        const mergedReg = emitDefaultInitializer(ctx, srcReg, target.right, loc);
        work.push({ kind: 'node', target: target.left, srcReg: mergedReg, ref: item.ref });
        continue;
      }

      if (target.type === 'ObjectPattern') {
        const coercedReg = newRegister(ctx.module);
        emit(ctx.module, ctx.currentBlock, {
          op: OP.CAST,
          dest: coercedReg,
          source: srcReg,
          castKind: 'requireObjectCoercible',
        }, loc);
        const namedKeys = [];
        for (const prop of target.properties) {
          if (prop && prop.type === 'Property' && !prop.computed && prop.key) {
            const keyName = prop.key.type === 'Identifier' ? prop.key.name
              : prop.key.type === 'Literal' ? String(prop.key.value) : null;
            if (keyName != null) namedKeys.push(keyName);
          }
        }
        for (let i = target.properties.length - 1; i >= 0; i--) {
          const prop = target.properties[i];
          if (!prop) continue;
          work.push({ kind: 'obj_prop', prop, srcReg: coercedReg, namedKeys });
        }
        continue;
      }

      if (target.type === 'ArrayPattern') {
        const iterReg = newRegister(ctx.module);
        emit(ctx.module, ctx.currentBlock, {
          op: OP.CAST,
          dest: iterReg,
          source: srcReg,
          castKind: 'iterItems',
        }, loc);
        let restPos = -1;
        for (let i = 0; i < target.elements.length; i++) {
          if (target.elements[i] && target.elements[i].type === 'RestElement') {
            restPos = i;
            break;
          }
        }
        const limit = restPos >= 0 ? restPos : target.elements.length - 1;
        for (let i = limit; i >= 0; i--) {
          const elem = target.elements[i];
          if (elem == null) continue;
          work.push({ kind: 'arr_elem', elem, index: i, srcReg: iterReg });
        }
        continue;
      }

      if (isAssign && target.type === 'MemberExpression') {
        const ref = item.ref || preEvalRef(target);
        if (target.computed) {
          emit(ctx.module, ctx.currentBlock, {
            op: OP.SET_INDEX, object: ref.objReg, key: ref.keyReg, value: srcReg,
          }, loc);
        } else {
          const t = hooks.resolvePropTarget(ctx, target.property.name);
          const sp = {
            op: OP.SET_PROP,
            object: ref.objReg,
            propName: t.propName,
            value: srcReg,
          };
          if (t.propKind) sp.propKind = t.propKind;
          emit(ctx.module, ctx.currentBlock, sp, loc);
        }
        continue;
      }

      if (!isAssign) {
        const r = newRegister(ctx.module);
        emit(ctx.module, ctx.currentBlock, {
          op: OP.OPAQUE,
          dest: r,
          reason: REASONS.UNIMPLEMENTED,
          details: 'destructuring target shape not yet modeled: ' + target.type,
          affects: null,
        }, loc);
      }
    }
  }

  // emitDefaultInitializer — `target = init` in a binding pattern,
  // assignment pattern or formal parameter list. The initialiser is
  // evaluated ONLY when the incoming value is `undefined` (not for
  // `null` or any other falsy value), so it is lowered into its own
  // block behind a `value === undefined` branch: side effects of an
  // initialiser that is never reached must not leak into the analysis.
  // Returns the register holding the value the target receives.
  function emitDefaultInitializer(ctx, srcReg, initNode, loc) {
    if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) hooks.emitTryThrowCheck(ctx, loc);
    const predBlock = ctx.currentBlock;
    if (!isLiveOpenBlock(predBlock)) {
      // Unreachable code: lower the initialiser in place so any function
      // it contains still gets a CFG; its value is never observed.
      lowerExpression(ctx, initNode);
      return srcReg;
    }
    const undefReg = newRegister(ctx.module);
    emit(ctx.module, predBlock, { op: OP.CONST, dest: undefReg, value: undefined }, loc);
    const isUndefReg = newRegister(ctx.module);
    emit(ctx.module, predBlock, {
      op: OP.BIN_OP, dest: isUndefReg, operator: '===', left: srcReg, right: undefReg,
    }, loc);
    const initBlock = createBlock(ctx.module);
    const mergeBlock = createBlock(ctx.module);
    ctx.blocks.set(initBlock.id, initBlock);
    ctx.blocks.set(mergeBlock.id, mergeBlock);
    emit(ctx.module, predBlock, {
      op: OP.BRANCH, cond: isUndefReg, trueTarget: initBlock.id, falseTarget: mergeBlock.id,
    }, loc);
    addEdge(predBlock, initBlock);
    addEdge(predBlock, mergeBlock);
    const entryScope = snapshotScope(ctx.scope);

    ctx.currentBlock = initBlock;
    const initReg = lowerExpression(ctx, initNode);
    if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) hooks.emitTryThrowCheck(ctx, loc);
    const initExitBlock = ctx.currentBlock;
    const initScope = snapshotScope(ctx.scope);
    if (isLiveOpenBlock(initExitBlock)) {
      emit(ctx.module, initExitBlock, { op: OP.JUMP, target: mergeBlock.id }, loc);
      addEdge(initExitBlock, mergeBlock);
    }

    ctx.currentBlock = mergeBlock;
    restoreScope(ctx.scope, entryScope);
    const preds = [{ block: predBlock, scope: entryScope }];
    const incoming = [{ pred: predBlock.id, value: srcReg }];
    if (initExitBlock.succs.includes(mergeBlock.id)) {
      preds.push({ block: initExitBlock, scope: initScope });
      incoming.push({ pred: initExitBlock.id, value: initReg });
    }
    emitScopePhis(ctx, mergeBlock, preds, loc);
    if (incoming.length === 1) return srcReg;
    const dest = newRegister(ctx.module);
    emit(ctx.module, mergeBlock, { op: OP.PHI, dest, incoming }, loc);
    return dest;
  }

  function assignDestructuringTarget(ctx, target, srcReg, loc) {
    destructureTargetIter(ctx, target, srcReg, true, BIND.VAR, loc);
  }

  function bindDestructuringTarget(ctx, target, srcReg, kind, loc) {
    destructureTargetIter(ctx, target, srcReg, false, kind, loc);
  }

  function enqueueOptionalChain(ctx, chain, tasks, loc, opts) {
    let curChain = chain;
    let curLoc = loc;
    let curOpts = opts || null;
    while (curChain) {
      const mergeBlock = createBlock(ctx.module);
      ctx.blocks.set(mergeBlock.id, mergeBlock);
      const isDelete = !!(curOpts && curOpts.isDelete);
      const trackThis = !!(curOpts && curOpts.trackThis);
      const chainCtx = {
        mergeBlock,
        entryScope: snapshotScope(ctx.scope),
        shortPreds: [],
        prevThisReg: null,
        isDelete,
        trackThis,
      };
      tasks.push({ kind: 'opt_chain_merge', chainCtx, loc: curLoc });
      for (let i = curChain.links.length - 1; i >= 0; i--) {
        const link = curChain.links[i];
        const linkLoc = locFromNode(link, ctx.filename);
        const isDeleteLast = isDelete && i === curChain.links.length - 1;
        tasks.push({ kind: 'opt_chain_step', chainCtx, link, isDeleteLast, loc: linkLoc });
        if (link.optional) {
          tasks.push({ kind: 'opt_chain_check', chainCtx, loc: linkLoc });
        }
      }
      const firstLink = curChain.links[0];
      const root = curChain.root;
      // Preserve `this` across parenthesized member callees before `?.()`:
      // e.g. `(a?.f)?.()` or `(a.f)?.()`.
      if (firstLink && firstLink.type === 'CallExpression' &&
          root && root.type === 'MemberExpression' &&
          !(root.object && root.object.type === 'Super')) {
        const rootOpt = unwindOptionalChain(root);
        const rootLoc = locFromNode(root, ctx.filename);
        tasks.push({ kind: 'opt_chain_set_root_this', chainCtx, loc: rootLoc });
        if (rootOpt) {
          curChain = rootOpt;
          curLoc = rootLoc;
          curOpts = { trackThis: true };
          continue;
        }
        if (root.computed) {
          tasks.push({ kind: 'emit_call_member_index', loc: rootLoc });
          tasks.push({ kind: 'visit', node: root.property });
        } else {
          tasks.push({ kind: 'emit_call_member_prop', propName: root.property.name, loc: rootLoc });
        }
        tasks.push({ kind: 'visit', node: root.object });
        break;
      }
      tasks.push({ kind: 'visit', node: root });
      break;
    }
  }

  // --- Expression lowering ------------------------------------------------
  //
  // lowerExpression is the public entry point. It delegates to an
  // iterative work-stack lowerer so deeply nested expression trees
  // (e.g. `1 + 2 + ... + 10000`) do not blow the JS call stack.
  //
  // The iterative lowerer maintains two stacks:
  //   tasks[]   — pending work items (see below)
  //   results[] — register results produced so far
  //
  // When a task completes, it pushes its output register onto
  // results. Higher-level tasks then pop their operand registers
  // from results and emit the combining instruction.

  function lowerExpression(ctx, node) {
    return lowerExpressionIter(ctx, node);
  }

  function lowerExpressionIter(ctx, root) {
    const tasks = [{ kind: 'visit', node: root }];
    const results = [];

    while (tasks.length > 0) {
      const task = tasks.pop();
      switch (task.kind) {
        case 'visit': {
          visitNode(ctx, task.node, tasks, results, task.isObjectMethod, task.homeObjectBindingName);
          break;
        }
        case 'emit_binop': {
          const rightReg = results.pop();
          const leftReg = results.pop();
          const dest = newRegister(ctx.module);
          const binInstr = {
            op: OP.BIN_OP,
            dest,
            operator: task.operator,
            left: leftReg,
            right: rightReg,
          };
          if (task.isPrivateIn) binInstr.isPrivateIn = true;
          if (task.isWithCheck) binInstr.isWithCheck = true;
          emit(ctx.module, ctx.currentBlock, binInstr, task.loc);
          results.push(dest);
          break;
        }
        case 'emit_unop': {
          const operandReg = results.pop();
          const dest = newRegister(ctx.module);
          emit(ctx.module, ctx.currentBlock, {
            op: OP.UN_OP,
            dest,
            operator: task.operator,
            operand: operandReg,
          }, task.loc);
          results.push(dest);
          break;
        }
        case 'emit_member_prop': {
          const objReg = results.pop();
          const dest = newRegister(ctx.module);
          const t = hooks.resolvePropTarget(ctx, task.propName);
          const gp = { op: OP.GET_PROP, dest, object: objReg, propName: t.propName };
          if (t.propKind) gp.propKind = t.propKind;
          emit(ctx.module, ctx.currentBlock, gp, task.loc);
          results.push(dest);
          break;
        }
        case 'emit_member_index': {
          const keyReg = results.pop();
          const objReg = results.pop();
          const dest = newRegister(ctx.module);
          const gi = { op: OP.GET_INDEX, dest, object: objReg, key: keyReg };
          if (task.superProp) {
            gi.superProp = true;
            gi.superFallbackThis = task.superFallbackThis;
            if (task.superIsProtoObj) gi.superIsProtoObj = true;
          }
          emit(ctx.module, ctx.currentBlock, gi, task.loc);
          results.push(dest);
          break;
        }
        case 'emit_super_call_index': {
          const keyReg = results.pop();
          const dest = newRegister(ctx.module);
          const gi = {
            op: OP.GET_INDEX, dest, object: task.superReg, key: keyReg,
            superProp: true, superFallbackThis: task.thisReg,
          };
          if (task.superIsProtoObj) gi.superIsProtoObj = true;
          emit(ctx.module, ctx.currentBlock, gi, task.loc);
          results.push(dest);
          results.push(task.thisReg);
          break;
        }
        case 'emit_call': {
          // Pop nArgs from results (these were pushed left-to-right, so
          // in task execution order they come off in reverse).
          const argRegs = new Array(task.nArgs);
          for (let i = task.nArgs - 1; i >= 0; i--) argRegs[i] = results.pop();
          let thisReg = null;
          if (task.hasThis) thisReg = results.pop();
          const calleeReg = results.pop();
          const dest = newRegister(ctx.module);
          const callInstr = {
            op: OP.CALL,
            dest,
            callee: calleeReg,
            args: argRegs,
            thisArg: thisReg,
            methodName: task.methodName || null,
            calleeName: task.calleeName || null,
            spreadAt: task.spreadAt && task.spreadAt.length > 0 ? task.spreadAt.slice() : null,
            isSuperCtorCall: !!task.isSuperCtorCall,
          };
          emit(ctx.module, ctx.currentBlock, callInstr, task.loc);
          recordCallInstr(ctx, callInstr);
          hooks.emitTryThrowCheck(ctx, task.loc);
          if (task.isSuperCtorCall && thisReg != null) {
            hooks.emitInitFieldsAfterSuper(ctx, thisReg, task.loc);
          }
          results.push(task.isSuperCtorCall && thisReg != null ? thisReg : dest);
          break;
        }
        case 'emit_with_call': {
          const argRegs = new Array(task.nArgs);
          for (let i = task.nArgs - 1; i >= 0; i--) argRegs[i] = results.pop();
          const withThisReg = results.pop();
          const fromWithReg = results.pop();
          const calleeReg = results.pop();
          if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) hooks.emitTryThrowCheck(ctx, task.loc);
          const predBlock = ctx.currentBlock;
          if (!isLiveOpenBlock(predBlock)) {
            const undefReg = newRegister(ctx.module);
            emit(ctx.module, predBlock, { op: OP.CONST, dest: undefReg, value: undefined }, task.loc);
            results.push(undefReg);
            break;
          }
          const entryScope = snapshotScope(ctx.scope);
          const hitCallBlock = createBlock(ctx.module);
          const missCallBlock = createBlock(ctx.module);
          const mergeBlock = createBlock(ctx.module);
          ctx.blocks.set(hitCallBlock.id, hitCallBlock);
          ctx.blocks.set(missCallBlock.id, missCallBlock);
          ctx.blocks.set(mergeBlock.id, mergeBlock);
          emit(ctx.module, predBlock, {
            op: OP.BRANCH, cond: fromWithReg, trueTarget: hitCallBlock.id, falseTarget: missCallBlock.id,
          }, task.loc);
          addEdge(predBlock, hitCallBlock);
          addEdge(predBlock, missCallBlock);
          const spreadAt = task.spreadAt && task.spreadAt.length > 0 ? task.spreadAt.slice() : null;
          const preds = [];
          const valIncoming = [];
          ctx.currentBlock = hitCallBlock;
          const hitDest = newRegister(ctx.module);
          const hitCall = {
            op: OP.CALL,
            dest: hitDest,
            callee: calleeReg,
            args: argRegs,
            thisArg: withThisReg,
            methodName: task.calleeName || null,
            calleeName: null,
            spreadAt,
            isSuperCtorCall: false,
          };
          emit(ctx.module, ctx.currentBlock, hitCall, task.loc);
          recordCallInstr(ctx, hitCall);
          hooks.emitTryThrowCheck(ctx, task.loc);
          if (isLiveOpenBlock(ctx.currentBlock)) {
            const hitExit = ctx.currentBlock;
            const hitScope = snapshotScope(ctx.scope);
            emit(ctx.module, hitExit, { op: OP.JUMP, target: mergeBlock.id }, task.loc);
            addEdge(hitExit, mergeBlock);
            preds.push({ block: hitExit, scope: hitScope });
            valIncoming.push({ pred: hitExit.id, value: hitDest });
          }
          ctx.currentBlock = missCallBlock;
          restoreScope(ctx.scope, entryScope);
          const missDest = newRegister(ctx.module);
          const missCall = {
            op: OP.CALL,
            dest: missDest,
            callee: calleeReg,
            args: argRegs,
            thisArg: null,
            methodName: null,
            calleeName: task.calleeName || null,
            spreadAt,
            isSuperCtorCall: false,
          };
          emit(ctx.module, ctx.currentBlock, missCall, task.loc);
          recordCallInstr(ctx, missCall);
          hooks.emitTryThrowCheck(ctx, task.loc);
          if (isLiveOpenBlock(ctx.currentBlock)) {
            const missExit = ctx.currentBlock;
            const missScope = snapshotScope(ctx.scope);
            emit(ctx.module, missExit, { op: OP.JUMP, target: mergeBlock.id }, task.loc);
            addEdge(missExit, mergeBlock);
            preds.push({ block: missExit, scope: missScope });
            valIncoming.push({ pred: missExit.id, value: missDest });
          }
          ctx.currentBlock = mergeBlock;
          restoreScope(ctx.scope, entryScope);
          if (preds.length > 0) {
            emitScopePhis(ctx, mergeBlock, preds, task.loc);
            if (valIncoming.length === 1) {
              results.push(valIncoming[0].value);
            } else {
              const dest = newRegister(ctx.module);
              emit(ctx.module, mergeBlock, { op: OP.PHI, dest, incoming: valIncoming }, task.loc);
              results.push(dest);
            }
          } else {
            mergeBlock._dead = true;
            const undefReg = newRegister(ctx.module);
            emit(ctx.module, mergeBlock, { op: OP.CONST, dest: undefReg, value: undefined }, task.loc);
            results.push(undefReg);
          }
          break;
        }
        case 'emit_call_member_index': {
          const keyReg = results.pop();
          const objReg = results[results.length - 1];
          const dest = newRegister(ctx.module);
          emit(ctx.module, ctx.currentBlock, {
            op: OP.GET_INDEX, dest, object: objReg, key: keyReg,
          }, task.loc);
          const thisReg = results.pop();
          results.push(dest);
          results.push(thisReg);
          break;
        }
        case 'emit_call_member_prop': {
          const objReg = results[results.length - 1];  // peek (leave `this` on stack)
          const dest = newRegister(ctx.module);
          const t = hooks.resolvePropTarget(ctx, task.propName);
          const gp = { op: OP.GET_PROP, dest, object: objReg, propName: t.propName };
          if (t.propKind) gp.propKind = t.propKind;
          emit(ctx.module, ctx.currentBlock, gp, task.loc);
          // Swap: [..., this] → [..., callee, this] (callee below this for emit_call)
          const thisReg = results.pop();
          results.push(dest);
          results.push(thisReg);
          break;
        }
        case 'emit_new': {
          const argRegs = new Array(task.nArgs);
          for (let i = task.nArgs - 1; i >= 0; i--) argRegs[i] = results.pop();
          const ctorReg = results.pop();
          const dest = newRegister(ctx.module);
          const newInstr = {
            op: OP.NEW, dest, ctor: ctorReg, args: argRegs,
            calleeName: task.calleeName || null,
            spreadAt: task.spreadAt && task.spreadAt.length > 0 ? task.spreadAt.slice() : null,
          };
          emit(ctx.module, ctx.currentBlock, newInstr, task.loc);
          recordCallInstr(ctx, newInstr);
          hooks.emitTryThrowCheck(ctx, task.loc);
          results.push(dest);
          break;
        }
        case 'emit_await': {
          const argReg = results.pop();
          const dest = newRegister(ctx.module);
          emit(ctx.module, ctx.currentBlock, {
            op: OP.CAST, castKind: 'await', dest, source: argReg,
          }, task.loc);
          hooks.emitTryThrowCheck(ctx, task.loc);
          results.push(dest);
          break;
        }
        case 'emit_delete_prop': {
          const objReg = results.pop();
          const t = hooks.resolvePropTarget(ctx, task.propName);
          const dest = newRegister(ctx.module);
          const dp = { op: OP.DELETE_PROP, dest, object: objReg, propName: t.propName };
          if (t.propKind) dp.propKind = t.propKind;
          emit(ctx.module, ctx.currentBlock, dp, task.loc);
          hooks.emitTryThrowCheck(ctx, task.loc);
          results.push(dest);
          break;
        }
        case 'emit_delete_index': {
          const keyReg = results.pop();
          const objReg = results.pop();
          const dest = newRegister(ctx.module);
          emit(ctx.module, ctx.currentBlock, {
            op: OP.DELETE_INDEX,
            dest,
            object: objReg,
            key: keyReg,
          }, task.loc);
          hooks.emitTryThrowCheck(ctx, task.loc);
          results.push(dest);
          break;
        }
        case 'emit_delete_discard': {
          results.pop();
          const dest = newRegister(ctx.module);
          emit(ctx.module, ctx.currentBlock, {
            op: OP.CONST, dest, value: true,
          }, task.loc);
          results.push(dest);
          break;
        }
        case 'emit_class_expr': {
          const parentReg = task.hasSuper ? results.pop() : null;
          const classObjReg = hooks.emitClassFromParent(ctx, task.node, parentReg, task.loc);
          results.push(classObjReg);
          break;
        }
        case 'opt_chain_set_root_this': {
          task.chainCtx.prevThisReg = results.pop();
          break;
        }
        case 'opt_chain_check': {
          const ch = task.chainCtx;
          const curReg = results[results.length - 1];
          if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) hooks.emitTryThrowCheck(ctx, task.loc);
          const predBlock = ctx.currentBlock;
          const entryScope = snapshotScope(ctx.scope);
          if (isLiveOpenBlock(predBlock)) {
            const nullReg = newRegister(ctx.module);
            emit(ctx.module, predBlock, { op: OP.CONST, dest: nullReg, value: null }, task.loc);
            const isNullReg = newRegister(ctx.module);
            emit(ctx.module, predBlock, {
              op: OP.BIN_OP, dest: isNullReg, operator: '==', left: curReg, right: nullReg,
            }, task.loc);
            const shortBlock = createBlock(ctx.module);
            const contBlock = createBlock(ctx.module);
            ctx.blocks.set(shortBlock.id, shortBlock);
            ctx.blocks.set(contBlock.id, contBlock);
            emit(ctx.module, predBlock, {
              op: OP.BRANCH, cond: isNullReg, trueTarget: shortBlock.id, falseTarget: contBlock.id,
            }, task.loc);
            addEdge(predBlock, shortBlock);
            addEdge(predBlock, contBlock);
            const shortReg = newRegister(ctx.module);
            emit(ctx.module, shortBlock, {
              op: OP.CONST, dest: shortReg, value: ch.isDelete ? true : undefined,
            }, task.loc);
            emit(ctx.module, shortBlock, { op: OP.JUMP, target: ch.mergeBlock.id }, task.loc);
            addEdge(shortBlock, ch.mergeBlock);
            ch.shortPreds.push({ block: shortBlock, scope: entryScope, reg: shortReg });
            ctx.currentBlock = contBlock;
          }
          break;
        }
        case 'opt_chain_step': {
          const ch = task.chainCtx;
          const link = task.link;
          const linkLoc = locFromNode(link, ctx.filename);
          if (link.type === 'MemberExpression') {
            if (task.isDeleteLast) {
              if (link.computed) {
                tasks.push({ kind: 'emit_delete_index', loc: linkLoc });
                tasks.push({ kind: 'visit', node: link.property });
              } else {
                const objReg = results.pop();
                const t = hooks.resolvePropTarget(ctx, link.property.name);
                const dest = newRegister(ctx.module);
                const dp = { op: OP.DELETE_PROP, dest, object: objReg, propName: t.propName };
                if (t.propKind) dp.propKind = t.propKind;
                emit(ctx.module, ctx.currentBlock, dp, linkLoc);
                hooks.emitTryThrowCheck(ctx, linkLoc);
                results.push(dest);
              }
            } else if (link.computed) {
              const objReg = results[results.length - 1];
              const linkState = { objReg };
              tasks.push({ kind: 'opt_chain_finish_index', chainCtx: ch, linkState, loc: linkLoc });
              tasks.push({ kind: 'visit', node: link.property });
            } else {
              const objReg = results.pop();
              ch.prevThisReg = objReg;
              const dest = newRegister(ctx.module);
              const t = hooks.resolvePropTarget(ctx, link.property.name);
              const gp = { op: OP.GET_PROP, dest, object: objReg, propName: t.propName };
              if (t.propKind) gp.propKind = t.propKind;
              emit(ctx.module, ctx.currentBlock, gp, linkLoc);
              results.push(dest);
            }
          } else if (link.type === 'CallExpression') {
            const calleeReg = results.pop();
            const hasThis = ch.prevThisReg != null;
            const thisReg = ch.prevThisReg;
            ch.prevThisReg = null;
            const nArgs = link.arguments.length;
            const spreadAt = [];
            const argNodes = link.arguments.map((arg, i) => {
              if (arg && arg.type === 'SpreadElement') {
                spreadAt.push(i);
                return arg.argument;
              }
              return arg;
            });
            let methodName = null;
            if (hasThis && link.callee && link.callee.type === 'MemberExpression' &&
                !link.callee.computed && link.callee.property) {
              methodName = link.callee.property.name;
            }
            results.push(calleeReg);
            if (hasThis) results.push(thisReg);
            if (task.isDeleteLast) {
              tasks.push({ kind: 'emit_delete_discard', loc: linkLoc });
            }
            tasks.push({
              kind: 'emit_call', nArgs, hasThis, loc: linkLoc,
              methodName, calleeName: null, spreadAt,
            });
            for (let i = nArgs - 1; i >= 0; i--) {
              tasks.push({ kind: 'visit', node: argNodes[i] });
            }
          }
          break;
        }
        case 'opt_chain_finish_index': {
          const ch = task.chainCtx;
          const keyReg = results.pop();
          const objReg = results.pop();
          ch.prevThisReg = objReg;
          const dest = newRegister(ctx.module);
          emit(ctx.module, ctx.currentBlock, {
            op: OP.GET_INDEX, dest, object: objReg, key: keyReg,
          }, task.loc);
          results.push(dest);
          break;
        }
        case 'opt_chain_merge': {
          const ch = task.chainCtx;
          const normalReg = results.pop();
          if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) hooks.emitTryThrowCheck(ctx, task.loc);
          const normalExitBlock = ctx.currentBlock;
          const normalScope = snapshotScope(ctx.scope);
          const preds = [];
          const valIncoming = [];
          const thisIncoming = ch.trackThis ? [] : null;
          for (let i = 0; i < ch.shortPreds.length; i++) {
            const sp = ch.shortPreds[i];
            preds.push({ block: sp.block, scope: sp.scope });
            valIncoming.push({ pred: sp.block.id, value: sp.reg });
            if (thisIncoming) thisIncoming.push({ pred: sp.block.id, value: sp.reg });
          }
          if (isLiveOpenBlock(normalExitBlock)) {
            let normalThisReg = null;
            if (thisIncoming) {
              if (ch.prevThisReg != null) {
                normalThisReg = ch.prevThisReg;
              } else {
                normalThisReg = newRegister(ctx.module);
                emit(ctx.module, normalExitBlock, { op: OP.CONST, dest: normalThisReg, value: undefined }, task.loc);
              }
            }
            emit(ctx.module, normalExitBlock, { op: OP.JUMP, target: ch.mergeBlock.id }, task.loc);
            addEdge(normalExitBlock, ch.mergeBlock);
            preds.push({ block: normalExitBlock, scope: normalScope });
            valIncoming.push({ pred: normalExitBlock.id, value: normalReg });
            if (thisIncoming) thisIncoming.push({ pred: normalExitBlock.id, value: normalThisReg });
          }
          ctx.currentBlock = ch.mergeBlock;
          restoreScope(ctx.scope, ch.entryScope);
          if (preds.length > 0) {
            emitScopePhis(ctx, ch.mergeBlock, preds, task.loc);
            if (valIncoming.length === 1) {
              results.push(valIncoming[0].value);
            } else {
              const dest = newRegister(ctx.module);
              emit(ctx.module, ch.mergeBlock, { op: OP.PHI, dest, incoming: valIncoming }, task.loc);
              results.push(dest);
            }
            if (thisIncoming) {
              if (thisIncoming.length === 1) {
                results.push(thisIncoming[0].value);
              } else {
                const thisDest = newRegister(ctx.module);
                emit(ctx.module, ch.mergeBlock, { op: OP.PHI, dest: thisDest, incoming: thisIncoming }, task.loc);
                results.push(thisDest);
              }
            }
          } else {
            ch.mergeBlock._dead = true;
            const deadReg = newRegister(ctx.module);
            emit(ctx.module, ch.mergeBlock, {
              op: OP.CONST, dest: deadReg, value: ch.isDelete ? true : undefined,
            }, task.loc);
            results.push(deadReg);
            if (thisIncoming) results.push(deadReg);
          }
          break;
        }
        case 'cond_after_test': {
          const c = task.condCtx;
          const condReg = results.pop();
          if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) hooks.emitTryThrowCheck(ctx, task.loc);
          c.predBlock = ctx.currentBlock;
          const predLive = isLiveOpenBlock(c.predBlock);
          c.thenBlock = createBlock(ctx.module);
          ctx.blocks.set(c.thenBlock.id, c.thenBlock);
          c.elseBlock = createBlock(ctx.module);
          ctx.blocks.set(c.elseBlock.id, c.elseBlock);
          c.mergeBlock = createBlock(ctx.module);
          ctx.blocks.set(c.mergeBlock.id, c.mergeBlock);
          if (predLive) {
            emit(ctx.module, c.predBlock, {
              op: OP.BRANCH,
              cond: condReg,
              trueTarget: c.thenBlock.id,
              falseTarget: c.elseBlock.id,
            }, task.loc);
            addEdge(c.predBlock, c.thenBlock);
            addEdge(c.predBlock, c.elseBlock);
          } else {
            c.thenBlock._dead = true;
            c.elseBlock._dead = true;
            c.mergeBlock._dead = true;
          }
          c.entryScope = snapshotScope(ctx.scope);
          ctx.currentBlock = c.thenBlock;
          break;
        }
        case 'cond_after_then': {
          const c = task.condCtx;
          c.thenReg = results.pop();
          if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) hooks.emitTryThrowCheck(ctx, task.loc);
          c.thenExitBlock = ctx.currentBlock;
          c.thenScope = snapshotScope(ctx.scope);
          if (isLiveOpenBlock(c.thenExitBlock)) {
            emit(ctx.module, c.thenExitBlock, {
              op: OP.JUMP, target: c.mergeBlock.id,
            }, task.loc);
            addEdge(c.thenExitBlock, c.mergeBlock);
          }
          restoreScope(ctx.scope, c.entryScope);
          ctx.currentBlock = c.elseBlock;
          break;
        }
        case 'cond_merge': {
          const c = task.condCtx;
          const elseReg = results.pop();
          if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) hooks.emitTryThrowCheck(ctx, task.loc);
          const elseExitBlock = ctx.currentBlock;
          const elseScope = snapshotScope(ctx.scope);
          if (isLiveOpenBlock(elseExitBlock)) {
            emit(ctx.module, elseExitBlock, {
              op: OP.JUMP, target: c.mergeBlock.id,
            }, task.loc);
            addEdge(elseExitBlock, c.mergeBlock);
          }
          ctx.currentBlock = c.mergeBlock;
          restoreScope(ctx.scope, c.entryScope);
          const preds = [];
          const resIncoming = [];
          if (c.thenExitBlock.succs.includes(c.mergeBlock.id)) {
            preds.push({ block: c.thenExitBlock, scope: c.thenScope });
            resIncoming.push({ pred: c.thenExitBlock.id, value: c.thenReg });
          }
          if (elseExitBlock.succs.includes(c.mergeBlock.id)) {
            preds.push({ block: elseExitBlock, scope: elseScope });
            resIncoming.push({ pred: elseExitBlock.id, value: elseReg });
          }
          if (preds.length > 0) {
            emitScopePhis(ctx, c.mergeBlock, preds, task.loc);
            if (resIncoming.length === 1) {
              results.push(resIncoming[0].value);
            } else {
              const resultReg = newRegister(ctx.module);
              emit(ctx.module, c.mergeBlock, {
                op: OP.PHI, dest: resultReg, incoming: resIncoming,
              }, task.loc);
              results.push(resultReg);
            }
          } else {
            c.mergeBlock._dead = true;
            const undefReg = newRegister(ctx.module);
            emit(ctx.module, c.mergeBlock, {
              op: OP.CONST, dest: undefReg, value: undefined,
            }, task.loc);
            results.push(undefReg);
          }
          break;
        }
        case 'logic_after_left': {
          const l = task.logicCtx;
          l.leftReg = results.pop();
          if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) hooks.emitTryThrowCheck(ctx, task.loc);
          l.predBlock = ctx.currentBlock;
          l.entryScope = snapshotScope(ctx.scope);
          const predLive = isLiveOpenBlock(l.predBlock);
          l.rhsBlock = createBlock(ctx.module);
          ctx.blocks.set(l.rhsBlock.id, l.rhsBlock);
          l.mergeBlock = createBlock(ctx.module);
          ctx.blocks.set(l.mergeBlock.id, l.mergeBlock);
          if (predLive) {
            if (l.operator === '&&') {
              emit(ctx.module, l.predBlock, {
                op: OP.BRANCH,
                cond: l.leftReg,
                trueTarget: l.rhsBlock.id,
                falseTarget: l.mergeBlock.id,
              }, task.loc);
              addEdge(l.predBlock, l.rhsBlock);
              addEdge(l.predBlock, l.mergeBlock);
            } else if (l.operator === '||') {
              emit(ctx.module, l.predBlock, {
                op: OP.BRANCH,
                cond: l.leftReg,
                trueTarget: l.mergeBlock.id,
                falseTarget: l.rhsBlock.id,
              }, task.loc);
              addEdge(l.predBlock, l.mergeBlock);
              addEdge(l.predBlock, l.rhsBlock);
            } else {
              // `??`: evaluate RHS iff left == null (null or undefined).
              const nullReg = newRegister(ctx.module);
              emit(ctx.module, l.predBlock, {
                op: OP.CONST, dest: nullReg, value: null,
              }, task.loc);
              const isNullishReg = newRegister(ctx.module);
              emit(ctx.module, l.predBlock, {
                op: OP.BIN_OP,
                dest: isNullishReg,
                operator: '==',
                left: l.leftReg,
                right: nullReg,
              }, task.loc);
              emit(ctx.module, l.predBlock, {
                op: OP.BRANCH,
                cond: isNullishReg,
                trueTarget: l.rhsBlock.id,
                falseTarget: l.mergeBlock.id,
              }, task.loc);
              addEdge(l.predBlock, l.rhsBlock);
              addEdge(l.predBlock, l.mergeBlock);
            }
          } else {
            l.rhsBlock._dead = true;
            l.mergeBlock._dead = true;
          }
          ctx.currentBlock = l.rhsBlock;
          break;
        }
        case 'logic_merge': {
          const l = task.logicCtx;
          const rightReg = results.pop();
          if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) hooks.emitTryThrowCheck(ctx, task.loc);
          const rhsExitBlock = ctx.currentBlock;
          const rhsScope = snapshotScope(ctx.scope);
          if (isLiveOpenBlock(rhsExitBlock)) {
            emit(ctx.module, rhsExitBlock, {
              op: OP.JUMP, target: l.mergeBlock.id,
            }, task.loc);
            addEdge(rhsExitBlock, l.mergeBlock);
          }
          ctx.currentBlock = l.mergeBlock;
          restoreScope(ctx.scope, l.entryScope);
          const preds = [];
          const resIncoming = [];
          if (l.predBlock.succs.includes(l.mergeBlock.id)) {
            preds.push({ block: l.predBlock, scope: l.entryScope });
            resIncoming.push({ pred: l.predBlock.id, value: l.leftReg });
          }
          if (rhsExitBlock.succs.includes(l.mergeBlock.id)) {
            preds.push({ block: rhsExitBlock, scope: rhsScope });
            resIncoming.push({ pred: rhsExitBlock.id, value: rightReg });
          }
          if (preds.length > 0) {
            emitScopePhis(ctx, l.mergeBlock, preds, task.loc);
            if (resIncoming.length === 1) {
              results.push(resIncoming[0].value);
            } else {
              const resultReg = newRegister(ctx.module);
              emit(ctx.module, l.mergeBlock, {
                op: OP.PHI, dest: resultReg, incoming: resIncoming,
              }, task.loc);
              results.push(resultReg);
            }
          } else {
            l.mergeBlock._dead = true;
            results.push(l.leftReg);
          }
          break;
        }
        case 'emit_template': {
          const exprRegs = new Array(task.nExprs);
          for (let i = task.nExprs - 1; i >= 0; i--) exprRegs[i] = results.pop();
          const quasiRegs = task.quasiValues.map(v => {
            const r = newRegister(ctx.module);
            emit(ctx.module, ctx.currentBlock, {
              op: OP.CONST, dest: r, value: v,
            }, task.loc);
            return r;
          });
          let acc = quasiRegs[0];
          for (let i = 0; i < task.nExprs; i++) {
            let dest = newRegister(ctx.module);
            emit(ctx.module, ctx.currentBlock, {
              op: OP.BIN_OP, dest, operator: '+', left: acc, right: exprRegs[i], isTemplateConcat: true,
            }, task.loc);
            acc = dest;
            dest = newRegister(ctx.module);
            emit(ctx.module, ctx.currentBlock, {
              op: OP.BIN_OP, dest, operator: '+', left: acc, right: quasiRegs[i + 1], isTemplateConcat: true,
            }, task.loc);
            acc = dest;
          }
          results.push(acc);
          break;
        }
        case 'emit_const': {
          const dest = newRegister(ctx.module);
          emit(ctx.module, ctx.currentBlock, {
            op: OP.CONST, dest, value: task.value,
          }, task.loc);
          results.push(dest);
          break;
        }
        case 'emit_array_alloc': {
          let visitCount = 0;
          for (let i = 0; i < task.kinds.length; i++) if (task.kinds[i] !== 'hole') visitCount++;
          const popped = new Array(visitCount);
          for (let i = visitCount - 1; i >= 0; i--) popped[i] = results.pop();
          let pIdx = 0;
          const fields = new Map();
          const spreadSources = [];  // [ { position, reg } ]
          let index = 0;
          for (const k of task.kinds) {
            if (k === 'hole') { index++; continue; }
            const reg = popped[pIdx++];
            if (k === 'spread') {
              spreadSources.push({ position: index, reg });
              index++;
            } else {
              fields.set(String(index), reg);
              index++;
            }
          }
          const lengthReg = newRegister(ctx.module);
          emit(ctx.module, ctx.currentBlock, {
            op: OP.CONST, dest: lengthReg, value: index,
          }, task.loc);
          fields.set('length', lengthReg);
          const dest = newRegister(ctx.module);
          const allocInstr = {
            op: OP.ALLOC, dest, kind: 'Array', fields,
            spreads: spreadSources.length > 0 ? spreadSources : null,
          };
          emit(ctx.module, ctx.currentBlock, allocInstr, task.loc);
          results.push(dest);
          break;
        }
        case 'emit_tagged_strings': {
          const quasis = task.quasis || [];
          const fields = new Map();
          const templateRaw = new Array(quasis.length);
          for (let i = 0; i < quasis.length; i++) {
            const q = quasis[i];
            const cooked = q && q.value && q.value.cooked !== null ? q.value.cooked : undefined;
            templateRaw[i] = q && q.value ? q.value.raw : '';
            const elemReg = newRegister(ctx.module);
            emit(ctx.module, ctx.currentBlock, {
              op: OP.CONST, dest: elemReg, value: cooked,
            }, task.loc);
            fields.set(String(i), elemReg);
          }
          const lengthReg = newRegister(ctx.module);
          emit(ctx.module, ctx.currentBlock, {
            op: OP.CONST, dest: lengthReg, value: quasis.length,
          }, task.loc);
          fields.set('length', lengthReg);
          const dest = newRegister(ctx.module);
          emit(ctx.module, ctx.currentBlock, {
            op: OP.ALLOC, dest, kind: 'Array', fields, spreads: null, templateRaw,
          }, task.loc);
          results.push(dest);
          break;
        }
        case 'emit_object_alloc': {
          let totalPops = 0;
          for (let i = 0; i < task.kinds.length; i++) {
            const k = task.kinds[i];
            totalPops += (k === 'computed' || k === 'computed_get' || k === 'computed_set') ? 2 : 1;
          }
          const popped = new Array(totalPops);
          for (let i = totalPops - 1; i >= 0; i--) popped[i] = results.pop();
          let pIdx = 0;
          const fields = new Map();
          const getters = new Map();
          const setters = new Map();
          const computedPairs = [];   // [ { keyReg, valReg, accessorKind? } ]
          const spreadSources = [];   // [ reg ]
          const entries = [];         // source-ordered property/computed/spread entries
          // A later definition of a statically named property REPLACES an
          // earlier one of the other sort: `{ x: 1, get x() {} }` has only
          // the accessor, `{ get x() {}, x: 1 }` only the data property, and
          // `{ get x() {}, x: 1, set x(v) {} }` drops BOTH the earlier getter
          // and the middle data property (a getter and a setter of one name
          // coexist only when no intervening data property separates them).
          // The replaced definition's value was still evaluated — its register
          // simply is not stored.
          const lastDataDef = new Map();      // name → last data index in task.kinds
          const lastAccessorDef = new Map();  // name → last accessor index in task.kinds
          for (let i = 0; i < task.kinds.length; i++) {
            const k = task.kinds[i];
            const name = task.staticKeys[i];
            if (name == null) continue;
            if (k === 'prop' || k === 'shorthand') {
              lastDataDef.set(name, i);
            } else if (k === 'get' || k === 'set') {
              lastAccessorDef.set(name, i);
            }
          }
          const isReplaced = (i) => {
            const name = task.staticKeys[i];
            if (isAccessorKind(task.kinds[i])) {
              const laterData = lastDataDef.get(name);
              return laterData != null && laterData > i;
            }
            const laterAcc = lastAccessorDef.get(name);
            return laterAcc != null && laterAcc > i;
          };
          for (let i = 0; i < task.kinds.length; i++) {
            const k = task.kinds[i];
            if (k === 'prop' || k === 'shorthand' || k === 'get' || k === 'set') {
              const valReg = popped[pIdx++];
              const name = task.staticKeys[i];
              if (name != null && !isReplaced(i)) {
                if (k === 'get') {
                  getters.set(name, valReg);
                  entries.push({ kind: 'prop', key: name, valReg, accessorKind: 'get' });
                } else if (k === 'set') {
                  setters.set(name, valReg);
                  entries.push({ kind: 'prop', key: name, valReg, accessorKind: 'set' });
                } else {
                  fields.set(name, valReg);
                  const ent = { kind: 'prop', key: name, valReg };
                  if (k === 'shorthand') ent.isProtoSetter = false;
                  entries.push(ent);
                }
              }
              continue;
            }
            if (k === 'computed' || k === 'computed_get' || k === 'computed_set') {
              const keyReg = popped[pIdx++];
              const valReg = popped[pIdx++];
              const accessorKind = k === 'computed_get' ? 'get' : (k === 'computed_set' ? 'set' : null);
              const pair = accessorKind ? { keyReg, valReg, accessorKind } : { keyReg, valReg };
              computedPairs.push(pair);
              entries.push(Object.assign({ kind: 'computed' }, pair));
              continue;
            }
            if (k === 'spread') {
              const srcReg = popped[pIdx++];
              spreadSources.push(srcReg);
              entries.push({ kind: 'spread', reg: srcReg });
              continue;
            }
          }
          const dest = newRegister(ctx.module);
          emit(ctx.module, ctx.currentBlock, {
            op: OP.ALLOC, dest, kind: 'Object', fields,
            getters: getters.size > 0 ? getters : null,
            setters: setters.size > 0 ? setters : null,
            computed: computedPairs.length > 0 ? computedPairs : null,
            spreads: spreadSources.length > 0 ? spreadSources : null,
            entries: entries.length > 0 ? entries : null,
          }, task.loc);
          if (task.homeBoxReg != null) {
            emit(ctx.module, ctx.currentBlock, {
              op: OP.SET_PROP, object: task.homeBoxReg, propName: 'v', value: dest,
            }, task.loc);
          }
          results.push(dest);
          break;
        }
        case 'emit_assign': {
          if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) hooks.emitTryThrowCheck(ctx, task.loc);
          // PutValue: the assigned value stays on `results` as the
          // expression's own value.
          emitIdentStore(ctx, task.name, results[results.length - 1], task.loc);
          break;
        }
        case 'emit_update_ident': {
          // `results` holds GetValue(x), read by the preceding visit.
          const oldReg = results.pop();
          const { newReg, oldNumReg } = emitUpdateNumeric(ctx, oldReg, task.op, task.loc);
          emitIdentStore(ctx, task.name, newReg, task.loc);
          // Prefix returns the updated value; postfix returns ToNumeric(prior).
          results.push(task.prefix ? newReg : oldNumReg);
          break;
        }
        case 'emit_ref_get_prop': {
          // GetValue of a property reference whose base object stays on
          // `results` for the PutValue that follows the right-hand side.
          const objReg = results[results.length - 1];
          const dest = newRegister(ctx.module);
          const t = hooks.resolvePropTarget(ctx, task.propName);
          const gp = { op: OP.GET_PROP, dest, object: objReg, propName: t.propName };
          if (t.propKind) gp.propKind = t.propKind;
          emit(ctx.module, ctx.currentBlock, gp, task.loc);
          results.push(dest);
          break;
        }
        case 'emit_ref_get_index': {
          const keyReg = results[results.length - 1];
          const objReg = results[results.length - 2];
          const dest = newRegister(ctx.module);
          emit(ctx.module, ctx.currentBlock, {
            op: OP.GET_INDEX, dest, object: objReg, key: keyReg,
          }, task.loc);
          results.push(dest);
          break;
        }
        case 'emit_yield': {
          const valReg = results.pop();
          const dest = newRegister(ctx.module);
          emit(ctx.module, ctx.currentBlock, {
            op: OP.YIELD, dest, value: valReg, delegate: !!task.delegate,
          }, task.loc);
          hooks.emitTryThrowCheck(ctx, task.loc);
          results.push(dest);
          break;
        }
        case 'emit_sequence': {
          const last = results.pop();
          for (let i = 1; i < task.count; i++) results.pop();
          results.push(last);
          break;
        }
        case 'emit_unimplemented_expr': {
          const dest = newRegister(ctx.module);
          emit(ctx.module, ctx.currentBlock, {
            op: OP.OPAQUE, dest,
            reason: REASONS.UNIMPLEMENTED,
            details: task.details,
            affects: null,
          }, task.loc);
          results.push(dest);
          break;
        }
        case 'emit_set_prop': {
          if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) hooks.emitTryThrowCheck(ctx, task.loc);
          const valReg = results.pop();
          const objReg = results.pop();
          const t = hooks.resolvePropTarget(ctx, task.propName);
          const sp = { op: OP.SET_PROP, object: objReg, propName: t.propName, value: valReg };
          if (t.propKind) sp.propKind = t.propKind;
          if (task.isDefineField) sp.isDefineField = true;
          emit(ctx.module, ctx.currentBlock, sp, task.loc);
          results.push(valReg);
          break;
        }
        case 'emit_set_index': {
          if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) hooks.emitTryThrowCheck(ctx, task.loc);
          const valReg = results.pop();
          const keyReg = results.pop();
          const objReg = results.pop();
          const si = {
            op: OP.SET_INDEX,
            object: objReg,
            key: keyReg,
            value: valReg,
          };
          if (task.isDefineField) si.isDefineField = true;
          emit(ctx.module, ctx.currentBlock, si, task.loc);
          results.push(valReg);
          break;
        }
        case 'emit_update_member_prop': {
          const objReg = results.pop();
          const t = hooks.resolvePropTarget(ctx, task.propName);
          const oldReg = newRegister(ctx.module);
          const gp = { op: OP.GET_PROP, dest: oldReg, object: objReg, propName: t.propName };
          if (t.propKind) gp.propKind = t.propKind;
          emit(ctx.module, ctx.currentBlock, gp, task.loc);
          const { newReg, oldNumReg } = emitUpdateNumeric(ctx, oldReg, task.op, task.loc);
          const sp = { op: OP.SET_PROP, object: objReg, propName: t.propName, value: newReg };
          if (t.propKind) sp.propKind = t.propKind;
          emit(ctx.module, ctx.currentBlock, sp, task.loc);
          results.push(task.prefix ? newReg : oldNumReg);
          break;
        }
        case 'emit_update_member_index': {
          const keyReg = results.pop();
          const objReg = results.pop();
          const oldReg = newRegister(ctx.module);
          emit(ctx.module, ctx.currentBlock, {
            op: OP.GET_INDEX, dest: oldReg, object: objReg, key: keyReg,
          }, task.loc);
          const { newReg, oldNumReg } = emitUpdateNumeric(ctx, oldReg, task.op, task.loc);
          emit(ctx.module, ctx.currentBlock, {
            op: OP.SET_INDEX, object: objReg, key: keyReg, value: newReg,
          }, task.loc);
          results.push(task.prefix ? newReg : oldNumReg);
          break;
        }
        case 'emit_destructure_assign': {
          const srcReg = results.pop();
          assignDestructuringTarget(ctx, task.target, srcReg, task.loc);
          results.push(srcReg);
          break;
        }
        default:
          throw new Error('ir: unknown task kind ' + task.kind);
      }
    }

    if (results.length !== 1) {
      if (results.length === 0) {
        const dest = newRegister(ctx.module);
        emit(ctx.module, ctx.currentBlock, {
          op: OP.CONST, dest, value: undefined,
        }, locFromNode(root, ctx.filename));
        return dest;
      }
      return results[results.length - 1];
    }
    return results[0];
  }

  // Per ECMA-262 UpdateExpression (`++` / `--`): coerce the old value via
  // `ToNumeric`, preserving BigInt (`old +/- 1n`) and converting all other
  // values with unary `+` (`(+old) +/- 1`) so `"1"++` yields `2` (not `"11"`).
  function emitUpdateNumeric(ctx, oldReg, op, loc) {
    if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) hooks.emitTryThrowCheck(ctx, loc);
    const predBlock = ctx.currentBlock;
    if (!isLiveOpenBlock(predBlock)) {
      const numOldReg = newRegister(ctx.module);
      emit(ctx.module, predBlock, {
        op: OP.UN_OP, dest: numOldReg, operator: '+', operand: oldReg,
      }, loc);
      const oneReg = newRegister(ctx.module);
      emit(ctx.module, predBlock, { op: OP.CONST, dest: oneReg, value: 1 }, loc);
      const newReg = newRegister(ctx.module);
      emit(ctx.module, predBlock, {
        op: OP.BIN_OP, dest: newReg, operator: op, left: numOldReg, right: oneReg,
      }, loc);
      return { newReg, oldNumReg: numOldReg };
    }
    const typeofReg = newRegister(ctx.module);
    emit(ctx.module, predBlock, {
      op: OP.UN_OP, dest: typeofReg, operator: 'typeof', operand: oldReg,
    }, loc);
    const bigStrReg = newRegister(ctx.module);
    emit(ctx.module, predBlock, { op: OP.CONST, dest: bigStrReg, value: 'bigint' }, loc);
    const isBigReg = newRegister(ctx.module);
    emit(ctx.module, predBlock, {
      op: OP.BIN_OP, dest: isBigReg, operator: '===', left: typeofReg, right: bigStrReg,
    }, loc);
    const bigBlock = createBlock(ctx.module);
    const numBlock = createBlock(ctx.module);
    const mergeBlock = createBlock(ctx.module);
    ctx.blocks.set(bigBlock.id, bigBlock);
    ctx.blocks.set(numBlock.id, numBlock);
    ctx.blocks.set(mergeBlock.id, mergeBlock);
    emit(ctx.module, predBlock, {
      op: OP.BRANCH, cond: isBigReg, trueTarget: bigBlock.id, falseTarget: numBlock.id,
    }, loc);
    addEdge(predBlock, bigBlock);
    addEdge(predBlock, numBlock);

    const oneBigReg = newRegister(ctx.module);
    emit(ctx.module, bigBlock, { op: OP.CONST, dest: oneBigReg, value: 1n }, loc);
    const bigNewReg = newRegister(ctx.module);
    emit(ctx.module, bigBlock, {
      op: OP.BIN_OP, dest: bigNewReg, operator: op, left: oldReg, right: oneBigReg,
    }, loc);
    emit(ctx.module, bigBlock, { op: OP.JUMP, target: mergeBlock.id }, loc);
    addEdge(bigBlock, mergeBlock);

    ctx.currentBlock = numBlock;
    const numOldReg = newRegister(ctx.module);
    emit(ctx.module, ctx.currentBlock, {
      op: OP.UN_OP, dest: numOldReg, operator: '+', operand: oldReg,
    }, loc);
    if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) hooks.emitTryThrowCheck(ctx, loc);
    let numExitBlock = ctx.currentBlock;
    let numNewReg = null;
    if (isLiveOpenBlock(numExitBlock)) {
      const oneNumReg = newRegister(ctx.module);
      emit(ctx.module, numExitBlock, { op: OP.CONST, dest: oneNumReg, value: 1 }, loc);
      numNewReg = newRegister(ctx.module);
      emit(ctx.module, numExitBlock, {
        op: OP.BIN_OP, dest: numNewReg, operator: op, left: numOldReg, right: oneNumReg,
      }, loc);
      emit(ctx.module, numExitBlock, { op: OP.JUMP, target: mergeBlock.id }, loc);
      addEdge(numExitBlock, mergeBlock);
    }

    ctx.currentBlock = mergeBlock;
    const newIncoming = [{ pred: bigBlock.id, value: bigNewReg }];
    const oldIncoming = [{ pred: bigBlock.id, value: oldReg }];
    if (numNewReg != null && numExitBlock.succs.includes(mergeBlock.id)) {
      newIncoming.push({ pred: numExitBlock.id, value: numNewReg });
      oldIncoming.push({ pred: numExitBlock.id, value: numOldReg });
    }
    const newReg = newRegister(ctx.module);
    emit(ctx.module, mergeBlock, {
      op: OP.PHI,
      dest: newReg,
      incoming: newIncoming,
    }, loc);
    const oldNumReg = newRegister(ctx.module);
    emit(ctx.module, mergeBlock, {
      op: OP.PHI,
      dest: oldNumReg,
      incoming: oldIncoming,
    }, loc);
    return { newReg, oldNumReg };
  }

  // visitNode: first-visit dispatch for an AST node. Pushes follow-up
  // tasks onto `tasks` (in reverse order, because tasks is a stack)
  // and either pushes immediate results or leaves them to be produced
  // by the follow-up tasks.
  function visitNode(ctx, node, tasks, results, isObjectMethod, homeObjectBindingName) {
    if (!node) {
      tasks.push({ kind: 'emit_const', value: undefined, loc: null });
      return;
    }
    const loc = locFromNode(node, ctx.filename);
    switch (node.type) {
      case 'Literal': {
        const dest = newRegister(ctx.module);
        emit(ctx.module, ctx.currentBlock, {
          op: OP.CONST, dest, value: node.value,
        }, loc);
        results.push(dest);
        return;
      }
      case 'Identifier': {
        const withObjRegs = activeWithObjects(ctx, node.name, loc);
        if (withObjRegs.length > 0) {
          const mergeBlock = createBlock(ctx.module);
          ctx.blocks.set(mergeBlock.id, mergeBlock);
          const phiIncoming = [];
          for (let wi = 0; wi < withObjRegs.length; wi++) {
            const wEntry = { objReg: withObjRegs[wi] };
            let checkBlock = ctx.currentBlock;
            if (!isLiveOpenBlock(checkBlock)) break;
            const keyReg = newRegister(ctx.module);
            emit(ctx.module, checkBlock, { op: OP.CONST, dest: keyReg, value: node.name }, loc);
            const hasReg = newRegister(ctx.module);
            emit(ctx.module, checkBlock, {
              op: OP.BIN_OP, dest: hasReg, operator: 'in', left: keyReg, right: wEntry.objReg, isWithCheck: true,
            }, loc);
            if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) hooks.emitTryThrowCheck(ctx, loc);
            checkBlock = ctx.currentBlock;
            if (!isLiveOpenBlock(checkBlock)) break;
            const hitBlock = createBlock(ctx.module);
            const missBlock = createBlock(ctx.module);
            ctx.blocks.set(hitBlock.id, hitBlock);
            ctx.blocks.set(missBlock.id, missBlock);
            emit(ctx.module, checkBlock, {
              op: OP.BRANCH, cond: hasReg, trueTarget: hitBlock.id, falseTarget: missBlock.id,
            }, loc);
            addEdge(checkBlock, hitBlock);
            addEdge(checkBlock, missBlock);
            ctx.currentBlock = hitBlock;
            const hitReg = newRegister(ctx.module);
            emit(ctx.module, hitBlock, {
              op: OP.GET_PROP, dest: hitReg, object: wEntry.objReg, propName: node.name,
            }, loc);
            if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) hooks.emitTryThrowCheck(ctx, loc);
            const hitExitBlock = ctx.currentBlock;
            if (isLiveOpenBlock(hitExitBlock)) {
              emit(ctx.module, hitExitBlock, { op: OP.JUMP, target: mergeBlock.id }, loc);
              addEdge(hitExitBlock, mergeBlock);
              phiIncoming.push({ pred: hitExitBlock.id, value: hitReg });
            }
            ctx.currentBlock = missBlock;
          }
          if (isLiveOpenBlock(ctx.currentBlock)) {
            const outerReg = resolveOuterIdent(ctx, node.name, loc);
            if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) hooks.emitTryThrowCheck(ctx, loc);
            const outerExitBlock = ctx.currentBlock;
            if (isLiveOpenBlock(outerExitBlock)) {
              emit(ctx.module, outerExitBlock, { op: OP.JUMP, target: mergeBlock.id }, loc);
              addEdge(outerExitBlock, mergeBlock);
              phiIncoming.push({ pred: outerExitBlock.id, value: outerReg });
            }
          }
          ctx.currentBlock = mergeBlock;
          if (phiIncoming.length === 1) {
            results.push(phiIncoming[0].value);
          } else if (phiIncoming.length > 1) {
            const dest = newRegister(ctx.module);
            emit(ctx.module, mergeBlock, { op: OP.PHI, dest, incoming: phiIncoming }, loc);
            results.push(dest);
          } else {
            mergeBlock._dead = true;
            const dest = newRegister(ctx.module);
            emit(ctx.module, mergeBlock, { op: OP.CONST, dest, value: undefined }, loc);
            results.push(dest);
          }
          return;
        }
        results.push(resolveOuterIdent(ctx, node.name, loc));
        return;
      }
      case 'Super': {
        const superReg = hooks.resolveSuperClassReg(ctx, loc);
        if (superReg != null) {
          results.push(superReg);
          return;
        }
        results.push(hooks.emitThisExpr(ctx, loc));
        return;
      }
      case 'ThisExpression': {
        results.push(hooks.emitThisExpr(ctx, loc));
        return;
      }
      case 'MetaProperty': {
        if (node.meta && node.meta.name === 'new' && node.property && node.property.name === 'target') {
          results.push(hooks.emitNewTargetExpr(ctx, loc));
          return;
        }
        if (node.meta && node.meta.name === 'import' && node.property && node.property.name === 'meta') {
          const dest = newRegister(ctx.module);
          emit(ctx.module, ctx.currentBlock, {
            op: OP.GET_GLOBAL, dest, name: '<import.meta>', isImportMeta: true, moduleFile: ctx.filename || '',
          }, loc);
          results.push(dest);
          return;
        }
        const dest = lowerUnimplementedExpr(ctx, node, loc);
        results.push(dest);
        return;
      }
      case 'PrivateIdentifier': {
        const dest = newRegister(ctx.module);
        emit(ctx.module, ctx.currentBlock, {
          op: OP.CONST, dest, value: hooks.resolvePropTarget(ctx, node.name).propName,
        }, loc);
        results.push(dest);
        return;
      }
      case 'AwaitExpression': {
        tasks.push({ kind: 'emit_await', loc });
        tasks.push({ kind: 'visit', node: node.argument });
        return;
      }
      case 'BinaryExpression': {
        const isPrivateIn = node.operator === 'in' && node.left && node.left.type === 'PrivateIdentifier';
        tasks.push({ kind: 'emit_binop', operator: node.operator, isPrivateIn, isWithCheck: !!node._isWithCheck, loc });
        tasks.push({ kind: 'visit', node: node.right });
        tasks.push({ kind: 'visit', node: node.left });
        return;
      }
      case 'LogicalExpression': {
        // Short-circuit CFG lowering for `&&`, `||`, `??` (iterative).
        const logicCtx = { operator: node.operator };
        tasks.push({ kind: 'logic_merge', logicCtx, loc });
        tasks.push({ kind: 'visit', node: node.right });
        tasks.push({ kind: 'logic_after_left', logicCtx, loc });
        tasks.push({ kind: 'visit', node: node.left });
        return;
      }
      case 'UnaryExpression': {
        if (node.operator === 'delete') {
          if (node.argument && (node.argument.type === 'MemberExpression' || node.argument.type === 'CallExpression')) {
            const optChain = unwindOptionalChain(node.argument);
            if (optChain) {
              enqueueOptionalChain(ctx, optChain, tasks, loc, { isDelete: true });
              return;
            }
          }
          if (node.argument && node.argument.type === 'MemberExpression') {
            if (node.argument.computed) {
              tasks.push({ kind: 'emit_delete_index', loc });
              tasks.push({ kind: 'visit', node: node.argument.property });
              tasks.push({ kind: 'visit', node: node.argument.object });
            } else {
              tasks.push({ kind: 'emit_delete_prop', propName: node.argument.property.name, loc });
              tasks.push({ kind: 'visit', node: node.argument.object });
            }
            return;
          }
          if (node.argument && node.argument.type === 'Identifier') {
            const withObjRegs = activeWithObjects(ctx, node.argument.name, loc);
            if (withObjRegs.length > 0) {
              const name = node.argument.name;
              const ownB = lookupBinding(ctx.scope, name);
              const isDeclared = !!(ownB && !ownB.implicitGlobal) ||
                findBindingOrigin(ctx, name) !== GLOBAL_ORIGIN;
              const mergeBlock = createBlock(ctx.module);
              ctx.blocks.set(mergeBlock.id, mergeBlock);
              const resIncoming = [];
              for (const objReg of withObjRegs) {
                let checkBlock = ctx.currentBlock;
                if (!isLiveOpenBlock(checkBlock)) break;
                const keyReg = newRegister(ctx.module);
                emit(ctx.module, checkBlock, { op: OP.CONST, dest: keyReg, value: name }, loc);
                const hasReg = newRegister(ctx.module);
                emit(ctx.module, checkBlock, {
                  op: OP.BIN_OP, dest: hasReg, operator: 'in', left: keyReg, right: objReg, isWithCheck: true,
                }, loc);
                if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) hooks.emitTryThrowCheck(ctx, loc);
                checkBlock = ctx.currentBlock;
                if (!isLiveOpenBlock(checkBlock)) break;
                const hitBlock = createBlock(ctx.module);
                const missBlock = createBlock(ctx.module);
                ctx.blocks.set(hitBlock.id, hitBlock);
                ctx.blocks.set(missBlock.id, missBlock);
                emit(ctx.module, checkBlock, {
                  op: OP.BRANCH, cond: hasReg, trueTarget: hitBlock.id, falseTarget: missBlock.id,
                }, loc);
                addEdge(checkBlock, hitBlock);
                addEdge(checkBlock, missBlock);
                ctx.currentBlock = hitBlock;
                const hitResReg = newRegister(ctx.module);
                emit(ctx.module, hitBlock, {
                  op: OP.DELETE_PROP, dest: hitResReg, object: objReg, propName: name,
                }, loc);
                if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) hooks.emitTryThrowCheck(ctx, loc);
                const hitExitBlock = ctx.currentBlock;
                if (isLiveOpenBlock(hitExitBlock)) {
                  emit(ctx.module, hitExitBlock, { op: OP.JUMP, target: mergeBlock.id }, loc);
                  addEdge(hitExitBlock, mergeBlock);
                  resIncoming.push({ pred: hitExitBlock.id, value: hitResReg });
                }
                ctx.currentBlock = missBlock;
              }
              if (isLiveOpenBlock(ctx.currentBlock)) {
                const missExit = ctx.currentBlock;
                const missResReg = newRegister(ctx.module);
                emit(ctx.module, missExit, { op: OP.CONST, dest: missResReg, value: !isDeclared }, loc);
                emit(ctx.module, missExit, { op: OP.JUMP, target: mergeBlock.id }, loc);
                addEdge(missExit, mergeBlock);
                resIncoming.push({ pred: missExit.id, value: missResReg });
              }
              ctx.currentBlock = mergeBlock;
              if (resIncoming.length === 1) {
                results.push(resIncoming[0].value);
              } else if (resIncoming.length > 1) {
                const dest = newRegister(ctx.module);
                emit(ctx.module, mergeBlock, { op: OP.PHI, dest, incoming: resIncoming }, loc);
                results.push(dest);
              } else {
                mergeBlock._dead = true;
                const dest = newRegister(ctx.module);
                emit(ctx.module, mergeBlock, { op: OP.CONST, dest, value: true }, loc);
                results.push(dest);
              }
              return;
            }
          }
          if (node.argument && node.argument.type !== 'Identifier') {
            tasks.push({ kind: 'emit_delete_discard', loc });
            tasks.push({ kind: 'visit', node: node.argument });
            return;
          }
          tasks.push({ kind: 'emit_const', value: true, loc });
          return;
        }
        tasks.push({ kind: 'emit_unop', operator: node.operator, loc });
        tasks.push({ kind: 'visit', node: node.argument });
        return;
      }
      case 'UpdateExpression': {
        const op = node.operator === '++' ? '+' : '-';
        if (node.argument.type === 'Identifier') {
          tasks.push({ kind: 'emit_update_ident',
            name: node.argument.name, op, prefix: node.prefix, loc });
          tasks.push({ kind: 'visit', node: node.argument });
          return;
        }
        if (node.argument.type === 'MemberExpression') {
          const baseNode = assignTargetBase(node.argument);
          if (node.argument.computed) {
            tasks.push({
              kind: 'emit_update_member_index',
              op, prefix: node.prefix, loc,
            });
            tasks.push({ kind: 'visit', node: node.argument.property });
            tasks.push({ kind: 'visit', node: baseNode });
          } else {
            tasks.push({
              kind: 'emit_update_member_prop',
              propName: node.argument.property.name,
              op, prefix: node.prefix, loc,
            });
            tasks.push({ kind: 'visit', node: baseNode });
          }
          return;
        }
        tasks.push({ kind: 'emit_unimplemented_expr',
          details: 'UpdateExpression on unrecognised target', loc });
        return;
      }
      case 'YieldExpression': {
        if (node.argument) {
          tasks.push({ kind: 'emit_yield', delegate: !!node.delegate, loc });
          tasks.push({ kind: 'visit', node: node.argument });
        } else {
          tasks.push({ kind: 'emit_yield', delegate: false, loc });
          tasks.push({ kind: 'emit_const', value: undefined, loc });
        }
        return;
      }
      case 'SequenceExpression': {
        const exprs = node.expressions || [];
        if (exprs.length === 0) {
          tasks.push({ kind: 'emit_unimplemented_expr',
            details: 'empty SequenceExpression', loc });
          return;
        }
        tasks.push({ kind: 'emit_sequence', count: exprs.length, loc });
        for (let i = exprs.length - 1; i >= 0; i--) {
          tasks.push({ kind: 'visit', node: exprs[i] });
        }
        return;
      }
      case 'MemberExpression': {
        const optChain = unwindOptionalChain(node);
        if (optChain) {
          enqueueOptionalChain(ctx, optChain, tasks, loc);
          return;
        }
        if (node.object && node.object.type === 'Super' && node.property) {
          const sup = hooks.resolveSuperTarget(ctx, loc);
          const thisReg = hooks.emitThisExpr(ctx, loc);
          if (sup != null) {
            if (!node.computed) {
              const dest = newRegister(ctx.module);
              const gp = {
                op: OP.GET_PROP,
                dest,
                object: sup.reg,
                propName: node.property.name,
                superProp: true,
                superFallbackThis: thisReg,
              };
              if (sup.isProtoObj) gp.superIsProtoObj = true;
              emit(ctx.module, ctx.currentBlock, gp, loc);
              results.push(dest);
              return;
            }
            tasks.push({
              kind: 'emit_member_index',
              superProp: true,
              superFallbackThis: thisReg,
              superIsProtoObj: sup.isProtoObj,
              loc,
            });
            results.push(sup.reg);
            tasks.push({ kind: 'visit', node: node.property });
            return;
          }
        }
        if (node.computed) {
          tasks.push({ kind: 'emit_member_index', loc });
          tasks.push({ kind: 'visit', node: node.property });
          tasks.push({ kind: 'visit', node: node.object });
        } else {
          tasks.push({ kind: 'emit_member_prop', propName: node.property.name, loc });
          tasks.push({ kind: 'visit', node: node.object });
        }
        return;
      }
      case 'AssignmentExpression': {
        // ECMAScript evaluation order for `lhs op= rhs`:
        //   1. evaluate the lhs REFERENCE (base object, then key);
        //   2. compound / logical only: GetValue(lhs);
        //   3. evaluate rhs — for `&&=` `||=` `??=` only when the old
        //      value does not already decide the result;
        //   4. combine, then PutValue(lhs).
        // The tasks below are pushed in reverse of that order.
        const op = node.operator === '=' ? null : node.operator.slice(0, -1);
        const isLogical = op === '&&' || op === '||' || op === '??';
        const logicCtx = isLogical ? { operator: op } : null;
        const pushRhs = () => {
          if (isLogical) {
            // The store sits inside the rhs arm, so a short-circuited
            // assignment neither evaluates rhs nor writes the target.
            tasks.push({ kind: 'visit', node: node.right });
            tasks.push({ kind: 'logic_after_left', logicCtx, loc });
          } else {
            if (op) tasks.push({ kind: 'emit_binop', operator: op, loc });
            tasks.push({ kind: 'visit', node: node.right });
          }
        };
        if (node.left.type === 'Identifier') {
          if (isLogical) tasks.push({ kind: 'logic_merge', logicCtx, loc });
          tasks.push({ kind: 'emit_assign', name: node.left.name, loc });
          pushRhs();
          if (op) tasks.push({ kind: 'visit', node: node.left });
          return;
        }
        if (node.left.type === 'MemberExpression') {
          const baseNode = assignTargetBase(node.left);
          const isDefineField = !!node.isDefineField;
          if (isLogical) tasks.push({ kind: 'logic_merge', logicCtx, loc });
          if (node.left.computed) {
            tasks.push({ kind: 'emit_set_index', isDefineField, loc });
            pushRhs();
            if (op) tasks.push({ kind: 'emit_ref_get_index', loc });
            tasks.push({ kind: 'visit', node: node.left.property });
            tasks.push({ kind: 'visit', node: baseNode });
          } else {
            const propName = node.left.property.name;
            tasks.push({ kind: 'emit_set_prop', propName, isDefineField, loc });
            pushRhs();
            if (op) tasks.push({ kind: 'emit_ref_get_prop', propName, loc });
            tasks.push({ kind: 'visit', node: baseNode });
          }
          return;
        }
        if (node.left.type === 'ObjectPattern' || node.left.type === 'ArrayPattern' ||
            node.left.type === 'ObjectExpression' || node.left.type === 'ArrayExpression') {
          const pattern = exprToPattern(node.left);
          tasks.push({
            kind: 'emit_destructure_assign',
            target: pattern,
            loc,
          });
          tasks.push({ kind: 'visit', node: node.right });
          return;
        }
        const dest = lowerUnimplementedExpr(ctx, node, loc);
        results.push(dest);
        return;
      }
      case 'TaggedTemplateExpression':
      case 'CallExpression': {
        const isTagged = node.type === 'TaggedTemplateExpression';
        if (!isTagged) {
          const optChain = unwindOptionalChain(node);
          if (optChain) {
            enqueueOptionalChain(ctx, optChain, tasks, loc);
            return;
          }
        }
        const calleeNode = isTagged ? node.tag : node.callee;
        const spreadAt = [];
        const argTasks = [];
        if (isTagged) {
          const tpl = node.quasi;
          const quasis = (tpl && tpl.quasis) || [];
          const exprs = (tpl && tpl.expressions) || [];
          argTasks.push({
            kind: 'emit_tagged_strings',
            quasis,
            loc: locFromNode(tpl || node, ctx.filename),
          });
          for (let i = 0; i < exprs.length; i++) {
            argTasks.push({ kind: 'visit', node: exprs[i] });
          }
        } else {
          for (let i = 0; i < node.arguments.length; i++) {
            const arg = node.arguments[i];
            if (arg && arg.type === 'SpreadElement') {
              spreadAt.push(i);
              argTasks.push({ kind: 'visit', node: arg.argument });
            } else {
              argTasks.push({ kind: 'visit', node: arg });
            }
          }
        }
        const nArgs = argTasks.length;
        const pushArgTasks = () => {
          for (let i = nArgs - 1; i >= 0; i--) {
            tasks.push(argTasks[i]);
          }
        };
        // `super(args)` inside a subclass constructor: invoke parent's
        // `meta.ctor` with `this` and the exact `super` arguments.
        if (calleeNode.type === 'Super') {
          const superReg = hooks.resolveSuperClassReg(ctx, loc);
          const thisReg = hooks.emitThisExpr(ctx, loc);
          if (superReg != null) {
            const ctorReg = newRegister(ctx.module);
            emit(ctx.module, ctx.currentBlock, {
              op: OP.GET_PROP, dest: ctorReg, object: superReg, propName: 'ctor', propKind: 'meta',
            }, loc);
            results.push(ctorReg);
            results.push(thisReg);
            tasks.push({
              kind: 'emit_call', nArgs, hasThis: true, loc,
              methodName: null, calleeName: null, spreadAt, isSuperCtorCall: true,
            });
            pushArgTasks();
            return;
          }
        }
        // `super.method(args)` / `super[expr](args)` (both class and object-literal methods):
        if (calleeNode.type === 'MemberExpression' &&
            calleeNode.object && calleeNode.object.type === 'Super' &&
            calleeNode.property) {
          const sup = hooks.resolveSuperTarget(ctx, loc);
          const thisReg = hooks.emitThisExpr(ctx, loc);
          if (sup != null) {
            if (!calleeNode.computed) {
              const propName = calleeNode.property.name;
              const methodReg = newRegister(ctx.module);
              const gp = {
                op: OP.GET_PROP,
                dest: methodReg,
                object: sup.reg,
                propName,
                superProp: true,
                superFallbackThis: thisReg,
              };
              if (sup.isProtoObj) gp.superIsProtoObj = true;
              emit(ctx.module, ctx.currentBlock, gp, loc);
              results.push(methodReg);
              results.push(thisReg);
              tasks.push({
                kind: 'emit_call', nArgs, hasThis: true, loc,
                methodName: propName, spreadAt,
              });
              pushArgTasks();
              return;
            }
            tasks.push({
              kind: 'emit_call', nArgs, hasThis: true, loc,
              methodName: null, spreadAt,
            });
            pushArgTasks();
            tasks.push({
              kind: 'emit_super_call_index',
              superReg: sup.reg,
              thisReg,
              superIsProtoObj: sup.isProtoObj,
              loc,
            });
            tasks.push({ kind: 'visit', node: calleeNode.property });
            return;
          }
        }
        const hasMemberCallee = calleeNode.type === 'MemberExpression';
        if (hasMemberCallee) {
          const methodName = !calleeNode.computed && calleeNode.property
            ? calleeNode.property.name
            : null;
          const calleeOptChain = unwindOptionalChain(calleeNode);
          tasks.push({
            kind: 'emit_call', nArgs, hasThis: true, loc,
            methodName, spreadAt,
          });
          pushArgTasks();
          if (calleeOptChain) {
            enqueueOptionalChain(
              ctx,
              calleeOptChain,
              tasks,
              locFromNode(calleeNode, ctx.filename),
              { trackThis: true },
            );
            return;
          }
          if (calleeNode.computed) {
            tasks.push({ kind: 'emit_call_member_index', loc });
            tasks.push({ kind: 'visit', node: calleeNode.property });
          } else {
            tasks.push({
              kind: 'emit_call_member_prop',
              propName: calleeNode.property.name,
              loc,
            });
          }
          tasks.push({ kind: 'visit', node: calleeNode.object });
        } else {
          const calleeName = calleeNode.type === 'Identifier'
            ? calleeNode.name
            : null;
          if (calleeName === 'eval') {
            if (ctx.fn) ctx.fn.hasDirectEval = true;
            if (ctx._funcStack) {
              for (let fi = 0; fi < ctx._funcStack.length; fi++) {
                const ef = ctx._funcStack[fi] && ctx._funcStack[fi].fn;
                if (ef) ef.hasDirectEval = true;
              }
            }
          }
          if (calleeName != null) {
            const withEntries = activeWithEntries(ctx, calleeName, loc);
            if (withEntries.length > 0) {
              const calleeLoc = locFromNode(calleeNode, ctx.filename);
              const entryScope = snapshotScope(ctx.scope);
              const mergeBlock = createBlock(ctx.module);
              ctx.blocks.set(mergeBlock.id, mergeBlock);
              const preds = [];
              const calleeIncoming = [];
              const fromWithIncoming = [];
              const withThisIncoming = [];
              for (let wi = 0; wi < withEntries.length; wi++) {
                const entry = withEntries[wi];
                let checkBlock = ctx.currentBlock;
                if (!isLiveOpenBlock(checkBlock)) break;
                const keyReg = newRegister(ctx.module);
                emit(ctx.module, checkBlock, { op: OP.CONST, dest: keyReg, value: calleeName }, calleeLoc);
                const hasReg = newRegister(ctx.module);
                emit(ctx.module, checkBlock, {
                  op: OP.BIN_OP, dest: hasReg, operator: 'in', left: keyReg, right: entry.objReg, isWithCheck: true,
                }, calleeLoc);
                if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) hooks.emitTryThrowCheck(ctx, calleeLoc);
                checkBlock = ctx.currentBlock;
                if (!isLiveOpenBlock(checkBlock)) break;
                const hitBlock = createBlock(ctx.module);
                const missBlock = createBlock(ctx.module);
                ctx.blocks.set(hitBlock.id, hitBlock);
                ctx.blocks.set(missBlock.id, missBlock);
                emit(ctx.module, checkBlock, {
                  op: OP.BRANCH, cond: hasReg, trueTarget: hitBlock.id, falseTarget: missBlock.id,
                }, calleeLoc);
                addEdge(checkBlock, hitBlock);
                addEdge(checkBlock, missBlock);
                ctx.currentBlock = hitBlock;
                const hitCalleeReg = newRegister(ctx.module);
                emit(ctx.module, hitBlock, {
                  op: OP.GET_PROP, dest: hitCalleeReg, object: entry.objReg, propName: calleeName,
                }, calleeLoc);
                if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) hooks.emitTryThrowCheck(ctx, calleeLoc);
                let hitThisReg = entry.objReg;
                if (entry.pairReg != null && isLiveOpenBlock(ctx.currentBlock)) {
                  const ownerFnReg = lowerExpression(ctx, hooks.withOwnerFnAst());
                  const ownerKeyReg = newRegister(ctx.module);
                  emit(ctx.module, ctx.currentBlock, { op: OP.CONST, dest: ownerKeyReg, value: calleeName }, calleeLoc);
                  hitThisReg = newRegister(ctx.module);
                  const ownerCall = {
                    op: OP.CALL,
                    dest: hitThisReg,
                    callee: ownerFnReg,
                    args: [entry.pairReg, ownerKeyReg],
                    thisArg: null,
                    methodName: null,
                    calleeName: null,
                    spreadAt: null,
                  };
                  emit(ctx.module, ctx.currentBlock, ownerCall, calleeLoc);
                  recordCallInstr(ctx, ownerCall);
                  hooks.emitTryThrowCheck(ctx, calleeLoc);
                }
                if (isLiveOpenBlock(ctx.currentBlock)) {
                  const hitExit = ctx.currentBlock;
                  const hitScope = snapshotScope(ctx.scope);
                  const trueReg = newRegister(ctx.module);
                  emit(ctx.module, hitExit, { op: OP.CONST, dest: trueReg, value: true }, calleeLoc);
                  emit(ctx.module, hitExit, { op: OP.JUMP, target: mergeBlock.id }, calleeLoc);
                  addEdge(hitExit, mergeBlock);
                  preds.push({ block: hitExit, scope: hitScope });
                  calleeIncoming.push({ pred: hitExit.id, value: hitCalleeReg });
                  fromWithIncoming.push({ pred: hitExit.id, value: trueReg });
                  withThisIncoming.push({ pred: hitExit.id, value: hitThisReg });
                }
                ctx.currentBlock = missBlock;
                restoreScope(ctx.scope, entryScope);
              }
              if (isLiveOpenBlock(ctx.currentBlock)) {
                const outerReg = resolveOuterIdent(ctx, calleeName, calleeLoc);
                if (ctx.currentBlock && ctx.currentBlock._hasMayThrow) hooks.emitTryThrowCheck(ctx, calleeLoc);
                if (isLiveOpenBlock(ctx.currentBlock)) {
                  const missExit = ctx.currentBlock;
                  const missScope = snapshotScope(ctx.scope);
                  const falseReg = newRegister(ctx.module);
                  emit(ctx.module, missExit, { op: OP.CONST, dest: falseReg, value: false }, calleeLoc);
                  const undefThisReg = newRegister(ctx.module);
                  emit(ctx.module, missExit, { op: OP.CONST, dest: undefThisReg, value: undefined }, calleeLoc);
                  emit(ctx.module, missExit, { op: OP.JUMP, target: mergeBlock.id }, calleeLoc);
                  addEdge(missExit, mergeBlock);
                  preds.push({ block: missExit, scope: missScope });
                  calleeIncoming.push({ pred: missExit.id, value: outerReg });
                  fromWithIncoming.push({ pred: missExit.id, value: falseReg });
                  withThisIncoming.push({ pred: missExit.id, value: undefThisReg });
                }
              }
              ctx.currentBlock = mergeBlock;
              restoreScope(ctx.scope, entryScope);
              if (preds.length > 0) {
                emitScopePhis(ctx, mergeBlock, preds, calleeLoc);
                const mergeVal = (incoming) => {
                  if (incoming.length === 1) return incoming[0].value;
                  const r = newRegister(ctx.module);
                  emit(ctx.module, mergeBlock, { op: OP.PHI, dest: r, incoming }, calleeLoc);
                  return r;
                };
                results.push(mergeVal(calleeIncoming));
                results.push(mergeVal(fromWithIncoming));
                results.push(mergeVal(withThisIncoming));
              } else {
                mergeBlock._dead = true;
                const u = newRegister(ctx.module);
                emit(ctx.module, mergeBlock, { op: OP.CONST, dest: u, value: undefined }, calleeLoc);
                results.push(u);
                results.push(u);
                results.push(u);
              }
              tasks.push({
                kind: 'emit_with_call', nArgs, loc,
                calleeName, spreadAt,
              });
              pushArgTasks();
              return;
            }
          }
          tasks.push({
            kind: 'emit_call', nArgs, hasThis: false, loc,
            calleeName, spreadAt,
          });
          pushArgTasks();
          tasks.push({ kind: 'visit', node: calleeNode });
        }
        return;
      }
      case 'NewExpression': {
        const nArgs = node.arguments.length;
        let calleeName = null;
        if (node.callee.type === 'Identifier') {
          calleeName = node.callee.name;
        } else if (node.callee.type === 'MemberExpression' &&
                   node.callee.property && node.callee.property.type === 'Identifier') {
          calleeName = node.callee.property.name;
        }
        const spreadAt = [];
        for (let i = 0; i < nArgs; i++) {
          if (node.arguments[i] && node.arguments[i].type === 'SpreadElement') {
            spreadAt.push(i);
          }
        }
        tasks.push({ kind: 'emit_new', nArgs, loc, calleeName, spreadAt });
        for (let i = nArgs - 1; i >= 0; i--) {
          const arg = node.arguments[i];
          tasks.push({
            kind: 'visit',
            node: (arg && arg.type === 'SpreadElement') ? arg.argument : arg,
          });
        }
        tasks.push({ kind: 'visit', node: node.callee });
        return;
      }
      case 'ClassExpression': {
        // Iterative: evaluate optional superClass on the task stack first,
        // then build the class object in `emit_class_expr`.
        if (node.superClass) {
          tasks.push({ kind: 'emit_class_expr', node, hasSuper: true, loc });
          tasks.push({ kind: 'visit', node: node.superClass });
        } else {
          tasks.push({ kind: 'emit_class_expr', node, hasSuper: false, loc });
        }
        return;
      }
      case 'FunctionExpression':
      case 'ArrowFunctionExpression': {
        const fnOpts = isObjectMethod
          ? (homeObjectBindingName ? { isObjectMethod: true, homeObjectBindingName } : { isObjectMethod: true })
          : null;
        const dest = hooks.lowerFunctionExprNode(ctx, node, loc, fnOpts);
        results.push(dest);
        return;
      }
      case 'ConditionalExpression': {
        // Iterative lowering via cond_after_test / cond_after_then / cond_merge.
        const condCtx = {};
        tasks.push({ kind: 'cond_merge', condCtx, loc });
        tasks.push({ kind: 'visit', node: node.alternate });
        tasks.push({ kind: 'cond_after_then', condCtx, loc });
        tasks.push({ kind: 'visit', node: node.consequent });
        tasks.push({ kind: 'cond_after_test', condCtx, loc });
        tasks.push({ kind: 'visit', node: node.test });
        return;
      }
      case 'TemplateLiteral': {
        const quasis = node.quasis || [];
        const exprs = node.expressions || [];
        if (quasis.length === 0) {
          tasks.push({ kind: 'emit_const', value: '', loc });
          return;
        }
        tasks.push({
          kind: 'emit_template',
          quasiValues: quasis.map(q => q.value.cooked || ''),
          nExprs: exprs.length,
          loc,
        });
        for (let i = exprs.length - 1; i >= 0; i--) {
          tasks.push({ kind: 'visit', node: exprs[i] });
        }
        return;
      }
      case 'ArrayExpression': {
        const elements = node.elements || [];
        const kinds = [];
        const visitNodes = [];
        for (const e of elements) {
          if (e == null) {
            kinds.push('hole');
          } else if (e.type === 'SpreadElement') {
            kinds.push('spread');
            visitNodes.push(e.argument);
          } else {
            kinds.push('elem');
            visitNodes.push(e);
          }
        }
        tasks.push({ kind: 'emit_array_alloc', kinds, loc });
        for (let i = visitNodes.length - 1; i >= 0; i--) {
          tasks.push({ kind: 'visit', node: visitNodes[i] });
        }
        return;
      }
      case 'ObjectExpression': {
        const properties = node.properties || [];
        let needsHomeObj = false;
        for (const p of properties) {
          if (p.type === 'SpreadElement') continue;
          const isObjFn = !!((p.kind === 'get' || p.kind === 'set' || p.method) &&
            p.value && p.value.type === 'FunctionExpression');
          if (isObjFn && methodUsesSuper(p.value)) { needsHomeObj = true; break; }
        }
        let homeBoxReg = null;
        let homeObjName = null;
        if (needsHomeObj) {
          homeBoxReg = emitAllocBox(ctx, emitUndefinedConst(ctx, loc), loc);
          homeObjName = '<home_obj_' + (ctx._nextSuperId++) + '>';
          defineLexical(ctx.scope, homeObjName, homeBoxReg, BIND.LET, true);
        }
        const kinds = [];
        const staticKeys = [];
        const visitSpecs = [];
        for (const p of properties) {
          if (p.type === 'SpreadElement') {
            kinds.push('spread');
            staticKeys.push(null);
            visitSpecs.push({ node: p.argument, isObjectMethod: false });
            continue;
          }
          if (p.kind === 'get' || p.kind === 'set') {
            const isObjFn = !!(p.value && p.value.type === 'FunctionExpression');
            if (p.computed) {
              kinds.push('computed_' + p.kind);
              staticKeys.push(null);
              visitSpecs.push({ node: p.key, isObjectMethod: false });
              visitSpecs.push({ node: p.value, isObjectMethod: isObjFn });
              continue;
            }
            kinds.push(p.kind);
            const base = p.key.type === 'Identifier' ? p.key.name
              : p.key.type === 'Literal' ? String(p.key.value) : null;
            staticKeys.push(base);
            visitSpecs.push({ node: p.value, isObjectMethod: isObjFn });
            continue;
          }
          const isObjMethod = !!(p.method && p.value && p.value.type === 'FunctionExpression');
          if (p.computed) {
            kinds.push('computed');
            staticKeys.push(null);
            visitSpecs.push({ node: p.key, isObjectMethod: false });
            visitSpecs.push({ node: p.value, isObjectMethod: isObjMethod });
            continue;
          }
          kinds.push((p.shorthand || p.method) ? 'shorthand' : 'prop');
          const key = p.key.type === 'Identifier' ? p.key.name
            : p.key.type === 'Literal' ? String(p.key.value) : null;
          staticKeys.push(key);
          visitSpecs.push({ node: p.value, isObjectMethod: isObjMethod });
        }
        tasks.push({ kind: 'emit_object_alloc', kinds, staticKeys, homeBoxReg, loc });
        for (let i = visitSpecs.length - 1; i >= 0; i--) {
          tasks.push({
            kind: 'visit',
            node: visitSpecs[i].node,
            isObjectMethod: visitSpecs[i].isObjectMethod,
            homeObjectBindingName: visitSpecs[i].isObjectMethod ? homeObjName : null,
          });
        }
        return;
      }
      default: {
        const dest = lowerUnimplementedExpr(ctx, node, loc);
        results.push(dest);
        return;
      }
    }
  }

  return {
    exprToPattern,
    destructureTargetIter,
    emitDefaultInitializer,
    assignDestructuringTarget,
    bindDestructuringTarget,
    assignTargetBase,
    unwindOptionalChain,
    enqueueOptionalChain,
    emitUpdateNumeric,
    lowerExpression,
    lowerExpressionIter,
    visitNode,
  };
}

module.exports = {
  exprToPattern,
  createExpr,
};
