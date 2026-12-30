// transfer/sinks.js — Thin orchestrator wiring the strictly-acyclic sink,
// symbol/DOM-state, call-site, and DOM-observation leaves under ./sinks/.
//
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const { createSymbolsAndDom } = require('./sinks/symbols-and-dom.js');
const { createCallSites } = require('./sinks/call-sites.js');
const { createDomObservations } = require('./sinks/dom-observations.js');
const { createTaintFlows } = require('./sinks/taint-flows.js');

function createSinks(deps) {
  const {
    EPHEMERAL_SOURCE_LABELS,
    DOM_CELL_PREFIX,
    recordSymbol,
    allocSourceSym,
    allocChildSym,
    recordSymChild,
    parentScopeFromSym,
    recordSourceDelivery,
    sourceDeliveryForLabel,
    resolveTagFromType,
    instrLoc,
    domCellKey,
    domStateField,
    domCellRead,
    readTypeToSort,
    sourceLabelToReason,
    extractValueFormula,
  } = createSymbolsAndDom(deps);

  const {
    resolveCallDescriptor,
    snapshotCallArg,
    recordCallSite,
  } = createCallSites(deps);

  const {
    DOM_ROOT_TYPES,
    recordDomMutation,
    recordDomMutationForWrite,
    isDomMutationType,
    recordStringLiteralArgs,
    recordStringLiteralSetProp,
    maybeRecordInnerHtmlAssignment,
  } = createDomObservations(deps);

  const {
    attributeTaintSources,
    emitTaintFlow,
    replayCachedTaintFlows,
    flushDetachedAnchorFlows,
    flushDetachedAnchorSubtree,
    flushEscapedDetachedAnchors,
    maybeEmitSinkFlowForWrite,
    maybeEmitDynamicDomWriteSink,
    maybeEmitSinkFlowForCall,
  } = createTaintFlows(deps, {
    extractValueFormula,
    resolveCallDescriptor,
    resolveTagFromType,
    sourceDeliveryForLabel,
  });

  return {
    EPHEMERAL_SOURCE_LABELS,
    DOM_CELL_PREFIX,
    DOM_ROOT_TYPES,
    recordSymbol,
    allocSourceSym,
    allocChildSym,
    recordSymChild,
    parentScopeFromSym,
    recordSourceDelivery,
    resolveTagFromType,
    instrLoc,
    domCellKey,
    domStateField,
    domCellRead,
    readTypeToSort,
    sourceLabelToReason,
    extractValueFormula,
    attributeTaintSources,
    emitTaintFlow,
    replayCachedTaintFlows,
    flushDetachedAnchorFlows,
    flushDetachedAnchorSubtree,
    flushEscapedDetachedAnchors,
    maybeEmitSinkFlowForWrite,
    maybeEmitDynamicDomWriteSink,
    maybeEmitSinkFlowForCall,
    resolveCallDescriptor,
    snapshotCallArg,
    recordCallSite,
    recordDomMutation,
    recordDomMutationForWrite,
    isDomMutationType,
    recordStringLiteralArgs,
    recordStringLiteralSetProp,
    maybeRecordInnerHtmlAssignment,
  };
}

module.exports = { createSinks };
