// Responsive UI shell controller for /analyzer/.
// Manages desktop sidebar collapse, draggable dock splitter, mobile pane
// navigation, slide-over Demos & Options drawer, and live badge mirroring.
(function () {
  'use strict';

  var MOBILE_QUERY = '(max-width: 959px)';
  var COMPACT_EDITOR_QUERY = '(max-width: 819px)';
  var DEFAULT_DOCK_HEIGHT = 270;
  var MIN_DOCK_HEIGHT = 140;
  var STORAGE_DOCK_KEY = 'san_analyzer_dock_height';
  var STORAGE_SIDEBAR_KEY = 'san_analyzer_sidebar_collapsed';

  var mobileMq = window.matchMedia(MOBILE_QUERY);
  var compactMq = window.matchMedia(COMPACT_EDITOR_QUERY);

  var layoutHandlers = [];
  var compactHandlers = [];
  var layoutRaf = 0;
  var savedDockHeight = readSavedNumber(STORAGE_DOCK_KEY, DEFAULT_DOCK_HEIGHT);

  function readSavedNumber(key, fallback) {
    try {
      var raw = window.localStorage.getItem(key);
      if (raw != null && raw !== '') {
        var n = parseInt(raw, 10);
        if (isFinite(n) && n >= MIN_DOCK_HEIGHT) return n;
      }
    } catch (e) { /* storage disabled */ }
    return fallback;
  }

  function writeStorage(key, value) {
    try {
      window.localStorage.setItem(key, String(value));
    } catch (e) { /* storage disabled */ }
  }

  function runLayoutHandlers() {
    for (var i = 0; i < layoutHandlers.length; i++) {
      try {
        layoutHandlers[i]();
      } catch (e) { /* ignore transient layout errors */ }
    }
  }

  function scheduleLayout(immediate) {
    if (immediate) runLayoutHandlers();
    if (layoutRaf) return;
    layoutRaf = window.requestAnimationFrame(function () {
      layoutRaf = 0;
      runLayoutHandlers();
    });
  }

  function notifyCompactHandlers() {
    var compact = compactMq.matches;
    for (var i = 0; i < compactHandlers.length; i++) {
      try {
        compactHandlers[i](compact);
      } catch (e) { /* ignore */ }
    }
  }

  function addMediaListener(mq, fn) {
    if (typeof mq.addEventListener === 'function') {
      mq.addEventListener('change', fn);
    } else if (typeof mq.addListener === 'function') {
      mq.addListener(fn);
    }
  }

  // --- Mobile view switching (files | code | results) ------------------
  var navButtons = document.querySelectorAll('#mobileNav [data-mobile-tab]');

  function setMobileView(view) {
    if (view !== 'code' && view !== 'results' && view !== 'files') {
      view = 'code';
    }
    document.body.dataset.mobileView = view;
    for (var i = 0; i < navButtons.length; i++) {
      var btn = navButtons[i];
      var active = btn.dataset.mobileTab === view;
      btn.classList.toggle('active', active);
      btn.setAttribute('aria-selected', active ? 'true' : 'false');
    }
    if (view === 'code') {
      scheduleLayout(true);
    }
  }

  for (var ni = 0; ni < navButtons.length; ni++) {
    (function (btn) {
      btn.addEventListener('click', function () {
        setControlsOpen(false);
        setMobileView(btn.dataset.mobileTab);
      });
    })(navButtons[ni]);
  }

  // --- Mobile Controls Slide-Over Drawer -------------------------------
  var controlsToggle = document.getElementById('mobileControlsToggle');
  var controlsClose = document.getElementById('mobileControlsClose');
  var controlsBackdrop = document.getElementById('controlsBackdrop');
  var controlsDrawer = document.getElementById('controlsDrawer');

  function isControlsOpen() {
    return document.body.classList.contains('controls-open');
  }

  function setControlsOpen(open) {
    var want = !!open && mobileMq.matches;
    document.body.classList.toggle('controls-open', want);
    if (controlsToggle) {
      controlsToggle.setAttribute('aria-expanded', want ? 'true' : 'false');
    }
    if (controlsBackdrop) {
      controlsBackdrop.setAttribute('aria-hidden', want ? 'false' : 'true');
    }
    if (want && controlsClose) {
      controlsClose.focus();
    }
  }

  if (controlsToggle) {
    controlsToggle.addEventListener('click', function () {
      setControlsOpen(!isControlsOpen());
    });
  }
  if (controlsClose) {
    controlsClose.addEventListener('click', function () {
      setControlsOpen(false);
      if (controlsToggle) controlsToggle.focus();
    });
  }
  if (controlsBackdrop) {
    controlsBackdrop.addEventListener('click', function () {
      setControlsOpen(false);
    });
  }

  // Auto-close the mobile drawer when the user picks a demo or triggers a workspace action.
  var demoPresetEl = document.getElementById('demoPreset');
  if (demoPresetEl) {
    demoPresetEl.addEventListener('change', function () {
      if (mobileMq.matches) {
        setControlsOpen(false);
        setMobileView('code');
      }
    });
  }
  var resetDemoEl = document.getElementById('resetDemo');
  if (resetDemoEl) {
    resetDemoEl.addEventListener('click', function () {
      if (mobileMq.matches) {
        setControlsOpen(false);
        setMobileView('code');
      }
    });
  }
  var openFolderEl = document.getElementById('openFolder');
  if (openFolderEl) {
    openFolderEl.addEventListener('click', function () {
      if (mobileMq.matches) setControlsOpen(false);
    });
  }
  var openGitHubEl = document.getElementById('openGitHub');
  if (openGitHubEl) {
    openGitHubEl.addEventListener('click', function () {
      if (mobileMq.matches) setControlsOpen(false);
    });
  }
  var beautifyAllEl = document.getElementById('beautifyAllBtn');
  if (beautifyAllEl) {
    beautifyAllEl.addEventListener('click', function () {
      if (mobileMq.matches) {
        setControlsOpen(false);
        setMobileView('code');
      }
    });
  }
  var downloadPatchEl = document.getElementById('downloadPatch');
  if (downloadPatchEl) {
    downloadPatchEl.addEventListener('click', function () {
      if (mobileMq.matches) setControlsOpen(false);
    });
  }
  var applyContextEl = document.getElementById('applyContextUrl');
  var contextUrlEl = document.getElementById('contextUrl');
  if (applyContextEl) {
    applyContextEl.addEventListener('click', function () {
      if (!mobileMq.matches) return;
      var raw = contextUrlEl ? contextUrlEl.value.trim() : '';
      if (!raw) {
        setControlsOpen(false);
        return;
      }
      try {
        var u = new URL(raw);
        if (u.protocol === 'http:' || u.protocol === 'https:') {
          setControlsOpen(false);
        }
      } catch (e) { /* keep open so validation message is visible */ }
    });
  }
  var customAcceptEl = document.getElementById('customAccept');
  if (customAcceptEl) {
    customAcceptEl.addEventListener('click', function () {
      if (mobileMq.matches) setControlsOpen(false);
    });
  }
  var analysisModeEl = document.getElementById('analysisMode');
  if (analysisModeEl) {
    analysisModeEl.addEventListener('change', function () {
      if (mobileMq.matches && analysisModeEl.value === 'custom') {
        setControlsOpen(false);
      }
    });
  }

  document.addEventListener('keydown', function (ev) {
    if (ev.key === 'Escape' && isControlsOpen()) {
      var acceptModal = document.getElementById('acceptModal');
      var ghModal = document.getElementById('githubModal');
      if ((acceptModal && acceptModal.style.display !== 'none') ||
          (ghModal && ghModal.style.display !== 'none')) return;
      ev.preventDefault();
      setControlsOpen(false);
      if (controlsToggle) controlsToggle.focus();
    }
  });

  // --- Desktop Collapsible Sidebar -------------------------------------
  var sidebarToggle = document.getElementById('sidebarToggle');

  function setSidebarCollapsed(collapsed) {
    document.body.classList.toggle('sidebar-collapsed', !!collapsed);
    if (sidebarToggle) {
      sidebarToggle.setAttribute('aria-expanded', collapsed ? 'false' : 'true');
    }
    writeStorage(STORAGE_SIDEBAR_KEY, collapsed ? '1' : '0');
    scheduleLayout(false);
  }

  if (sidebarToggle) {
    try {
      if (window.localStorage.getItem(STORAGE_SIDEBAR_KEY) === '1') {
        document.body.classList.add('sidebar-collapsed');
        sidebarToggle.setAttribute('aria-expanded', 'false');
      }
    } catch (e) { /* storage disabled */ }

    sidebarToggle.addEventListener('click', function () {
      setSidebarCollapsed(!document.body.classList.contains('sidebar-collapsed'));
    });
  }

  // --- Desktop Draggable Horizontal Dock Splitter ----------------------
  var dockEl = document.querySelector('.dock');
  var workEl = document.querySelector('.work');
  var resizerEl = document.getElementById('dockResizer');

  function maxDockHeight() {
    if (!workEl) return 520;
    var rect = workEl.getBoundingClientRect();
    return Math.max(MIN_DOCK_HEIGHT + 60, Math.floor(rect.height * 0.72));
  }

  function applyDesktopDockHeight(px, persist) {
    if (!dockEl || mobileMq.matches) return;
    var clamped = Math.max(MIN_DOCK_HEIGHT, Math.min(maxDockHeight(), Math.round(px)));
    savedDockHeight = clamped;
    dockEl.style.height = clamped + 'px';
    if (persist) writeStorage(STORAGE_DOCK_KEY, clamped);
    scheduleLayout(false);
  }

  function syncDockMode() {
    if (!dockEl) return;
    if (mobileMq.matches) {
      dockEl.style.height = '';
    } else {
      applyDesktopDockHeight(savedDockHeight, false);
    }
  }

  if (resizerEl && dockEl && workEl) {
    var dragging = false;

    resizerEl.addEventListener('pointerdown', function (ev) {
      if (mobileMq.matches) return;
      if (ev.button != null && ev.button !== 0) return;
      dragging = true;
      document.body.classList.add('resizing-dock');
      if (typeof resizerEl.setPointerCapture === 'function') {
        try { resizerEl.setPointerCapture(ev.pointerId); } catch (e) { /* ignore */ }
      }
      ev.preventDefault();
    });

    resizerEl.addEventListener('pointermove', function (ev) {
      if (!dragging) return;
      var workRect = workEl.getBoundingClientRect();
      var nextHeight = workRect.bottom - ev.clientY;
      applyDesktopDockHeight(nextHeight, false);
    });

    function finishDrag(ev) {
      if (!dragging) return;
      dragging = false;
      document.body.classList.remove('resizing-dock');
      if (ev && typeof resizerEl.releasePointerCapture === 'function') {
        try { resizerEl.releasePointerCapture(ev.pointerId); } catch (e) { /* ignore */ }
      }
      writeStorage(STORAGE_DOCK_KEY, savedDockHeight);
      scheduleLayout(true);
    }

    resizerEl.addEventListener('pointerup', finishDrag);
    resizerEl.addEventListener('pointercancel', finishDrag);

    resizerEl.addEventListener('keydown', function (ev) {
      if (mobileMq.matches) return;
      if (ev.key === 'ArrowUp') {
        ev.preventDefault();
        applyDesktopDockHeight(savedDockHeight + 24, true);
      } else if (ev.key === 'ArrowDown') {
        ev.preventDefault();
        applyDesktopDockHeight(savedDockHeight - 24, true);
      } else if (ev.key === 'Home') {
        ev.preventDefault();
        applyDesktopDockHeight(DEFAULT_DOCK_HEIGHT, true);
      }
    });
  }

  // --- Live Mobile Bottom Nav Badge Mirroring --------------------------
  var countTaintEl = document.getElementById('countTaint');
  var navResultsBadge = document.getElementById('mobileNavResultsBadge');
  var fileCountEl = document.getElementById('fileCount');
  var navFilesBadge = document.getElementById('mobileNavFilesBadge');

  function syncResultsBadge() {
    if (!countTaintEl || !navResultsBadge) return;
    var text = (countTaintEl.textContent || '0').trim();
    var num = parseInt(text, 10) || 0;
    navResultsBadge.textContent = text;
    navResultsBadge.classList.toggle('high', num > 0);
    navResultsBadge.classList.toggle('empty', num === 0);
  }

  function syncFilesBadge() {
    if (!fileCountEl || !navFilesBadge) return;
    var text = (fileCountEl.textContent || '').trim();
    navFilesBadge.textContent = text;
    navFilesBadge.classList.toggle('hidden', !text);
  }

  syncResultsBadge();
  syncFilesBadge();

  if (typeof MutationObserver === 'function') {
    if (countTaintEl) {
      new MutationObserver(syncResultsBadge).observe(countTaintEl, {
        childList: true,
        characterData: true,
        subtree: true,
        attributes: true,
        attributeFilter: ['class'],
      });
    }
    if (fileCountEl) {
      new MutationObserver(syncFilesBadge).observe(fileCountEl, {
        childList: true,
        characterData: true,
        subtree: true,
      });
    }
  }

  // Keep aria-selected accurate on dock tabs when switched.
  var dockTabsEl = document.getElementById('dockTabs');
  if (dockTabsEl) {
    dockTabsEl.addEventListener('click', function () {
      var tabs = dockTabsEl.querySelectorAll('.dock-tab');
      for (var i = 0; i < tabs.length; i++) {
        tabs[i].setAttribute('aria-selected', tabs[i].classList.contains('active') ? 'true' : 'false');
      }
    });
  }

  // --- Breakpoint & Resize Handling ------------------------------------
  function handleBreakpointChange() {
    if (!mobileMq.matches && isControlsOpen()) {
      setControlsOpen(false);
    }
    syncDockMode();
    scheduleLayout(false);
  }

  addMediaListener(mobileMq, handleBreakpointChange);
  addMediaListener(compactMq, function () {
    notifyCompactHandlers();
    scheduleLayout(false);
  });

  window.addEventListener('resize', function () {
    if (!mobileMq.matches) {
      applyDesktopDockHeight(savedDockHeight, false);
    }
    scheduleLayout(false);
  });

  // Initial layout state
  setMobileView(document.body.dataset.mobileView || 'code');
  syncDockMode();

  // --- Public bridge for monaco-init.js --------------------------------
  window.__sanUiShell = {
    isMobile: function () { return mobileMq.matches; },
    isCompactEditor: function () { return compactMq.matches; },
    setMobileView: setMobileView,
    showCodeView: function () {
      if (mobileMq.matches) {
        setControlsOpen(false);
        setMobileView('code');
      }
    },
    ensureSidebarVisible: function () {
      if (mobileMq.matches) {
        setControlsOpen(false);
        setMobileView('files');
      } else if (document.body.classList.contains('sidebar-collapsed')) {
        setSidebarCollapsed(false);
      }
    },
    closeControls: function () {
      setControlsOpen(false);
    },
    buildToggleBox: function (rows, openLabel, closeLabel, titleText) {
      var box = document.createElement('div');
      box.className = 'trace-box';
      for (var ri = 0; ri < rows.length; ri++) {
        var r = rows[ri];
        var rowEl = document.createElement('div');
        rowEl.className = 'trace-step';
        var badge = document.createElement('span');
        badge.className = 'trace-kind' + (r.kindCls ? ' ' + r.kindCls : '');
        badge.textContent = r.badge;
        rowEl.appendChild(badge);
        var det = document.createElement('span');
        det.className = 'trace-detail';
        det.textContent = r.detail;
        rowEl.appendChild(det);
        if (r.locText) {
          var locEl = document.createElement('span');
          locEl.className = 'row-loc';
          locEl.textContent = r.locText;
          rowEl.appendChild(locEl);
        }
        if (r.onClick) rowEl.addEventListener('click', r.onClick);
        box.appendChild(rowEl);
      }
      var btn = document.createElement('button');
      btn.className = 'show-reproducer';
      btn.textContent = openLabel;
      btn.title = titleText;
      btn.addEventListener('click', function (ev) {
        ev.stopPropagation();
        btn.textContent = box.classList.toggle('visible') ? closeLabel : openLabel;
      });
      return { button: btn, box: box };
    },
    scheduleLayout: scheduleLayout,
    registerLayoutHandler: function (fn) {
      if (typeof fn === 'function') layoutHandlers.push(fn);
    },
    registerCompactHandler: function (fn) {
      if (typeof fn === 'function') {
        compactHandlers.push(fn);
        fn(compactMq.matches);
      }
    },
  };

  // --- Attack Surface Multi-File Helpers & Panel Renderer --------------
  function hasOwnKey(obj, k) {
    return !!obj && Object.prototype.hasOwnProperty.call(obj, k);
  }

  function fileMetaMap(slice) {
    var map = Object.create(null);
    if (slice && Array.isArray(slice.files)) {
      for (var i = 0; i < slice.files.length; i++) {
        map[slice.files[i].file] = slice.files[i];
      }
    }
    return map;
  }

  function hiddenControlCount(slice, state, fileFilter) {
    if (!slice || !Array.isArray(slice.statements)) return 0;
    var meta = fileMetaMap(slice);
    var ff = fileFilter != null ? fileFilter : (state.fileFilter || 'all');
    var n = 0;
    for (var i = 0; i < slice.statements.length; i++) {
      var st = slice.statements[i];
      if (!st || st.dependence !== 'control') continue;
      if (ff && ff !== 'all' && st.file !== ff) continue;
      if (state.hideMinified && meta[st.file] && meta[st.file].isMinified) continue;
      if (state.sourceFilter !== 'all' &&
          (!Array.isArray(st.sources) || st.sources.indexOf(state.sourceFilter) === -1)) continue;
      n++;
    }
    return n;
  }

  function fileStats(slice, state) {
    var out = Object.create(null);
    if (!slice || !Array.isArray(slice.statements)) return out;
    var meta = fileMetaMap(slice);
    for (var i = 0; i < slice.statements.length; i++) {
      var st = slice.statements[i];
      if (!st || !st.file) continue;
      if (!state.includeControl && st.dependence === 'control') continue;
      if (state.hideMinified && meta[st.file] && meta[st.file].isMinified) continue;
      if (state.sourceFilter !== 'all' &&
          (!Array.isArray(st.sources) || st.sources.indexOf(state.sourceFilter) === -1)) continue;
      var rec = out[st.file];
      if (!rec) {
        rec = out[st.file] = {
          file: st.file,
          meta: meta[st.file] || null,
          stmtCount: 0,
          sinkIds: Object.create(null),
          sinkCount: 0,
          sources: Object.create(null),
          stmts: [],
        };
      }
      rec.stmtCount++;
      rec.stmts.push(st);
      if (Array.isArray(st.sinkFlowIds)) {
        for (var si = 0; si < st.sinkFlowIds.length; si++) {
          var sid = st.sinkFlowIds[si];
          if (!rec.sinkIds[sid]) { rec.sinkIds[sid] = 1; rec.sinkCount++; }
        }
      }
      if (Array.isArray(st.sources)) {
        for (var k = 0; k < st.sources.length; k++) rec.sources[st.sources[k]] = 1;
      }
    }
    return out;
  }

  function relevanceRank(item) {
    if (!item) return 9;
    if (item.hasSink || (Array.isArray(item.sinkFlowIds) && item.sinkFlowIds.length > 0)) return 0;
    if (item.hasEscape || (Array.isArray(item.escapeIds) && item.escapeIds.length > 0)) return 1;
    if (item.dependence === 'both') return 2;
    if (item.dependence === 'data') return 3;
    return 4;
  }

  function compareByLocation(a, b) {
    var af = (a && (a.file || (a.location && a.location.file))) || '';
    var bf = (b && (b.file || (b.location && b.location.file))) || '';
    if (af !== bf) return af < bf ? -1 : 1;
    var al = (a && a.location && a.location.line) || 0;
    var bl = (b && b.location && b.location.line) || 0;
    return al - bl;
  }

  function sortSurfaceItems(list, sortBy) {
    var copy = list.slice();
    if (sortBy === 'file') {
      copy.sort(compareByLocation);
    } else {
      copy.sort(function (a, b) {
        var r = relevanceRank(a) - relevanceRank(b);
        return r !== 0 ? r : compareByLocation(a, b);
      });
    }
    return copy;
  }

  function buildFileSliceText(slice, state, folderFiles, filePath) {
    var stats = fileStats(slice, state);
    var rec = stats[filePath];
    if (!rec || !rec.stmts.length) {
      return '// No attacker-affected code in ' + filePath + ' under current filters.\n' +
        '// Pick a file from the Attack Surface sidebar filter or toggle Control-Flow: On.\n';
    }
    var meta = rec.meta;
    var srcText = hasOwnKey(folderFiles, filePath) ? String(folderFiles[filePath]) : '';
    var srcLines = srcText ? srcText.split(/\r?\n/) : [];
    var stmts = rec.stmts.slice().sort(compareByLocation);
    var blocks = [];
    if (meta && meta.isMinified && Array.isArray(meta.ranges) && meta.ranges.length &&
        state.includeControl && state.sourceFilter === 'all') {
      blocks.push(meta.code || '');
    } else {
      var spans = [];
      for (var i = 0; i < stmts.length; i++) {
        var st = stmts[i];
        var l0 = (st.location && st.location.line) || 0;
        var l1 = (st.location && st.location.endLine && st.location.endLine >= l0) ? st.location.endLine : l0;
        if ((meta && meta.isMinified) || !srcLines.length) {
          blocks.push('// line ' + l0 + ' [' + (st.hasSink ? 'sink' : st.dependence) + ': ' +
            (st.sources || []).join(', ') + ']\n' + (st.code || st.snippet || ''));
          continue;
        }
        if (l0 > 0) {
          var last = spans.length ? spans[spans.length - 1] : null;
          if (last && l0 <= last.end + 1) {
            if (l1 > last.end) last.end = l1;
          } else {
            spans.push({ start: l0, end: l1 });
          }
        }
      }
      for (var si = 0; si < spans.length; si++) {
        var sp = spans[si];
        var chunk = srcLines.slice(Math.max(0, sp.start - 1), Math.min(srcLines.length, sp.end)).join('\n');
        var label = sp.start === sp.end ? ('line ' + sp.start) : ('lines ' + sp.start + '-' + sp.end);
        blocks.push('// ' + label + '\n' + chunk);
      }
    }
    var srcs = Object.keys(rec.sources).sort().join(', ');
    var hdr = '// === Attack Surface: ' + filePath + ' (' + rec.stmtCount + ' stmt(s), ' +
      rec.sinkCount + ' sink(s)' + (srcs ? ' | sources: ' + srcs : '') + ') ===\n\n';
    return hdr + blocks.join('\n\n') + '\n';
  }

  function buildFilteredSliceText(slice, state, filteredStmts) {
    if (state.sourceFilter === 'all' && state.fileFilter === 'all' &&
        state.includeControl && !state.hideMinified && !state.query.trim() &&
        typeof slice.code === 'string') {
      return slice.code;
    }
    var byFile = Object.create(null);
    for (var i = 0; i < filteredStmts.length; i++) {
      var st = filteredStmts[i];
      var f = st.file || '<unknown>';
      if (!byFile[f]) byFile[f] = [];
      byFile[f].push(st);
    }
    var files = Object.keys(byFile).sort();
    var sections = [];
    for (var fi = 0; fi < files.length; fi++) {
      var fname = files[fi];
      var items = byFile[fname].slice().sort(compareByLocation);
      var chunks = [];
      for (var ji = 0; ji < items.length; ji++) {
        var it = items[ji];
        var l0 = it.location ? it.location.line : 0;
        var l1 = it.location && it.location.endLine ? it.location.endLine : l0;
        chunks.push('// line ' + (l0 === l1 ? l0 : (l0 + '-' + l1)) +
          ' [' + (it.hasSink ? 'sink' : it.dependence) + ': ' + (it.sources || []).join(', ') + ']\n' +
          (it.code || it.snippet || ''));
      }
      sections.push('// === ' + fname + ' ===\n' + chunks.join('\n\n'));
    }
    return sections.join('\n\n');
  }

  function renderPanel(container, slice, state, cb) {
    var prevActive = document.activeElement;
    var restoreSearch = !!(prevActive && prevActive.dataset && prevActive.dataset.surfaceSearch === '1');
    var prevStart = restoreSearch ? prevActive.selectionStart : null;
    var prevEnd = restoreSearch ? prevActive.selectionEnd : null;

    container.replaceChildren();
    var sound = slice.soundness || {};
    var metaMap = fileMetaMap(slice);
    var allFiles = Array.isArray(slice.files) ? slice.files : [];
    var allSources = Array.isArray(slice.sources) ? slice.sources : [];
    var minifiedCount = 0;
    for (var mi = 0; mi < allFiles.length; mi++) {
      if (allFiles[mi].isMinified) minifiedCount++;
    }
    if (minifiedCount === 0) state.hideMinified = false;
    if (state.sourceFilter !== 'all' && allSources.indexOf(state.sourceFilter) === -1) state.sourceFilter = 'all';
    if (state.fileFilter !== 'all' && !metaMap[state.fileFilter]) state.fileFilter = 'all';

    var q = (state.query || '').trim().toLowerCase();
    function matches(item) {
      if (!item) return false;
      if (!state.includeControl && item.dependence === 'control') return false;
      if (state.fileFilter !== 'all' && item.file !== state.fileFilter) return false;
      if (state.hideMinified && metaMap[item.file] && metaMap[item.file].isMinified) return false;
      if (state.sourceFilter !== 'all' &&
          (!Array.isArray(item.sources) || item.sources.indexOf(state.sourceFilter) === -1)) return false;
      if (q) {
        var hay = [
          item.file || '',
          item.name || '',
          item.functionName || '',
          item.dependence || '',
          item.hasSink ? 'sink' : '',
          item.hasEscape ? 'escape' : '',
          (item.sources || []).join(' '),
          item.snippet || '',
        ].join(' ').toLowerCase();
        if (hay.indexOf(q) === -1) return false;
      }
      return true;
    }

    var filteredFns = sortSurfaceItems((slice.functions || []).filter(matches), state.sortBy);
    var filteredStmts = sortSurfaceItems((slice.statements || []).filter(matches), state.sortBy);

    var shownFiles = Object.create(null);
    var shownSinks = Object.create(null);
    var shownFileCount = 0;
    var shownSinkCount = 0;
    for (var si = 0; si < filteredStmts.length; si++) {
      var st0 = filteredStmts[si];
      if (st0.file && !shownFiles[st0.file]) { shownFiles[st0.file] = 1; shownFileCount++; }
      if (Array.isArray(st0.sinkFlowIds)) {
        for (var k = 0; k < st0.sinkFlowIds.length; k++) {
          if (!shownSinks[st0.sinkFlowIds[k]]) { shownSinks[st0.sinkFlowIds[k]] = 1; shownSinkCount++; }
        }
      }
    }

    var hiddenCtrl = hiddenControlCount(slice, state, state.fileFilter);

    // Primary sticky toolbar
    var bar = document.createElement('div');
    bar.className = 'panel-toolbar';

    var sumLabel = document.createElement('span');
    sumLabel.className = 'row-sub';
    sumLabel.style.marginTop = '0';
    sumLabel.textContent = shownFileCount + '/' + allFiles.length + ' file(s) · ' +
      filteredFns.length + ' fn(s) · ' + filteredStmts.length + ' stmt(s) · ' +
      shownSinkCount + ' sink(s)' +
      (sound.provablyComplete ? '' : ' (soundness assumptions present)');
    bar.appendChild(sumLabel);

    var sp = document.createElement('span');
    sp.className = 'spacer';
    bar.appendChild(sp);

    var openEdBtn = document.createElement('button');
    openEdBtn.className = 'btn-mini primary-mini';
    openEdBtn.type = 'button';
    openEdBtn.textContent = 'Open in Editor View';
    openEdBtn.title = 'Inspect the active file\'s Attack Surface slice full-screen in Monaco';
    openEdBtn.addEventListener('click', function () {
      cb.onOpenEditorView(state.fileFilter !== 'all' ? state.fileFilter : null);
    });
    bar.appendChild(openEdBtn);

    var ctrlBtn = document.createElement('button');
    ctrlBtn.className = 'btn-mini' + (state.includeControl ? ' active' : '');
    ctrlBtn.type = 'button';
    ctrlBtn.textContent = state.includeControl
      ? 'Control-Flow: On'
      : ('Control-Flow: Off' + (hiddenCtrl > 0 ? ' (+' + hiddenCtrl + ')' : ''));
    ctrlBtn.addEventListener('click', function () {
      state.includeControl = !state.includeControl;
      cb.onStateChange();
    });
    bar.appendChild(ctrlBtn);

    var sortBtn = document.createElement('button');
    sortBtn.className = 'btn-mini';
    sortBtn.type = 'button';
    sortBtn.textContent = state.sortBy === 'relevance' ? 'Sort: Relevance' : 'Sort: File';
    sortBtn.title = 'Toggle between Relevance (sinks first) and File/Line order';
    sortBtn.addEventListener('click', function () {
      state.sortBy = state.sortBy === 'relevance' ? 'file' : 'relevance';
      cb.onStateChange();
    });
    bar.appendChild(sortBtn);

    if (minifiedCount > 0) {
      var minBtn = document.createElement('button');
      minBtn.className = 'btn-mini' + (state.hideMinified ? ' active' : '');
      minBtn.type = 'button';
      minBtn.textContent = 'Hide Minified (' + minifiedCount + ')';
      minBtn.addEventListener('click', function () {
        state.hideMinified = !state.hideMinified;
        cb.onStateChange();
      });
      bar.appendChild(minBtn);
    }

    var viewBtn = document.createElement('button');
    viewBtn.className = 'btn-mini' + (state.showCode ? ' active' : '');
    viewBtn.type = 'button';
    viewBtn.textContent = state.showCode ? 'Show List' : 'View Slice Code';
    viewBtn.addEventListener('click', function () {
      state.showCode = !state.showCode;
      cb.onStateChange();
    });
    bar.appendChild(viewBtn);

    var copyBtn = document.createElement('button');
    copyBtn.className = 'btn-mini';
    copyBtn.type = 'button';
    copyBtn.textContent = 'Copy Slice';
    copyBtn.addEventListener('click', function () {
      cb.onCopy(buildFilteredSliceText(slice, state, filteredStmts), copyBtn, 'Copy Slice');
    });
    bar.appendChild(copyBtn);

    var searchIn = document.createElement('input');
    searchIn.type = 'search';
    searchIn.className = 'finding-search';
    searchIn.dataset.surfaceSearch = '1';
    searchIn.placeholder = 'Filter surface…';
    searchIn.setAttribute('aria-label', 'Filter attack surface');
    searchIn.value = state.query || '';
    searchIn.addEventListener('input', function () {
      state.query = searchIn.value || '';
      cb.onStateChange();
    });
    bar.appendChild(searchIn);
    container.appendChild(bar);

    if (restoreSearch) {
      searchIn.focus();
      if (prevStart != null && prevEnd != null) {
        searchIn.setSelectionRange(prevStart, prevEnd);
      }
    }

    // Secondary filter bar: Files (multi-file) + Sources
    if (allFiles.length > 1 || allSources.length > 0) {
      var filterBar = document.createElement('div');
      filterBar.className = 'panel-toolbar panel-subbar';

      if (allFiles.length > 1) {
        var allFileChip = document.createElement('button');
        allFileChip.type = 'button';
        allFileChip.className = 'btn-mini' + (state.fileFilter === 'all' ? ' active' : '');
        allFileChip.textContent = 'All Files (' + allFiles.length + ')';
        allFileChip.addEventListener('click', function () {
          state.fileFilter = 'all';
          cb.onStateChange();
        });
        filterBar.appendChild(allFileChip);

        for (var fi = 0; fi < allFiles.length; fi++) {
          (function (fEnt) {
            if (state.hideMinified && fEnt.isMinified) return;
            var chip = document.createElement('button');
            chip.type = 'button';
            chip.className = 'btn-mini' + (state.fileFilter === fEnt.file ? ' active' : '');
            var shortName = fEnt.file.length > 26 ? ('…' + fEnt.file.slice(-24)) : fEnt.file;
            chip.textContent = shortName + (fEnt.isMinified ? ' [min]' : '') +
              (fEnt.sinkCount > 0 ? ' (' + fEnt.sinkCount + ')' : '');
            chip.title = fEnt.file + ' — ' + fEnt.statementCount + ' stmt(s), ' + fEnt.sinkCount + ' sink(s)';
            chip.addEventListener('click', function () {
              state.fileFilter = fEnt.file;
              cb.onStateChange();
            });
            filterBar.appendChild(chip);
          })(allFiles[fi]);
        }
      }

      if (allSources.length > 0) {
        var srcList = ['all'].concat(allSources);
        for (var ci = 0; ci < srcList.length; ci++) {
          (function (srcName) {
            var sChip = document.createElement('button');
            sChip.type = 'button';
            sChip.className = 'filter-pill' + (state.sourceFilter === srcName ? ' active' : '');
            sChip.textContent = srcName === 'all' ? 'All Sources' : srcName;
            sChip.addEventListener('click', function () {
              state.sourceFilter = srcName;
              cb.onStateChange();
            });
            filterBar.appendChild(sChip);
          })(srcList[ci]);
        }
      }

      container.appendChild(filterBar);
    }

    if (state.showCode) {
      var slicePre = document.createElement('pre');
      slicePre.className = 'fetch-meta surface-code';
      slicePre.textContent = buildFilteredSliceText(slice, state, filteredStmts) || '// No matching attacker-affected statements';
      container.appendChild(slicePre);
      return;
    }

    if (!filteredFns.length && !filteredStmts.length) {
      var none = document.createElement('div');
      none.className = 'empty-hint';
      none.textContent = (!state.includeControl && hiddenCtrl > 0)
        ? ('No direct data-flow statements match — ' + hiddenCtrl + ' control-flow statement(s) hidden (toggle Control-Flow: On).')
        : 'No attack surface items match the current filters';
      container.appendChild(none);
      return;
    }

    if (filteredFns.length > 0) {
      var fnHdr = document.createElement('div');
      fnHdr.className = 'surface-section-head';
      fnHdr.textContent = 'Affected Functions (' + filteredFns.length + ')';
      container.appendChild(fnHdr);
      for (var fni = 0; fni < filteredFns.length; fni++) {
        (function (fnItem) {
          var fnRow = document.createElement('div');
          fnRow.className = 'row';
          var fnHead = document.createElement('div');
          fnHead.className = 'row-head';
          var depTag = document.createElement('span');
          depTag.className = 'severity ' + (fnItem.sinkFlowIds && fnItem.sinkFlowIds.length ? 'high' : (fnItem.dependence === 'control' ? 'low' : 'medium'));
          depTag.textContent = (fnItem.sinkFlowIds && fnItem.sinkFlowIds.length) ? 'sink' : fnItem.dependence;
          fnHead.appendChild(depTag);
          var fnNameEl = document.createElement('span');
          fnNameEl.className = 'rejected-reason';
          fnNameEl.textContent = fnItem.name ? ('fn ' + fnItem.name + '()') : '<anonymous fn>';
          fnHead.appendChild(fnNameEl);
          var srcTag = document.createElement('span');
          srcTag.className = 'row-sub';
          srcTag.style.marginTop = '0';
          srcTag.textContent = '[' + (fnItem.sources || []).join(', ') + '] · ' + fnItem.statementCount + ' stmt(s)';
          fnHead.appendChild(srcTag);
          if (fnItem.location && fnItem.location.file) {
            var fnLoc = document.createElement('span');
            fnLoc.className = 'row-loc';
            fnLoc.textContent = fnItem.location.file + (fnItem.location.line ? ':' + fnItem.location.line : '');
            fnHead.appendChild(fnLoc);
          }
          fnRow.appendChild(fnHead);
          if (fnItem.snippet) {
            var fnSnip = document.createElement('div');
            fnSnip.className = 'fetch-meta';
            fnSnip.textContent = fnItem.snippet;
            fnRow.appendChild(fnSnip);
          }
          fnRow.addEventListener('click', function () {
            if (fnItem.location && fnItem.location.file) {
              cb.onJump(fnItem.location.file, fnItem.location.line);
            }
          });
          container.appendChild(fnRow);
        })(filteredFns[fni]);
      }
    }

    var stHdr = document.createElement('div');
    stHdr.className = 'surface-section-head';
    stHdr.textContent = 'Affected Statements (' + filteredStmts.length + ')';
    container.appendChild(stHdr);

    for (var sti = 0; sti < filteredStmts.length; sti++) {
      (function (st) {
        var stRow = document.createElement('div');
        stRow.className = 'row';
        var stHead = document.createElement('div');
        stHead.className = 'row-head';
        var stDep = document.createElement('span');
        stDep.className = 'severity ' + (st.hasSink ? 'critical' : (st.hasEscape ? 'high' : (st.dependence === 'control' ? 'low' : 'medium')));
        stDep.textContent = st.hasSink ? 'sink' : (st.hasEscape ? 'escape' : st.dependence);
        stHead.appendChild(stDep);
        var stSrc = document.createElement('span');
        stSrc.className = 'rejected-reason';
        stSrc.textContent = (st.sources || []).join(', ');
        stHead.appendChild(stSrc);
        if (st.functionName) {
          var inFn = document.createElement('span');
          inFn.className = 'row-sub';
          inFn.style.marginTop = '0';
          inFn.textContent = 'in ' + st.functionName + '()';
          stHead.appendChild(inFn);
        }
        if (st.location && st.location.file) {
          var stLoc = document.createElement('span');
          stLoc.className = 'row-loc';
          stLoc.textContent = st.location.file + (st.location.line ? ':' + st.location.line : '');
          stHead.appendChild(stLoc);
        }
        stRow.appendChild(stHead);
        if (st.snippet) {
          var stSnip = document.createElement('div');
          stSnip.className = 'fetch-meta';
          stSnip.textContent = st.snippet;
          stRow.appendChild(stSnip);
        }
        stRow.addEventListener('click', function () {
          if (st.location && st.location.file) {
            cb.onJump(st.location.file, st.location.line);
          }
        });
        container.appendChild(stRow);
      })(filteredStmts[sti]);
    }
  }

  window.__sanSurface = {
    fileMetaMap: fileMetaMap,
    hiddenControlCount: hiddenControlCount,
    fileStats: fileStats,
    buildFileSliceText: buildFileSliceText,
    buildFilteredSliceText: buildFilteredSliceText,
    renderPanel: renderPanel,
  };
})();
