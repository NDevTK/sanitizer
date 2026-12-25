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
      if (acceptModal && acceptModal.style.display !== 'none') return;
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
})();
