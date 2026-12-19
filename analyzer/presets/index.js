// Merges external + known-insecure CDN preset registries for analyzer/monaco-init.js.
(function (root) {
  'use strict';
  var merged = Object.create(null);
  var groups = [
    { id: 'external', label: 'External Libraries (Live CDN)', presets: root.SAN_EXTERNAL_PRESETS || {} },
    { id: 'insecure', label: 'Known Insecure Libraries & Unsafe Usage (Live CDN)', presets: root.SAN_INSECURE_PRESETS || {} },
  ];
  for (var gi = 0; gi < groups.length; gi++) {
    var map = groups[gi].presets;
    var keys = Object.keys(map);
    for (var ki = 0; ki < keys.length; ki++) {
      merged[keys[ki]] = map[keys[ki]];
    }
  }
  root.SAN_CDN_PRESETS = merged;
  root.SAN_CDN_PRESET_GROUPS = groups;
})(typeof window !== 'undefined' ? window : globalThis);
