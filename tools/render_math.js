// Pre-render TeX with the vendored KaTeX. stdin: {macros, items:[{tex, display}]}; stdout: [{ok, html|error}].
'use strict';
if (process.argv.includes('--help') || process.argv.length < 3) {
  console.log('usage: node render_math.js KATEX.js < items.json (called by build_site.py)');
  process.exit(process.argv.includes('--help') ? 0 : 2);
}
const path = require('path');
const katex = require(path.resolve(process.argv[2]));
const input = JSON.parse(require('fs').readFileSync(0, 'utf8'));
const out = input.items.map(function (it) {
  try {
    return {ok: true, html: katex.renderToString(it.tex, {
      displayMode: !!it.display, throwOnError: true, strict: 'ignore', trust: false,
      output: 'htmlAndMathml', macros: Object.assign({}, input.macros)})};
  } catch (e) {
    return {ok: false, error: String(e.message || e)};
  }
});
process.stdout.write(JSON.stringify(out));
