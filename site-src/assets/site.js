'use strict';
// Result filters and copy buttons. No dependencies, no network.

// Edit distance between two short words: insertion, deletion, substitution or swap of neighbours, each 1.
function editDistance(a, b) {
  var rows = [];
  for (var i = 0; i <= a.length; i += 1) {
    rows.push([i]);
    for (var j = 1; j <= b.length; j += 1) {
      if (i === 0) { rows[0][j] = j; continue; }
      var best = Math.min(rows[i - 1][j] + 1, rows[i][j - 1] + 1, rows[i - 1][j - 1] + (a[i - 1] === b[j - 1] ? 0 : 1));
      if (i > 1 && j > 1 && a[i - 1] === b[j - 2] && a[i - 2] === b[j - 1]) best = Math.min(best, rows[i - 2][j - 2] + 1);
      rows[i][j] = best;
    }
  }
  return rows[a.length][b.length];
}

// Does one folded query word match the folded search text of one result?
function matchesToken(token, text) {
  // a short word (three letters or fewer: "gs", "np", "ii", "4", or "teu" while typing) must begin a word of the text
  if (token.length <= 3) return (text.match(/[\p{L}\p{N}]+/gu) || []).some(function (word) { return word.indexOf(token) === 0; });
  // as typed, anywhere in the text
  if (text.indexOf(token) >= 0) return true;
  if (token.length < 5) return false;
  // without a plural ending
  if (/s$/.test(token) && text.indexOf(token.slice(0, -1)) >= 0) return true;
  if (/es$/.test(token) && text.indexOf(token.slice(0, -2)) >= 0) return true;
  // a typo: the start of some word (hyphenated words whole and in parts) is close to the token
  var allowed = token.length >= 9 ? 2 : 1;
  var words = (text.match(/[\p{L}\p{N}-]+/gu) || []).concat(text.match(/[\p{L}\p{N}]+/gu) || []);
  return words.some(function (word) {
    return [token.length - 1, token.length, token.length + 1].some(function (size) {
      return word.length >= size && editDistance(token, word.slice(0, size)) <= allowed;
    });
  });
}

(function () {
  var form = document.querySelector('form.filters');
  if (form) {
    var selects = form.querySelectorAll('select[data-filter]');
    var items = document.querySelectorAll('.result-item');
    var shown = document.getElementById('shown');
    var params = new URLSearchParams(location.search);
    var box = form.querySelector('input[data-search]');
    // The same folding as data-text has: lower case, en and em dashes as hyphens, no combining marks.
    var fold = function (text) {
      return text.toLowerCase().replace(/[\u2013\u2014]/g, '-').normalize('NFD').replace(/\p{M}/gu, '');
    };
    var apply = function () {
      var count = 0;
      var words = box ? fold(box.value).split(/\s+/).filter(Boolean) : [];
      items.forEach(function (item) {
        var ok = Array.prototype.every.call(selects, function (s) {
          return !s.value || (item.getAttribute('data-' + s.dataset.filter) || '').split(' ').indexOf(s.value) >= 0;
        }) && words.every(function (word) {
          return matchesToken(word, item.getAttribute('data-text') || '');
        });
        item.hidden = !ok;
        if (ok) count += 1;
      });
      shown.textContent = count + ' of ' + items.length + ' shown';
    };
    selects.forEach(function (s) {
      var wanted = params.get(s.dataset.filter);
      if (wanted) s.value = wanted;
      s.addEventListener('change', apply);
    });
    if (box) box.addEventListener('input', apply);
    form.addEventListener('submit', function (e) { e.preventDefault(); });
    form.hidden = false;
    apply();
  }
  if (navigator.clipboard) {
    document.querySelectorAll('pre.copy').forEach(function (pre) {
      var button = document.createElement('button');
      button.type = 'button';
      button.className = 'copybtn';
      button.textContent = 'Copy';
      button.addEventListener('click', function () {
        navigator.clipboard.writeText(pre.querySelector('code').textContent).then(function () {
          button.textContent = 'Copied';
        });
      });
      pre.parentNode.insertBefore(button, pre);
    });
  }
})();
