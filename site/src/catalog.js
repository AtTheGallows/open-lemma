/* Problems list: search and filters over data/catalog.json. */
(function () {
  const OL = window.OL, root = window.OL_ROOT || '', cfg = window.OL_CFG || {};
  const $ = function (id) { return document.getElementById(id); };
  const list = $('list'), more = $('more'), count = $('count');
  const PAGE = 60; let shown = PAGE, cat, hits = [];
  const href = function (p, num) { return p.f === 2 ? '#' : cfg.preview ? root + 'index.html#' + OL.hashId(p.k + '-' + num) : root + 'p/' + p.k + '/#c' + num; };
  function fillSubs() {
    const a = $('f-area').value, keep = $('f-sub').value;
    let h = '<option value="">All subfields</option>';
    cat.subs.map(function (s, i) { return [s, i]; }).filter(function (x) { return a === '' || x[0].a === +a; })
      .sort(function (x, y) { return x[0].n < y[0].n ? -1 : 1; })
      .forEach(function (x) { h += '<option value="' + x[1] + '">' + OL.esc(x[0].n) + ' (' + x[0].c + ')</option>'; });
    $('f-sub').innerHTML = h; $('f-sub').value = keep; if ($('f-sub').value !== keep) $('f-sub').value = '';
  }
  function apply() {
    const q = $('q').value.trim().toLowerCase().split(/\s+/).filter(Boolean);
    const a = $('f-area').value, s = $('f-sub').value, st = $('f-status').value, src = $('f-src').value, self = $('f-self').checked;
    hits = cat.papers.filter(function (p) {
      if (s !== '' && p.s !== +s) return false;
      if (src !== '' && p.f !== +src) return false;
      if (a !== '' && cat.subs[p.s].a !== +a) return false;
      if (st !== '' && !p.p.some(function (x) { return (x[1] > 0) === (st === '1'); })) return false;
      if (self && !p.p.some(function (x) { return x[2] & 1; })) return false;
      if (q.length) { const hay = p._h || (p._h = (p.t + ' ' + p.au + ' ' + p.k + ' ' + p.p.map(function (x) { return x[3] || ''; }).join(' ') + ' ' + cat.subs[p.s].n).toLowerCase()); if (!q.every(function (w) { return hay.indexOf(w) >= 0; })) return false; }
      return true;
    });
    shown = PAGE; draw();
  }
  function draw() {
    const n = hits.reduce(function (t, p) { return t + p.p.length; }, 0);
    count.textContent = n.toLocaleString('en-US') + ' problems in ' + hits.length.toLocaleString('en-US') + ' papers';
    list.innerHTML = hits.slice(0, shown).map(function (p) {
      const sub = cat.subs[p.s];
      return '<li><a href="' + href(p, p.p[0][0]) + '"' + (p.f === 2 ? ' data-open="' + p._i + '"' : '') + '><span class="r-title">' + OL.esc(p.t) + '</span><span class="r-meta">' + (p.au ? OL.esc(p.au) + ', ' : '') + OL.esc(cat.areas[sub.a].n) + ' / ' + OL.esc(sub.n) + (p.f ? '' : ', ' + p.d) + '</span></a><span class="chips">' +
        p.p.map(function (x, j) { return '<a class="chip' + (x[1] ? ' is-ok' : '') + '" href="' + href(p, x[0]) + '"' + (p.f === 2 ? ' data-open="' + p._i + '" data-j="' + j + '"' : '') + ' title="' + OL.esc(x[3] || 'Conjecture ' + (+x[0])) + (x[1] ? ', settled in Lean' : '') + '">' + (p.f ? '#' + (+x[0]) : p.k + '-' + x[0]) + '</a>'; }).join('') + '</span></li>';
    }).join('') || '<li>No problems match. Clear a filter or try a shorter search.</li>';
    more.hidden = shown >= hits.length;
    if (window.renderMathInElement) list.querySelectorAll('.r-title').forEach(function (el) { window.renderMathInElement(el, { delimiters: [{ left: '$', right: '$', display: false }], throwOnError: false }); });
  }
  fetch(root + 'data/catalog.json' + (cfg.v ? '?v=' + cfg.v : '')).then(function (r) { return r.json(); }).then(function (c) {
    cat = c; c.papers.forEach(function (p, i) { p._i = i; });
    list.addEventListener('click', function (e) { const a = e.target.closest('[data-open]'); if (a && window.PK) { e.preventDefault(); PK.open(+a.dataset.open, +(a.dataset.j || 0)); } });
    const m = /[?&]area=(\d+)/.exec(location.search); if (m) $('f-area').value = m[1];
    fillSubs(); apply();
    $('q').addEventListener('input', apply);
    $('f-area').addEventListener('change', function () { fillSubs(); apply(); });
    ['f-sub', 'f-status', 'f-src', 'f-self'].forEach(function (id) { $(id).addEventListener('change', apply); });
    more.addEventListener('click', function () { shown += PAGE; draw(); });
  }, function () { count.textContent = 'Could not load the catalog. Reload the page to try again.'; });
})();
