/* Copy buttons, math, and the problem panel on the home page. */
(function () {
  const OL = window.OL, root = window.OL_ROOT || '', cfg = window.OL_CFG || {};
  OL.renderMath = function (el) {
    if (!window.renderMathInElement) return;
    window.renderMathInElement(el, {
      delimiters: [{ left: '$$', right: '$$', display: true }, { left: '\\[', right: '\\]', display: true }, { left: '$', right: '$', display: false }, { left: '\\(', right: '\\)', display: false }],
      throwOnError: false, strict: false, errorColor: 'currentColor', ignoredTags: ['script', 'style', 'pre', 'code', 'textarea'],
      macros: { '\\R': '\\mathbb{R}', '\\Z': '\\mathbb{Z}', '\\N': '\\mathbb{N}', '\\Q': '\\mathbb{Q}', '\\C': '\\mathbb{C}', '\\F': '\\mathbb{F}', '\\eps': '\\varepsilon' },
    });
  };
  document.querySelectorAll('.statement, .paper h1, .r-title, .sb-sum, .abstract p').forEach(OL.renderMath);

  document.addEventListener('click', function (e) {
    const b = e.target.closest('.copy-btn');
    if (!b) return;
    const text = b.getAttribute('data-copy');
    const done = function () { const o = b.textContent; b.textContent = 'Copied'; setTimeout(function () { b.textContent = o; }, 1400); };
    const fallback = function () { const c = b.parentNode.querySelector('code'); const r = document.createRange(); r.selectNodeContents(c); const s = getSelection(); s.removeAllRanges(); s.addRange(r); };
    try { navigator.clipboard.writeText(text).then(done, fallback); } catch (err) { fallback(); }
  });

  const panel = document.getElementById('panel');
  if (!panel) return;
  const body = document.getElementById('panel-body');
  const chunks = {};
  function loadPaper(idx, arxiv) {
    const c = Math.floor(idx / 32);
    chunks[c] = chunks[c] || fetch(root + 'data/chunks/' + c + '.json').then(function (r) { return r.json(); });
    return chunks[c].then(function (o) { return o[arxiv]; });
  }
  OL.openPaper = function (idx, num, quiet) {
    OL.data.then(function (cat) {
      const lite = cat.papers[idx];
      panel.hidden = false;
      body.innerHTML = '<p class="meta">Loading…</p>';
      if (!quiet) { try { history.replaceState(null, '', '#' + OL.hashId(lite.k + '-' + (num || lite.p[0][0]))); } catch (e) {} }
      loadPaper(idx, lite.k).then(function (p) {
        const sub = cat.subs[lite.s], area = cat.areas[sub.a];
        let h = '<p class="crumbs">' + OL.esc(area.n) + ' / ' + OL.esc(sub.n) + '</p><h2>' + OL.esc(p.title) + '</h2>';
        if (p.authors.length) h += '<p class="byline">' + OL.esc(p.authors.join(', ')) + '</p>';
        h += '<p class="meta"><a href="' + OL.esc(p.url) + '" target="_blank" rel="noopener">' + (p.source === 'arxiv' ? 'arXiv:' + OL.esc(p.arxiv) : p.source === 'erdosproblems' ? 'erdosproblems.com' : 'formal-conjectures') + '</a>' + (p.category ? ', ' + OL.esc(p.category) : '') + ', ' + OL.esc(p.date);
        if (!cfg.preview) h += ', <a href="' + root + 'p/' + OL.esc(p.key) + '/">Full page</a>';
        h += '</p>';
        p.problems.forEach(function (q) { h += OL.problemHtml(q, cfg, { focus: num && q.id.endsWith('-' + num) && p.problems.length > 1 }); });
        body.innerHTML = h;
        body.querySelectorAll('.statement, h2').forEach(OL.renderMath);
        const f = body.querySelector('.is-focus');
        panel.scrollTop = 0;
        if (f) f.scrollIntoView({ block: 'start' });
      }, function () { body.innerHTML = '<p class="meta">Could not load this paper. Check your connection and try again.</p>'; });
    });
  };
  function close() { panel.hidden = true; try { history.replaceState(null, '', location.pathname + location.search); } catch (e) {} if (OL.graph) OL.graph.select(-1); }
  document.getElementById('panel-close').addEventListener('click', close);
  document.addEventListener('keydown', function (e) { if (e.key === 'Escape' && !panel.hidden) close(); });
  function fromHash() {
    const m = /^#(p-[a-z0-9-]+)-(\d+)$/.exec(location.hash);
    if (!m) return;
    OL.data.then(function (cat) {
      const idx = cat.papers.findIndex(function (p) { return OL.hashId(p.k) === m[1]; });
      if (idx >= 0) { OL.openPaper(idx, m[2], true); if (OL.graph) OL.graph.select(idx, true); }
    });
  }
  window.addEventListener('hashchange', fromHash);
  fromHash();
})();

// sections rise once as they enter; without scripting they are simply visible
(function () {
  const els = [].slice.call(document.querySelectorAll('[data-reveal]'));
  if (!els.length || !('IntersectionObserver' in window) || window.matchMedia('(prefers-reduced-motion: reduce)').matches) return;
  const io = new IntersectionObserver(function (es) { es.forEach(function (e) { if (e.isIntersecting) { e.target.classList.add('is-in'); io.unobserve(e.target); } }); }, { rootMargin: '0px 0px -12% 0px' });
  els.forEach(function (e) { if (e.getBoundingClientRect().top > window.innerHeight * 0.9) { e.classList.add('will-in'); io.observe(e); } });
})();
