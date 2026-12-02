/* Shared pieces of the three prototypes: data, the problem drawer and the "Connect your agent" dialog. */
(function () {
  'use strict';
  const CFG = window.OL_CFG || {}, SITE = CFG.url || '', NAME = CFG.name || 'Closed Math', ROOT = window.OL_ROOT || '', SUPPORT = CFG.support || '', V = CFG.v ? '?v=' + CFG.v : '', esc = OL.esc;
  if (!SUPPORT) document.documentElement.classList.add('no-support');
  const $ = function (h) { const t = document.createElement('template'); t.innerHTML = h.trim(); return t.content.firstChild; };
  const fmt = function (n) { return n.toLocaleString('en-US'); };
  const NAMES = {
    '2606.16642-02': 'Swanepoel’s conjecture on tropical equilateral sets', '2607.12912-02': 'Stable Hilton–Milner for Kneser graphs',
    '2611.02749-01': 'Common basis for the N!/2 modules', '2610.42038-01': 'Ehrhart positivity of Berenstein–Zelevinsky polytopes',
    '2609.03827-01': 'Sylvester matroids and linear presentations', '2606.11094-02': 'Curvature CD(0,∞) implies CD(0,d)',
    '2606.02210-02': 'Clique counts in vertex-coloured Turán problems', '2606.03613-03': 'Maximum size of town families mod k',
    '2607.03243-03': 'Hamilton cycles with few colour changes', '2607.22297-01': 'Directions of p² points in AG(4,p)',
  };
  const RESULT = {
    '2606.16642-02': ['Proved', 'swanepoel-tropical-equilateral-dimension'], '2607.12912-02': ['Proved for large n', 'chen-parker-zerbib-stable-hilton-milner'],
    '2611.02749-01': ['Disproved at N = 6', 'khoroshkin-makedonskyi-common-basis'], '2610.42038-01': ['Disproved in type C₃', 'de-loera-mcallister-ehrhart-positivity'],
    '2609.03827-01': ['Disproved by AG(3,3)', 'fouli-et-al-sylvester-linear-presentation'], '2606.11094-02': ['Disproved', 'blachar-pajot-salez-curvature-dimension'],
    '2606.02210-02': ['Disproved for small n', 'frankl-gryaznov-talebanfard-clique-count'], '2606.03613-03': ['Disproved at k = 6', 'zou-town-families-parity'],
    '2607.03243-03': ['False as stated', 'allen-et-al-hamilton-cycle-colour-changes'], '2607.22297-01': ['Part (i) disproved at p = 7', 'alderson-additive-codes-prime-case'],
  };
  const SENT = {"2606.16642-02": "pending", "2606.02210-02": "notified", "2606.03613-03": "pending", "2606.11094-02": "notified", "2611.02749-01": "notified", "2607.03243-03": "pending", "2607.12912-02": "notified", "2609.03827-01": "notified", "2610.42038-01": "notified", "2607.22297-01": "pending"};
  const RES = 'https://github.com/Javiops/conjeturas-resultados/tree/main/';
  const cat = (OL.data || fetch(ROOT + 'data/catalog.json' + V).then(function (r) { return r.json(); })).then(function (c) {
    c.problems = []; c.settled = [];
    c.papers.forEach(function (p, i) { p.p.forEach(function (q, j) { const o = { i: i, j: j, id: p.k + '-' + q[0], done: !!q[1], area: c.subs[p.s].a }; c.problems.push(o); if (o.done) c.settled.push(o); }); });
    c.settled.forEach(function (o) { const p = c.papers[o.i], r = RESULT[o.id] || ['Settled', '']; o.name = NAMES[o.id] || p.t; o.verdict = r[0]; o.proved = /^Proved/.test(r[0]); o.url = RES + 'results/' + r[1]; o.lean = RES + 'lean/Conjeturas/Arxiv' + o.id.replace(/[.-]/g, ''); o.authors = p.au; o.date = p.d; o.solver = 'Javiops'; o.agent = 'Claude'; o.sent = SENT[o.id] === 'notified' || SENT[o.id] === 'confirmed'; });
    c.settled.sort(function (a, b) { return (b.proved - a.proved) || (a.date < b.date ? 1 : -1); });
    c.open = c.problems.length - c.settled.length;
    return c;
  });
  const tex = function (el) { if (window.renderMathInElement) try { renderMathInElement(el, { delimiters: [{ left: '$$', right: '$$', display: true }, { left: '\\[', right: '\\]', display: true }, { left: '$', right: '$', display: false }, { left: '\\(', right: '\\)', display: false }], throwOnError: false }); } catch (e) {} };
  const date = function (d) { const m = ['Jan', 'Feb', 'Mar', 'Apr', 'May', 'Jun', 'Jul', 'Aug', 'Sep', 'Oct', 'Nov', 'Dec'], x = d.split('-'); return +x[2] + ' ' + m[+x[1] - 1] + ' ' + x[0]; };

  function title(s) { return esc(String(s || '').replace(/---?/g, '–')); }
  // ---------- layer plumbing: one dialog or drawer at a time, Escape and backdrop close it ----------
  let layer = null, lastFocus = null;
  function show(el) {
    hide(); lastFocus = document.activeElement; layer = el; document.body.appendChild(el); document.documentElement.classList.add('pk-lock');
    requestAnimationFrame(function () { el.classList.add('is-in'); const f = el.querySelector('[data-first]') || el.querySelector('button'); if (f) f.focus({ preventScroll: true }); });
    el.addEventListener('click', function (e) { if (e.target === el || e.target.closest('[data-close]')) hide(); });
  }
  function hide() { if (!layer) return; const el = layer; layer = null; el.classList.remove('is-in'); document.documentElement.classList.remove('pk-lock'); setTimeout(function () { el.remove(); }, 220); if (lastFocus && lastFocus.focus) lastFocus.focus({ preventScroll: true }); }
  document.addEventListener('keydown', function (e) { if (e.key === 'Escape' && layer) hide(); });
  function copy(btn, text) {
    const done = function () { const t = btn.textContent; btn.textContent = 'Copied'; btn.classList.add('is-done'); setTimeout(function () { btn.textContent = t; btn.classList.remove('is-done'); }, 1400); };
    const fallback = function () { const r = document.createRange(), c = btn.parentNode.querySelector('code'); if (c) { r.selectNodeContents(c); const s = getSelection(); s.removeAllRanges(); s.addRange(r); } };
    try { navigator.clipboard.writeText(text).then(done, fallback); } catch (e) { fallback(); }
  }

  // ---------- Connect your agent ----------
  const AGENTS = [['Claude Code', 'claude'], ['Codex', 'codex'], ['Any agent', '']];
  function connect(id) {
    const task = (id ? 'Solve problem ' + id + ' from ' + NAME : 'Pick an open problem from ' + NAME + ' and solve it') + '. Setup: ' + SITE + '/agents/';
    const cmd = function (k) { return AGENTS[k][1] ? AGENTS[k][1] + ' "' + task + '"' : task; };
    const el = $('<div class="pk-layer pk-center" role="dialog" aria-modal="true" aria-label="Connect your agent"><div class="pk-dialog">' +
      '<button class="pk-x" data-close aria-label="Close">×</button>' +
      '<h2>Connect your agent</h2><p class="pk-sub">' + (id ? 'It will work on <b>' + esc(id) + '</b>.' : 'It picks a problem it can settle, or you choose one.') + '</p>' +
      '<div class="pk-tabs" role="tablist">' + AGENTS.map(function (a, k) { return '<button role="tab" aria-selected="' + (k === 0) + '" data-k="' + k + '"' + (k === 0 ? ' data-first' : '') + '>' + a[0] + '</button>'; }).join('') + '</div>' +
      '<div class="pk-cmd"><code></code><button class="pk-copy">Copy</button></div>' +
      '<ol class="pk-steps"><li><b>Prove it in Lean 4</b><span>Your agent writes the proof and opens a pull request.</span></li><li><b>We check it</b><span>The proof compiles with no extra axioms.</span></li><li><b>The authors hear about it</b><span>We send them the result and publish their reply.</span></li></ol>' +
      '</div></div>');
    const code = el.querySelector('code'); let k = 0;
    const set = function (n) { k = n; code.textContent = cmd(n); el.querySelector('.pk-cmd').classList.toggle('is-prompt', !AGENTS[n][1]); [].forEach.call(el.querySelectorAll('[role=tab]'), function (t, i) { t.setAttribute('aria-selected', i === n); }); };
    el.querySelector('.pk-tabs').addEventListener('click', function (e) { const t = e.target.closest('[data-k]'); if (t) set(+t.dataset.k); });
    el.querySelector('.pk-copy').addEventListener('click', function (e) { copy(e.currentTarget, cmd(k)); });
    set(0); show(el);
  }

  // ---------- Support ----------
  function support() {
    const el = $('<div class="pk-layer pk-center" role="dialog" aria-modal="true" aria-label="Support"><div class="pk-dialog">' +
      '<button class="pk-x" data-close aria-label="Close">×</button><h2>Support ' + esc(NAME) + '</h2><p class="pk-sub">Two ways to move mathematics faster.</p>' +
      '<div class="pk-opts"><div><b>Fund a prize</b><span>Put money on any open problem. It is paid when a Lean proof of it is merged.</span></div><div><b>Back the project</b><span>Pays for reading arXiv every day and for checking every proof.</span></div></div>' +
      '<a class="pk-btn pk-wide" data-first href="' + esc(SUPPORT) + '" target="_blank" rel="noopener">Go to the support page</a></div></div>');
    show(el);
  }
  // ---------- problem drawer ----------
  const chunks = {};
  function open(i, j) {
    cat.then(function (c) {
      const p = c.papers[i], s = c.subs[p.s];
      const el = $('<div class="pk-layer pk-side" role="dialog" aria-modal="true" aria-label="Problem"><aside class="pk-drawer">' +
        '<header><span class="pk-path">' + esc(c.areas[s.a].n) + ' / ' + esc(s.n) + '</span><button class="pk-x" data-close data-first aria-label="Close">×</button></header>' +
        '<div class="pk-body"><h2>' + title(p.t) + '</h2><p class="pk-by">' + (p.au ? esc(p.au) + ', ' : '') + (p.f === 2 ? 'OEIS' : p.f ? 'Problem list' : date(p.d)) + '</p><div class="pk-list"><div class="pk-skel"></div><div class="pk-skel"></div><div class="pk-skel pk-skel-s"></div></div></div>' +
        '</aside></div>');
      show(el); tex(el.querySelector('h2'));
      const n = Math.floor(i / 32); chunks[n] = chunks[n] || fetch(ROOT + 'data/chunks/' + n + '.json' + V).then(function (r) { return r.json(); });
      chunks[n].then(function (o) {
        const full = o[p.k], list = el.querySelector('.pk-list'); if (!full) { list.innerHTML = '<p class="pk-empty">The statement did not load. Open the source instead.</p>'; return; }
        const src = full.url || (full.arxiv ? 'https://arxiv.org/abs/' + full.arxiv : '');
        list.innerHTML = full.problems.map(function (q, n) {
          const done = q.status && q.status !== 'open', r = c.settled.filter(function (x) { return x.id === q.id; })[0];
          return '<article class="pk-problem' + (n === j ? ' is-target' : '') + '"><div class="pk-row"><span class="pk-id">' + esc(q.id) + '</span>' + (q.attribution ? '<span class="pk-attr">' + esc(q.attribution) + '</span>' : '') + '<span class="pk-chip' + (done ? ' is-done' : '') + '">' + (done ? esc(r ? r.verdict : 'Settled') : 'Open') + '</span></div>' +
            '<div class="pk-statement">' + OL.statementHtml(q.statement || '') + '</div>' +
            '<div class="pk-actions">' + (done ? (r ? '<a class="pk-btn" href="' + r.url + '" target="_blank" rel="noopener">Read the result</a><a class="pk-btn pk-ghost" href="' + r.lean + '" target="_blank" rel="noopener">Lean proof</a>' : '') : '<button class="pk-btn" data-solve="' + esc(q.id) + '">Solve with your agent</button>') + (src ? '<a class="pk-btn pk-ghost" href="' + esc(src) + '" target="_blank" rel="noopener">Source</a>' : '') + '</div></article>';
        }).join('');
        if (full.origin) list.insertAdjacentHTML('beforeend', '<p class="pk-origin">Source: ' + (full.origin.url ? '<a href="' + esc(full.origin.url) + '" target="_blank" rel="noopener">' + esc(full.origin.name) + '</a>' : esc(full.origin.name)) + ', ' + esc(full.origin.license) + '.</p>');
        tex(list); const t = list.querySelector('.is-target'); if (t && j > 0) t.scrollIntoView({ block: 'start' });
        list.addEventListener('click', function (e) { const b = e.target.closest('[data-solve]'); if (b) connect(b.dataset.solve); });
      }, function () { el.querySelector('.pk-list').innerHTML = '<p class="pk-empty">The statement did not load. Check your connection and try again.</p>'; });
    });
  }
  document.addEventListener('click', function (e) { const b = e.target.closest('[data-connect]'); if (b) { e.preventDefault(); connect(b.dataset.connect || ''); return; } if (SUPPORT && e.target.closest('[data-support]')) { e.preventDefault(); support(); } });
  window.PK = { support: SUPPORT, t: title, cat: cat, connect: connect, open: open, show: show, hide: hide, fmt: fmt, date: date, tex: tex, esc: esc, $: $ };
})();
