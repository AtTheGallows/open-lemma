/* Live attack: reads live.json from the repository's `live` branch and shows it as a feed. */
(function () {
  const CFG = window.OL_CFG || {}, ROOT = window.OL_ROOT || '';
  const m = /github\.com\/([^/]+)\/([^/]+)/.exec(CFG.repo || '');
  const SRC = window.OL_LIVE || (m ? 'https://raw.githubusercontent.com/' + m[1] + '/' + m[2].replace(/\.git$/, '') + '/live/live.json' : '');
  const get = function () { return SRC ? fetch(SRC + (SRC.indexOf('?') < 0 ? '?' : '&') + 't=' + Math.floor(Date.now() / 60000), { cache: 'no-store' }).then(function (r) { return r.ok ? r.json() : null; }).catch(function () { return null; }) : Promise.resolve(null); };
  const esc = function (s) { return String(s == null ? '' : s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;'); };
  const two = function (n) { return (n < 10 ? '0' : '') + n; };
  const span = function (ms) { const s = Math.max(0, Math.floor(ms / 1000)), h = Math.floor(s / 3600); return (h ? h + ':' : '') + two(Math.floor(s % 3600 / 60)) + ':' + two(s % 60); };
  const clock = function (t) { const d = new Date(t); return isNaN(d) ? '' : two(d.getHours()) + ':' + two(d.getMinutes()); };
  const PH = { read: 'Reading', search: 'Searching', formalize: 'Formalizing', lean: 'Proving in Lean', check: 'Checking', done: 'Done' };
  const LEAN = { none: 'Not started', compiling: 'Compiling', error: 'Does not compile yet', ok: 'Compiles' };
  const OUT = { proved: 'Proved', disproved: 'Disproved', stopped: 'Stopped' };

  // Small "Live" mark for any page that has a [data-live-mark] link.
  const mark = document.querySelector('[data-live-mark]');
  const page = document.getElementById('live-page');
  if (!mark && !page) return;
  let state = null, shown = '';

  function tick() { if (!page || !state || !state.started) return; const el = document.getElementById('lv-clock'); if (el) el.textContent = span((state.active ? Date.now() : new Date(state.ended || state.updated).getTime()) - new Date(state.started).getTime()); }

  function problem(id) {
    if (!id || shown === id) return; shown = id;
    const key = id.replace(/-\d+$/, ''), box = document.getElementById('lv-problem');
    fetch(ROOT + 'api/papers/' + encodeURIComponent(key) + '.json').then(function (r) { return r.ok ? r.json() : null; }).then(function (p) {
      if (!p) { box.innerHTML = '<p class="lv-id">' + esc(id) + '</p>'; return; }
      const q = (p.problems || []).filter(function (x) { return x.id === id; })[0] || (p.problems || [])[0] || {};
      box.innerHTML = '<p class="lv-id">' + esc(id) + '</p><h2>' + esc(p.title || '') + '</h2><div class="statement">' + (window.OL && OL.statementHtml ? OL.statementHtml(q.statement || '') : esc(q.statement || '')) + '</div>' +
        '<p class="lv-links"><a class="btn ghost" href="' + esc(p.source === 'oeis' ? p.url : ROOT + 'p/' + key + '/') + '">Open the problem</a></p>';
      if (window.PK && PK.tex) PK.tex(box);
    }).catch(function () {});
  }

  function render(d) {
    state = d;
    if (mark) { const on = !!(d && d.active); mark.hidden = !on; if (on) mark.classList.add('is-on'); }
    if (!page) return;
    const has = d && d.problem, on = !!(d && d.active);
    page.classList.remove('is-on', 'is-over', 'is-idle'); page.classList.add(on ? 'is-on' : has ? 'is-over' : 'is-idle');
    document.getElementById('lv-state').textContent = on ? 'Live' : has ? (OUT[d.outcome] || 'Ended') : 'Off air';
    document.getElementById('lv-title').textContent = on ? (PH[d.phase] || 'Working') + '.' : has ? 'Last attack.' : 'No attack running.';
    document.getElementById('lv-body').hidden = !has; document.getElementById('lv-empty').hidden = !!has;
    if (!has) return;
    const steps = d.steps || [];
    document.getElementById('lv-steps').textContent = d.count || steps.length;
    document.getElementById('lv-tried').textContent = (d.tried || 0).toLocaleString('en-US');
    document.getElementById('lv-lean').textContent = LEAN[d.lean] || LEAN.none;
    document.getElementById('lv-feed').innerHTML = steps.slice().reverse().map(function (s, i) {
      return '<li' + (i === 0 && on ? ' class="now"' : '') + '><time>' + clock(s.t) + '</time><span class="lv-ph">' + esc(PH[s.phase] || '') + '</span><p>' + esc(s.text) + '</p></li>';
    }).join('');
    if (window.PK && PK.tex) PK.tex(document.getElementById('lv-feed'));
    problem(d.problem); tick();
  }

  const load = function () { get().then(render); };
  load(); setInterval(load, 60000); if (page) setInterval(tick, 1000);
  document.addEventListener('visibilitychange', function () { if (!document.hidden) load(); });
})();
