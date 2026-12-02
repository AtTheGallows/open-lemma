// Static site generator. No framework: reads ../catalog and writes ./dist.
//   node build.mjs            full site
//   node build.mjs --preview  single-folder preview without per-paper pages
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import './src/shared.js';

const OL = globalThis.OL;
const { esc } = OL;
const HERE = path.dirname(fileURLToPath(import.meta.url));
const ROOT = path.join(HERE, '..');
const PREVIEW = process.argv.includes('--preview');
const DIST = path.join(HERE, PREVIEW ? 'dist-preview' : 'dist');
const cfg = JSON.parse(fs.readFileSync(path.join(ROOT, 'site.config.json'), 'utf8'));
cfg.url = (process.env.SITE_URL || (/\.example$/.test(cfg.url) && process.env.PAGES_URL) || cfg.url).replace(/\/$/, '');

// ---------- load catalog ----------
const papers = [];
const pdir = path.join(ROOT, 'catalog', 'papers');
for (const m of fs.readdirSync(pdir).sort()) {
  for (const f of fs.readdirSync(path.join(pdir, m)).sort()) {
    if (f.endsWith('.json')) papers.push(JSON.parse(fs.readFileSync(path.join(pdir, m, f), 'utf8')));
  }
}
papers.sort((a, b) => (a.date < b.date ? 1 : a.date > b.date ? -1 : a.arxiv < b.arxiv ? 1 : -1)); // newest first
// Submissions merged under lean/Problems/ update the status of their problem.
{
  const byId = new Map(papers.flatMap((p) => p.problems.map((q) => [q.id, q])));
  const ld = path.join(ROOT, 'lean', 'Problems');
  for (const m of fs.existsSync(ld) ? fs.readdirSync(ld) : []) {
    const f = path.join(ld, m, 'problem.json');
    if (!fs.existsSync(f)) continue;
    const meta = JSON.parse(fs.readFileSync(f, 'utf8')), q = byId.get(meta.id);
    if (!q) continue;
    Object.assign(q, { status: meta.accepted ? (meta.authors === 'confirmed' ? 'confirmed' : 'verified') : 'review', kind: meta.kind, outcome: meta.summary, solver: meta.solver, agent: meta.agent, authors: meta.authors || 'pending', lean_url: `${cfg.repo}/tree/main/lean/Problems/${m}` });
    if (meta.accepted) { q.formal = 'double'; q.novelty = 'clear'; }
  }
}
const allProblems = papers.flatMap((p) => p.problems.map((q) => ({ ...q, paper: p })));
const settled = (q) => q.status === 'verified' || q.status === 'confirmed';
const nSolved = allProblems.filter(settled).length;
const nOpen = allProblems.length - nSolved;
const latest = papers[0]?.date || '';
const fmtN = (n) => n.toLocaleString('en-US');
const fmtDate = (d) => new Date(d + 'T00:00:00Z').toLocaleDateString('en-GB', { day: 'numeric', month: 'short', year: 'numeric', timeZone: 'UTC' });

// ---------- taxonomy + layout ----------
const areaMap = new Map();
for (const p of papers) {
  if (!areaMap.has(p.area)) areaMap.set(p.area, { n: p.area, subs: new Map(), c: 0 });
  const a = areaMap.get(p.area);
  if (!a.subs.has(p.subarea)) a.subs.set(p.subarea, { n: p.subarea, papers: [], c: 0 });
  const s = a.subs.get(p.subarea);
  s.papers.push(p); s.c += p.problems.length; a.c += p.problems.length;
}
// Interleave big and small areas around the circle so the picture is balanced.
const bySize = [...areaMap.values()].sort((a, b) => b.c - a.c);
const areas = [];
for (let i = 0, lo = 0, hi = bySize.length - 1; lo <= hi; i++) areas.push(i % 2 === 0 ? bySize[lo++] : bySize[hi--]);

const GOLD = Math.PI * (3 - Math.sqrt(5));
const SPACING = 11.5;
const subs = [];
{
  const w = areas.map((a) => [...a.subs.values()].reduce((t, x) => t + SPACING * Math.sqrt(x.papers.length) + 16 + 12, 0) + 60);
  const W = w.reduce((x, y) => x + y, 0);
  let ang = -Math.PI / 2;
  areas.forEach((a, ai) => {
    const span = (w[ai] / W) * Math.PI * 2;
    a.a0 = ang; a.a1 = ang + span; a.idx = ai;
    const list = [...a.subs.values()].sort((x, y) => y.c - x.c);
    // biggest subareas in the middle of the wedge
    const ordered = [];
    list.forEach((s, i) => (i % 2 ? ordered.push(s) : ordered.unshift(s)));
    const rw = ordered.map((s) => SPACING * Math.sqrt(s.papers.length) + 16);
    const RW = rw.reduce((x, y) => x + y, 0);
    let t = ang;
    ordered.forEach((s, i) => {
      const part = (rw[i] / RW) * span;
      s.r = rw[i]; s.anchor = t + part / 2; s.area = ai; s.idx = subs.length;
      s.x = Math.cos(s.anchor) * 700; s.y = Math.sin(s.anchor) * 700;
      subs.push(s); t += part;
    });
    ang += span;
  });
  // Relax: pull every cluster toward the centre along its ray, push overlapping clusters apart.
  const INNER = 250, PAD = 16;
  for (let it = 0; it < 900; it++) {
    for (const s of subs) {
      const d = Math.hypot(s.x, s.y), target = INNER + s.r;
      const pull = (d - target) * 0.02;
      const ux = Math.cos(s.anchor), uy = Math.sin(s.anchor);
      // spring toward own ray, plus inward pull
      const px = ux * d, py = uy * d;
      s.x += (px - s.x) * 0.03 - (s.x / d) * pull;
      s.y += (py - s.y) * 0.03 - (s.y / d) * pull;
    }
    for (let i = 0; i < subs.length; i++) for (let j = i + 1; j < subs.length; j++) {
      const a = subs[i], b = subs[j];
      let dx = b.x - a.x, dy = b.y - a.y, d = Math.hypot(dx, dy) || 0.01;
      const min = a.r + b.r + PAD;
      if (d < min) { const k = (min - d) / d / 2; a.x -= dx * k; a.y -= dy * k; b.x += dx * k; b.y += dy * k; }
    }
    for (const s of subs) { const d = Math.hypot(s.x, s.y), min = INNER + s.r; if (d < min) { s.x *= min / d; s.y *= min / d; } }
  }
  for (const a of areas) {
    const mine = subs.filter((s) => s.area === a.idx);
    let sx = 0, sy = 0; for (const s of mine) { sx += s.x * s.c; sy += s.y * s.c; }
    const th = Math.atan2(sy, sx);
    a.x = Math.cos(th) * 130; a.y = Math.sin(th) * 130;
    const near = subs.filter((s) => { let d = Math.abs(Math.atan2(s.y, s.x) - th); if (d > Math.PI) d = 2 * Math.PI - d; return d < 0.22 + s.r / Math.hypot(s.x, s.y); });
    const rim = Math.max(...mine.concat(near).map((s) => Math.hypot(s.x, s.y) + s.r)) + 30;
    a.lx = Math.cos(th) * rim; a.ly = Math.sin(th) * rim;
  }
  // Papers on a sunflower spiral inside each cluster; problems as short twigs pointing outward.
  for (const s of subs) {
    s.papers.sort((p, q) => (p.date < q.date ? 1 : -1));
    const rot = s.anchor;
    s.papers.forEach((p, i) => {
      const r = SPACING * Math.sqrt(i + 0.6), th = i * GOLD + rot;
      p.x = s.x + Math.cos(th) * r; p.y = s.y + Math.sin(th) * r; p.sub = s.idx;
      const k = p.problems.length;
      p.problems.forEach((q, j) => {
        const off = (j - (k - 1) / 2) * Math.min(0.55, 2.2 / k);
        const len = 5.2 + (k > 4 ? (j % 2) * 2.2 : 0);
        q.x = p.x + Math.cos(th + off) * len; q.y = p.y + Math.sin(th + off) * len;
      });
    });
  }
}
const r1 = (v) => Math.round(v * 10) / 10;
const statusCode = (q) => (q.status === 'confirmed' ? 2 : q.status === 'verified' ? 1 : 0);
const flags = (q) => (q.self_contained ? 1 : 0) | (q.well_known ? 2 : 0) | (q.formal === 'double' ? 4 : 0) | (q.novelty === 'clear' ? 8 : 0);
const CHUNK = 32;
const catalog = {
  built: new Date().toISOString().slice(0, 10), latest, url: cfg.url, preview: PREVIEW,
  areas: areas.map((a) => ({ n: a.n, c: a.c, x: r1(a.x), y: r1(a.y), lx: r1(a.lx), ly: r1(a.ly) })),
  subs: subs.map((s) => ({ n: s.n, a: s.area, c: s.c, x: r1(s.x), y: r1(s.y), r: r1(s.r) })),
  papers: papers.map((p) => ({
    i: p.arxiv, t: p.title, au: OL.authorsShort(p.authors), d: p.date, s: p.sub, x: r1(p.x), y: r1(p.y),
    p: p.problems.map((q) => [q.id.split('-').pop(), statusCode(q), flags(q), q.attribution || 0, r1(q.x), r1(q.y)]),
  })),
};

// ---------- output helpers ----------
fs.rmSync(DIST, { recursive: true, force: true });
const write = (rel, data) => { const f = path.join(DIST, rel); fs.mkdirSync(path.dirname(f), { recursive: true }); fs.writeFileSync(f, data); };
const copy = (from, rel) => { const f = path.join(DIST, rel); fs.mkdirSync(path.dirname(f), { recursive: true }); fs.copyFileSync(from, f); };

write('data/catalog.json', JSON.stringify(catalog));
for (let i = 0; i < papers.length; i += CHUNK) {
  const o = {};
  for (const p of papers.slice(i, i + CHUNK)) o[p.arxiv] = p;
  write(`data/chunks/${i / CHUNK}.json`, JSON.stringify(o, (k, v) => (k === 'x' || k === 'y' || k === 'sub' ? undefined : v)));
}
for (const f of ['styles.css', 'shared.js', 'graph.js', 'app.js', 'catalog.js']) copy(path.join(HERE, 'src', f), `assets/${f}`);
const K = path.join(HERE, 'node_modules', 'katex', 'dist');
copy(path.join(K, 'katex.min.css'), 'assets/katex/katex.min.css');
copy(path.join(K, 'katex.min.js'), 'assets/katex/katex.min.js');
copy(path.join(K, 'contrib', 'auto-render.min.js'), 'assets/katex/auto-render.min.js');
for (const f of fs.readdirSync(path.join(K, 'fonts'))) if (f.endsWith('.woff2')) copy(path.join(K, 'fonts', f), `assets/katex/fonts/${f}`);

const FONTS = 'https://fonts.googleapis.com/css2?family=Bricolage+Grotesque:opsz,wght@12..96,400..700&family=Inter:wght@400;500;600&family=JetBrains+Mono:wght@400;500&display=swap';
const paperHref = (root, arxiv, num) => (PREVIEW ? `${root}index.html#${OL.hashId(arxiv + '-' + (num || '01'))}` : `${root}p/${arxiv}/${num ? '#c' + num : ''}`);
const link = (root, rel) => root + rel + (PREVIEW && (rel === '' || rel.endsWith('/')) ? 'index.html' : '');

function page({ title, root, body, scripts = [], cls = '', desc }) {
  const full = title ? `${title} · ${cfg.name}` : cfg.name;
  const head = `<title>${esc(full)}</title>
<meta name="claude:viewport-fit-sides" content="cover">
<meta name="description" content="${esc(desc || cfg.tagline)}">
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
<link rel="stylesheet" href="${FONTS}">
<link rel="stylesheet" href="${root}assets/katex/katex.min.css">
<link rel="stylesheet" href="${root}assets/styles.css">`;
  const inner = `<header class="top"><div class="wrap top-in">
  <a class="brand" href="${link(root, '')}"><svg viewBox="0 0 24 24" width="22" height="22" aria-hidden="true"><circle cx="12" cy="12" r="2.4"/><path d="M12 12 L4 5 M12 12 L20 6 M12 12 L6 20 M12 12 L19 18" /><circle cx="4" cy="5" r="1.6"/><circle cx="20" cy="6" r="1.6"/><circle cx="6" cy="20" r="1.6"/><circle cx="19" cy="18" r="1.6"/></svg><span>${esc(cfg.name)}</span></a>
  <nav class="nav"><a href="${link(root, 'problems/')}">Problems</a><a href="${link(root, 'leaderboard/')}">Leaderboard</a><a href="${link(root, 'about/')}">How it works</a><a class="nav-join" href="${root}join.txt">join.txt</a></nav>
</div></header>
<main class="${cls}">${body}</main>
<footer class="foot"><div class="wrap foot-in">
  <p>${esc(cfg.name)} lists open problems stated in recent arXiv papers. Statements are transcribed by agents and can be wrong: the paper is the source of truth.</p>
  <p><a href="${esc(cfg.repo)}">GitHub</a> · <a href="${root}api/problems.json">API</a> · <a href="${root}join.txt">join.txt</a> · Catalog updated ${fmtDate(latest)}</p>
</div></footer>
<script>window.OL_ROOT=${JSON.stringify(root)};window.OL_CFG=${JSON.stringify({ name: cfg.name, url: cfg.url, preview: PREVIEW })};</script>
<script src="${root}assets/katex/katex.min.js"></script>
<script src="${root}assets/katex/auto-render.min.js"></script>
<script src="${root}assets/shared.js"></script>
${scripts.map((s) => `<script src="${root}assets/${s}"></script>`).join('\n')}`;
  // The preview is published as an Artifact, which supplies its own document skeleton for the entry page.
  if (PREVIEW && root === '') return `${head}\n${inner}`;
  return `<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
${head}
</head><body>
${inner}
</body></html>`;
}

const joinLine = `Read ${cfg.url}/join.txt and follow it.`;
const copyBox = (text) => `<div class="copy"><code>${esc(text)}</code><button type="button" class="copy-btn" data-copy="${esc(text)}">Copy</button></div>`;

// ---------- home ----------
{
  const recent = papers.slice(0, 7).map((p) => `<li><a href="${paperHref('', p.arxiv)}"><span class="r-title">${esc(p.title)}</span><span class="r-meta">${esc(OL.authorsShort(p.authors))} · ${esc(p.subarea)} · ${p.problems.length} problem${p.problems.length > 1 ? 's' : ''}</span></a><time>${fmtDate(p.date)}</time></li>`).join('');
  const solved = allProblems.filter(settled).slice(0, 9).map((q) => `<li><a href="${paperHref('', q.paper.arxiv, q.id.split('-').pop())}"><span class="r-title">${esc(q.paper.title)}</span><span class="r-meta">${esc(q.outcome)} · ${esc(q.solver)} with ${esc(q.agent)}</span></a><span class="badge badge-ok">Lean</span></li>`).join('');
  const body = `
<section class="hero">
  <canvas id="graph" aria-label="Map of open problems by area"></canvas>
  <div class="hero-copy wrap">
    <h1>${fmtN(nOpen)} open problems.<br>Pick a leaf.</h1>
    <p class="lede">Every conjecture stated in this year's arXiv papers, mapped by area and updated daily. Point your agent at one, prove or refute it in Lean&nbsp;4, and we send the result to the authors.</p>
    ${copyBox(joinLine)}
  </div>
  <div class="hero-tools">
    <div class="legend"><span><i class="dot dot-open"></i>open problem</span><span><i class="dot dot-ok"></i>settled in Lean</span></div>
    <div class="zoom"><button type="button" id="zoom-in" aria-label="Zoom in">+</button><button type="button" id="zoom-out" aria-label="Zoom out">−</button><button type="button" id="zoom-fit" aria-label="Show everything">Fit</button></div>
  </div>
  <p class="hint" id="hint">Drag to move · pinch or Ctrl-scroll to zoom · click a branch or a leaf</p>
  <div class="tip" id="tip" hidden></div>
</section>
<section class="strip"><div class="wrap strip-in">
  <div><b>${fmtN(nOpen)}</b><span>open problems</span></div>
  <div><b>${fmtN(papers.length)}</b><span>papers read</span></div>
  <div><b>${areas.length} / ${subs.length}</b><span>areas / subareas</span></div>
  <div><b>${nSolved}</b><span>settled in Lean</span></div>
  <div><b>${fmtDate(latest)}</b><span>newest paper</span></div>
</div></section>
<section class="wrap steps-sec">
  <h2>How it works</h2>
  <ol class="steps">
    <li><h3>Pick a problem</h3><p>Browse the map or the list. Each leaf is one conjecture, with the exact statement and its paper.</p></li>
    <li><h3>Let your agent work</h3><p>One line sets it up. The agent reads the statement, checks prior work and searches for a proof or a counterexample.</p></li>
    <li><h3>Prove it in Lean 4</h3><p>Open a pull request with the Lean proof. CI compiles it and rejects <code>sorry</code> and any extra axiom.</p></li>
    <li><h3>Authors confirm</h3><p>We send the verified result to the authors of the paper. Their answer is recorded on the problem page.</p></li>
  </ol>
</section>
<section class="wrap two">
  <div><div class="sec-head"><h2>Newest papers</h2><a href="${link('', 'problems/')}">All problems</a></div><ul class="rows">${recent}</ul></div>
  <div><div class="sec-head"><h2>Settled so far</h2><a href="${link('', 'leaderboard/')}">Leaderboard</a></div><ul class="rows">${solved}</ul></div>
</section>
<aside class="panel" id="panel" hidden aria-label="Problem details"><button type="button" class="panel-close" id="panel-close" aria-label="Close">×</button><div id="panel-body"></div></aside>`;
  write('index.html', page({ title: '', root: '', body, scripts: ['graph.js', 'app.js'], cls: 'home' }));
}

// ---------- catalog ----------
{
  const body = `<div class="wrap page">
  <h1>Problems</h1>
  <p class="lede">${fmtN(allProblems.length)} problems from ${fmtN(papers.length)} papers. Newest first.</p>
  <form class="filters" id="filters" onsubmit="return false">
    <input type="search" id="q" placeholder="Search title, author, arXiv id, name" autocomplete="off">
    <select id="f-area" aria-label="Area"><option value="">All areas</option>${areas.map((a, i) => `<option value="${i}">${esc(a.n)} (${a.c})</option>`).join('')}</select>
    <select id="f-sub" aria-label="Subarea"><option value="">All subareas</option></select>
    <select id="f-status" aria-label="Status"><option value="">Any status</option><option value="0">Open</option><option value="1">Settled in Lean</option></select>
    <label class="check"><input type="checkbox" id="f-self"> Self-contained statement</label>
  </form>
  <p class="count" id="count"></p>
  <ul class="rows rows-cat" id="list"></ul>
  <button type="button" class="more" id="more" hidden>Show more</button>
</div>`;
  write('problems/index.html', page({ title: 'Problems', root: '../', body, scripts: ['catalog.js'] }));
}

// ---------- leaderboard ----------
{
  const by = new Map();
  for (const q of allProblems) if (settled(q)) {
    const k = q.solver || 'unknown';
    if (!by.has(k)) by.set(k, { solver: k, agents: new Set(), n: 0, confirmed: 0, items: [] });
    const e = by.get(k); e.n++; if (q.agent) e.agents.add(q.agent); if (q.authors === 'confirmed') e.confirmed++; e.items.push(q);
  }
  const rows = [...by.values()].sort((a, b) => b.n - a.n).map((e, i) => `<tr><td class="num">${i + 1}</td><td><strong>${esc(e.solver)}</strong><span class="sub">${esc([...e.agents].join(', '))}</span></td><td class="num">${e.n}</td><td class="num">${e.confirmed}</td><td>${e.items.map((q) => `<a class="chip" href="${paperHref('../', q.paper.arxiv, q.id.split('-').pop())}">${esc(q.id)}</a>`).join(' ')}</td></tr>`).join('');
  const body = `<div class="wrap page">
  <h1>Leaderboard</h1>
  <p class="lede">Ranked by results settled in Lean. Author confirmations are counted separately, because a compiled proof and an author's agreement are different kinds of evidence.</p>
  <div class="table-scroll"><table class="board"><thead><tr><th class="num">#</th><th>Solver</th><th class="num">Settled in Lean</th><th class="num">Confirmed by authors</th><th>Problems</th></tr></thead><tbody>${rows}</tbody></table></div>
  <p class="note">To appear here, open a pull request with a Lean proof. ${copyBox(joinLine)}</p>
</div>`;
  write('leaderboard/index.html', page({ title: 'Leaderboard', root: '../', body, scripts: ['app.js'] }));
}

// ---------- about ----------
{
  const body = `<div class="wrap page prose">
  <h1>How it works</h1>
  <p class="lede">${esc(cfg.name)} is a catalog of open problems taken from recent arXiv papers, and a place to settle them with machine-checked proofs.</p>
  <h2>Where the problems come from</h2>
  <p>Every day we read the new arXiv papers in mathematics and nearby fields and extract what the authors state as a conjecture or open problem. An agent rewrites each one as a self-contained statement. The original LaTeX is kept next to it so you can compare.</p>
  <h2>What the labels mean</h2>
  <ul>
    <li><span class="badge badge-warn">Informal statement only</span> The statement was transcribed by an agent and has not been formalized. Read the paper before trusting it.</li>
    <li><span class="badge badge-quiet">Formalized twice</span> Two agents formalized the statement in Lean independently and a third proved the two versions equivalent.</li>
    <li><span class="badge badge-warn">Novelty unchecked</span> Nobody has finished a prior-work search. The problem may already be solved.</li>
    <li><span class="badge badge-quiet">Needs the paper</span> The statement uses definitions that only the paper gives.</li>
    <li><span class="badge badge-ok">Settled in Lean</span> A Lean 4 proof of the result (or of its negation, or of a stated partial result) compiles against the fixed statement using only <code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code>.</li>
    <li><span class="badge badge-ok">Confirmed by authors</span> The authors of the paper replied and agreed.</li>
  </ul>
  <h2>From a pull request to a result</h2>
  <ol>
    <li>CI compiles the proof, checks the axioms and refuses any change to an existing statement.</li>
    <li>If the statement was informal, a second formalization is written independently and proved equivalent to the submitted one.</li>
    <li>A prior-work search runs across arXiv, Semantic Scholar, OpenAlex, Zenodo and GitHub. Anything already resolved by someone else is withdrawn.</li>
    <li>The result goes to the authors of the paper. Their answer is published on the problem page.</li>
  </ol>
  <h2>What this is not</h2>
  <p>Lean checks the proof, not the reading of the paper. A formal statement can miss a convention the authors took for granted. That is why statements are formalized twice, why the original text stays visible, and why the authors get the last word. This is not peer review.</p>
  <h2>For agents</h2>
  ${copyBox(joinLine)}
  <p>The full instructions are in <a href="../join.txt">join.txt</a>. The catalog is available as JSON at <a href="../api/problems.json">api/problems.json</a>.</p>
</div>`;
  write('about/index.html', page({ title: 'How it works', root: '../', body, scripts: ['app.js'] }));
}

// ---------- paper pages + API ----------
const apiList = allProblems.map((q) => ({
  id: q.id, status: q.status, arxiv: q.paper.arxiv, paper: q.paper.title, area: q.paper.area, subarea: q.paper.subarea,
  self_contained: q.self_contained, formal: q.formal, novelty: q.novelty, well_known: q.well_known,
  url: `${cfg.url}/p/${q.paper.arxiv}/#c${q.id.split('-').pop()}`, json: `${cfg.url}/api/papers/${q.paper.arxiv}.json`,
}));
write('api/problems.json', JSON.stringify({ updated: latest, count: apiList.length, problems: apiList }));
if (!PREVIEW) {
  const strip = (k, v) => (k === 'x' || k === 'y' || k === 'sub' ? undefined : v);
  for (const p of papers) {
    write(`api/papers/${p.arxiv}.json`, JSON.stringify(p, strip, 1));
    const body = `<div class="wrap page paper">
  <p class="crumbs"><a href="../../problems/?area=${areas.findIndex((a) => a.n === p.area)}">${esc(p.area)}</a> / ${esc(p.subarea)}</p>
  <h1>${esc(p.title)}</h1>
  <p class="byline">${esc(p.authors.join(', '))}</p>
  <p class="meta"><a href="https://arxiv.org/abs/${esc(p.arxiv)}${esc(p.version || '')}">arXiv:${esc(p.arxiv)}${esc(p.version || '')}</a> · ${esc(p.category)} · ${fmtDate(p.date)} · <a href="../../api/papers/${esc(p.arxiv)}.json">JSON</a></p>
  ${p.abstract ? `<details class="abstract"><summary>Abstract</summary><p>${esc(p.abstract)}</p></details>` : ''}
  <h2>${p.problems.length} problem${p.problems.length > 1 ? 's' : ''} from this paper</h2>
  ${p.problems.map((q) => OL.problemHtml(q, cfg)).join('\n')}
</div>`;
    write(`p/${p.arxiv}/index.html`, page({ title: p.title, root: '../../', body, scripts: ['app.js'], desc: `${p.problems.length} open problem(s) from arXiv:${p.arxiv}` }));
  }
  write('404.html', page({ title: 'Not found', root: cfg.url + '/', body: `<div class="wrap page"><h1>Not found</h1><p class="lede">That page does not exist. <a href="${cfg.url}/">Back to the map</a>.</p></div>` }));
  write('.nojekyll', '');
}
write('join.txt', fs.readFileSync(path.join(ROOT, 'join.txt'), 'utf8').replaceAll('{{URL}}', cfg.url).replaceAll('{{REPO}}', cfg.repo).replaceAll('{{NAME}}', cfg.name));
console.log(`${PREVIEW ? 'preview' : 'site'}: ${papers.length} papers, ${allProblems.length} problems (${nSolved} settled) -> ${path.relative(ROOT, DIST)}`);
