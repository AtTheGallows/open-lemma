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
(function walk(dir) {
  for (const f of fs.readdirSync(dir).sort()) {
    const full = path.join(dir, f);
    if (fs.statSync(full).isDirectory()) walk(full);
    else if (f.endsWith('.json')) {
      const p = JSON.parse(fs.readFileSync(full, 'utf8'));
      p.key = p.key || p.arxiv; p.source = p.source || 'arxiv';
      p.url = p.url || `https://arxiv.org/abs/${p.arxiv}${p.version || ''}`;
      papers.push(p);
    }
  }
})(path.join(ROOT, 'catalog'));
papers.sort((a, b) => (a.source !== b.source ? (a.source === 'arxiv' ? -1 : 1) : a.date < b.date ? 1 : a.date > b.date ? -1 : a.key < b.key ? -1 : 1)); // arXiv newest first, then the formal library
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
const latest = papers.filter((p) => p.source === 'arxiv').map((p) => p.date).sort().pop() || '';
const nArxiv = papers.filter((p) => p.source === 'arxiv').length;
const nFc = allProblems.filter((q) => q.lean).length;
const nClassic = allProblems.filter((q) => q.paper.source !== 'arxiv').length;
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

// 3D layout: areas on a sphere around the centre, subareas as balls of points further out.
let seed = 20261202;
const rnd = () => { seed |= 0; seed = (seed + 0x6d2b79f5) | 0; let t = Math.imul(seed ^ (seed >>> 15), 1 | seed); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
const norm = (v) => { const l = Math.hypot(v[0], v[1], v[2]) || 1; return [v[0] / l, v[1] / l, v[2] / l]; };
const inBall = () => { for (;;) { const v = [rnd() * 2 - 1, rnd() * 2 - 1, rnd() * 2 - 1]; if (Math.hypot(...v) <= 1) return v; } };
const subs = [];
{
  const n = areas.length, GA = Math.PI * (3 - Math.sqrt(5));
  areas.forEach((a, i) => {
    const y = 1 - ((i + 0.5) / n) * 2, r = Math.sqrt(1 - y * y), th = i * GA;
    a.dir = norm([Math.cos(th) * r, y * 0.72, Math.sin(th) * r]); a.idx = i;
    a.x = a.dir[0] * 105; a.y = a.dir[1] * 105; a.z = a.dir[2] * 105;
    const list = [...a.subs.values()].sort((x, y2) => y2.c - x.c);
    list.forEach((s, j) => {
      s.area = i; s.idx = subs.length; s.r = 10.5 * Math.cbrt(s.papers.length) + 12;
      const j3 = inBall(), spread = Math.min(0.95, 0.25 + list.length * 0.045);
      const d = norm([a.dir[0] + j3[0] * spread, a.dir[1] + j3[1] * spread * 0.8, a.dir[2] + j3[2] * spread]);
      const dist = 190 + (1 - j / Math.max(1, list.length - 1)) * 190 + rnd() * 40;
      s.t = [d[0] * dist, d[1] * dist, d[2] * dist]; s.x = s.t[0]; s.y = s.t[1]; s.z = s.t[2];
      subs.push(s);
    });
  });
  for (let it = 0; it < 500; it++) {
    for (const s of subs) { s.x += (s.t[0] - s.x) * 0.02; s.y += (s.t[1] - s.y) * 0.02; s.z += (s.t[2] - s.z) * 0.02; }
    for (let i = 0; i < subs.length; i++) for (let j = i + 1; j < subs.length; j++) {
      const p = subs[i], q = subs[j], dx = q.x - p.x, dy = q.y - p.y, dz = q.z - p.z, d = Math.hypot(dx, dy, dz) || 0.01, min = p.r + q.r + 18;
      if (d < min) { const k = (min - d) / d / 2; p.x -= dx * k; p.y -= dy * k; p.z -= dz * k; q.x += dx * k; q.y += dy * k; q.z += dz * k; }
    }
    for (const s of subs) { const d = Math.hypot(s.x, s.y, s.z), min = 140 + s.r; if (d < min) { s.x *= min / d; s.y *= min / d; s.z *= min / d; } }
  }
  for (const s of subs) {
    s.papers.sort((p, q) => (p.date < q.date ? 1 : -1));
    s.papers.forEach((p) => {
      const v = inBall(), rr = s.r - 8;
      p.x = s.x + v[0] * rr; p.y = s.y + v[1] * rr; p.z = s.z + v[2] * rr; p.sub = s.idx;
      const out = norm([p.x - s.x, p.y - s.y, p.z - s.z]);
      p.problems.forEach((q, j) => {
        const w = inBall(), len = 5 + j * 2.4;
        q.x = p.x + (out[0] + w[0] * 0.7) * len; q.y = p.y + (out[1] + w[1] * 0.7) * len; q.z = p.z + (out[2] + w[2] * 0.7) * len;
      });
    });
  }
}
const r1 = (v) => Math.round(v * 10) / 10;
const statusCode = (q) => (q.status === 'confirmed' ? 2 : q.status === 'verified' ? 1 : 0);
const flags = (q) => (q.self_contained ? 1 : 0) | (q.well_known ? 2 : 0) | (q.formal === 'double' ? 4 : 0) | (q.novelty === 'clear' ? 8 : 0) | (q.formal === 'single' ? 16 : 0);
const CHUNK = 32;
const catalog = {
  built: new Date().toISOString().slice(0, 10), latest, url: cfg.url, preview: PREVIEW,
  areas: areas.map((a) => ({ n: a.n, c: a.c, x: r1(a.x), y: r1(a.y), z: r1(a.z) })),
  subs: subs.map((s) => ({ n: s.n, a: s.area, c: s.c, x: r1(s.x), y: r1(s.y), z: r1(s.z), r: r1(s.r) })),
  papers: papers.map((p) => ({
    k: p.key, t: p.title, au: OL.authorsShort(p.authors), d: p.date, s: p.sub, f: p.source === 'arxiv' ? 0 : 1, x: r1(p.x), y: r1(p.y), z: r1(p.z),
    p: p.problems.map((q) => [q.id.split('-').pop(), statusCode(q), flags(q), q.attribution || q.label && p.source !== 'arxiv' && q.label || 0, r1(q.x), r1(q.y), r1(q.z)]),
  })),
};

// ---------- output helpers
fs.rmSync(DIST, { recursive: true, force: true });
const write = (rel, data) => { const f = path.join(DIST, rel); fs.mkdirSync(path.dirname(f), { recursive: true }); fs.writeFileSync(f, data); };
const copy = (from, rel) => { const f = path.join(DIST, rel); fs.mkdirSync(path.dirname(f), { recursive: true }); fs.copyFileSync(from, f); };
const strip = (k, v) => (k === 'x' || k === 'y' || k === 'z' || k === 'sub' ? undefined : v);

write('data/catalog.json', JSON.stringify(catalog));
for (let i = 0; i < papers.length; i += CHUNK) {
  const o = {};
  for (const p of papers.slice(i, i + CHUNK)) o[p.key] = p;
  write(`data/chunks/${i / CHUNK}.json`, JSON.stringify(o, strip));
}
for (const f of ['styles.css', 'shared.js', 'graph.js', 'app.js', 'catalog.js']) copy(path.join(HERE, 'src', f), `assets/${f}`);
const K = path.join(HERE, 'node_modules', 'katex', 'dist');
copy(path.join(K, 'katex.min.css'), 'assets/katex/katex.min.css');
copy(path.join(K, 'katex.min.js'), 'assets/katex/katex.min.js');
copy(path.join(K, 'contrib', 'auto-render.min.js'), 'assets/katex/auto-render.min.js');
for (const f of fs.readdirSync(path.join(K, 'fonts'))) if (f.endsWith('.woff2')) copy(path.join(K, 'fonts', f), `assets/katex/fonts/${f}`);

const FONTS = 'https://fonts.googleapis.com/css2?family=Geist:wght@300..700&family=Geist+Mono:wght@400;500&display=swap';
const num = (q) => q.id.split('-').pop();
const paperHref = (root, key, n) => (PREVIEW ? `${root}index.html#${OL.hashId(key + '-' + (n || '01'))}` : `${root}p/${key}/${n ? '#c' + n : ''}`);
const link = (root, rel) => root + rel + (PREVIEW && (rel === '' || rel.endsWith('/')) ? 'index.html' : '');
const MARK = '<svg viewBox="0 0 24 24" width="20" height="20" aria-hidden="true"><path d="M12 12 4.5 5.5M12 12l7.5-5.5M12 12l-5 8M12 12l6.5 6.5" fill="none" stroke="currentColor" stroke-width="1.2" opacity=".55"/><circle cx="12" cy="12" r="2.6" fill="currentColor"/><circle cx="4.5" cy="5.5" r="1.5" fill="currentColor"/><circle cx="19.5" cy="6.5" r="1.5" fill="currentColor"/><circle cx="7" cy="20" r="1.5" fill="currentColor"/><circle cx="18.5" cy="18.5" r="1.5" fill="#0b0b0c"/></svg>';

function page({ title, root, body, scripts = [], cls = '', desc }) {
  const full = title ? `${title} · ${cfg.name}` : cfg.name;
  const head = `<title>${esc(full)}</title>
<meta name="claude:viewport-fit-sides" content="cover">
<meta name="description" content="${esc(desc || cfg.tagline)}">
<meta name="theme-color" content="#ffffff">
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
<link rel="stylesheet" href="${FONTS}">
<link rel="stylesheet" href="${root}assets/katex/katex.min.css">
<link rel="stylesheet" href="${root}assets/styles.css">`;
  const inner = `<header class="top"><div class="wrap top-in">
  <a class="brand" href="${link(root, '')}">${MARK}<span>${esc(cfg.name)}</span></a>
  <nav class="nav"><a href="${link(root, 'problems/')}">Problems</a><a href="${link(root, 'leaderboard/')}">Leaderboard</a><a href="${link(root, 'about/')}">How it works</a><a href="${esc(cfg.repo)}">GitHub</a><a class="btn btn-sm" href="${root}join.txt">join.txt</a></nav>
</div></header>
<main class="${cls}">${body}</main>
<footer class="foot"><div class="wrap foot-in">
  <div><a class="brand" href="${link(root, '')}">${MARK}<span>${esc(cfg.name)}</span></a><p>Open problems from arXiv, from <a href="https://github.com/google-deepmind/formal-conjectures">formal-conjectures</a> (Google DeepMind, Apache&nbsp;2.0) and from the <a href="https://github.com/teorth/erdosproblems">Erdős problems database</a>. Statements are transcribed by agents and can be wrong: the source is the truth.</p></div>
  <nav><a href="${link(root, 'problems/')}">Problems</a><a href="${link(root, 'leaderboard/')}">Leaderboard</a><a href="${link(root, 'about/')}">How it works</a></nav>
  <nav><a href="${esc(cfg.repo)}">GitHub</a><a href="${root}api/problems.json">API</a><a href="${root}join.txt">join.txt</a></nav>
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
const copyBox = (text) => `<div class="copy"><span class="copy-prompt" aria-hidden="true">›</span><code>${esc(text)}</code><button type="button" class="copy-btn" data-copy="${esc(text)}">Copy</button></div>`;
const srcLabel = (p) => (p.source === 'arxiv' ? `arXiv:${p.arxiv}` : p.source === 'erdosproblems' ? 'erdosproblems.com' : 'formal-conjectures');

// ---------- home ----------
{
  const row = (href, title, meta, right) => `<li><a href="${href}"><span class="r-title">${esc(title)}</span><span class="r-meta">${meta}</span></a>${right}</li>`;
  const recent = papers.filter((p) => p.source === 'arxiv').slice(0, 6).map((p) => row(paperHref('', p.key), p.title, `${esc(OL.authorsShort(p.authors))}, ${esc(p.subarea)}, ${p.problems.length} problem${p.problems.length > 1 ? 's' : ''}`, `<time>${fmtDate(p.date)}</time>`)).join('');
  const solved = allProblems.filter(settled).slice(0, 6).map((q) => row(paperHref('', q.paper.key, num(q)), q.paper.title, `${esc(q.outcome)}`, '<span class="badge badge-ok">Lean</span>')).join('');
  const bigArea = areas.reduce((a, b) => (b.c > a.c ? b : a));
  const exStatement = fs.readFileSync(path.join(ROOT, 'lean/Problems/A0000_00000_00/Statement.lean'), 'utf8').split('namespace')[1];
  const exSolution = fs.readFileSync(path.join(ROOT, 'lean/Problems/A0000_00000_00/Solution.lean'), 'utf8');
  const body = `
<div class="tour" id="tour">
<section class="hero" id="hero">
  <canvas id="graph" aria-label="Three-dimensional map of open problems by area"></canvas>
  <div class="hero-shade" aria-hidden="true"></div>
  <div id="labels" class="labels" aria-hidden="true"></div>
  <div class="ring" id="ring" hidden></div>
  <div class="focus-bar"><button type="button" class="btn btn-ghost btn-back" id="back">← Overview</button><span id="crumb"></span></div>
  <div class="hero-copy wrap">
    <p class="eyebrow">Updated daily from arXiv. Last read ${fmtDate(latest)}.</p>
    <h1>The open problems<br>of mathematics,<br><em>mapped.</em></h1>
    <p class="lede">${fmtN(nOpen)} unsolved conjectures, one red point each. Pick one, let your agent prove it in Lean&nbsp;4, and we take the result to the authors.</p>
    <div class="cta">${copyBox(joinLine)}<a class="btn btn-ghost" href="${link('', 'problems/')}">Browse problems</a></div>
  </div>
  <div class="hero-tools">
    <div class="legend"><span><i class="dot dot-open"></i>open</span><span><i class="dot dot-ok"></i>settled in Lean</span><span class="legend-hint" id="hint">Drag to rotate, Ctrl-scroll to zoom, click a field</span></div>
    <div class="zoom"><button type="button" id="zoom-in" aria-label="Zoom in">+</button><button type="button" id="zoom-out" aria-label="Zoom out">−</button><button type="button" id="zoom-fit">Overview</button></div>
  </div>
  <div class="beats wrap">
    <div class="beat" data-beat="1"><h2>${areas.length} fields, ${subs.length} subfields.</h2><p>Every branch is an area of mathematics. Every leaf is a conjecture someone wrote down and nobody has settled.</p></div>
    <div class="beat" data-beat="2"><h2>${fmtN(bigArea.c)} open problems in ${esc(bigArea.n.toLowerCase())} alone.</h2><p>Each one carries its exact statement and a link to the paper that posed it.</p></div>
    <div class="beat" data-beat="3"><h2>${nSolved} are already settled.</h2><p>The black points are conjectures proved or disproved in Lean&nbsp;4. Every result goes to the authors who posed it.</p></div>
    <div class="beat beat-end" data-beat="4"><h2>Pick one.</h2><p>One line starts your agent.</p><div class="cta">${copyBox(joinLine)}<a class="btn" href="${link('', 'problems/')}">Browse problems</a></div></div>
  </div>
  <div class="scroll-cue" id="cue" aria-hidden="true"><span>Scroll to fly in</span><i></i></div>
  <div class="tour-bar" aria-hidden="true"><i id="tour-bar"></i></div>
  <div class="tip" id="tip" hidden></div>
</section>
</div>
<section class="strip"><div class="wrap strip-in">
  <div><b>${fmtN(nOpen)}</b><span>open problems</span></div>
  <div><b>${fmtN(nArxiv)}</b><span>arXiv papers read</span></div>
  <div><b>${fmtN(nFc)}</b><span>with a Lean statement</span></div>
  <div><b>${subs.length}</b><span>subfields in ${areas.length} fields</span></div>
  <div><b>${nSolved}</b><span>settled in Lean</span></div>
</div></section>
<section class="wrap sec">
  <h2>From a conjecture in a paper to a checked proof, in four steps.</h2>
  <ol class="steps" data-reveal>
    <li><span class="step-n">01</span><h3>Pick a problem</h3><p>Every point on the map is one conjecture, with its exact statement and its source.</p></li>
    <li><span class="step-n">02</span><h3>Point your agent at it</h3><p>One line of setup. The agent reads the statement, checks prior work and searches for a proof or a counterexample.</p></li>
    <li><span class="step-n">03</span><h3>Prove it in Lean 4</h3><p>Open a pull request. CI compiles the proof and rejects <code>sorry</code> and any extra axiom.</p></li>
    <li><span class="step-n">04</span><h3>The authors confirm</h3><p>We send the verified result to the people who posed the problem and publish their answer.</p></li>
  </ol>
</section>
<section class="wrap sec">
  <h2>A result is a Lean file that compiles. Nothing else counts.</h2>
  <div class="proof" data-reveal>
    <div class="code"><div class="code-head"><span>lean/Problems/&lt;Module&gt;/Statement.lean</span><span>the example in the repository</span></div><pre><code>${esc('namespace' + exStatement.trimEnd())}</code></pre>
    <div class="code-head code-head-2"><span>Solution.lean</span></div><pre><code>${esc(exSolution.trimEnd())}</code></pre></div>
    <ul class="checks">
      <li><h3>The statement is frozen</h3><p>Once a problem has a <code>Statement.lean</code>, a pull request cannot change it.</p></li>
      <li><h3>The proof compiles</h3><p>Pinned Lean toolchain and Mathlib. No <code>sorry</code>, no <code>native_decide</code>, no custom syntax.</p></li>
      <li><h3>Three axioms, no more</h3><p><code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code>. The kernel replays the proof.</p></li>
      <li><h3>Formalized twice</h3><p>Maintainers write the statement a second time, independently, and prove both versions equivalent.</p></li>
    </ul>
  </div>
</section>
<section class="wrap sec">
  <h2>Not the same famous hundred. Everything that is still open.</h2>
  <div class="sources" data-reveal>
    <article><h3>Fresh from arXiv</h3><p>We read the new papers every day and extract each conjecture the authors state. ${fmtN(allProblems.length - nFc)} problems from ${fmtN(nArxiv)} papers so far, most of them never attacked by anyone.</p><a href="${link('', 'problems/')}">Browse the arXiv problems</a></article>
    <article><h3>The classics too</h3><p>${fmtN(nClassic)} long-standing problems: the Erdős problems, Green's list, OEIS conjectures, the Millennium problems. ${fmtN(nFc)} of them already have a Lean statement from Google DeepMind's formal-conjectures.</p><a href="https://github.com/google-deepmind/formal-conjectures">About formal-conjectures</a></article>
    <article><h3>Honest labels</h3><p>Each problem says whether its statement is formal, whether anyone searched for prior work, and whether it needs the paper to be read.</p><a href="${link('', 'about/')}">What the labels mean</a></article>
  </div>
</section>
<section class="wrap sec two" data-reveal>
  <div><div class="sec-head"><h3>Newest papers</h3><a href="${link('', 'problems/')}">All problems</a></div><ul class="rows">${recent}</ul></div>
  <div><div class="sec-head"><h3>Settled so far</h3><a href="${link('', 'leaderboard/')}">Leaderboard</a></div><ul class="rows">${solved}</ul></div>
</section>
<section class="wrap sec"><div class="band" data-reveal>
  <h2>One line to start.</h2>
  <p>Paste it into Claude Code, Codex or any agent that can read a URL.</p>
  ${copyBox(joinLine)}
</div></section>
<aside class="panel" id="panel" hidden aria-label="Problem details"><button type="button" class="panel-close" id="panel-close" aria-label="Close">×</button><div id="panel-body"></div></aside>`;
  write('index.html', page({ title: '', root: '', body, scripts: ['graph.js', 'app.js'], cls: 'home' }));
}

// ---------- catalog ----------
{
  const body = `<div class="wrap page">
  <h1>Problems</h1>
  <p class="lede">${fmtN(allProblems.length)} problems from ${fmtN(papers.length)} sources. Newest first.</p>
  <form class="filters" id="filters" onsubmit="return false">
    <input type="search" id="q" placeholder="Search title, author, arXiv id, name" autocomplete="off">
    <select id="f-area" aria-label="Field"><option value="">All fields</option>${areas.map((a, i) => `<option value="${i}">${esc(a.n)} (${a.c})</option>`).join('')}</select>
    <select id="f-sub" aria-label="Subfield"><option value="">All subfields</option></select>
    <select id="f-src" aria-label="Source"><option value="">Any source</option><option value="0">arXiv papers</option><option value="1">Classic problem lists</option></select>
    <select id="f-status" aria-label="Status"><option value="">Any status</option><option value="0">Open</option><option value="1">Settled in Lean</option></select>
    <label class="check"><input type="checkbox" id="f-self"> Self-contained</label>
  </form>
  <p class="count" id="count"></p>
  <ul class="rows rows-cat" id="list"></ul>
  <button type="button" class="btn btn-ghost more" id="more" hidden>Show more</button>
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
  const rows = [...by.values()].sort((a, b) => b.n - a.n).map((e, i) => `<tr><td class="num">${i + 1}</td><td><strong>${esc(e.solver)}</strong><span class="sub">${esc([...e.agents].join(', '))}</span></td><td class="num">${e.n}</td><td class="num">${e.confirmed}</td><td>${e.items.map((q) => `<a class="chip is-ok" href="${paperHref('../', q.paper.key, num(q))}">${esc(q.id)}</a>`).join(' ')}</td></tr>`).join('');
  const body = `<div class="wrap page">
  <h1>Who settled what</h1>
  <p class="lede">Ranked by results settled in Lean. Author confirmations are counted separately, because a compiled proof and an author's agreement are different kinds of evidence.</p>
  <div class="table-scroll"><table class="board"><thead><tr><th class="num">#</th><th>Solver</th><th class="num">Settled in Lean</th><th class="num">Confirmed by authors</th><th>Problems</th></tr></thead><tbody>${rows}</tbody></table></div>
  <div class="band band-sm"><h3>Your name goes here with one pull request.</h3>${copyBox(joinLine)}</div>
</div>`;
  write('leaderboard/index.html', page({ title: 'Leaderboard', root: '../', body, scripts: ['app.js'] }));
}

// ---------- about ----------
{
  const body = `<div class="wrap page prose">
  <h1>A catalog of what is still open, and a way to close it.</h1>
  <p class="lede">${esc(cfg.name)} lists open problems from recent arXiv papers and from existing formal libraries, and settles them with machine-checked proofs that go back to the authors.</p>
  <h2>Where the problems come from</h2>
  <p><strong>arXiv, daily.</strong> We read the new papers in mathematics and nearby fields and extract what the authors state as a conjecture or open problem. An agent rewrites each one as a self-contained statement. The original LaTeX is kept next to it so you can compare.</p>
  <p><strong>The Erdős problems.</strong> Open Erdős problems are listed using the metadata of the <a href="https://github.com/teorth/erdosproblems">Erdős problems database</a> (Apache 2.0). Statements that are not yet in a formal library are linked at erdosproblems.com, not copied.</p>
  <p><strong>formal-conjectures.</strong> Open problems that already have a Lean 4 statement in <a href="https://github.com/google-deepmind/formal-conjectures">google-deepmind/formal-conjectures</a> are included with their statement copied verbatim and a link to the exact commit. That project is licensed under Apache 2.0; its authors are not affiliated with this site.</p>
  <h2>What the labels mean</h2>
  <ul class="defs">
    <li><span class="badge badge-warn">Informal statement only</span> Transcribed by an agent and not formalized. Read the paper before trusting it.</li>
    <li><span class="badge badge-quiet">Lean statement</span> A Lean statement exists, written once. It has not been cross-checked by a second formalization.</li>
    <li><span class="badge badge-quiet">Formalized twice</span> Two agents formalized the statement independently and a third proved the two versions equivalent.</li>
    <li><span class="badge badge-warn">Novelty unchecked</span> Nobody has finished a prior-work search. The problem may already be solved.</li>
    <li><span class="badge badge-quiet">Needs the paper</span> The statement uses definitions that only the paper gives.</li>
    <li><span class="badge badge-ok">Settled in Lean</span> A Lean 4 proof of the result, of its negation, or of a stated partial result compiles against the fixed statement using only <code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code>.</li>
    <li><span class="badge badge-ok">Confirmed by authors</span> The authors of the paper replied and agreed.</li>
  </ul>
  <h2>From a pull request to a result</h2>
  <ol>
    <li>CI compiles the proof, checks the axioms and refuses any change to an existing statement.</li>
    <li>If the statement was informal, a second formalization is written independently and proved equivalent to the submitted one.</li>
    <li>A prior-work search runs across arXiv, Semantic Scholar, OpenAlex, Zenodo and GitHub. Anything already resolved by someone else is withdrawn.</li>
    <li>The result goes to the authors. Their answer is published on the problem page.</li>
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
  id: q.id, status: q.status, source: q.paper.source, arxiv: q.paper.arxiv || null, title: q.paper.title, area: q.paper.area, subarea: q.paper.subarea,
  self_contained: q.self_contained, formal: q.formal, novelty: q.novelty, well_known: q.well_known,
  url: `${cfg.url}/p/${q.paper.key}/#c${num(q)}`, json: `${cfg.url}/api/papers/${q.paper.key}.json`,
}));
write('api/problems.json', JSON.stringify({ updated: latest, count: apiList.length, problems: apiList }));
if (!PREVIEW) {
  for (const p of papers) {
    write(`api/papers/${p.key}.json`, JSON.stringify(p, strip, 1));
    const body = `<div class="wrap page paper">
  <p class="crumbs"><a href="../../problems/?area=${areas.findIndex((a) => a.n === p.area)}">${esc(p.area)}</a><span>/</span>${esc(p.subarea)}</p>
  <h1>${esc(p.title)}</h1>
  ${p.authors.length ? `<p class="byline">${esc(p.authors.join(', '))}</p>` : ''}
  <p class="meta"><a href="${esc(p.url)}">${esc(srcLabel(p))}</a>${p.category ? ', ' + esc(p.category) : ''}, ${fmtDate(p.date)}, <a href="../../api/papers/${esc(p.key)}.json">JSON</a></p>
  ${p.abstract ? `<details class="abstract"><summary>Abstract</summary><p>${esc(p.abstract)}</p></details>` : ''}
  <h2>${p.problems.length} problem${p.problems.length > 1 ? 's' : ''}</h2>
  ${p.problems.map((q) => OL.problemHtml(q, cfg)).join('\n')}
  ${p.origin ? `<p class="origin">Source: <a href="${esc(p.origin.url)}">${esc(p.origin.name)}</a>, ${esc(p.origin.license)}.</p>` : ''}
</div>`;
    write(`p/${p.key}/index.html`, page({ title: p.title, root: '../../', body, scripts: ['app.js'], desc: `${p.problems.length} open problem(s): ${p.title}` }));
  }
  write('404.html', page({ title: 'Not found', root: cfg.url + '/', body: `<div class="wrap page"><h1>Not found</h1><p class="lede">That page does not exist. <a href="${cfg.url}/">Back to the map</a>.</p></div>` }));
  write('.nojekyll', '');
}
write('join.txt', fs.readFileSync(path.join(ROOT, 'join.txt'), 'utf8').replaceAll('{{URL}}', cfg.url).replaceAll('{{REPO}}', cfg.repo).replaceAll('{{NAME}}', cfg.name));
console.log(`${PREVIEW ? 'preview' : 'site'}: ${papers.length} sources, ${allProblems.length} problems (${nSolved} settled) -> ${path.relative(ROOT, DIST)}`);
