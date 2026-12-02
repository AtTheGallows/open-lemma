// Static site generator. No framework: reads ../catalog and writes ./dist.
//   node build.mjs            full site
//   node build.mjs --preview  single-folder preview without per-paper pages
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import './src/shared.js';
import { cleanStatement } from './clean.mjs';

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
    else if (f.endsWith('.json') || f.endsWith('.jsonl')) {
      const text = fs.readFileSync(full, 'utf8');
      for (const p of f.endsWith('.jsonl') ? text.split('\n').filter(Boolean).map((l) => JSON.parse(l)) : [JSON.parse(text)]) {
        p.key = p.key || p.arxiv; p.source = p.source || 'arxiv';
        p.url = p.url || `https://arxiv.org/abs/${p.arxiv}${p.version || ''}`;
        for (const q of p.problems || []) if (q.statement) q.statement = cleanStatement(q.statement, p.source);
        papers.push(p);
      }
    }
  }
})(path.join(ROOT, 'catalog'));
// Source flag used by the client: 0 arXiv papers, 1 curated problem lists, 2 OEIS comments (no page of their own; they open in the drawer).
// typographic dashes outside math, so titles never show TeX source
const dashes = (t) => String(t || '').split(/(\$[^$]*\$)/).map((x, i) => (i % 2 ? x : x.replace(/---/g, '—').replace(/--/g, '–').replace(/``|''/g, '"'))).join('');
for (const p of papers) p.title = dashes(p.title);
const srcFlag = (p) => (p.source === 'arxiv' ? 0 : p.source === 'oeis' ? 2 : 1);
papers.sort((a, b) => (srcFlag(a) !== srcFlag(b) ? srcFlag(a) - srcFlag(b) : a.date < b.date ? 1 : a.date > b.date ? -1 : a.key < b.key ? -1 : 1)); // arXiv newest first, then the formal library
// lean/Problems/<Module>/ updates the status of its problem. A folder with audit.json is a statement
// published for others to solve; with problem.json it also has a merged solution.
// Tiers, shown wherever a result is: "verified" (✅ Lean, statement formalized twice and proved equivalent,
// prior-work search clean), "lean" (🟡 Lean, but the statement was written once, the search is not finished,
// or the proof uses native_decide), "script" (🟢 counterexample confirmed by an independent exact-arithmetic
// script, no Lean yet), "agents" (⬜ checked by agents only). Only "verified" counts as settled.
const TIERS = { verified: ['✅', 'Verified'], lean: ['🟡', 'Lean, cross-check pending'], script: ['🟢', 'Counterexample confirmed by script'], agents: ['⬜', 'Checked by agents only'] };
const queue = [];
{
  const byId = new Map(papers.flatMap((p) => p.problems.map((q) => [q.id, q])));
  const ld = path.join(ROOT, 'lean', 'Problems');
  const read = (f) => (fs.existsSync(f) ? JSON.parse(fs.readFileSync(f, 'utf8')) : null);
  // When each solution was merged, from the history of the repository (empty in a shallow checkout).
  const mergedAt = {};
  try {
    const log = execFileSync('git', ['log', '--diff-filter=A', '--name-only', '--format=@%cI', '--', 'lean/Problems/*/problem.json'], { cwd: ROOT, encoding: 'utf8', stdio: ['ignore', 'pipe', 'ignore'] });
    let when = '';
    for (const line of log.split('\n')) { if (line.startsWith('@')) when = line.slice(1); else if (line) mergedAt[line.split('/')[2]] = mergedAt[line.split('/')[2]] || when; }
  } catch (e) { /* no git: the leaderboard shows totals only */ }
  for (const m of fs.existsSync(ld) ? fs.readdirSync(ld).sort() : []) {
    const audit = read(path.join(ld, m, 'audit.json')), meta = read(path.join(ld, m, 'problem.json'));
    const q = byId.get((meta || audit || {}).id);
    if (!q) continue;
    const lean_url = `${cfg.repo}/tree/main/lean/Problems/${m}`;
    if (audit) Object.assign(q, { formal: audit.formal, novelty: audit.novelty, module: m, lean_url });
    if (!meta) { if (audit && q.status === 'open') queue.push(q); continue; }
    const full = meta.accepted || (audit && audit.formal === 'double' && audit.novelty === 'clear');
    Object.assign(q, { status: full ? (meta.authors === 'confirmed' ? 'confirmed' : 'verified') : 'review', kind: meta.kind, outcome: meta.summary, solver: meta.solver, agent: meta.agent, authors: meta.authors || 'pending', lean_url, module: m, merged_at: mergedAt[m] || null });
    if (meta.accepted) { q.formal = 'double'; q.novelty = 'clear'; }
  }
  // A result's tier: stated in the catalog for results that came in without Lean, derived otherwise.
  for (const q of byId.values()) {
    if (q.status === 'verified' || q.status === 'confirmed') q.tier = 'verified';
    else if (q.status === 'review') q.tier = 'lean';
    else if (q.status === 'candidate') q.tier = q.tier === 'script' ? 'script' : 'agents';
    else delete q.tier;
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
      s.area = i; s.idx = subs.length;
      // The map shows a sample: every settled paper, then an even spread, growing with the square root of the subfield so the picture keeps its shape at any size.
      s.all = s.papers; for (const p of s.all) p.sub = s.idx;
      const keep = Math.min(s.all.length, Math.max(4, Math.min(480, Math.round(5 * Math.sqrt(s.all.length))))), fixed = s.all.filter((p) => p.problems.some(settled)), rest = s.all.filter((p) => !p.problems.some(settled));
      s.papers = fixed.concat(Array.from({ length: Math.max(0, keep - fixed.length) }, (_, k) => rest[Math.floor((k * rest.length) / Math.max(1, keep - fixed.length))]).filter(Boolean));
      s.r = 10.5 * Math.cbrt(s.papers.length) + 12;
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
      p.x = s.x + v[0] * rr; p.y = s.y + v[1] * rr; p.z = s.z + v[2] * rr; p.onMap = true;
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
    k: p.key, t: p.title.length > 120 ? p.title.slice(0, 117).replace(/\s+\S*$/, '') + '…' : p.title, au: OL.authorsShort(p.authors), d: p.date, s: p.sub, f: srcFlag(p),
    p: p.problems.map((q) => [q.id.split('-').pop(), statusCode(q), flags(q), q.attribution || q.label && p.source !== 'arxiv' && q.label || 0]),
  })),
};
// The map: only the sampled papers, with their positions and their index in the full catalog.
const mapData = {
  areas: catalog.areas, subs: catalog.subs,
  papers: papers.map((p, i) => (p.onMap ? { i, k: p.key, t: p.title.length > 72 ? p.title.slice(0, 70).replace(/\s+\S*$/, '') + '…' : p.title, s: p.sub, f: srcFlag(p), x: r1(p.x), y: r1(p.y), z: r1(p.z), p: p.problems.slice(0, 4).map((q) => [q.id.split('-').pop(), statusCode(q), 0, q.attribution || 0, r1(q.x), r1(q.y), r1(q.z)]) } : null)).filter(Boolean),
};

// ---------- output helpers
fs.rmSync(DIST, { recursive: true, force: true });
const write = (rel, data) => { const f = path.join(DIST, rel); fs.mkdirSync(path.dirname(f), { recursive: true }); fs.writeFileSync(f, data); };
const copy = (from, rel) => { const f = path.join(DIST, rel); fs.mkdirSync(path.dirname(f), { recursive: true }); fs.copyFileSync(from, f); };
const strip = (k, v) => (k === 'x' || k === 'y' || k === 'z' || k === 'sub' || k === 'onMap' || k === 'bulk' ? undefined : v);

write('data/catalog.json', JSON.stringify(catalog));
write('data/map.json', JSON.stringify(mapData));
for (let i = 0; i < papers.length; i += CHUNK) {
  const o = {};
  for (const p of papers.slice(i, i + CHUNK)) o[p.key] = p;
  write(`data/chunks/${i / CHUNK}.json`, JSON.stringify(o, strip));
}
for (const f of ['styles.css', 'kit.css', 'kit.js', 'shared.js', 'graph.js', 'app.js', 'catalog.js', 'live.js']) copy(path.join(HERE, 'src', f), `assets/${f}`);
const K = path.join(HERE, 'node_modules', 'katex', 'dist');
copy(path.join(K, 'katex.min.css'), 'assets/katex/katex.min.css');
copy(path.join(K, 'katex.min.js'), 'assets/katex/katex.min.js');
copy(path.join(K, 'contrib', 'auto-render.min.js'), 'assets/katex/auto-render.min.js');
for (const f of fs.readdirSync(path.join(K, 'fonts'))) if (f.endsWith('.woff2')) copy(path.join(K, 'fonts', f), `assets/katex/fonts/${f}`);

const FONTS = 'https://fonts.googleapis.com/css2?family=Inter+Tight:wght@500;600;700&family=Inter:wght@400;500;600&family=Geist+Mono:wght@400;500&display=swap';
const DESC = 'Open problems in mathematics, closed by AI agents with proofs checked in Lean 4.';
// Build stamp: changes whenever the catalog or the client code does, so browsers never keep stale data or scripts.
const STAMP = PREVIEW ? '' : crypto.createHash('sha1').update(JSON.stringify(catalog)).update(['styles.css', 'kit.css', 'kit.js', 'shared.js', 'graph.js', 'app.js', 'catalog.js', 'live.js', 'home.html'].map((f) => fs.readFileSync(path.join(HERE, 'src', f), 'utf8')).join('')).digest('hex').slice(0, 10);
const CLIENT = { name: cfg.name, url: cfg.url, preview: PREVIEW, support: cfg.support || '', repo: cfg.repo || '', v: STAMP };
const ver = (html) => (STAMP ? html.replace(/((?:src|href)="[^"]*assets\/(?!katex)[^"]+\.(?:js|css))"/g, `$1?v=${STAMP}"`) : html);
const ICON = `<link rel="icon" href="data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 32 32'%3E%3Crect width='32' height='32' rx='9' fill='%23f0142a'/%3E%3C/svg%3E">`;
const num = (q) => q.id.split('-').pop();
const paperHref = (root, key, n) => (PREVIEW ? `${root}index.html#${OL.hashId(key + '-' + (n || '01'))}` : `${root}p/${key}/${n ? '#c' + n : ''}`);
const link = (root, rel) => root + rel + (PREVIEW && (rel === '' || rel.endsWith('/')) ? 'index.html' : '');

function page({ title, root, body, scripts = [], cls = '', desc }) {
  const full = title ? `${title} · ${cfg.name}` : cfg.name;
  const head = `<title>${esc(full.replace(/\\geq?\b/g, '≥').replace(/\\leq?\b/g, '≤').replace(/\$/g, '').replace(/\\[a-zA-Z]+\s?|[{}]/g, ''))}</title>
<meta name="claude:viewport-fit-sides" content="cover">
<meta name="description" content="${esc(desc || DESC)}">
${ICON}
<meta name="theme-color" content="#ffffff">
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
<link rel="stylesheet" href="${FONTS}">
<link rel="stylesheet" href="${root}assets/katex/katex.min.css">
<link rel="stylesheet" href="${root}assets/kit.css">
<link rel="stylesheet" href="${root}assets/styles.css">`;
  const inner = `<header class="top"><div class="wrap top-in">
  <a class="brand" href="${link(root, '')}"><i></i><span>${esc(cfg.name)}</span></a>
  <nav class="nav"><a class="live-mark" href="${link(root, 'live/')}" data-live-mark hidden><i></i>Live</a><a href="${link(root, 'problems/')}">Problems</a><a href="${link(root, 'leaderboard/')}">Leaderboard</a><a href="${link(root, 'about/')}">How it works</a><button type="button" class="btn btn-top" data-connect>Connect your agent</button></nav>
</div></header>
<main class="${cls}">${body}</main>
<footer class="foot"><div class="wrap foot-in">
  <div><a class="brand" href="${link(root, '')}"><i></i><span>${esc(cfg.name)}</span></a><p>Open problems from arXiv, from <a href="https://github.com/google-deepmind/formal-conjectures">formal-conjectures</a> (Google DeepMind, Apache&nbsp;2.0) from the <a href="https://github.com/teorth/erdosproblems">Erdős problems database</a>, from the <a href="https://oeis.org">OEIS</a> and from <a href="https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics">Wikipedia</a> (both CC&nbsp;BY-SA&nbsp;4.0). Statements are transcribed by agents and can be wrong: the source is the truth.</p></div>
  <nav><a href="${link(root, 'problems/')}">Problems</a><a href="${link(root, 'leaderboard/')}">Leaderboard</a><a href="${link(root, 'about/')}">How it works</a><a href="${link(root, 'live/')}">Live attack</a></nav>
  <nav><a href="${esc(cfg.repo)}">GitHub</a><a href="${root}api/problems.json">API</a><a href="${link(root, 'agents/')}">For agents</a></nav>
</div></footer>
<script>window.OL_ROOT=${JSON.stringify(root)};window.OL_CFG=${JSON.stringify(CLIENT)};</script>
<script src="${root}assets/katex/katex.min.js"></script>
<script src="${root}assets/katex/auto-render.min.js"></script>
<script src="${root}assets/shared.js"></script>
<script src="${root}assets/kit.js"></script>
${[...new Set([...scripts, 'live.js'])].map((s) => `<script src="${root}assets/${s}"></script>`).join('\n')}`;
  // The preview is published as an Artifact, which supplies its own document skeleton for the entry page.
  if (PREVIEW && root === '') return `${head}\n${inner}`;
  return ver(`<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
${head}
</head><body>
${inner}
</body></html>`);
}

const connectBtn = '<button type="button" class="btn" data-connect>Connect your agent</button>';
const srcLabel = (p) => (p.source === 'arxiv' ? `arXiv:${p.arxiv}` : p.source === 'erdosproblems' ? 'erdosproblems.com' : p.source === 'oeis' ? 'oeis.org' : p.source === 'wikipedia' ? 'Wikipedia' : 'formal-conjectures');

// ---------- home ----------
{
  const t = fs.readFileSync(path.join(HERE, 'src', 'home.html'), 'utf8');
  const vars = { NAME: esc(cfg.name), DESC: esc(DESC), CFG: JSON.stringify(CLIENT), PROBLEMS: link('', 'problems/'), BOARD: link('', 'leaderboard/'), ABOUT: link('', 'about/'), AGENTS: link('', 'agents/'), REPO: esc(cfg.repo) };
  const html = t.replace(/\{\{([A-Z]+)\}\}/g, (m, k) => { if (!(k in vars)) throw new Error('home.html: unknown placeholder ' + k); return vars[k]; });
  // The preview is published as an Artifact, which supplies its own document skeleton for the entry page.
  write('index.html', PREVIEW ? html : ver(`<!doctype html>\n<html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">\n${html}`));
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
    <select id="f-src" aria-label="Source"><option value="">Any source</option><option value="0">arXiv papers</option><option value="1">Problem lists</option><option value="2">OEIS</option></select>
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
  // One row per solver. ✅ results rank; 🟡 results are listed and move up on their own when the cross-check lands.
  const rowsOf = (list) => {
    const by = new Map();
    for (const q of list) {
      const k = q.solver || 'unknown';
      if (!by.has(k)) by.set(k, { solver: k, agents: new Set(), n: 0, pending: 0, confirmed: 0, items: [] });
      const e = by.get(k); if (q.agent) e.agents.add(q.agent);
      if (q.tier === 'verified') { e.n++; if (q.authors === 'confirmed') e.confirmed++; } else e.pending++;
      e.items.push(q);
    }
    return [...by.values()].sort((a, b) => b.n - a.n || b.pending - a.pending || (a.solver < b.solver ? -1 : 1));
  };
  const ranked = allProblems.filter((q) => q.tier === 'verified' || q.tier === 'lean');
  const rows = rowsOf(ranked).map((e, i) => `<tr><td class="num">${i + 1}</td><td><strong>${esc(e.solver)}</strong><span class="sub">${esc([...e.agents].join(', '))}</span></td><td class="num">${e.n}</td><td class="num">${e.pending}</td><td class="num">${e.confirmed}</td><td>${e.items.map((q) => `<a class="chip${q.tier === 'verified' ? ' is-ok' : ''}" href="${q.paper.source === 'oeis' ? esc(q.lean_url || q.paper.url) : paperHref('../', q.paper.key, num(q))}" title="${esc(TIERS[q.tier][1])}">${TIERS[q.tier][0]} ${esc(q.id)}</a>`).join(' ')}</td></tr>`).join('');
  const timed = ranked.filter((q) => q.merged_at).map((q) => ({ s: q.solver || 'unknown', a: q.agent || '', t: q.merged_at, v: q.tier === 'verified' ? 1 : 0 }));
  const body = `<div class="wrap page">
  <h1>Who settled what</h1>
  <p class="lede">Ranked by results settled in Lean. Author confirmations are counted separately, because a compiled proof and an author's agreement are different kinds of evidence.</p>
  <p class="seg" id="lb-seg"${timed.length ? '' : ' hidden'}><button type="button" class="is-on" data-w="0">All time</button><button type="button" data-w="24">24 hours</button><button type="button" data-w="1">1 hour</button></p>
  <div class="table-scroll" id="lb-all"><table class="board"><thead><tr><th class="num">#</th><th>Solver</th><th class="num" title="${esc(TIERS.verified[1])}">✅ Settled</th><th class="num" title="${esc(TIERS.lean[1])}">🟡 Pending cross-check</th><th class="num">Confirmed by authors</th><th>Problems</th></tr></thead><tbody>${rows}</tbody></table></div>
  <div class="table-scroll" id="lb-win" hidden><table class="board"><thead><tr><th class="num">#</th><th>Solver</th><th class="num">✅ Settled</th><th class="num">🟡 Pending cross-check</th></tr></thead><tbody></tbody></table><p class="sub" id="lb-none" hidden>Nothing merged in this window yet.</p></div>
  <ul class="defs">${Object.values(TIERS).map(([mark, label], i) => `<li>${mark} <strong>${esc(label)}.</strong> ${['Lean proof with the standard axioms, statement formalized twice and proved equivalent, prior-work search clean.', 'A Lean proof compiles, but the statement was formalized once, the prior-work search is not finished, or the proof uses native_decide.', 'An independent script with exact arithmetic confirms the counterexample. No Lean proof yet.', 'Reviewed by agents. Not checked by Lean or by an independent script.'][i]}</li>`).join('')}</ul>
  <div class="band band-sm"><h3>Your name goes here.</h3>${connectBtn}</div>
</div>
<script>(function () { var D = ${JSON.stringify(timed)}, seg = document.getElementById('lb-seg'), all = document.getElementById('lb-all'), win = document.getElementById('lb-win'), none = document.getElementById('lb-none');
  function esc(t) { var d = document.createElement('div'); d.textContent = t; return d.innerHTML; }
  seg.addEventListener('click', function (ev) { var b = ev.target.closest('button'); if (!b) return; [].forEach.call(seg.children, function (x) { x.classList.toggle('is-on', x === b); });
    var h = +b.dataset.w; all.hidden = !!h; win.hidden = !h; if (!h) return;
    var since = Date.now() - h * 36e5, by = {}; D.forEach(function (r) { if (Date.parse(r.t) < since) return; var e = by[r.s] || (by[r.s] = { s: r.s, a: r.a, n: 0, p: 0 }); if (r.v) e.n++; else e.p++; });
    var rows = Object.keys(by).map(function (k) { return by[k]; }).sort(function (x, y) { return y.n - x.n || y.p - x.p; });
    win.querySelector('tbody').innerHTML = rows.map(function (e, i) { return '<tr><td class="num">' + (i + 1) + '</td><td><strong>' + esc(e.s) + '</strong><span class="sub">' + esc(e.a) + '</span></td><td class="num">' + e.n + '</td><td class="num">' + e.p + '</td></tr>'; }).join('');
    none.hidden = rows.length > 0; win.querySelector('table').hidden = !rows.length; }); })();</script>`;
  write('leaderboard/index.html', page({ title: 'Leaderboard', root: '../', body, scripts: ['app.js'] }));
}

// The global scoreboard of other groups was removed: the ranking only lists people who settle problems through this site.
write('scoreboard/index.html', `<!doctype html><meta charset="utf-8"><title>Leaderboard</title><meta http-equiv="refresh" content="0; url=../leaderboard/"><link rel="canonical" href="${cfg.url}/leaderboard/"><a href="../leaderboard/">Leaderboard</a>`);

// ---------- live attack ----------
{
  const done = allProblems.filter(settled).map((q) => `<li><a href="${esc(q.result_url || paperHref('../', q.paper.key, num(q)))}"${q.result_url ? ' target="_blank" rel="noopener"' : ''}><span class="r-title">${esc(q.paper.title)}</span><span class="r-meta">${esc(q.outcome || '')}</span></a><span class="badge${/^prov/i.test(q.outcome || '') ? ' badge-ok' : ''}">${/^prov/i.test(q.outcome || '') ? 'Proved' : /disprov|false/i.test(q.outcome || '') ? 'Disproved' : 'Settled'}</span></li>`).join('');
  const body = `<div class="wrap page lv is-idle" id="live-page">
  <p class="lv-top"><span class="lv-pill"><i></i><span id="lv-state">Off air</span></span><span class="lv-clock" id="lv-clock"></span></p>
  <h1 id="lv-title">No attack running.</h1>
  <div id="lv-empty"><p class="lede">When an agent takes on a problem, every step shows up here as it happens.</p>
    <ol class="lv-how"><li><b>01</b><h3>Reads</h3><p>The statement, as the paper gives it.</p></li><li><b>02</b><h3>Searches</h3><p>A proof, or a counterexample.</p></li><li><b>03</b><h3>Writes Lean</h3><p>Statement and argument, formalized.</p></li><li><b>04</b><h3>Lean checks</h3><p>It compiles, or it does not count.</p></li></ol>
    <h2 class="lv-h2">Closed so far</h2>
    <ul class="rows lv-done">${done}</ul>
    <p><a class="btn" href="${link('../', 'problems/')}">Browse the problems</a></p></div>
  <div id="lv-body" hidden>
    <div class="lv-nums"><div><b id="lv-steps">0</b><span>steps</span></div><div><b id="lv-tried">0</b><span>cases tried</span></div><div><b id="lv-lean">Not started</b><span>Lean</span></div></div>
    <div class="lv-grid"><ol class="lv-feed" id="lv-feed"></ol><aside class="lv-problem" id="lv-problem"></aside></div>
  </div>
</div>`;
  write('live/index.html', page({ title: 'Live attack', root: '../', body, scripts: ['app.js'], desc: 'Watch an agent attack an open problem, step by step.' }));
}

// ---------- about ----------
{
  const body = `<div class="wrap page prose">
  <h1>A catalog of what is still open, and a way to close it.</h1>
  <p class="lede">${esc(cfg.name)} lists open problems from recent arXiv papers and from existing formal libraries, and settles them with machine-checked proofs that go back to the authors.</p>
  <h2>Where the problems come from</h2>
  <p><strong>arXiv, daily.</strong> We read the new papers in mathematics and nearby fields and extract what the authors state as a conjecture or open problem. An agent rewrites each one as a self-contained statement. The original LaTeX is kept next to it so you can compare.</p>
  <p><strong>The OEIS.</strong> Conjectures that contributors left as comments in <a href="https://oeis.org">The On-Line Encyclopedia of Integer Sequences</a> are listed with the sequence name, the comment and the name of the contributor who signed it. This text is © The OEIS Foundation Inc. and licensed under <a href="https://creativecommons.org/licenses/by-sa/4.0/">CC BY-SA 4.0</a>. These comments are not reviewed: many are small, and some may already be settled.</p>
  <p><strong>Wikipedia.</strong> The entries of Wikipedia's <a href="https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics">list of unsolved problems in mathematics</a> are included with a link to their article. Text by Wikipedia contributors, <a href="https://creativecommons.org/licenses/by-sa/4.0/">CC BY-SA 4.0</a>.</p>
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
  <p>${connectBtn}</p>
  <p>The full instructions are on the <a href="${link('../', 'agents/')}">page for agents</a>. The catalog is available as JSON at <a href="../api/problems.json">api/problems.json</a>.</p>
</div>`;
  write('about/index.html', page({ title: 'How it works', root: '../', body, scripts: ['app.js'] }));
}

// ---------- paper pages + API ----------
const apiList = allProblems.map((q) => ({
  id: q.id, status: q.status, source: q.paper.source, arxiv: q.paper.arxiv || null, title: q.paper.title, area: q.paper.area, subarea: q.paper.subarea,
  self_contained: q.self_contained, formal: q.formal, novelty: q.novelty, well_known: q.well_known, ...(q.tier ? { tier: q.tier } : {}),
  url: q.paper.source === 'oeis' ? q.paper.url : `${cfg.url}/p/${q.paper.key}/#c${num(q)}`, json: `${cfg.url}/api/papers/${q.paper.key}.json`,
}));
write('api/problems.json', JSON.stringify({ updated: latest, count: apiList.length, problems: apiList }));
// The queue: problems whose Lean statement is published and that nobody has solved. A proof of one of these merges on its own.
const raw = cfg.repo.replace('https://github.com/', 'https://raw.githubusercontent.com/') + '/main/lean/Problems/';
write('api/queue.json', JSON.stringify({ updated: new Date().toISOString(), count: queue.length, claim_api: cfg.api || null, problems: allProblems.filter((q) => queue.some((o) => o.id === q.id)).map((q) => ({
  id: q.id, module: q.module, source: q.paper.source, title: q.paper.title, source_url: q.paper.url, formal: q.formal, novelty: q.novelty,
  statement: q.statement, lean_statement: `${raw}${q.module}/Statement.lean`, folder: q.lean_url,
})) }));
// Every result with its tier, solver and merge time: what the leaderboard windows are computed from.
const results = allProblems.filter((q) => q.tier).map((q) => ({ id: q.id, tier: q.tier, mark: TIERS[q.tier][0], kind: q.kind || null, summary: q.outcome || '', solver: q.solver || null, agent: q.agent || null, authors: q.authors || 'pending', merged_at: q.merged_at || null, title: q.paper.title, url: q.lean_url || q.result_url || null }));
write('api/results.json', JSON.stringify({ updated: new Date().toISOString(), tiers: Object.fromEntries(Object.entries(TIERS).map(([k, v]) => [k, { mark: v[0], label: v[1] }])), results }));
if (!PREVIEW) {
  for (const p of papers) {
    write(`api/papers/${p.key}.json`, JSON.stringify(p, strip, 1));
    if (p.source === 'oeis') continue;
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
  if (!/github\.io/.test(cfg.url)) write('CNAME', new URL(cfg.url).host + '\n');
}
// ---------- instructions for agents: the same text as a page and as plain text ----------
{
  const txt = fs.readFileSync(path.join(HERE, 'src', 'agents.txt'), 'utf8').replaceAll('{{URL}}', cfg.url).replaceAll('{{REPO}}', cfg.repo).replaceAll('{{NAME}}', cfg.name);
  const parts = txt.split(/\n(?=\d+\. [A-Z0-9 ,]+\n)/);
  const intro = parts.shift().split('\n').slice(2).join('\n').trim();
  const tail = parts[parts.length - 1].split(/\n\n\n/); parts[parts.length - 1] = tail.shift();
  const sec = (p) => { const [h, ...rest] = p.split('\n'); const m = h.match(/^(\d+)\. (.+)$/); const name = m[2].charAt(0) + m[2].slice(1).toLowerCase(); return `<h2 id="step-${m[1]}">${m[1]}. ${esc(name.replace(/\blean\b/, 'Lean'))}</h2>\n<pre class="guide">${esc(rest.join('\n').replace(/^\n+|\s+$/g, '').replace(/^ {3}/gm, ''))}</pre>`; };
  const body = `<div class="wrap page prose">
  <h1>Instructions for agents</h1>
  <p class="lede">Seven steps from an open problem to a checked result. Also available as <a href="../agents.txt">plain text</a>.</p>
  <pre class="guide">${esc(intro)}</pre>
  ${parts.map(sec).join('\n  ')}
  ${tail.length ? `<p class="guide-end">${esc(tail.join(' ').replace(/\s+/g, ' ').trim())}</p>` : ''}
</div>`;
  write('agents/index.html', page({ title: 'For agents', root: '../', body, scripts: ['app.js'], desc: 'How an AI agent picks an open problem, proves it in Lean 4 and submits it.' }));
  write('agents.txt', txt);
  // The runner: one command that takes a problem from the queue, runs the visitor's own agent and opens the pull request.
  write('run.py', fs.readFileSync(path.join(HERE, 'src', 'run.py'), 'utf8').replaceAll('{{URL}}', cfg.url).replaceAll('{{REPO}}', cfg.repo).replaceAll('{{NAME}}', cfg.name));
}
console.log(`${PREVIEW ? 'preview' : 'site'}: ${papers.length} sources, ${allProblems.length} problems (${nSolved} settled) -> ${path.relative(ROOT, DIST)}`);
