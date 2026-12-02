/* The map: Mathematics at the centre, areas, subareas, papers on sunflower spirals, problems as leaves. Canvas 2D. */
(function () {
  const OL = window.OL, root = window.OL_ROOT || '';
  OL.data = fetch(root + 'data/catalog.json').then(function (r) { return r.json(); });
  const cv = document.getElementById('graph');
  if (!cv) return;
  const ctx = cv.getContext('2d'), tip = document.getElementById('tip'), hint = document.getElementById('hint');
  const reduce = window.matchMedia('(prefers-reduced-motion: reduce)').matches;
  let cat, W = 0, H = 0, dpr = 1, view = { k: 0.3, x: 0, y: 0 }, target = null, grow = reduce ? 1 : 0, t0 = 0;
  let hover = null, selected = -1, colors = {}, grid = new Map(), maxR = 1, needs = true, moved = false;
  const CELL = 24;

  function readColors() {
    const cs = getComputedStyle(document.documentElement), g = function (n) { return cs.getPropertyValue(n).trim(); };
    colors = { bg: g('--bg'), ink: g('--ink'), muted: g('--muted'), line: g('--line'), ok: g('--leaf-ok'), h: [] };
    for (let i = 0; i < 10; i++) colors.h.push(g('--h' + i));
    needs = true;
  }
  function resize() {
    const r = cv.getBoundingClientRect();
    dpr = Math.min(window.devicePixelRatio || 1, 2);
    W = r.width; H = r.height; cv.width = Math.round(W * dpr); cv.height = Math.round(H * dpr);
    needs = true;
  }
  // Region of the canvas the map should occupy: on wide screens the left side holds the copy.
  function region() { return W >= 860 ? { x0: Math.max(W * 0.37, (W - Math.min(W, 1120)) / 2 + 440), x1: W - 10, y0: 8, y1: H - 40 } : { x0: 6, x1: W - 6, y0: 6, y1: H - 6 }; }
  function fitTo(cx, cy, r, animate) {
    const g = region(), k = Math.min((g.x1 - g.x0) / (2 * r), (g.y1 - g.y0) / (2 * r));
    const v = { k: Math.max(0.12, Math.min(k, 9)), x: 0, y: 0 };
    v.x = (g.x0 + g.x1) / 2 - cx * v.k; v.y = (g.y0 + g.y1) / 2 - cy * v.k;
    if (animate && !reduce) target = v; else { view = v; target = null; }
    needs = true;
  }
  let box = [0, 0, 1, 1];
  const fitAll = function (a) {
    const g = region(), pad = 26, lab = W >= 860 ? 140 : 14; // room for the area names on the rim
    const k = Math.min((g.x1 - g.x0 - 2 * lab) / (box[2] - box[0]), (g.y1 - g.y0 - 2 * pad) / (box[3] - box[1]));
    const v = { k: k, x: (g.x0 + g.x1) / 2 - (box[0] + box[2]) / 2 * k, y: (g.y0 + g.y1) / 2 - (box[1] + box[3]) / 2 * k };
    if (a && !reduce) target = v; else { view = v; target = null; }
    needs = true;
  };
  const sx = function (x) { return x * view.k + view.x; }, sy = function (y) { return y * view.k + view.y; };

  function build() {
    cat.subs.forEach(function (s) { maxR = Math.max(maxR, Math.hypot(s.x, s.y) + s.r); });
    cat.areas.forEach(function (a) { maxR = Math.max(maxR, Math.hypot(a.lx, a.ly) + 10); });
    box = [1e9, 1e9, -1e9, -1e9];
    const grow = function (x, y, r) { box[0] = Math.min(box[0], x - r); box[1] = Math.min(box[1], y - r); box[2] = Math.max(box[2], x + r); box[3] = Math.max(box[3], y + r); };
    cat.subs.forEach(function (s) { grow(s.x, s.y, s.r); }); cat.areas.forEach(function (a) { grow(a.lx, a.ly, 0); });
    cat.papers.forEach(function (p, i) {
      const add = function (x, y, j) { const key = Math.floor(x / CELL) + ',' + Math.floor(y / CELL); let c = grid.get(key); if (!c) grid.set(key, c = []); c.push([x, y, i, j]); };
      add(p.x, p.y, -1); p.p.forEach(function (q, j) { add(q[4], q[5], j); });
    });
  }
  function pick(mx, my) {
    const wx = (mx - view.x) / view.k, wy = (my - view.y) / view.k, rad = Math.max(9 / view.k, 3.2);
    let best = null, bd = rad * rad;
    for (let gx = Math.floor((wx - rad) / CELL); gx <= Math.floor((wx + rad) / CELL); gx++) for (let gy = Math.floor((wy - rad) / CELL); gy <= Math.floor((wy + rad) / CELL); gy++) {
      const c = grid.get(gx + ',' + gy); if (!c) continue;
      for (const n of c) { const d = (n[0] - wx) * (n[0] - wx) + (n[1] - wy) * (n[1] - wy); if (d < bd) { bd = d; best = { type: 'paper', i: n[2], j: n[3] }; } }
    }
    if (best) return best;
    for (let i = 0; i < cat.areas.length; i++) { const a = cat.areas[i]; if (Math.hypot(a.x - wx, a.y - wy) < 12 / view.k * 0.6 + 6 || (Math.abs(a.lx - wx) < 70 / view.k && Math.abs(a.ly - wy) < 12 / view.k)) return { type: 'area', i: i }; }
    for (let i = 0; i < cat.subs.length; i++) { const s = cat.subs[i]; if (Math.hypot(s.x - wx, s.y - wy) < s.r) return { type: 'sub', i: i }; }
    return null;
  }

  function label(text, x, y, font, color, align) {
    ctx.font = font; ctx.textAlign = align || 'center'; ctx.textBaseline = 'middle';
    ctx.lineWidth = 4; ctx.strokeStyle = colors.bg; ctx.lineJoin = 'round'; ctx.strokeText(text, x, y);
    ctx.fillStyle = color; ctx.fillText(text, x, y);
  }
  function draw(now) {
    if (grow < 1) { if (!t0) t0 = now; const t = Math.min(1, (now - t0) / 1700); grow = 1 - Math.pow(1 - t, 3); needs = true; }
    if (target) {
      const e = 0.16; view.k += (target.k - view.k) * e; view.x += (target.x - view.x) * e; view.y += (target.y - view.y) * e;
      if (Math.abs(target.k - view.k) < 0.001 * view.k && Math.abs(target.x - view.x) < 0.4 && Math.abs(target.y - view.y) < 0.4) { view = target; target = null; }
      needs = true;
    }
    if (needs && cat) { needs = false; paint(); }
    requestAnimationFrame(draw);
  }
  function paint() {
    const k = view.k, lim = grow * (maxR + 40), body = getComputedStyle(document.body).fontFamily;
    const display = '"Bricolage Grotesque", ' + body;
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0); ctx.clearRect(0, 0, W, H);
    const hovArea = hover && hover.type === 'area' ? hover.i : hover && hover.type === 'sub' ? cat.subs[hover.i].a : -1;
    const vis = function (x, y, pad) { const X = sx(x), Y = sy(y); return X > -pad && X < W + pad && Y > -pad && Y < H + pad; };

    // trunk: centre -> areas -> subareas
    ctx.lineCap = 'round';
    cat.areas.forEach(function (a, i) {
      if (Math.hypot(a.x, a.y) > lim) return;
      ctx.strokeStyle = colors.h[i % 10]; ctx.globalAlpha = 0.75; ctx.lineWidth = Math.max(1.2, Math.sqrt(a.c) * 0.11 * Math.sqrt(k) * 2.4);
      ctx.beginPath(); ctx.moveTo(sx(0), sy(0)); ctx.lineTo(sx(a.x), sy(a.y)); ctx.stroke();
    });
    cat.subs.forEach(function (s) {
      const a = cat.areas[s.a], d = Math.hypot(s.x, s.y); if (d > lim) return;
      ctx.strokeStyle = colors.h[s.a % 10]; ctx.globalAlpha = hovArea === s.a ? 0.9 : 0.5; ctx.lineWidth = Math.max(0.8, Math.sqrt(s.c) * 0.09 * Math.sqrt(k) * 2.2);
      // curve that leaves the area node radially and bends toward the cluster
      const al = Math.hypot(a.x, a.y), cx = a.x / al * (al + (d - al) * 0.55), cy = a.y / al * (al + (d - al) * 0.55);
      ctx.beginPath(); ctx.moveTo(sx(a.x), sy(a.y)); ctx.quadraticCurveTo(sx(cx), sy(cy), sx(s.x), sy(s.y)); ctx.stroke();
    });
    // spokes and twigs, batched per area
    const pr = Math.max(0.9, Math.min(3.2, 1.25 * Math.sqrt(k) * 1.6)), qr = Math.max(0.8, Math.min(3.6, 1.05 * Math.sqrt(k) * 1.9));
    for (let ai = 0; ai < cat.areas.length; ai++) {
      const col = colors.h[ai % 10];
      ctx.strokeStyle = col; ctx.lineWidth = Math.max(0.5, Math.min(1.1, k * 0.9)); ctx.globalAlpha = hovArea === ai ? 0.42 : 0.2;
      ctx.beginPath();
      cat.papers.forEach(function (p) {
        const s = cat.subs[p.s]; if (s.a !== ai || Math.hypot(p.x, p.y) > lim || !vis(s.x, s.y, s.r * k + 20)) return;
        ctx.moveTo(sx(s.x), sy(s.y)); ctx.lineTo(sx(p.x), sy(p.y));
      });
      ctx.stroke();
      ctx.globalAlpha = 0.55; ctx.lineWidth = Math.max(0.5, Math.min(1.2, k));
      ctx.beginPath();
      cat.papers.forEach(function (p) {
        const s = cat.subs[p.s]; if (s.a !== ai || Math.hypot(p.x, p.y) > lim || !vis(p.x, p.y, 20)) return;
        p.p.forEach(function (q) { ctx.moveTo(sx(p.x), sy(p.y)); ctx.lineTo(sx(q[4]), sy(q[5])); });
      });
      ctx.stroke();
      ctx.globalAlpha = 1; ctx.fillStyle = col;
      ctx.beginPath();
      cat.papers.forEach(function (p) {
        const s = cat.subs[p.s]; if (s.a !== ai || Math.hypot(p.x, p.y) > lim || !vis(p.x, p.y, 20)) return;
        p.p.forEach(function (q) { if (q[1]) return; const X = sx(q[4]), Y = sy(q[5]); ctx.moveTo(X + qr, Y); ctx.arc(X, Y, qr, 0, 6.2832); });
      });
      ctx.fill();
      ctx.globalAlpha = 0.5; ctx.beginPath();
      cat.papers.forEach(function (p) {
        const s = cat.subs[p.s]; if (s.a !== ai || Math.hypot(p.x, p.y) > lim || !vis(p.x, p.y, 20)) return;
        const X = sx(p.x), Y = sy(p.y); ctx.moveTo(X + pr * 0.7, Y); ctx.arc(X, Y, pr * 0.7, 0, 6.2832);
      });
      ctx.fill(); ctx.globalAlpha = 1;
    }
    // settled leaves
    cat.papers.forEach(function (p) {
      if (Math.hypot(p.x, p.y) > lim) return;
      p.p.forEach(function (q) {
        if (!q[1]) return; const X = sx(q[4]), Y = sy(q[5]), r = Math.max(3, qr * 1.7);
        ctx.fillStyle = colors.ok; ctx.globalAlpha = 0.25; ctx.beginPath(); ctx.arc(X, Y, r * 2.3, 0, 6.2832); ctx.fill();
        ctx.globalAlpha = 1; ctx.beginPath(); ctx.arc(X, Y, r, 0, 6.2832); ctx.fill();
        ctx.lineWidth = 1.2; ctx.strokeStyle = colors.bg; ctx.stroke();
      });
    });
    // hubs
    cat.subs.forEach(function (s) { if (Math.hypot(s.x, s.y) > lim) return; ctx.fillStyle = colors.h[s.a % 10]; ctx.beginPath(); ctx.arc(sx(s.x), sy(s.y), Math.max(2, 3.2 * Math.sqrt(k)), 0, 6.2832); ctx.fill(); });
    cat.areas.forEach(function (a, i) { if (Math.hypot(a.x, a.y) > lim) return; ctx.fillStyle = colors.h[i % 10]; ctx.beginPath(); ctx.arc(sx(a.x), sy(a.y), Math.max(4, 7 * Math.sqrt(k)), 0, 6.2832); ctx.fill(); ctx.lineWidth = 2; ctx.strokeStyle = colors.bg; ctx.stroke(); });
    ctx.fillStyle = colors.ink; ctx.beginPath(); ctx.arc(sx(0), sy(0), Math.max(6, 11 * Math.sqrt(k)), 0, 6.2832); ctx.fill();

    // highlighted paper
    const hi = function (idx, strong) {
      const p = cat.papers[idx]; if (!p) return;
      ctx.strokeStyle = colors.ink; ctx.fillStyle = colors.ink; ctx.lineWidth = 1.4;
      ctx.beginPath(); p.p.forEach(function (q) { ctx.moveTo(sx(p.x), sy(p.y)); ctx.lineTo(sx(q[4]), sy(q[5])); }); ctx.stroke();
      ctx.beginPath(); ctx.arc(sx(p.x), sy(p.y), pr + 1.2, 0, 6.2832); ctx.fill();
      p.p.forEach(function (q) { ctx.fillStyle = q[1] ? colors.ok : colors.ink; ctx.beginPath(); ctx.arc(sx(q[4]), sy(q[5]), qr + 1.4, 0, 6.2832); ctx.fill(); });
      if (strong) { ctx.lineWidth = 1.5; ctx.strokeStyle = colors.ink; ctx.beginPath(); ctx.arc(sx(p.x), sy(p.y), Math.max(14, 11 * k), 0, 6.2832); ctx.stroke(); }
    };
    if (selected >= 0) hi(selected, true);
    if (hover && hover.type === 'paper') hi(hover.i, false);

    // labels
    if (grow > 0.5) {
      ctx.globalAlpha = Math.min(1, (grow - 0.5) * 3);
      const order = cat.subs.map(function (s, i) { return i; }).sort(function (a, b) { return cat.subs[b].c - cat.subs[a].c; });
      const boxes = [];
      order.forEach(function (i) {
        const s = cat.subs[i], on = s.r * k > 52 || (hover && hover.type === 'sub' && hover.i === i) || hovArea === s.a;
        if (!on || !vis(s.x, s.y, 80)) return;
        const d = Math.hypot(s.x, s.y), X = sx(s.x + s.x / d * (s.r + 4)), Y = sy(s.y + s.y / d * (s.r + 4)) + (s.y > 0 ? 9 : -9);
        ctx.font = '500 11.5px ' + body; const w = ctx.measureText(s.n).width / 2 + 5;
        if (boxes.some(function (b) { return Math.abs(b[0] - X) < b[2] + w && Math.abs(b[1] - Y) < 15; })) return;
        boxes.push([X, Y, w]);
        label(s.n, X, Y, '500 11.5px ' + body, colors.muted);
      });
      cat.areas.forEach(function (a, i) {
        const d = Math.hypot(a.lx, a.ly), ux = a.lx / d, side = Math.abs(ux) > 0.3;
        const f = '600 ' + (W < 860 && k < 0.5 ? 11.5 : Math.max(13, Math.min(18, 12 + k * 6))) + 'px ' + display;
        if (W < 860) { ctx.font = f; const hw = ctx.measureText(a.n).width / 2 + 4; label(a.n, Math.max(hw, Math.min(W - hw, sx(a.lx - a.lx / d * 14))), sy(a.ly - a.ly / d * 14), f, colors.ink, 'center'); return; }
        label(a.n, sx(a.lx), sy(a.ly), f, hovArea === i ? colors.h[i % 10] : colors.ink, side ? (ux > 0 ? 'left' : 'right') : 'center');
      });
      label('Mathematics', sx(0), sy(0) - Math.max(6, 11 * Math.sqrt(k)) - 12, '650 ' + Math.max(14, Math.min(20, 14 + k * 6)) + 'px ' + display, colors.ink);
      ctx.globalAlpha = 1;
    }
  }

  function showTip(h, mx, my) {
    if (!h) { tip.hidden = true; return; }
    let html;
    if (h.type === 'paper') { const p = cat.papers[h.i], q = h.j >= 0 ? p.p[h.j] : null; html = '<b>' + OL.esc(p.t) + '</b><span>' + (q ? OL.esc(p.i + '-' + q[0]) + (q[3] ? ' · ' + OL.esc(q[3]) : '') + (q[1] ? ' · settled in Lean' : ' · open') : OL.esc(p.au) + ' · ' + p.p.length + ' problem' + (p.p.length > 1 ? 's' : '')) + '</span>'; }
    else if (h.type === 'sub') { const s = cat.subs[h.i]; html = '<b>' + OL.esc(s.n) + '</b><span>' + s.c + ' problems · click to zoom in</span>'; }
    else { const a = cat.areas[h.i]; html = '<b>' + OL.esc(a.n) + '</b><span>' + a.c + ' problems · click to zoom in</span>'; }
    tip.innerHTML = html; tip.hidden = false;
    const r = cv.getBoundingClientRect(), hr = cv.parentNode.getBoundingClientRect(), tw = tip.offsetWidth, th = tip.offsetHeight;
    let x = mx + (r.left - hr.left) + 14, y = my + (r.top - hr.top) + 14;
    if (x + tw > hr.width - 8) x = mx + (r.left - hr.left) - tw - 12;
    if (y + th > hr.height - 8) y = my + (r.top - hr.top) - th - 12;
    tip.style.left = Math.max(8, x) + 'px'; tip.style.top = Math.max(8, y) + 'px';
  }
  function zoomAt(mx, my, f) {
    const v = target || view, k = Math.max(0.12, Math.min(9, v.k * f)), wx = (mx - v.x) / v.k, wy = (my - v.y) / v.k;
    const n = { k: k, x: mx - wx * k, y: my - wy * k };
    if (reduce) view = n; else target = n; needs = true;
  }
  function act(h) {
    if (!h) return;
    if (hint) hint.classList.add('is-off');
    if (h.type === 'paper') { selected = h.i; needs = true; OL.openPaper && OL.openPaper(h.i, h.j >= 0 ? cat.papers[h.i].p[h.j][0] : null); }
    else if (h.type === 'sub') { const s = cat.subs[h.i]; fitTo(s.x, s.y, s.r + 24, true); }
    else { let x0 = 1e9, x1 = -1e9, y0 = 1e9, y1 = -1e9; cat.subs.forEach(function (s) { if (s.a !== h.i) return; x0 = Math.min(x0, s.x - s.r); x1 = Math.max(x1, s.x + s.r); y0 = Math.min(y0, s.y - s.r); y1 = Math.max(y1, s.y + s.r); }); const a = cat.areas[h.i]; x0 = Math.min(x0, a.x); x1 = Math.max(x1, a.x); y0 = Math.min(y0, a.y); y1 = Math.max(y1, a.y); fitTo((x0 + x1) / 2, (y0 + y1) / 2, Math.max(x1 - x0, y1 - y0) / 2 + 30, true); }
  }

  const ptrs = new Map(); let drag = null, pinch = 0;
  const pos = function (e) { const r = cv.getBoundingClientRect(); return [e.clientX - r.left, e.clientY - r.top]; };
  cv.addEventListener('pointerdown', function (e) {
    ptrs.set(e.pointerId, pos(e)); moved = false;
    if (e.pointerType !== 'touch') { cv.setPointerCapture(e.pointerId); drag = { p: pos(e), x: view.x, y: view.y }; target = null; }
    if (ptrs.size === 2) { const a = [...ptrs.values()]; pinch = Math.hypot(a[0][0] - a[1][0], a[0][1] - a[1][1]); }
  });
  cv.addEventListener('pointermove', function (e) {
    const p = pos(e);
    if (ptrs.has(e.pointerId)) ptrs.set(e.pointerId, p);
    if (ptrs.size === 2 && pinch) { const a = [...ptrs.values()], d = Math.hypot(a[0][0] - a[1][0], a[0][1] - a[1][1]); zoomAt((a[0][0] + a[1][0]) / 2, (a[0][1] + a[1][1]) / 2, d / pinch); pinch = d; moved = true; return; }
    if (drag) {
      const dx = p[0] - drag.p[0], dy = p[1] - drag.p[1];
      if (Math.abs(dx) + Math.abs(dy) > 4) { moved = true; cv.classList.add('is-drag'); if (hint) hint.classList.add('is-off'); }
      if (moved) { view.x = drag.x + dx; view.y = drag.y + dy; needs = true; showTip(null); return; }
    }
    if (!cat || e.pointerType === 'touch') return;
    const h = pick(p[0], p[1]);
    if (JSON.stringify(h) !== JSON.stringify(hover)) { hover = h; needs = true; }
    cv.classList.toggle('is-hit', !!h); showTip(h, p[0], p[1]);
  });
  const up = function (e) {
    const p = pos(e); ptrs.delete(e.pointerId); pinch = 0; cv.classList.remove('is-drag');
    const was = drag; drag = null;
    if (!moved && cat && (was || e.pointerType === 'touch') && e.type === 'pointerup') act(pick(p[0], p[1]));
  };
  cv.addEventListener('pointerup', up); cv.addEventListener('pointercancel', up);
  cv.addEventListener('pointerleave', function () { if (hover) { hover = null; needs = true; } showTip(null); cv.classList.remove('is-hit'); });
  cv.addEventListener('wheel', function (e) { if (!e.ctrlKey && !e.metaKey) return; e.preventDefault(); const p = pos(e); zoomAt(p[0], p[1], Math.exp(-e.deltaY * 0.012)); if (hint) hint.classList.add('is-off'); }, { passive: false });
  cv.addEventListener('dblclick', function (e) { const p = pos(e); zoomAt(p[0], p[1], 1.8); });
  const btn = function (id, fn) { const b = document.getElementById(id); if (b) b.addEventListener('click', fn); };
  btn('zoom-in', function () { const g = region(); zoomAt((g.x0 + g.x1) / 2, (g.y0 + g.y1) / 2, 1.6); });
  btn('zoom-out', function () { const g = region(); zoomAt((g.x0 + g.x1) / 2, (g.y0 + g.y1) / 2, 1 / 1.6); });
  btn('zoom-fit', function () { fitAll(true); });

  OL.graph = {
    select: function (idx, zoom) { selected = idx; needs = true; if (zoom && idx >= 0 && cat) { const p = cat.papers[idx]; fitTo(p.x, p.y, 70, true); } },
  };
  window.matchMedia('(prefers-color-scheme: dark)').addEventListener('change', readColors);
  new MutationObserver(readColors).observe(document.documentElement, { attributes: true, attributeFilter: ['data-theme'] });
  window.addEventListener('resize', function () { const full = !target && Math.abs(view.k - 0) >= 0; resize(); if (full && !moved && selected < 0) fitAll(false); });
  if (document.fonts && document.fonts.ready) document.fonts.ready.then(function () { needs = true; });

  readColors(); resize();
  OL.data.then(function (c) { cat = c; build(); fitAll(false); requestAnimationFrame(draw); });
})();
