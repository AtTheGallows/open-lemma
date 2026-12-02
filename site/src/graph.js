/* The map: a three-dimensional tree. Mathematics at the core, fields as limbs, subfields as clusters,
   every open problem a point of light. Plain WebGL, no dependencies. */
(function () {
  const OL = window.OL, root = window.OL_ROOT || '';
  // The map is symbolic: a fixed-size sample of the catalog (data/map.json), so it draws the same however large the catalog grows.
  const MAP = fetch(root + 'data/map.json' + ((window.OL_CFG || {}).v ? '?v=' + window.OL_CFG.v : '')).then(function (r) { return r.json(); });
  const cv = document.getElementById('graph');
  if (!cv) return;
  const hero = cv.parentNode, tip = document.getElementById('tip'), hint = document.getElementById('hint');
  const labels = document.getElementById('labels'), ring = document.getElementById('ring'), crumb = document.getElementById('crumb') || {};
  const reduce = window.matchMedia('(prefers-reduced-motion: reduce)').matches;
  const gl = cv.getContext('webgl', { antialias: true, alpha: true, premultipliedAlpha: true });
  if (!gl) { hero.classList.add('no-gl'); return; }

  // field colours, tuned for additive light on a dark ground
  const HUES = [[0.94, 0.08, 0.16], [0.80, 0.04, 0.11], [1.0, 0.26, 0.27], [0.66, 0.02, 0.09], [0.98, 0.16, 0.22], [0.88, 0.06, 0.15], [1.0, 0.36, 0.34], [0.74, 0.04, 0.12], [0.96, 0.12, 0.2], [0.58, 0.02, 0.08]];
  const GOLD = [0.04, 0.04, 0.05]; // settled problems are drawn in ink

  // ---------- shaders ----------
  function prog(vs, fs) {
    const p = gl.createProgram();
    [[gl.VERTEX_SHADER, vs], [gl.FRAGMENT_SHADER, fs]].forEach(function (s) { const o = gl.createShader(s[0]); gl.shaderSource(o, s[1]); gl.compileShader(o); if (!gl.getShaderParameter(o, gl.COMPILE_STATUS)) console.error(gl.getShaderInfoLog(o)); gl.attachShader(p, o); });
    gl.linkProgram(p); return p;
  }
  const PV = 'attribute vec3 aPos;attribute vec3 aCol;attribute float aSize;attribute float aT;attribute float aSeed;uniform mat4 uM;uniform float uScale,uGrow,uTime,uNear,uFar,uCap;varying vec3 vCol;varying float vA;' +
    'void main(){vec4 p=uM*vec4(aPos,1.);gl_Position=p;float g=smoothstep(aT,aT+.07,uGrow);float tw=.86+.14*sin(uTime*1.3+aSeed*50.);float fog=clamp((uFar-p.w)/(uFar-uNear),.38,1.);float big=step(2.,aSeed);gl_PointSize=clamp(aSize*uScale/p.w,1.5,max(15.,aSize*.7)*uCap)*(.4+.6*g);vCol=aCol;vA=mix(g*tw*fog,g,big);}';
  const PF = 'precision mediump float;varying vec3 vCol;varying float vA;void main(){float d=length(gl_PointCoord-.5)*2.;float core=smoothstep(.78,.52,d);float halo=pow(max(0.,1.-d),2.)*.22;float a=clamp(core+halo*(1.-core),0.,1.)*vA;gl_FragColor=vec4(vCol*a,a);}';
  const LV = 'attribute vec3 aPos;attribute vec4 aCol;attribute float aT;uniform mat4 uM;uniform float uGrow,uNear,uFar;varying vec4 vCol;' +
    'void main(){vec4 p=uM*vec4(aPos,1.);gl_Position=p;float g=smoothstep(aT,aT+.05,uGrow);float fog=clamp((uFar-p.w)/(uFar-uNear),.1,1.);vCol=vec4(aCol.rgb,aCol.a*g*fog);}';
  const LF = 'precision mediump float;varying vec4 vCol;void main(){gl_FragColor=vec4(vCol.rgb*vCol.a,vCol.a);}';
  const P = prog(PV, PF), L = prog(LV, LF);
  const loc = function (p, names, uni) { const o = {}; names.forEach(function (n) { o[n] = uni ? gl.getUniformLocation(p, n) : gl.getAttribLocation(p, n); }); return o; };
  const pa = loc(P, ['aPos', 'aCol', 'aSize', 'aT', 'aSeed']), pu = loc(P, ['uM', 'uScale', 'uGrow', 'uTime', 'uNear', 'uFar', 'uCap'], true);
  const la = loc(L, ['aPos', 'aCol', 'aT']), lu = loc(L, ['uM', 'uGrow', 'uNear', 'uFar'], true);
  const pbuf = gl.createBuffer(), lbuf = gl.createBuffer();
  let nPts = 0, nLines = 0;

  // ---------- state ----------
  let cat, W = 0, H = 0, dpr = 1, maxR = 1000, M = new Float32Array(16);
  const cam = { yaw: 0.6, pitch: 0.18, dist: 2600, tx: 0, ty: 0, tz: 0 }, goal = { dist: 2600, tx: 0, ty: 0, tz: 0, pitch: 0.18 };
  let grow = reduce ? 1 : 0, t0 = 0, last = 0, idle = 0, focus = -1, hover = null, selected = -1, dragging = false, moved = false, visible = true;
  const pick = []; // [x,y,z,paperIdx,problemIdx]
  let offK = window.innerWidth >= 860 ? 0.4 : 0, oyK = window.innerWidth >= 860 ? 0 : (document.getElementById('tour') ? 0.36 : -0.3);
  // ---------- scroll tour: the page scroll flies the camera through the map ----------
  const tour = document.getElementById('tour'), beatEls = [].slice.call(document.querySelectorAll('.beat')), tourBar = document.getElementById('tour-bar'), cue = document.getElementById('cue'), copyEl = document.querySelector('.hero-copy');
  let tourOn = false, tp = 0, tpSeen = -1, tourHold = false, keys = null, tourArea = -1, tourSel = null, cur = null;
  const sm = function (x) { x = Math.max(0, Math.min(1, x)); return x * x * (3 - 2 * x); };
  function tourInit() {
    if (!tour || reduce) return;
    // inside a frame that grows with its content nothing scrolls, so the tour would never play
    tourOn = true; tour.classList.add('is-on');
    if (document.documentElement.scrollHeight <= window.innerHeight + 4) { tourOn = false; tour.classList.remove('is-on'); resize(); return; }
    resize();
    let A = 0; cat.areas.forEach(function (a, i) { if (a.c > cat.areas[A].c) A = i; });
    let x = 0, y = 0, z = 0, n = 0, r = 0; const a = cat.areas[A];
    cat.subs.forEach(function (s) { if (s.a === A) { x += s.x; y += s.y; z += s.z; n++; } });
    x = (x / n + a.x) / 2; y = (y / n + a.y) / 2; z = (z / n + a.z) / 2;
    cat.subs.forEach(function (s) { if (s.a === A) r = Math.max(r, Math.hypot(s.x - x, s.y - y, s.z - z) + s.r); });
    let S = null; cat.papers.forEach(function (p, i) { p.p.forEach(function (q, j) { if (q[1] && (!S || p.k === '2606.16642')) S = { i: i, j: j, q: q }; }); });
    tourArea = A; tourSel = S;
    const wide = W >= 860, ov = wide ? overview() : maxR * 2.5;
    keys = [
      { t: [0, 0, 0], d: ov, yaw: 0.6, pitch: 0.18, off: wide ? 0.4 : 0, oy: wide ? 0 : 0.36 },
      { t: [0, 0, 0], d: maxR * (wide ? 0.72 : 1.1), yaw: 2.3, pitch: 0.46, off: wide ? 0.3 : 0, oy: wide ? 0 : 0.34 },
      { t: [x, y, z], d: Math.max(380, r * (wide ? 2.7 : 3.4)), yaw: Math.atan2(a.x, a.z), pitch: 0.12, off: wide ? 0.24 : 0, oy: wide ? 0 : 0.34 },
      S ? { t: [S.q[4], S.q[5], S.q[6]], d: wide ? 150 : 210, yaw: Math.atan2(S.q[4], S.q[6]) + 0.7, pitch: 0.2, off: wide ? 0.3 : 0, oy: wide ? 0 : 0.34 } : null,
      { t: [0, 0, 0], d: ov * (wide ? 1.3 : 1.15), yaw: 0, pitch: 0.62, off: 0, oy: wide ? -0.42 : -0.16 },
    ];
    if (!keys[3]) keys[3] = keys[2];
    for (let i = 1; i < keys.length; i++) { while (keys[i].yaw < keys[i - 1].yaw + 0.5) keys[i].yaw += 6.2832; }
  }
  function tourStep(now) {
    const r = tour.getBoundingClientRect(), top = parseFloat(getComputedStyle(hero).top) || 0, span = Math.max(1, r.height - hero.offsetHeight);
    tp = Math.max(0, Math.min(1, (top - r.top) / span));
    if (Math.abs(tp - tpSeen) > 0.0015) { tourHold = false; tpSeen = tp; }
    const n = keys.length - 1, f = Math.min(n - 1e-6, tp * n), i = Math.floor(f), e = sm((f - i - 0.22) / 0.6), a = keys[i], b = keys[i + 1], mix = function (u, v) { return u + (v - u) * e; };
    // the distance dips mid-flight so the camera pulls back a little between two close stops
    cur = { off: mix(a.off, b.off), oy: mix(a.oy, b.oy) };
    if (focus < 0 && !tourHold) {
      goal.tx = mix(a.t[0], b.t[0]); goal.ty = mix(a.t[1], b.t[1]); goal.tz = mix(a.t[2], b.t[2]);
      goal.dist = Math.exp(mix(Math.log(a.d), Math.log(b.d))) * (1 + 0.25 * Math.sin(e * Math.PI) * (i === 1 || i === 2 ? 1 : 0));
      goal.pitch = mix(a.pitch, b.pitch); cam.goalYaw = mix(a.yaw, b.yaw) + Math.sin(now / 5200) * 0.07;
    }
    for (let k = 0; k <= n; k++) {
      const o = 1 - sm((Math.abs(tp * n - k) - 0.2) / 0.22), el = k ? beatEls[k - 1] : copyEl; if (!el) continue;
      el.style.opacity = focus < 0 ? o.toFixed(3) : 0; el.style.transform = 'translateY(' + ((1 - o) * (tp * n > k ? -28 : 28)).toFixed(1) + 'px)'; el.classList.toggle('is-live', o > 0.5 && focus < 0);
    }
    if (tourBar) tourBar.style.transform = 'scaleX(' + tp.toFixed(4) + ')';
    if (cue) cue.classList.toggle('is-off', tp > 0.012 || focus >= 0);
  }
  let areaEls = [], subEls = [], coreEl, subOrder = [];

  function resize() {
    const r = cv.getBoundingClientRect(); dpr = Math.min(window.devicePixelRatio || 1, 2);
    W = r.width; H = r.height; cv.width = Math.round(W * dpr); cv.height = Math.round(H * dpr); gl.viewport(0, 0, cv.width, cv.height);
  }
  const overview = function () { const z = (window.OL_GRAPH || {}).zoom || 1; return maxR * (W < 860 ? 2.1 : 1.56) * Math.max(1, (H / W) * 0.95) / z; };

  function build() {
    const pts = [], lines = [];
    cat.subs.forEach(function (s) { maxR = Math.max(maxR, Math.hypot(s.x, s.y, s.z) + s.r); });
    const tOf = function (x, y, z) { return Math.min(0.9, Math.hypot(x, y, z) / maxR * 0.9); };
    const pt = function (x, y, z, c, size, seed) { pts.push(x, y, z, c[0], c[1], c[2], size, tOf(x, y, z), seed); };
    const seg = function (a, b, c, al) { lines.push(a[0], a[1], a[2], c[0], c[1], c[2], al, tOf(a[0], a[1], a[2]), b[0], b[1], b[2], c[0], c[1], c[2], al, tOf(b[0], b[1], b[2])); };
    const curve = function (a, b, bend, c, al) {
      const m = [(a[0] + b[0]) / 2 + bend[0], (a[1] + b[1]) / 2 + bend[1], (a[2] + b[2]) / 2 + bend[2]]; let prev = a;
      for (let i = 1; i <= 20; i++) { const t = i / 20, u = 1 - t; const q = [u * u * a[0] + 2 * u * t * m[0] + t * t * b[0], u * u * a[1] + 2 * u * t * m[1] + t * t * b[1], u * u * a[2] + 2 * u * t * m[2] + t * t * b[2]]; seg(prev, q, c, al); prev = q; }
    };
    let sd = 7; const rnd = function () { sd = (sd * 16807) % 2147483647; return sd / 2147483647; };
    // dust: faint far points that give the space depth
    for (let i = 0; i < 1400; i++) { const r = maxR * (0.5 + rnd() * 2.2), th = rnd() * 6.283, ph = Math.acos(rnd() * 2 - 1); pts.push(r * Math.sin(ph) * Math.cos(th), r * Math.cos(ph) * 0.8, r * Math.sin(ph) * Math.sin(th), 0.98, 0.62, 0.64, 3 + rnd() * 5, rnd() * 0.5, rnd()); }
    pt(0, 0, 0, [0.94, 0.08, 0.16], 78, 0.1);
    cat.areas.forEach(function (a, i) {
      const c = HUES[i % 10]; pt(a.x, a.y, a.z, c, 40, i / 10);
      curve([0, 0, 0], [a.x, a.y, a.z], [(rnd() - 0.5) * 60, (rnd() - 0.5) * 60, (rnd() - 0.5) * 60], c, 0.75);
      curve([0, 0, 0], [a.x, a.y, a.z], [(rnd() - 0.5) * 90, (rnd() - 0.5) * 90, (rnd() - 0.5) * 90], c, 0.35);
    });
    cat.subs.forEach(function (s, i) {
      const a = cat.areas[s.a], c = HUES[s.a % 10], d = Math.hypot(s.x - a.x, s.y - a.y, s.z - a.z);
      pt(s.x, s.y, s.z, c, 22, i / 97);
      const al = Math.hypot(a.x, a.y, a.z), bend = [a.x / al * d * 0.28 + (rnd() - 0.5) * d * 0.25, a.y / al * d * 0.28 + (rnd() - 0.5) * d * 0.25, a.z / al * d * 0.28 + (rnd() - 0.5) * d * 0.25];
      curve([a.x, a.y, a.z], [s.x, s.y, s.z], bend, c, 0.6);
    });
    const late = [];
    cat.papers.forEach(function (p, i) {
      const s = cat.subs[p.s], c = HUES[s.a % 10];
      const fine = false;
      if (!fine) { seg([s.x, s.y, s.z], [p.x, p.y, p.z], c, 0.2); pt(p.x, p.y, p.z, c, 7, rnd()); }
      p.p.forEach(function (q, j) {
        if (!fine) seg([p.x, p.y, p.z], [q[4], q[5], q[6]], c, 0.5);
        if (q[1]) late.push([q[4], q[5], q[6]]); else pt(q[4], q[5], q[6], c, fine ? 6 + rnd() * 4 : 15 + rnd() * 7, rnd());
        pick.push([q[4], q[5], q[6], i, j]);
      });
    });
    late.forEach(function (q) { pt(q[0], q[1], q[2], [1, 1, 1], 56, 5); pt(q[0], q[1], q[2], GOLD, 42, 5); });
    cat.areas.forEach(function (a, i) { let best = null; cat.subs.forEach(function (s) { if (s.a === i && (!best || s.c > best.c)) best = s; }); a.c3 = [best.x, best.y + best.r + 26, best.z]; });
    nPts = pts.length / 9; nLines = lines.length / 8;
    gl.bindBuffer(gl.ARRAY_BUFFER, pbuf); gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(pts), gl.STATIC_DRAW);
    gl.bindBuffer(gl.ARRAY_BUFFER, lbuf); gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(lines), gl.STATIC_DRAW);

    const mk = function (cls, text, fn) { const e = document.createElement(fn ? 'button' : 'span'); e.className = 'lab ' + cls; e.textContent = text; if (fn) { e.type = 'button'; e.tabIndex = -1; e.addEventListener('click', fn); } labels.appendChild(e); return e; };
    coreEl = mk('lab-core', 'Mathematics');
    areaEls = cat.areas.map(function (a, i) { const e = mk('lab-area', a.n, function () { focusArea(i); }); e.style.setProperty('--c', 'rgb(' + HUES[i % 10].map(function (v) { return Math.round(v * 255); }).join(',') + ')'); return e; });
    subOrder = cat.subs.map(function (s, i) { return i; }).sort(function (a, b) { return cat.subs[b].c - cat.subs[a].c; });
    subEls = cat.subs.map(function (s, i) { return mk('lab-sub', s.n + ' ' + s.c, function () { focusSub(i); }); });
  }

  function focusArea(i) {
    focus = i; let x = 0, y = 0, z = 0, n = 0, r = 0; const a = cat.areas[i];
    cat.subs.forEach(function (s) { if (s.a === i) { x += s.x; y += s.y; z += s.z; n++; } });
    x = (x / n + a.x) / 2; y = (y / n + a.y) / 2; z = (z / n + a.z) / 2;
    cat.subs.forEach(function (s) { if (s.a === i) r = Math.max(r, Math.hypot(s.x - x, s.y - y, s.z - z) + s.r); });
    goal.tx = x; goal.ty = y; goal.tz = z; goal.dist = Math.max(420, r * 2.9);
    // turn the camera so the field faces the viewer
    cam.goalYaw = Math.atan2(a.x, a.z); goal.pitch = Math.max(-0.5, Math.min(0.5, Math.asin(a.y / Math.hypot(a.x, a.y, a.z)) * 0.6));
    idle = -6; moved = true; if (hint) hint.classList.add('is-off'); hero.classList.add('is-focus'); crumb.textContent = a.n + ', ' + a.c.toLocaleString('en-US') + ' problems';
  }
  function focusSub(i) { const s = cat.subs[i]; hero.classList.add('is-focus'); crumb.textContent = cat.areas[s.a].n + ' / ' + s.n + ', ' + s.c + ' problems'; focus = s.a; goal.tx = s.x; goal.ty = s.y; goal.tz = s.z; goal.dist = Math.max(260, s.r * 4.2); cam.goalYaw = Math.atan2(s.x, s.z); idle = -8; }
  function fit() { tourHold = false; hero.classList.remove('is-focus'); focus = -1; goal.tx = goal.ty = goal.tz = 0; goal.dist = overview(); goal.pitch = 0.18; cam.goalYaw = null; idle = 0; }

  // ---------- camera ----------
  function matrix() {
    const cp = Math.cos(cam.pitch), ex = cam.tx + Math.sin(cam.yaw) * cp * cam.dist, ey = cam.ty + Math.sin(cam.pitch) * cam.dist, ez = cam.tz + Math.cos(cam.yaw) * cp * cam.dist;
    let fx = cam.tx - ex, fy = cam.ty - ey, fz = cam.tz - ez; const fl = Math.hypot(fx, fy, fz); fx /= fl; fy /= fl; fz /= fl;
    let sx = -fz, sz = fx; const sl = Math.hypot(sx, sz); sx /= sl; sz /= sl; const sy = 0; // side = forward x up
    const ux = sy * fz - sz * fy, uy = sz * fx - sx * fz, uz = sx * fy - sy * fx;
    const f = 1 / Math.tan(0.36), asp = W / H, n = 20, fr = 12000;
    const a = f / asp, c = (fr + n) / (fr - n), d = -2 * fr * n / (fr - n);
    const tx = -(sx * ex + sy * ey + sz * ez), ty = -(ux * ex + uy * ey + uz * ez), tz = -(fx * ex + fy * ey + fz * ez);
    // clip.w is the distance along the view direction; on wide screens the tree sits right of centre
    const cfgG = window.OL_GRAPH || {}, og = focus >= 0 ? 0 : cur ? cur.off : cfgG.off != null ? cfgG.off : (W >= 860 ? 0.4 : 0), yg = focus >= 0 ? 0 : cur ? cur.oy : cfgG.oy != null ? cfgG.oy : (W >= 860 ? 0 : -0.3); offK += (og - offK) * 0.07; oyK += (yg - oyK) * 0.07; const off = offK, oy = oyK;
    M[0] = a * sx + off * fx; M[4] = a * sy + off * fy; M[8] = a * sz + off * fz; M[12] = a * tx + off * tz;
    M[1] = f * ux + oy * fx; M[5] = f * uy + oy * fy; M[9] = f * uz + oy * fz; M[13] = f * ty + oy * tz;
    M[2] = c * fx; M[6] = c * fy; M[10] = c * fz; M[14] = c * tz + d;
    M[3] = fx; M[7] = fy; M[11] = fz; M[15] = tz;
  }
  function project(x, y, z) {
    const w = M[3] * x + M[7] * y + M[11] * z + M[15]; if (w <= 1) return null;
    return [(M[0] * x + M[4] * y + M[8] * z + M[12]) / w * 0.5 * W + W / 2, H / 2 - (M[1] * x + M[5] * y + M[9] * z + M[13]) / w * 0.5 * H, w];
  }

  // ---------- frame ----------
  function frame(now) {
    requestAnimationFrame(frame);
    if (!cat || !visible) { last = now; return; }
    const dt = Math.min(0.05, (now - last) / 1000 || 0); last = now;
    if (!t0) t0 = now;
    const intro = reduce ? 1 : Math.min(1, (now - t0) / 3600), ease = 1 - Math.pow(1 - intro, 3);
    grow = reduce ? 1 : Math.min(1, (now - t0) / 3000);
    if (tourOn) tourStep(now);
    if (dragging && moved) tourHold = true;
    if (intro < 1 && focus < 0 && !moved && tp < 0.01) { cam.dist = goal.dist * (0.22 + 0.78 * ease); cam.yaw = 0.6 - (1 - ease) * 1.5; }
    else {
      const k = 1 - Math.pow(0.002, dt);
      cam.dist += (goal.dist - cam.dist) * k; cam.tx += (goal.tx - cam.tx) * k; cam.ty += (goal.ty - cam.ty) * k; cam.tz += (goal.tz - cam.tz) * k;
      if (!dragging) cam.pitch += (goal.pitch - cam.pitch) * k * 0.6;
      if (cam.goalYaw != null && !dragging) { let d = cam.goalYaw - cam.yaw; d = Math.atan2(Math.sin(d), Math.cos(d)); cam.yaw += d * k; if (Math.abs(d) < 0.002) cam.goalYaw = null; }
      idle += dt;
      if (!dragging && !reduce && idle > 0 && !hover && selected < 0 && (!tourOn || tourHold || focus >= 0)) cam.yaw += dt * (focus < 0 ? 0.045 : 0.02);
    }
    matrix();
    gl.clearColor(0, 0, 0, 0); gl.clear(gl.COLOR_BUFFER_BIT); gl.disable(gl.DEPTH_TEST); gl.enable(gl.BLEND); gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
    const near = cam.dist - maxR * 0.9, far = cam.dist + maxR * 1.5, S = 4;
    gl.useProgram(L); gl.bindBuffer(gl.ARRAY_BUFFER, lbuf);
    gl.enableVertexAttribArray(la.aPos); gl.vertexAttribPointer(la.aPos, 3, gl.FLOAT, false, 32, 0);
    gl.enableVertexAttribArray(la.aCol); gl.vertexAttribPointer(la.aCol, 4, gl.FLOAT, false, 32, 12);
    gl.enableVertexAttribArray(la.aT); gl.vertexAttribPointer(la.aT, 1, gl.FLOAT, false, 32, 28);
    gl.uniformMatrix4fv(lu.uM, false, M); gl.uniform1f(lu.uGrow, grow * 1.1); gl.uniform1f(lu.uNear, near); gl.uniform1f(lu.uFar, far);
    gl.drawArrays(gl.LINES, 0, nLines);
    gl.useProgram(P); gl.bindBuffer(gl.ARRAY_BUFFER, pbuf);
    gl.enableVertexAttribArray(pa.aPos); gl.vertexAttribPointer(pa.aPos, 3, gl.FLOAT, false, 9 * S, 0);
    gl.enableVertexAttribArray(pa.aCol); gl.vertexAttribPointer(pa.aCol, 3, gl.FLOAT, false, 9 * S, 12);
    gl.enableVertexAttribArray(pa.aSize); gl.vertexAttribPointer(pa.aSize, 1, gl.FLOAT, false, 9 * S, 24);
    gl.enableVertexAttribArray(pa.aT); gl.vertexAttribPointer(pa.aT, 1, gl.FLOAT, false, 9 * S, 28);
    gl.enableVertexAttribArray(pa.aSeed); gl.vertexAttribPointer(pa.aSeed, 1, gl.FLOAT, false, 9 * S, 32);
    gl.uniformMatrix4fv(pu.uM, false, M); gl.uniform1f(pu.uScale, H * dpr * 0.6); gl.uniform1f(pu.uCap, dpr); gl.uniform1f(pu.uGrow, grow * 1.1); gl.uniform1f(pu.uTime, reduce ? 0 : now / 1000); gl.uniform1f(pu.uNear, near); gl.uniform1f(pu.uFar, far);
    gl.drawArrays(gl.POINTS, 0, nPts);
    place(near, far);
  }
  function place(near, far) {
    const boxes = [], live = tourOn ? document.querySelector('.beat.is-live, .hero-copy.is-live') : document.querySelector('.hero-copy');
    if (live && focus < 0) { const r = live.getBoundingClientRect(), o = cv.getBoundingClientRect(); boxes.push([(r.left + r.right) / 2 - o.left, (r.top + r.bottom) / 2 - o.top, Math.min(r.width, 620) / 2 + 10 - (r.width > 620 ? (r.width - 620) / 2 : 0), r.height / 2 + 12]); }
    const put = function (e, x, y, z, show, dy, avoid) {
      const p = show ? project(x, y, z) : null, hw = e._w || (e._w = e.offsetWidth / 2 + 4);
      if (!p || p[0] < -40 || p[0] > W + 40 || p[1] < 10 || p[1] > H - 10) { e.style.opacity = 0; e.style.pointerEvents = 'none'; return; }
      const X = Math.max(hw + 6, Math.min(W - hw - 6, p[0])), Y = p[1] + (dy || 0);
      if (avoid) { if (boxes.some(function (b) { return Math.abs(b[0] - X) < b[2] + hw && Math.abs(b[1] - Y) < (b[3] || 22); })) { e.style.opacity = 0; e.style.pointerEvents = 'none'; return; } boxes.push([X, Y, hw]); }
      const depth = Math.max(0.35, Math.min(1, (far - p[2]) / (far - near) * 1.25));
      e.style.transform = 'translate(' + X.toFixed(1) + 'px,' + Y.toFixed(1) + 'px) translate(-50%,-50%)';
      e.style.opacity = (depth * Math.min(1, Math.max(0, grow * 3 - 1.6))).toFixed(2); e.style.pointerEvents = 'auto';
    };
    put(coreEl, 0, 0, 0, focus < 0, -30, true);
    cat.areas.forEach(function (a, i) { const c = a.c3; put(areaEls[i], c[0], c[1], c[2], focus < 0, 0, true); });
    subOrder.forEach(function (i) { const s = cat.subs[i], d = Math.hypot(s.x, s.y, s.z), k = (d + s.r + 14) / d; put(subEls[i], s.x * k, s.y * k, s.z * k, focus === s.a || (focus < 0 && tourOn && s.a === tourArea && Math.abs(tp - 0.5) < 0.09), 0, true); });
    const sel = hover ? hover : selected >= 0 ? { i: selected, j: 0 } : (tourOn && tourSel && focus < 0 && Math.abs(tp - 0.75) < 0.07) ? tourSel : null;
    if (sel) { const q = cat.papers[sel.i].p[Math.max(0, sel.j)], p = project(q[4], q[5], q[6]); if (p) { ring.hidden = false; ring.style.transform = 'translate(' + p[0] + 'px,' + p[1] + 'px) translate(-50%,-50%)'; } else ring.hidden = true; } else ring.hidden = true;
  }

  // ---------- interaction ----------
  function hit(mx, my) {
    let best = null, bd = 14 * 14;
    for (let n = 0; n < pick.length; n++) { const q = pick[n], p = project(q[0], q[1], q[2]); if (!p) continue; const d = (p[0] - mx) * (p[0] - mx) + (p[1] - my) * (p[1] - my); if (d < bd) { bd = d; best = { i: q[3], j: q[4] }; } }
    return best;
  }
  function showTip(h, mx, my) {
    if (!h) { tip.hidden = true; return; }
    const p = cat.papers[h.i], q = p.p[h.j], s = cat.subs[p.s];
    tip.innerHTML = '<b>' + OL.esc(p.t) + '</b><span>' + OL.esc(cat.areas[s.a].n) + ' / ' + OL.esc(s.n) + (q[3] ? ', ' + OL.esc(String(q[3]).split('.').pop().replace(/_/g, ' ')) : '') + (q[1] ? ', settled in Lean' : ', open') + '</span>'; if (window.PK && PK.tex) PK.tex(tip.firstChild);
    tip.hidden = false; const tw = tip.offsetWidth, th = tip.offsetHeight; let x = mx + 16, y = my + 16;
    if (x + tw > W - 8) x = mx - tw - 14; if (y + th > H - 8) y = my - th - 14;
    tip.style.left = Math.max(8, x) + 'px'; tip.style.top = Math.max(8, y) + 'px';
  }
  let dx0 = 0, dy0 = 0, yaw0 = 0, pitch0 = 0; const ptrs = new Map(); let pinch = 0;
  const pos = function (e) { const r = cv.getBoundingClientRect(); return [e.clientX - r.left, e.clientY - r.top]; };
  cv.addEventListener('pointerdown', function (e) {
    const p = pos(e); ptrs.set(e.pointerId, p); dragging = true; moved = false; dx0 = p[0]; dy0 = p[1]; yaw0 = cam.yaw; pitch0 = cam.pitch; cam.goalYaw = null;
    if (e.pointerType !== 'touch') cv.setPointerCapture(e.pointerId);
    if (ptrs.size === 2) { const a = [...ptrs.values()]; pinch = Math.hypot(a[0][0] - a[1][0], a[0][1] - a[1][1]); }
  });
  cv.addEventListener('pointermove', function (e) {
    const p = pos(e); if (ptrs.has(e.pointerId)) ptrs.set(e.pointerId, p);
    if (ptrs.size === 2 && pinch) { const a = [...ptrs.values()], d = Math.hypot(a[0][0] - a[1][0], a[0][1] - a[1][1]); goal.dist = Math.max(160, Math.min(overview() * 1.4, goal.dist * pinch / d)); pinch = d; moved = true; return; }
    if (dragging) {
      if (Math.abs(p[0] - dx0) + Math.abs(p[1] - dy0) > 4) { moved = true; cv.classList.add('is-drag'); if (hint) hint.classList.add('is-off'); }
      if (moved) { cam.yaw = yaw0 - (p[0] - dx0) * 0.006; cam.pitch = Math.max(-1.2, Math.min(1.2, pitch0 + (p[1] - dy0) * 0.005)); goal.pitch = cam.pitch; idle = -3; showTip(null); hover = null; return; }
    }
    if (!cat || e.pointerType === 'touch' || grow < 0.9) return;
    hover = hit(p[0], p[1]); cv.classList.toggle('is-hit', !!hover); showTip(hover, p[0], p[1]);
  });
  const up = function (e) {
    const p = pos(e); ptrs.delete(e.pointerId); pinch = 0; cv.classList.remove('is-drag'); const was = dragging; dragging = false;
    if (!moved && was && cat && e.type === 'pointerup') { const h = hit(p[0], p[1]); if (h) { selected = h.i; if (hint) hint.classList.add('is-off'); OL.openPaper && OL.openPaper(cat.papers[h.i].i, cat.papers[h.i].p[h.j][0]); } }
  };
  cv.addEventListener('pointerup', up); cv.addEventListener('pointercancel', up);
  cv.addEventListener('pointerleave', function () { hover = null; showTip(null); cv.classList.remove('is-hit'); });
  cv.addEventListener('wheel', function (e) { if (!e.ctrlKey && !e.metaKey) return; e.preventDefault(); goal.dist = Math.max(160, Math.min(overview() * 1.4, goal.dist * Math.exp(e.deltaY * 0.01))); moved = true; tourHold = true; if (hint) hint.classList.add('is-off'); }, { passive: false });
  const btn = function (id, fn) { const b = document.getElementById(id); if (b) b.addEventListener('click', fn); };
  btn('zoom-in', function () { moved = true; tourHold = true; goal.dist = Math.max(160, goal.dist / 1.5); });
  btn('zoom-out', function () { moved = true; tourHold = true; goal.dist = Math.min(overview() * 1.4, goal.dist * 1.5); });
  btn('zoom-fit', fit); btn('back', fit);

  OL.graph = {
    select: function (idx, zoom) { selected = idx; if (zoom && idx >= 0 && cat) { const p = cat.papers[idx]; focusSub(p.s); goal.tx = p.x; goal.ty = p.y; goal.tz = p.z; goal.dist = 300; cam.goalYaw = Math.atan2(p.x, p.z); moved = true; } },
    focusArea: function (i) { if (cat) focusArea(i); },
  };
  window.addEventListener('resize', function () { resize(); if (cat) tourInit(); if (focus < 0 && !tourOn) goal.dist = overview(); });
  if ('IntersectionObserver' in window) new IntersectionObserver(function (es) { visible = es[0].isIntersecting; }).observe(cv);
  resize();
  MAP.then(function (c) { cat = c; build(); tourInit(); goal.dist = overview(); cam.dist = goal.dist; hero.classList.add('is-ready'); requestAnimationFrame(frame); });
})();
