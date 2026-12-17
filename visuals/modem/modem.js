// The modem page: draws only. Every number is in the JSON block (visuals/modem/build.py, from the package).
// Math.sin/cos below place points on circles and turn the view; Math.tanh/asin are never used: theta and phi come in.
(function () {
  "use strict";
  const D = JSON.parse(document.getElementById("modem-data").textContent);
  const WD = window.MP_WORDS;
  const DAY = D.machine.day, M = D.machine, PT = D.machine.per_tick;
  const CLS = {}; D.classes.forEach((c) => { CLS[c.E + "," + c.Q] = c; });
  // ONE route through the page: one root, one clock. T counts the year's ticks; t = T mod 30 is the tick of the day;
  // closing (0..1) is the day's close, when the modem curls the coil into the ring and lays it on the chart.
  // a reader who asks for less motion gets the page standing still; play starts it
  const still = typeof matchMedia === "function" && matchMedia("(prefers-reduced-motion: reduce)").matches;
  const st = { T: 0, t: 0, closing: -1, yaw: 0.55, run: !still };
  const tickNow = () => st.T % DAY;
  const frac = (s) => { const p = String(s).split("/"); return p.length === 2 ? +p[0] / +p[1] : +p[0]; };
  const css = (n, fb) => (getComputedStyle(document.body).getPropertyValue(n) || "").trim() || fb;
  const COL = () => ({
    fg: getComputedStyle(document.body).color, muted: css("--muted", "#888"),
    line: "rgba(128,128,128,0.35)", e: "#4a90d9", b: "#e0832f", b2: "#c0392b", c2: "#2e9e6b", c3: "#8e44ad", c5: "#d4a017",
  });
  function fit(cv) {
    const r = window.devicePixelRatio || 1, w = cv.clientWidth, h = cv.clientHeight;
    if (cv.width !== Math.round(w * r) || cv.height !== Math.round(h * r)) { cv.width = Math.round(w * r); cv.height = Math.round(h * r); }
    const x = cv.getContext("2d"); x.setTransform(r, 0, 0, r, 0, 0); x.clearRect(0, 0, w, h); return [x, w, h];
  }
  function isDark() {   // the page's own theme, read from its background
    const m = (getComputedStyle(document.body).backgroundColor || "").match(/\d+/g);
    return m ? (+m[0] * 0.299 + +m[1] * 0.587 + +m[2] * 0.114) < 128 : false;
  }
  new MutationObserver(() => setTimeout(() => drawAll(), 30)).observe(document.documentElement, { attributes: true });
  const bitCol = (g, C) => g === 0 ? C.e : (Math.abs(g) === 2 ? C.b2 : C.b);

  // ---------- layer 1: the machine, a console: E8's 240 roots in eight rings of thirty, each blinking its bit ----------
  st.mult = 0; st.root = D.multiplets[0].default_root; st.within = 1;
  function rootView() { const r = M.roots[st.root], c = CLS[r.E + "," + r.Q]; return { index: st.root, r: r, theta: c.theta, u: c.u, phi: c.phi, steady: r.f + "/" + DAY }; }
  function stamp(id) { document.getElementById(id).textContent = "tick " + st.t + " · " + WD["mp.day"] + " " + (Math.floor(st.T / DAY) + 1); }
  function drawMachine() {
    const C = COL(), cv = document.getElementById("mp-machine"), [x, w, h] = fit(cv), G = D.grid, t = tickNow();
    const m = D.machine, mu = D.multiplets[st.mult], on = new Set(mu.roots), cw = w / 30, ch = h / G.length, r = Math.min(cw, ch) * 0.36;
    const dark = isDark(), K = dark ? { bg: "#0b0f14", off: "#1d2a38", sel: "#f4f4f4", beta: "#3ddc84", p1: "#ffb347", m1: "#58c4ff", p2: "#ff5a4e" }
      : { bg: "#e9edf1", off: "#c3ccd6", sel: "#1b1f24", beta: "#14934d", p1: "#e07b00", m1: "#1f7fd1", p2: "#d0342c" };
    x.fillStyle = K.bg; x.fillRect(0, 0, w, h);
    G.forEach((row, i) => row.forEach((ri, j) => {
      const g = M.roots[ri].bits[t], px = cw * (j + 0.5), py = ch * (i + 0.5), sel = on.has(ri);
      x.beginPath(); x.arc(px, py, r, 0, 7);
      x.fillStyle = g === 0 ? K.off : (Math.abs(g) === 2 ? K.p2 : (g > 0 ? K.p1 : K.m1));
      x.globalAlpha = sel ? 1 : (g === 0 ? 0.6 : (dark ? 0.45 : 0.6)); x.fill(); x.globalAlpha = 1;
      if (sel) { x.strokeStyle = K.sel; x.lineWidth = 1.5; x.stroke(); }
      if (ri === m.beta[t]) { x.beginPath(); x.arc(px, py, r + 5, 0, 7); x.strokeStyle = K.beta; x.lineWidth = 3; x.stroke(); }
    }));
    cv.onclick = (e) => {
      const b = cv.getBoundingClientRect(), j = Math.floor((e.clientX - b.left) / cw), i = Math.floor((e.clientY - b.top) / ch);
      if (G[i] && G[i][j] !== undefined) { const ri = G[i][j]; st.root = ri; st.mult = D.multiplets.findIndex((m) => m.roots.includes(ri)); document.getElementById("mp-multiplet").value = String(st.mult); drawAll(); }
    };
    stamp("mp-read-machine"); document.getElementById("mp-read-bar").textContent = M.roots[st.root].E + " " + WD["mp.empty"] + ", " + M.roots[st.root].Q + " " + WD["mp.carrying"] + " · f = " + M.roots[st.root].f;
    drawRings();
  }

  // the three rings as a digon, a triangle and a pentagon, each turning about its centre by 360/q a tick; one corner of
  // each touches the meeting point, and the three corners there with the steady part make the bit
  function drawRings() {
    const C = COL(), [x, w, h] = fit(document.getElementById("mp-rings")), r = M.roots[st.root], t = tickNow();
    const R = Math.min(h * 0.27, w * 0.17), mx = w * 0.5, my = h * 0.62;
    const ease = Math.min(1, st.within / 0.45), turn = 1 - Math.pow(1 - ease, 3);     // the turn within the tick
    // the direction from the meeting point to each shape's centre
    const dir = { 2: -Math.PI / 2, 3: Math.PI, 5: 0 }, look = { 2: C.c2, 3: C.c3, 5: C.c5 };
    const vmax = Math.max(1e-9, ...[2, 3, 5].flatMap((q) => r.rings[String(q)].map((v) => Math.abs(frac(v)))));
    const tPrev = (t - 1 + DAY) % DAY;
    D.machine.shapes.slice().sort((p, q) => q.corners - p.corners).forEach((sh) => {
      const q = sh.corners, col = look[sh.carrier], vals = r.rings[String(sh.carrier)], step = frac(sh.step_degrees) * Math.PI / 180;
      const ox = mx + R * Math.cos(dir[q]), oy = my + R * Math.sin(dir[q]), back = dir[q] + Math.PI;   // centre to meeting point
      // corner i points at the meeting point when i is the meeting corner; between ticks the shape turns by one step
      const k = sh.meeting[t], kPrev = sh.meeting[tPrev], spin = st.closing >= 0 ? 0 : (1 - turn) * step;
      const ang = (i) => back + (i - k) * step + spin * (k === kPrev ? 0 : 1);
      const corner = (i) => [ox + R * Math.cos(ang(i)), oy + R * Math.sin(ang(i)), ang(i)];
      x.beginPath(); for (let i = 0; i <= q; i++) { const p = corner(i % q); i ? x.lineTo(p[0], p[1]) : x.moveTo(p[0], p[1]); }
      if (q > 2) { x.globalAlpha = 0.09; x.fillStyle = col; x.fill(); x.globalAlpha = 1; }
      x.strokeStyle = col; x.lineWidth = 2.2; x.stroke();
      x.beginPath(); x.arc(ox, oy, 2.5, 0, 7); x.fillStyle = col; x.fill();
      vals.forEach((v, i) => {
        const [px, py, a] = corner(i), fv = frac(v), rr = 6 + 12 * Math.abs(fv) / vmax, at = i === k && turn > 0.98;
        x.beginPath(); x.arc(px, py, rr, 0, 7); x.fillStyle = fv > 0 ? C.b : (fv < 0 ? C.e : C.line);
        x.globalAlpha = at ? 1 : 0.55; x.fill(); x.globalAlpha = 1;
        if (at) { x.strokeStyle = C.fg; x.lineWidth = 2; x.stroke(); }
        x.fillStyle = C.fg; x.font = "12px sans-serif"; x.textAlign = "center";
        if (!at) x.fillText(v, px + (rr + 13) * Math.cos(a), py + (rr + 13) * Math.sin(a) + 4);
      });
      x.fillStyle = col; x.font = "bold 13px sans-serif"; x.textAlign = "center";
      x.fillText("c" + sh.carrier + " · " + sh.step_degrees + "° a tick", q === 2 ? (w < 600 ? ox + R * 0.95 : ox - R * 0.9) : ox, q === 2 ? oy - R * 0.6 : oy + R + 40);
    });
    // the meeting point and the bit beside it
    x.strokeStyle = C.fg; x.lineWidth = 1.5; x.beginPath(); x.arc(mx, my, 24, 0, 7); x.setLineDash([3, 3]); x.stroke(); x.setLineDash([]);
    const g = r.bits[t], parts = [String(r.f) + "/" + DAY].concat(D.machine.shapes.map((sh) => r.rings[String(sh.carrier)][sh.meeting[t]]));
    const narrow = w < 600, bx = narrow ? w * 0.13 : mx + R * 1.75, by = narrow ? my - R * 1.75 : my - R * 1.5;
    x.globalAlpha = turn; x.fillStyle = bitCol(g, C); x.font = "bold " + Math.round(R * 0.5) + "px sans-serif"; x.textAlign = "center";
    x.fillText(g > 0 ? "+" + g : String(g), bx, by); x.fillStyle = C.fg; x.font = "12px sans-serif";
    if (narrow) x.textAlign = "left";
    x.fillText("g = " + parts.join(" + ").replace(/\+ -/g, "− "), narrow ? 4 : bx, narrow ? by + 18 : by + 22); x.globalAlpha = 1; x.textAlign = "center";
    if (!narrow) { x.strokeStyle = C.line; x.beginPath(); x.moveTo(mx + 18, my - 18); x.lineTo(bx - R * 0.3, by + 30); x.stroke(); }
    if (st.closing >= 0 || t === 0) { x.fillStyle = C.c2; x.font = "bold 13px sans-serif"; x.fillText(WD["mp.day_closes"] + " · w³⁰ = 1", narrow ? w / 2 : bx, narrow ? h - 8 : by + 44); }
    if (Math.abs(g) === 2) {   // the dot through the middle is this root (or its opposite): beta_t = +-alpha
      x.fillStyle = bitCol(g, C); x.font = "bold 13px sans-serif"; x.textAlign = narrow ? "left" : "center";
      x.fillText(WD[g > 0 ? "mp.dot_is_root" : "mp.dot_is_opposite"], narrow ? 4 : bx, narrow ? by + 34 : by + 62); x.textAlign = "center";
    }
    // the day's strip: the bits so far
    const [y, w2, h2] = fit(document.getElementById("mp-strip")), cell = w2 / DAY;
    const m = D.machine;
    r.bits.forEach((_, tt) => {
      const gg = r.bits[m.strip_cell_tick[tt]];
      y.fillStyle = bitCol(gg, C); y.globalAlpha = tt <= t ? (gg === 0 ? 0.35 : 1) : 0.08;
      y.fillRect(tt * cell + 1, 4, cell - 2, h2 - 24); y.globalAlpha = 1;
      if (tt <= t) { y.fillStyle = C.fg; y.font = "11px sans-serif"; y.textAlign = "center"; y.fillText(gg > 0 ? "+" + gg : String(gg), tt * cell + cell / 2, h2 - 6); }
      if (tt <= t && Math.abs(gg) === 2) { y.fillStyle = C.fg; y.beginPath(); y.moveTo(tt * cell + cell / 2 - 4, 0); y.lineTo(tt * cell + cell / 2 + 4, 0); y.lineTo(tt * cell + cell / 2, 6); y.fill(); }
    });
    y.strokeStyle = C.fg; y.lineWidth = 2; y.strokeRect(t * cell + 0.5, 2, cell - 1, h2 - 20);
  }

  // ---------- layer 2: the modem (the coil bends into a ring on the sphere, the sphere unrolls into the chart) ----------
  function rot(p, yaw, pitch) {
    const cy = Math.cos(yaw), sy = Math.sin(yaw), cp = Math.cos(pitch), sp = Math.sin(pitch);
    const X = p[0] * cy + p[2] * sy, Z = -p[0] * sy + p[2] * cy, Y = p[1] * cp - Z * sp;
    return [X, Y, Z * cp + p[1] * sp];
  }
  function axisPoint(a, f, Rs) {
    // a in [0, DAY]: the tick; the stage s in [0, 3] decides the shape of the coil's axis
    const s = st.stage, th = f.theta, u = frac(f.u), ph = f.phi === null ? 2.6 * Math.sign(u) : Math.max(-2.6, Math.min(2.6, f.phi));
    const half = DAY / 2, R0 = DAY / (2 * Math.PI);
    if (s <= 1) return [a - half, 0, 0];
    if (s <= 2) {
      const b = s - 1, k = b * 2 * Math.PI / DAY, q = a - half;
      const X = k < 1e-6 ? q : Math.sin(k * q) / k, Z = k < 1e-6 ? 0 : (Math.cos(k * q) - 1) / k + b * R0;
      const sc = 1 + b * (Rs * Math.cos(th) / R0 - 1);
      return [X * sc, b * Rs * u, Z * sc];
    }
    // unroll: latitude ring (cos th sin L, u, cos th cos L) to the chart (L, phi, 0); e = 1 - s
    const s3 = s - 2, e = 1 - s3, Lg = 2 * Math.PI * (a - half) / DAY;
    let X, Z;
    if (e < 1e-4) { X = Lg; Z = 0; } else { X = Math.sin(Lg * e) / e; Z = (Math.cos(Lg * e) - 1) / e + e; }
    const c = e * Math.cos(th) + s3, hh = e * u + s3 * ph;
    return [Rs * c * X, Rs * hh, Rs * c * Z];
  }
  function drawModem() {
    const C = COL(), [x, w, h] = fit(document.getElementById("mp-modem")), f = rootView(), Rs = 6.5;
    st.stage = st.closing >= 0 ? 1 + 2 * Math.min(1, st.closing * 1.3) : 1;
    const flat = Math.max(0, Math.min(1, st.stage - 2)), sc = Math.min(w / (w < 600 ? 36 : 42), h / 18), pitch = 0.32 * (1 - flat), yaw = (st.stage > 1 ? 0.35 : 0.18) * (1 - flat);
    const P = (p) => { const r = rot(p, yaw, pitch); return [w / 2 + r[0] * sc, h * 0.5 - r[1] * sc, r[2]]; };
    const s = st.stage, amp = 1.0 * (s <= 2 ? 1 : 1 - 0.75 * (s - 2)), steady = frac(f.steady), N = DAY * PT;
    const re = (i) => f.r.coil.re[i];   // the carriers 2, 3, 5 together: the bit less the steady part
    const im = (i) => f.r.coil.im[i];
    // the sphere (fades in for the ring, out for the chart) and the chart's frame
    const sph = s < 1 ? 0 : s < 2 ? s - 1 : 3 - s;
    if (sph > 0.01) {
      x.globalAlpha = 0.35 * sph; x.strokeStyle = C.muted; x.lineWidth = 1;
      for (let lat = -60; lat <= 60; lat += 30) {
        const tl = lat * Math.PI / 180; x.beginPath();
        for (let i = 0; i <= 60; i++) { const L = i / 60 * 2 * Math.PI, p = P([Rs * Math.cos(tl) * Math.sin(L), Rs * Math.sin(tl), Rs * Math.cos(tl) * Math.cos(L)]); i ? x.lineTo(p[0], p[1]) : x.moveTo(p[0], p[1]); }
        x.stroke();
      }
      for (let k = 0; k < 6; k++) {
        const L = k * Math.PI / 6; x.beginPath();
        for (let i = 0; i <= 60; i++) { const tl = -Math.PI / 2 + i / 60 * Math.PI, p = P([Rs * Math.cos(tl) * Math.sin(L), Rs * Math.sin(tl), Rs * Math.cos(tl) * Math.cos(L)]); i ? x.lineTo(p[0], p[1]) : x.moveTo(p[0], p[1]); }
        x.stroke();
      }
      x.globalAlpha = 1;
    }
    // every class's latitude ring (stage 2) and chart line (stage 3), faint; the reading point dashed
    if (s > 1.6) {
      const lines = D.classes.map((c) => ({ u: frac(c.u), theta: c.theta, phi: c.phi, dash: false }));
      lines.push({ u: frac(D.modem.reading_u), theta: D.modem.reading_theta, phi: D.modem.reading_phi, dash: true });
      lines.forEach((c) => {
        const ff = { theta: c.theta, u: String(c.u), phi: c.phi };
        x.globalAlpha = Math.min(1, (s - 1.6) * 2) * (c.dash ? 0.8 : 0.3); x.strokeStyle = c.dash ? C.c2 : C.muted;
        x.setLineDash(c.dash ? [5, 4] : []); x.lineWidth = 1; x.beginPath();
        for (let i = 0; i <= 60; i++) { const p = P(axisPoint(i / 2, ff, Rs)); i ? x.lineTo(p[0], p[1]) : x.moveTo(p[0], p[1]); }
        x.stroke(); x.setLineDash([]);
        if (s > 2.6) { const e = P(axisPoint(DAY, ff, Rs)); x.fillStyle = x.strokeStyle; x.font = "11px sans-serif"; x.textAlign = "left"; x.fillText("u = " + (c.dash ? D.modem.reading_u + " (ω = " + D.modem.reading_omega + ")" : D.classes.find((k) => k.theta === c.theta).u), e[0] + 6, e[1] + 4); }
        x.globalAlpha = 1;
      });
    }
    // the coil: axis plus the carriers wound around it (re along up, im along the side)
    const pts = [];
    for (let i = 0; i <= N; i++) {
      const a = i / PT, A = axisPoint(a, f, Rs), B = axisPoint(Math.min(DAY, a + 0.05), f, Rs), B0 = axisPoint(Math.max(0, a - 0.05), f, Rs);
      let T = [B[0] - B0[0], B[1] - B0[1], B[2] - B0[2]]; const tn = Math.hypot(...T) || 1; T = T.map((v) => v / tn);
      let S = [T[2], 0, -T[0]]; const sn = Math.hypot(...S) || 1; S = S.map((v) => v / sn);   // side: T x up
      const y0 = (s <= 1 ? steady : 0) * 1;
      pts.push(P([A[0] + amp * im(i) * S[0], A[1] + y0 + amp * re(i), A[2] + amp * im(i) * S[2]]));
    }
    const grow = 1 - Math.pow(1 - Math.min(1, st.within / 0.45), 3), tNow = st.closing >= 0 ? DAY : st.t + grow;   // the coil grows by this tick's bit
    // the axis (the steady part)
    x.strokeStyle = C.c2; x.lineWidth = 1.3; x.setLineDash([5, 4]); x.beginPath();
    for (let i = 0; i <= N; i += 2) { const A = axisPoint(i / PT, f, Rs), p = P([A[0], A[1] + (s <= 1 ? steady : 0), A[2]]); i ? x.lineTo(p[0], p[1]) : x.moveTo(p[0], p[1]); }
    x.stroke(); x.setLineDash([]);
    // the whole day's coil, faint, so the layer is never blank; the grown part is drawn over it
    x.globalAlpha = 0.22; x.strokeStyle = C.fg; x.lineWidth = 1.6; x.beginPath();
    for (let i = 0; i <= N; i++) { const p = pts[i]; i ? x.lineTo(p[0], p[1]) : x.moveTo(p[0], p[1]); }
    x.stroke(); x.globalAlpha = 1;
    x.strokeStyle = C.fg; x.lineWidth = 2.2; x.beginPath();
    for (let i = 0; i <= N; i++) { if (i / PT > tNow + 1e-9) break; const p = pts[i]; i ? x.lineTo(p[0], p[1]) : x.moveTo(p[0], p[1]); }
    x.stroke();
    // the bits at whole ticks
    if (s < 1.5) {
      x.globalAlpha = s <= 1 ? 1 : 1 - 2 * (s - 1);
      for (let t = 0; t < DAY; t++) {
        if (t > tNow) break;
        const g = M.roots[f.index].bits[t], A = axisPoint(t, f, Rs), p = P([A[0], A[1] + g, A[2]]);
        x.beginPath(); x.arc(p[0], p[1], t === st.t && st.closing < 0 ? 6 : 3.4, 0, 7); x.fillStyle = bitCol(g, C); x.fill();
      }
      x.globalAlpha = 1;
    }
    const ph = f.phi === null ? "∞" : f.phi.toFixed(3);
    stamp("mp-read-modem"); document.getElementById("mp-read-modem").textContent +=
      " · g = " + f.r.bits[st.t] + (Math.abs(f.r.bits[st.t]) === 2 ? " (" + WD[f.r.bits[st.t] > 0 ? "mp.dot_is_root" : "mp.dot_is_opposite"] + ")" : "") + " · f/30 = " + f.steady + " · u = ω − α = " + f.u + " · θ = " + f.theta.toFixed(3) + " · φ = " + ph;
  }

  // ---------- layer 3: spacetime (x, y across, time up; the third direction dropped) ----------
  function drawSt() {
    const C = COL(), [x, w, h] = fit(document.getElementById("mp-st")), f = rootView(), S = D.spacetime;
    // the place after each tick, in the four links' counts, drawn in (t, x, y, z) through the links themselves
    const toPt = (c) => [0, 1, 2, 3].map((k) => c[0] * S.links[0][k] + c[1] * S.links[1][k] + c[2] * S.links[2][k] + c[3] * S.links[3][k]);
    const path = f.r.places.map(toPt), n = (st.T % S.ticks) + (st.closing >= 0 || st.within > 0.45 ? 1 : 0);
    let tmax = 1, smax = 0.6;
    path.forEach((p) => { tmax = Math.max(tmax, Math.abs(p[0])); smax = Math.max(smax, Math.abs(p[1]), Math.abs(p[2])); });
    const ts = Math.min(h * 0.4 / tmax, w * 0.3 / smax), ss = ts;
    const P = (q) => { const r = rot([q[1] * ss, q[0] * ts, q[2] * ss], st.yaw, 0.35); return [w / 2 + r[0], h / 2 - r[1]]; };
    // axes and the four null links from the origin, both ways in time
    x.strokeStyle = C.line; x.lineWidth = 1; x.beginPath();
    let a = P([-tmax, 0, 0, 0]), b = P([tmax, 0, 0, 0]); x.moveTo(a[0], a[1]); x.lineTo(b[0], b[1]); x.stroke();
    x.fillStyle = C.muted; x.font = "11px sans-serif"; x.fillText(WD["mp.time"], b[0] + 4, b[1]);
    S.links.forEach((nj, j) => {
      const k = tmax / nj[0];
      [1, -1].forEach((sg) => {
        const e = P(nj.map((v) => sg * k * v)), o = P([0, 0, 0, 0]);
        x.strokeStyle = [C.e, C.b, C.c3, C.c5][j]; x.globalAlpha = sg > 0 ? 0.8 : 0.3; x.lineWidth = 1.4;
        x.beginPath(); x.moveTo(o[0], o[1]); x.lineTo(e[0], e[1]); x.stroke(); x.globalAlpha = 1;
        if (sg > 0) { x.fillStyle = x.strokeStyle; x.fillText("n" + j, e[0] + 3, e[1]); }
      });
    });
    // where the bits land: the count laid on each link so far, a point on that link (the place is their sum)
    const cnt = f.r.places[n];
    S.links.forEach((nj, j) => { const p = P(nj.map((v) => cnt[j] * v)); x.beginPath(); x.arc(p[0], p[1], 4.5, 0, 7);
      x.fillStyle = [C.e, C.b, C.c3, C.c5][j]; x.fill(); x.fillStyle = C.fg; x.font = "11px sans-serif"; x.fillText(String(cnt[j]), p[0] + 6, p[1] - 4); });
    // the chronon's place, tick by tick
    x.strokeStyle = C.fg; x.lineWidth = 2; x.beginPath();
    for (let i = 0; i <= n; i++) { const p = P(path[i]); i ? x.lineTo(p[0], p[1]) : x.moveTo(p[0], p[1]); }
    x.stroke();
    const cur = P(path[n]); x.beginPath(); x.arc(cur[0], cur[1], 5, 0, 7); x.fillStyle = C.b; x.fill();
    const q = path[n], T = st.T % S.ticks, g = f.r.bits[T % DAY];
    if (n > T) { const a0 = P(path[T]); x.strokeStyle = C.b; x.lineWidth = 4; x.beginPath(); x.moveTo(a0[0], a0[1]); x.lineTo(cur[0], cur[1]); x.stroke(); }
    stamp("mp-read-st"); document.getElementById("mp-read-st").textContent +=
      " · g = " + g + (Math.abs(g) === 2 ? " (" + WD[g > 0 ? "mp.dot_is_root" : "mp.dot_is_opposite"] + ")" : "") + " → n" + S.link_of_tick[T] + " · " + WD["mp.place"] + " (t, x, y, z) = (" + q.map((v) => v.toFixed(2)).join(", ") + ")";
  }

  // ---------- layer 2, the modem whole: five panels on the one clock (st.T) and the one root (st.root) ----------
  // Every number drawn is in the data (visuals/modem/build.py from physics.modem): the carriers' cosines, the spectrum,
  // the brightnesses, the classes' latitudes and heights, the levels on the stack, E8 in its Coxeter plane, E9's marks,
  // the screen's holons, edges, window and corners, each root's parts on the screen and in the window.
  const SCR = D.screen, SK = D.stack;
  const PAL = () => {
    const C = COL(), dk = isDark();
    return Object.assign(C, {
      steady: dk ? "#7db0f2" : "#1e4b82", c2: dk ? "#5fd39a" : "#1f8a5b", c3: dk ? "#c9a2f5" : "#7b3fb8", c5: dk ? "#f2c14e" : "#a66f00",
      pos: dk ? "#ffb347" : "#d06a00", neg: dk ? "#58c4ff" : "#1f6fc0", two: dk ? "#ff6b5e" : "#c0392b",
      panel: css("--panel", dk ? "#1b1d22" : "#f7f5f0"), bg: css("--bg", dk ? "#141518" : "#fdfcfa"),
      grid: dk ? "rgba(255,255,255,0.05)" : "rgba(0,0,0,0.035)", rule: dk ? "rgba(255,255,255,0.16)" : "rgba(0,0,0,0.14)",
      shown: dk ? "#5fd39a" : "#166534", hid: dk ? "#f87171" : "#b91c1c",
      e0: dk ? "#fb923c" : "#c2410c", e1: dk ? "#7db0f2" : "#1d4ed8", e2: dk ? "rgba(170,180,200,0.45)" : "rgba(100,116,139,0.42)",
      links: dk ? ["#58c4ff", "#ffb347", "#c9a2f5", "#f2c14e"] : ["#1f6fc0", "#d06a00", "#7b3fb8", "#a66f00"],
    });
  };
  const CARC = (K, q) => ({ 1: K.steady, 2: K.c2, 3: K.c3, 5: K.c5 })[q] || K.muted;
  const fade = (t) => (st.run && t > tickNow() ? 0.25 : 1);   // the rest of the day, faint while it plays; whole when still
  const FONT = (px, b) => (b ? "600 " : "") + px + "px ui-sans-serif, -apple-system, 'Helvetica Neue', Arial, sans-serif";
  const MATHF = (px) => "italic " + px + "px 'Latin Modern Roman', 'STIX Two Text', Georgia, serif";
  function say(x, s, X, Y, col, px, align, bold, math) {
    x.fillStyle = col; x.font = math ? MATHF(px) : FONT(px, bold); x.textAlign = align || "left"; x.fillText(s, X, Y);
  }
  const sgn = (v) => (v > 0 ? "+" + v : String(v).replace("-", "−"));
  const fstr = (s) => String(s).replace("-", "−");
  const wave = (params, q, t) => params.reduce((a, p) => a + p[1] * Math.cos(2 * Math.PI * p[0] * t / q + p[2]), 0);
  const imgCache = {};
  function images(i) {      // w^t alpha for t = 0 .. a year: the root the chronon is at each tick
    if (!imgCache[i]) { const out = [i]; for (let t = 0; t < D.spacetime.ticks; t++) out.push(M.next[out[t]]); imgCache[i] = out; }
    return imgCache[i];
  }
  const live = (id, s) => { const el = document.getElementById(id); if (el) el.textContent = s; };
  function frameBox(x, X0, Y0, X1, Y1, K, title) {
    x.fillStyle = K.grid; x.fillRect(X0, Y0, X1 - X0, Y1 - Y0);
    if (title) say(x, title, X0 + 8, Y0 + 15, K.muted, 11.5, "left", true);
  }

  // (a) modulation: the bits as the steady part and three carriers; the spectrum and the brightnesses beside
  function drawModulation() {
    const K = PAL(), [x, w, h] = fit(document.getElementById("mp-c-modulation")), r = M.roots[st.root], t0 = tickNow();
    const wide = w >= 700, WW = wide ? w * 0.63 : w, WH = wide ? h : h * 0.6;
    const rows = [["g", 0, K.fg], ["f/30", 1, K.steady], ["c₂", 2, K.c2], ["c₃", 3, K.c3], ["c₅", 5, K.c5]];
    const L = 74, R = WW - 12, top = 6, rh = (WH - top - 26) / rows.length, sx = (t) => L + (R - L) * (t + 0.5) / DAY;
    const sy = rh / 2 / 2.25;       // one scale for every row, so the rows add: a bit of 2 fills its row
    const val = (q, t) => (q === 1 ? r.f / DAY : wave(r.waves[String(q)], q, t));
    const ring = (q, t) => (q === 1 ? r.f / DAY : frac(r.rings[String(q)][t % q]));
    x.fillStyle = K.rule; x.globalAlpha = 0.5; x.fillRect(sx(t0) - (R - L) / DAY / 2, top, (R - L) / DAY, rh * rows.length); x.globalAlpha = 1;
    rows.forEach(([lab, q, col], k) => {
      const y0 = top + rh * (k + 0.5);
      if (k % 2 === 0) { x.fillStyle = K.grid; x.fillRect(L, y0 - rh / 2, R - L, rh); }
      x.strokeStyle = K.rule; x.lineWidth = 1; x.beginPath(); x.moveTo(L, y0); x.lineTo(R, y0); x.stroke();
      say(x, lab, L - 10, y0 + 5, col, 14, "right", false, true);
      if (k > 0) say(x, k === 1 ? "=" : "+", 8, y0 + 5, K.muted, 14, "left");
      x.lineWidth = 1.7; x.beginPath();                    // the wave between whole ticks
      for (let i = 0; i <= 360; i++) {
        const tt = -0.5 + DAY * i / 360, v = q ? val(q, tt) : [1, 2, 3, 5].reduce((a, qq) => a + val(qq, tt), 0), X = sx(tt), Y = y0 - sy * v;
        i ? x.lineTo(X, Y) : x.moveTo(X, Y);
      }
      x.strokeStyle = q ? col : K.muted; x.globalAlpha = q ? 0.9 : 0.6; if (!q) x.setLineDash([3, 3]); x.stroke(); x.setLineDash([]); x.globalAlpha = 1;
      for (let tt = 0; tt < DAY; tt++) {                   // the values at whole ticks, which add to the bit
        const v = q ? ring(q, tt) : r.bits[tt], X = sx(tt), Y = y0 - sy * v, c = q ? col : bitCol(v, K);
        x.globalAlpha = fade(tt); x.strokeStyle = c; x.lineWidth = q ? 1.4 : 2.4;
        x.beginPath(); x.moveTo(X, y0); x.lineTo(X, Y); x.stroke();
        x.beginPath(); x.arc(X, Y, tt === t0 ? 4.6 : (q ? 2.4 : 3.4), 0, 7); x.fillStyle = c; x.fill();
        x.globalAlpha = 1;
      }
    });
    for (let tt = 0; tt < DAY; tt += 5) say(x, String(tt), sx(tt), WH - 8, K.muted, 10.5, "center");
    say(x, "t", R, WH - 8, K.muted, 12, "right", false, true);
    // the spectrum: one-sided power of the thirty bits, k = 0 .. 15, coloured by the period 30/gcd(k, 30)
    const gcd = (a, b) => (b ? gcd(b, a % b) : a), sp = r.spectrum, pmax = Math.max(1e-9, ...sp);
    const X0 = wide ? WW + 14 : 8, X1 = w - 8, Y0 = wide ? 6 : WH + 8, Y1 = h - 6;
    frameBox(x, X0, Y0, X1, Y1, K, WD["mp.spectrum"] + ", |ĝₖ|²");
    const bx0 = X0 + 14, bx1 = X1 - 10, by1 = Y0 + (Y1 - Y0) * (wide ? 0.58 : 0.5), by0 = Y0 + 30, bw = (bx1 - bx0) / sp.length;
    x.strokeStyle = K.rule; x.beginPath(); x.moveTo(bx0, by1); x.lineTo(bx1, by1); x.stroke();
    sp.forEach((p, k) => {
      const per = DAY / gcd(k, DAY), q = [1, 2, 3, 5].includes(per) ? per : 0, X = bx0 + bw * (k + 0.5), H = (by1 - by0) * p / pmax;
      if (q) { x.fillStyle = CARC(K, q); x.fillRect(X - bw * 0.32, by1 - H, bw * 0.64, H); say(x, "T" + "=" + per, X, by1 - H - 4, CARC(K, q), 9.5, "center"); }
      else { x.fillStyle = K.muted; x.globalAlpha = 0.5; x.fillRect(X - 1, by1 - 2, 2, 2); x.globalAlpha = 1; }
      if (k % 3 === 0 || q) say(x, String(k), X, by1 + 12, q ? CARC(K, q) : K.muted, 9.5, "center");
    });
    say(x, "k", bx1, by1 + 24, K.muted, 11, "right", false, true);
    say(x, WD["mp.dark"] + ": T = " + D.modem.dark.join(", "), bx0, by1 + 26, K.muted, 10.5, "left");
    // the brightness on each part: |P_d alpha|^2, the four adding to 2
    const names = [[1, "|P₁α|²"], [2, "|P₂α|²"], [3, "|P₃α|²"], [5, "|P₅α|²"]];
    let yy = by1 + 46; const step = Math.min(22, Math.max(14, (Y1 - yy - 4) / 4.4));
    say(x, WD["mp.brightness"], bx0, yy, K.muted, 11, "left", true); say(x, "Σ = 2", bx1, yy, K.fg, 11.5, "right", true); yy += step;
    names.forEach(([q, lab]) => {
      const v = frac(r.brightness[String(q)]);
      x.fillStyle = CARC(K, q); x.fillRect(bx0, yy - 9, Math.max(1.5, (bx1 - bx0 - 110) * v / 2), 10);
      say(x, lab + " = " + r.brightness[String(q)], bx1, yy, CARC(K, q), 11, "right");
      yy += step;
    });
    const g = r.bits[t0];
    live("mp-live-modulation", "g" + subs(t0) + " = " + sgn(g));
    live("mp-read-modulation", "tick " + t0 + " · g = " + sgn(g) + " = " + fstr(r.f + "/" + DAY) + " " + [2, 3, 5].map((q) => "+ " + fstr(r.rings[String(q)][t0 % q])).join(" ").replace(/\+ −/g, "− "));
  }
  function subs(n) { return String(n).split("").map((c) => "₀₁₂₃₄₅₆₇₈₉"[+c]).join(""); }

  // (b) projection: the sphere with every class's latitude, Mercator's chart with every class's height
  function drawProjection() {
    const K = PAL(), [x, w, h] = fit(document.getElementById("mp-c-projection")), f = rootView(), t0 = tickNow();
    const wide = w >= 700, mo = D.modem;
    const scx = wide ? w * 0.2 : w / 2, scy = wide ? h * 0.52 : h * 0.25, Rs = wide ? Math.min(w * 0.16, h * 0.4) : Math.min(w * 0.38, h * 0.2);
    const tilt = 0.42, lonOf = (t) => -Math.PI + 2 * Math.PI * (t + 0.5) / DAY;
    const S3 = (lat, lon) => {
      const X = Math.cos(lat) * Math.sin(lon), Y = Math.sin(lat), Z = Math.cos(lat) * Math.cos(lon);
      return [scx + Rs * X, scy - Rs * (Y * Math.cos(tilt) - Z * Math.sin(tilt)), Y * Math.sin(tilt) + Z * Math.cos(tilt)];
    };
    const curve = (fn, n, style) => {        // a closed curve on the sphere, its far side dashed and faint
      for (let i = 0; i < n; i++) {
        const a = fn(i / n), b = fn((i + 1) / n), back = (a[2] + b[2]) / 2 < 0;
        x.globalAlpha = (style.alpha || 1) * (back ? 0.3 : 1); x.strokeStyle = style.col; x.lineWidth = style.lw || 1;
        x.beginPath(); x.moveTo(a[0], a[1]); x.lineTo(b[0], b[1]); x.stroke();
      }
      x.globalAlpha = 1;
    };
    x.beginPath(); x.arc(scx, scy, Rs, 0, 7); x.fillStyle = K.grid; x.fill(); x.strokeStyle = K.rule; x.lineWidth = 1.2; x.stroke();
    for (let k = 0; k < 6; k++) curve((s) => S3(-Math.PI / 2 + Math.PI * s, k * Math.PI / 6), 40, { col: K.rule });
    curve((s) => S3(0, 2 * Math.PI * s), 60, { col: K.muted, alpha: 0.7 });
    const cl = D.classes, mine = cl.find((c) => c.u === f.u);
    cl.forEach((c) => {
      const me = c === mine;
      curve((s) => S3(c.theta, 2 * Math.PI * s), 72, { col: me ? K.pos : K.muted, lw: me ? 2.2 : 1, alpha: me ? 1 : 0.65 });
    });
    x.setLineDash([5, 4]); curve((s) => S3(mo.reading_theta, 2 * Math.PI * s), 72, { col: K.shown, lw: 1.5 }); x.setLineDash([]);
    for (let t = 0; t < DAY; t++) {           // the day runs round the class's latitude, a tick a step
      const p = S3(f.theta, lonOf(t)); if (p[2] < -0.05 && t !== t0) continue;
      x.globalAlpha = fade(t) * (p[2] < 0 ? 0.4 : 1); x.beginPath(); x.arc(p[0], p[1], t === t0 ? 6 : 2.6, 0, 7); x.fillStyle = bitCol(f.r.bits[t], K); x.fill(); x.globalAlpha = 1;
      if (t === t0) { x.strokeStyle = K.fg; x.lineWidth = 1.5; x.stroke(); }
    }
    say(x, WD["mp.sphere"] + " · sin θ = u", scx, wide ? h - 10 : scy + Rs + 22, K.muted, 12, "center");
    // the chart: longitude across (the day's ticks), height phi; u = 1 at the pole runs off to infinity
    const CX0 = wide ? w * 0.42 : 34, CX1 = w - 92, CY0 = wide ? 22 : h * 0.5, CY1 = h - 30, cm = (CY0 + CY1) / 2;
    const fmax = 0.95, fy = (ph) => cm - (CY1 - CY0) / 2 * ph / fmax, cx = (t) => CX0 + (CX1 - CX0) * (t + 0.5) / DAY;
    frameBox(x, CX0, CY0, CX1, CY1, K, null);
    for (let t = 0; t <= DAY; t += 5) { const X = CX0 + (CX1 - CX0) * t / DAY; x.strokeStyle = K.rule; x.beginPath(); x.moveTo(X, CY0); x.lineTo(X, CY1); x.stroke(); say(x, String(t), X, CY1 + 13, K.muted, 10.5, "center"); }
    say(x, WD["mp.chart"] + " · tanh φ = u", (CX0 + CX1) / 2, CY0 - 7, K.muted, 12, "center");
    say(x, "φ", CX0 - 8, CY0 + 12, K.muted, 13, "right", false, true);
    if (!wide) say(x, "t", CX1, CY1 + 26, K.muted, 12, "right", false, true);
    cl.forEach((c) => {
      const me = c === mine, Y = c.phi === null ? CY0 + 4 : fy(c.phi), col = me ? K.pos : K.muted;
      x.strokeStyle = col; x.lineWidth = me ? 2.2 : 1; x.globalAlpha = me ? 1 : 0.7;
      x.beginPath(); x.moveTo(CX0, Y); x.lineTo(CX1, Y); x.stroke(); x.globalAlpha = 1;
      say(x, "u = " + fstr(c.u) + (c.phi === null ? ", φ → ∞" : ""), CX1 + 6, Y + 4, col, 11, "left", me);
    });
    const ry = fy(mo.reading_phi);
    x.setLineDash([6, 4]); x.strokeStyle = K.shown; x.lineWidth = 1.6; x.beginPath(); x.moveTo(CX0, ry); x.lineTo(CX1, ry); x.stroke(); x.setLineDash([]);
    say(x, WD["mp.reading"] + ": u = " + fstr(mo.reading_u) + ", ω = " + mo.reading_omega + ", 1/α = " + mo.inverse_alpha_reading.toFixed(0), CX0 + 6, ry + 15, K.shown, 11.5, "left", true);
    const my = f.phi === null ? CY0 + 4 : fy(f.phi);
    for (let t = 0; t < DAY; t++) {
      x.globalAlpha = fade(t); x.beginPath(); x.arc(cx(t), my, t === t0 ? 6 : 2.6, 0, 7); x.fillStyle = bitCol(f.r.bits[t], K); x.fill(); x.globalAlpha = 1;
      if (t === t0) { x.strokeStyle = K.fg; x.lineWidth = 1.5; x.stroke(); }
    }
    if (wide) {                                // the same latitude, carried from the sphere to the chart
      const a = S3(f.theta, Math.PI / 2);
      x.strokeStyle = K.pos; x.globalAlpha = 0.55; x.setLineDash([2, 3]); x.lineWidth = 1.2;
      x.beginPath(); x.moveTo(a[0] + 4, a[1]); x.bezierCurveTo((a[0] + CX0) / 2, a[1], (a[0] + CX0) / 2, my, CX0, my); x.stroke(); x.setLineDash([]); x.globalAlpha = 1;
    }
    const ph = f.phi === null ? "∞" : f.phi.toFixed(4);
    live("mp-live-projection", "u = " + fstr(f.u) + " · φ = " + ph);
    live("mp-read-projection", "u = ω − α = " + fstr(f.u) + " · θ = " + f.theta.toFixed(4) + " · φ = " + ph + " · " + WD["mp.reading"] + " u = " + fstr(mo.reading_u) + " → 1/α = " + mo.inverse_alpha_reading.toFixed(0));
  }

  // (c) the stack: frames of E8 at E9, the chronon climbing a level for each bit; the level over a year; E9's marks
  function drawStack() {
    const K = PAL(), [x, w, h] = fit(document.getElementById("mp-c-stack")), r = M.roots[st.root], T = st.T % D.spacetime.ticks;
    const lv = r.levels, lo = Math.min(0, ...lv), hi = Math.max(0, ...lv), im = images(st.root), mu = new Set(D.multiplets[st.mult].roots);
    const wide = w >= 700, AX1 = wide ? w * 0.48 : w, AY1 = wide ? h - 10 : h * 0.56;
    const cxm = AX1 / 2 + 10, rx = AX1 * 0.36, ry = rx * 0.32, nF = hi - lo + 1;
    const gap = Math.min(34, (AY1 - 2 * ry - 20) / Math.max(1, nF - 1)), used = 2 * ry + gap * (nF - 1);
    const fy = (n) => AY1 - (AY1 - used) / 2 - ry - (n - lo) * gap;
    const at = (i, n) => [cxm + rx * SK.cox[i][0], fy(n) + ry * SK.cox[i][1]];
    const nNow = lv[T];
    for (let n = lo; n <= hi; n++) {
      const y = fy(n), here = n === nNow, zero = n === 0;
      x.beginPath(); x.ellipse(cxm, y, rx * 1.06, ry * 1.06, 0, 0, 7);
      x.fillStyle = K.bg; x.globalAlpha = 0.72; x.fill(); x.globalAlpha = 1;
      x.strokeStyle = here ? K.pos : (zero ? K.fg : K.rule); x.lineWidth = here || zero ? 1.6 : 1; x.stroke();
      if (here || zero || nF <= 9) {
        for (let i = 0; i < 240; i++) {
          const p = at(i, n); x.beginPath(); x.arc(p[0], p[1], here || zero ? 1.7 : 1.1, 0, 7);
          x.fillStyle = mu.has(i) && here ? K.pos : K.muted; x.globalAlpha = here ? 0.85 : (zero ? 0.55 : 0.3); x.fill();
        }
        x.globalAlpha = 1;
      }
      if (here || zero || (n - lo) % Math.max(1, Math.ceil(nF / 8)) === 0) say(x, "n = " + fstr(n), cxm - rx * 1.06 - 6, y + 4, here ? K.pos : K.muted, 10.5, "right", here);
    }
    // the chronon's way through the stack this day: at tick t it is w^t alpha on frame n_t
    x.lineWidth = 1.4;
    const d0 = T - (T % DAY);
    for (let t = d0; t < d0 + DAY; t++) {
      const a = at(im[t], lv[t]), b = at(im[t + 1], lv[t + 1]);
      x.strokeStyle = K.pos; x.globalAlpha = st.run && t >= T ? 0.1 : 0.8;
      x.beginPath(); x.moveTo(a[0], a[1]); x.lineTo(b[0], b[1]); x.stroke();
    }
    x.globalAlpha = 1;
    const cur = at(im[T], nNow), base = at(im[T], 0);
    x.setLineDash([4, 4]); x.strokeStyle = K.fg; x.lineWidth = 1.2; x.beginPath(); x.moveTo(cur[0], cur[1]); x.lineTo(base[0], base[1]); x.stroke(); x.setLineDash([]);
    x.beginPath(); x.arc(base[0], base[1], 4, 0, 7); x.strokeStyle = K.fg; x.stroke();
    x.beginPath(); x.arc(cur[0], cur[1], 6.5, 0, 7); x.fillStyle = K.pos; x.fill(); x.strokeStyle = K.fg; x.lineWidth = 1.5; x.stroke();
    say(x, "α + nδ ↦ α", (cur[0] + base[0]) / 2 + 10, (cur[1] + base[1]) / 2 + (nNow === 0 ? -14 : 4), K.fg, 13, "left", false, true);
    // the level over a year: one frame is four days, ℶ = 120 ticks; each tick's bit laid on its link
    const PX0 = wide ? w * 0.53 : 34, PX1 = w - 12, PY0 = wide ? 22 : AY1 + 22, PY1 = wide ? h * 0.55 : AY1 + (h - AY1) * 0.52;
    frameBox(x, PX0, PY0 - 16, PX1, PY1 + 18, K, WD["mp.level"] + " n · " + WD["mp.year"] + " = " + SK.year);
    const yr = D.spacetime.ticks, px = (t) => PX0 + 8 + (PX1 - PX0 - 16) * t / yr, span = Math.max(1, hi - lo);
    const py = (n) => PY1 - 6 - (PY1 - PY0 - 14) * (n - lo) / span;
    for (let dd = 1; dd < SK.links; dd++) { const X = px(dd * DAY); x.strokeStyle = K.rule; x.beginPath(); x.moveTo(X, PY0); x.lineTo(X, PY1); x.stroke(); }
    for (let dd = 0; dd < SK.links; dd++) say(x, WD["mp.day"] + " " + (dd + 1), px(dd * DAY + DAY / 2), PY1 + 13, K.muted, 10, "center");
    x.strokeStyle = K.rule; x.beginPath(); x.moveTo(PX0 + 8, py(0)); x.lineTo(PX1 - 8, py(0)); x.stroke();
    for (let t = 0; t < yr; t++) {
      x.strokeStyle = K.links[D.spacetime.link_of_tick[t]]; x.lineWidth = 2; x.globalAlpha = st.run && t >= T ? 0.25 : 1;
      x.beginPath(); x.moveTo(px(t), py(lv[t])); x.lineTo(px(t + 1), py(lv[t])); x.lineTo(px(t + 1), py(lv[t + 1])); x.stroke();
    }
    x.globalAlpha = 1;
    x.beginPath(); x.arc(px(T), py(lv[T]), 4.5, 0, 7); x.fillStyle = K.pos; x.fill();
    say(x, fstr(hi), PX1 - 6, py(hi) + 4, K.muted, 10, "right"); if (lo !== hi) say(x, fstr(lo), PX1 - 6, py(lo) - 2, K.muted, 10, "right");
    // E9's diagram with its marks: their squares add to the year, one frame
    const DX0 = PX0, DX1 = PX1, DY0 = PY1 + 30, DY1 = h - 8;
    frameBox(x, DX0, DY0, DX1, DY1, K, "E₉ · " + WD["mp.frame"] + " = Σ mᵢ² = " + SK.year);
    const cols = Math.max(...SK.pos.map((p) => p[0])) + 1, nx = (p) => DX0 + 22 + (DX1 - DX0 - 44) * p[0] / (cols - 1);
    const dyc = DY0 + (DY1 - DY0) * 0.62, nyy = (p) => dyc - p[1] * Math.min(34, (DY1 - DY0) * 0.3), rad = Math.min(12, (DX1 - DX0) / cols / 2.6);
    x.strokeStyle = K.muted; x.lineWidth = 1.4;
    SK.edges.forEach(([i, j]) => { x.beginPath(); x.moveTo(nx(SK.pos[i]), nyy(SK.pos[i])); x.lineTo(nx(SK.pos[j]), nyy(SK.pos[j])); x.stroke(); });
    SK.pos.forEach((p, i) => {
      const last = i === SK.pos.length - 1;
      x.beginPath(); x.arc(nx(p), nyy(p), rad, 0, 7); x.fillStyle = K.bg; x.fill(); x.strokeStyle = last ? K.pos : K.fg; x.lineWidth = 1.4; x.stroke();
      say(x, String(SK.marks[i]), nx(p), nyy(p) + 4, last ? K.pos : K.fg, 11, "center", true);
    });
    say(x, SK.marks.map((m) => m + "²").join(" + ") + " = " + SK.year + " = " + SK.links + " × " + DAY, (DX0 + DX1) / 2, DY1 - 6, K.muted, 10.5, "center");
    live("mp-live-stack", "n = " + fstr(nNow));
    live("mp-read-stack", "tick " + T + " · n = " + fstr(nNow) + " · " + WD["mp.frame"] + " (f₀, f₁, f₂, f₃) = (" + r.frame.join(", ") + ") · T = " + r.own_time + " · ⟨v, v⟩ = " + fstr(r.interval) + " · " + r.kind);
  }

  // (d) the screen: the holons shown within the disc, beside the window that decides which are shown
  function drawScreen() {
    const K = PAL(), [x, w, h] = fit(document.getElementById("mp-c-screen")), t0 = tickNow(), mu = D.multiplets[st.mult];
    const wide = w >= 700;
    const DXc = wide ? w * 0.32 : w / 2, DYc = wide ? h / 2 + 6 : w * 0.5 + 18, DR = wide ? Math.min(w * 0.29, h * 0.45) : w * 0.46;
    const s = DR / SCR.radius, P = (p) => [DXc + p[0] * s, DYc - p[1] * s];
    x.beginPath(); x.arc(DXc, DYc, DR + 4, 0, 7); x.fillStyle = K.grid; x.fill(); x.strokeStyle = K.rule; x.stroke();
    const EC = [K.e0, K.e1, K.e2], EW = [1.3, 1.1, 0.8];
    [2, 1, 0].forEach((kind) => {
      x.strokeStyle = EC[kind]; x.lineWidth = EW[kind]; x.beginPath();
      SCR.edges.forEach(([i, j, k]) => { if (k !== kind) return; const a = P(SCR.points[i]), b = P(SCR.points[j]); x.moveTo(a[0], a[1]); x.lineTo(b[0], b[1]); });
      x.stroke();
    });
    x.fillStyle = K.fg; SCR.points.forEach((p) => { const q = P(p); x.beginPath(); x.arc(q[0], q[1], 1.9, 0, 7); x.fill(); });
    say(x, "V₅,₁ · " + WD["mp.screen_word"] + " · R = " + SCR.radius + ", N = " + SCR.count, wide ? 10 : 8, 16, K.muted, 11.5, "left", true);
    const lens = SCR.edge_lengths;
    [["d/φ", 0], ["d", 1], ["φd", 2]].forEach(([lab, k], i) => {
      const Y = (wide ? h - 50 : DYc + DR + 22) + i * 14, X = wide ? 10 : 8;
      x.strokeStyle = EC[k]; x.lineWidth = 2; x.beginPath(); x.moveTo(X, Y - 4); x.lineTo(X + 18, Y - 4); x.stroke();
      say(x, lab + " = " + lens[k].toFixed(4), X + 24, Y, K.muted, 10.5, "left");
    });
    // the chosen particle's chronons, turned by the tick: their parts on the screen from this holon
    const imgOf = (i) => images(i)[t0], me = imgOf(st.root);
    const arrow = (a, b, col, lw) => {
      const dx = b[0] - a[0], dy = b[1] - a[1], L = Math.hypot(dx, dy) || 1, ux = dx / L, uy = dy / L;
      x.strokeStyle = col; x.fillStyle = col; x.lineWidth = lw; x.beginPath(); x.moveTo(a[0], a[1]); x.lineTo(b[0] - ux * 5, b[1] - uy * 5); x.stroke();
      x.beginPath(); x.moveTo(b[0], b[1]); x.lineTo(b[0] - ux * 8 - uy * 4, b[1] - uy * 8 + ux * 4); x.lineTo(b[0] - ux * 8 + uy * 4, b[1] - uy * 8 - ux * 4); x.fill();
    };
    const o = P([0, 0]);
    mu.roots.forEach((i) => { const j = imgOf(i); if (j === me) return; x.globalAlpha = 0.55; arrow(o, P(M.roots[j].screen), M.roots[j].shown ? K.shown : K.hid, 1.2); x.globalAlpha = 1; });
    arrow(o, P(M.roots[me].screen), M.roots[me].shown ? K.shown : K.hid, 2.6);
    x.beginPath(); x.arc(o[0], o[1], 5, 0, 7); x.strokeStyle = K.pos; x.lineWidth = 2; x.stroke();
    // the same, magnified: the holons near this one and the chronons' arrows, three times larger
    const zR = wide ? Math.min(78, DR * 0.32) : Math.min(70, DR * 0.34), zx = Math.min(w - zR - 4, DXc + DR - zR * 0.55), zy = Math.min(h - zR - 20, DYc + DR - zR * 0.55), zs = zR / 1.9;
    const Z = (p) => [zx + p[0] * zs, zy - p[1] * zs];
    x.save(); x.beginPath(); x.arc(zx, zy, zR, 0, 7); x.fillStyle = K.bg; x.fill(); x.strokeStyle = K.fg; x.lineWidth = 1.2; x.stroke(); x.clip();
    [2, 1, 0].forEach((kind) => {
      x.strokeStyle = EC[kind]; x.lineWidth = EW[kind] + 0.4; x.beginPath();
      SCR.edges.forEach(([i, j, k]) => { if (k !== kind) return; const pa = SCR.points[i], pb = SCR.points[j]; if (Math.hypot(...pa) > 2.6 && Math.hypot(...pb) > 2.6) return; const a2 = Z(pa), b2 = Z(pb); x.moveTo(a2[0], a2[1]); x.lineTo(b2[0], b2[1]); });
      x.stroke();
    });
    SCR.points.forEach((p) => { if (Math.hypot(...p) > 2.6) return; const q = Z(p); x.beginPath(); x.arc(q[0], q[1], 2.6, 0, 7); x.fillStyle = K.fg; x.fill(); });
    const zo = Z([0, 0]);
    mu.roots.forEach((i) => { const j = imgOf(i); if (j === me) return; x.globalAlpha = 0.6; arrow(zo, Z(M.roots[j].screen), M.roots[j].shown ? K.shown : K.hid, 1.4); x.globalAlpha = 1; });
    arrow(zo, Z(M.roots[me].screen), M.roots[me].shown ? K.shown : K.hid, 2.8);
    x.beginPath(); x.arc(zo[0], zo[1], 4.5, 0, 7); x.strokeStyle = K.pos; x.lineWidth = 2; x.stroke();
    x.restore();
    say(x, "× " + (zs / s).toFixed(1), zx, zy + zR + 13, K.muted, 10.5, "center");
    x.strokeStyle = K.muted; x.setLineDash([2, 3]); x.lineWidth = 1; x.beginPath(); x.arc(o[0], o[1], 1.9 * s, 0, 7); x.stroke(); x.setLineDash([]);
    // the window in V_(5,2): its ten edges, its thirty corners, every root's hidden part, the day's five chronons
    const WX0 = wide ? w * 0.64 : 8, WX1 = w - 8, WY0 = wide ? 8 : DYc + DR + 64, WY1 = h - 8;
    frameBox(x, WX0, WY0, WX1, WY1, K, "V₅,₂ · " + WD["mp.window"] + " W · " + SCR.window.length + " edges, " + SCR.corners.length + " corners");
    const wcx = (WX0 + WX1) / 2, wcy = (WY0 + WY1) / 2 + 8;
    const all = M.roots.map((rr) => Math.hypot(rr.hidden[0], rr.hidden[1])).concat(SCR.window.map((p) => Math.hypot(p[0], p[1])));
    const ws = Math.min(WX1 - WX0, WY1 - WY0 - 40) / 2 / (Math.max(...all) * 1.08), Q = (p) => [wcx + p[0] * ws, wcy - p[1] * ws];
    x.beginPath(); SCR.window.forEach((p, i) => { const q = Q(p); i ? x.lineTo(q[0], q[1]) : x.moveTo(q[0], q[1]); }); x.closePath();
    x.fillStyle = K.e1; x.globalAlpha = 0.12; x.fill(); x.globalAlpha = 1; x.strokeStyle = K.e1; x.lineWidth = 1.5; x.stroke();
    M.roots.forEach((rr) => { const q = Q(rr.hidden); x.beginPath(); x.arc(q[0], q[1], 1.4, 0, 7); x.fillStyle = K.muted; x.globalAlpha = 0.45; x.fill(); });
    x.globalAlpha = 1;
    const hull = new Set(SCR.window.map((p) => p[0].toFixed(6) + "," + p[1].toFixed(6)));
    SCR.corners.forEach((p) => { const q = Q(p), on = hull.has(p[0].toFixed(6) + "," + p[1].toFixed(6)); x.beginPath(); x.arc(q[0], q[1], on ? 3.4 : 2.6, 0, 7); x.fillStyle = on ? K.e1 : K.e0; x.fill(); });
    const wo = Q([0, 0]);
    SCR.five.forEach((i, k) => { const q = Q(M.roots[i].hidden); x.globalAlpha = 0.7; arrow(wo, q, K.muted, 1); x.globalAlpha = 1; say(x, "χ" + subs(k + 1), q[0] + 5, q[1] - 4, K.muted, 11, "left", false, true); });
    mu.roots.forEach((i) => { const j = imgOf(i); if (j === me) return; const q = Q(M.roots[j].hidden); x.beginPath(); x.arc(q[0], q[1], 3.2, 0, 7); x.fillStyle = M.roots[j].shown ? K.shown : K.hid; x.globalAlpha = 0.7; x.fill(); x.globalAlpha = 1; });
    const qm = Q(M.roots[me].hidden), shown = M.roots[me].shown;
    x.beginPath(); x.arc(qm[0], qm[1], 6.5, 0, 7); x.fillStyle = shown ? K.shown : K.hid; x.fill(); x.strokeStyle = K.fg; x.lineWidth = 1.5; x.stroke();
    say(x, WD[shown ? "mp.shown" : "mp.not_shown"], qm[0] + 10, qm[1] + 4, shown ? K.shown : K.hid, 12, "left", true);
    live("mp-live-screen", WD[shown ? "mp.shown" : "mp.not_shown"]);
    live("mp-read-screen", "tick " + t0 + " · x∥ = (" + M.roots[me].screen.map((v) => v.toFixed(3)).join(", ") + ") · x⊥ = (" + M.roots[me].hidden.map((v) => v.toFixed(3)).join(", ") + ") · " + WD[shown ? "mp.shown" : "mp.not_shown"]);
  }

  // (e) demodulation: the way back, from the height to the shares, from the waves to the bits, from the bits to the counts
  function drawDemodulation() {
    const K = PAL(), [x, w, h] = fit(document.getElementById("mp-c-demodulation")), f = rootView(), r = f.r, t0 = tickNow();
    const wide = w >= 700, cls = D.classes.find((c) => c.u === f.u);
    const cols = wide ? [[8, w * 0.3], [w * 0.33, w * 0.7], [w * 0.73, w - 8]] : [[8, w - 8], [8, w - 8], [8, w - 8]];
    const rowsY = wide ? [[8, h - 8], [8, h - 8], [8, h - 8]] : [[8, h * 0.3], [h * 0.33, h * 0.68], [h * 0.71, h - 8]];
    const box = (k, title) => { frameBox(x, cols[k][0], rowsY[k][0], cols[k][1], rowsY[k][1], K, title); return [cols[k][0] + (k === 1 ? 36 : 12), rowsY[k][0] + 30, cols[k][1] - 12, rowsY[k][1] - 10]; };
    // 1: the height read back to the shares
    let [X0, Y0, X1, Y1] = box(0, "1 · " + WD["mp.shares"]);
    const ph = f.phi === null ? "∞" : f.phi.toFixed(4), lineH = Math.min(22, (Y1 - Y0) / 4.6);
    say(x, "φ = " + ph, X0, Y0 + 8, K.fg, 15, "left", false, true);
    say(x, "↓  u = tanh φ = " + fstr(f.u), X0, Y0 + 8 + lineH, K.fg, 13.5, "left", false, true);
    say(x, "↓  α = " + cls.alpha + ",  ω = " + cls.omega, X0, Y0 + 8 + 2 * lineH, K.fg, 13.5, "left", false, true);
    const by = Y0 + 8 + 2.7 * lineH, bh = Math.min(16, Y1 - by - 4), aw = (X1 - X0) * frac(cls.alpha);
    x.fillStyle = K.muted; x.globalAlpha = 0.35; x.fillRect(X0, by, aw, bh); x.globalAlpha = 1;
    x.fillStyle = K.pos; x.fillRect(X0 + aw, by, X1 - X0 - aw, bh);
    if (aw > 26) say(x, "α", X0 + aw / 2, by + bh - 4, K.fg, 12, "center", false, true);
    if (X1 - X0 - aw > 26) say(x, "ω", X0 + aw + (X1 - X0 - aw) / 2, by + bh - 4, K.bg, 12, "center", false, true);
    // 2: the waves read back to the bits: at each tick the steady part and the three rings' places add to the bit
    [X0, Y0, X1, Y1] = box(1, "2 · " + WD["mp.bits_back"]);
    const cw = (X1 - X0) / DAY, parts = [[1, null], [2, "c₂"], [3, "c₃"], [5, "c₅"]], rH = Math.min(18, (Y1 - Y0 - 34) / 6);
    parts.forEach(([q], k) => {
      const Y = Y0 + k * (rH + 3);
      for (let t = 0; t < DAY; t++) {
        const v = q === 1 ? r.f / DAY : frac(r.rings[String(q)][t % q]);
        x.fillStyle = CARC(K, q); x.globalAlpha = fade(t) * Math.min(1, 0.15 + Math.abs(v) / 1.2);
        x.fillRect(X0 + t * cw + 0.5, Y, cw - 1, rH); x.globalAlpha = 1;
      }
      say(x, q === 1 ? "f/30" : "c" + subs(q), X0 - 4, Y + rH - 4, CARC(K, q), 10, "right", false, true);
    });
    const Yb = Y0 + 4 * (rH + 3) + 6;
    say(x, "Σ", X0 - 4, Yb + rH - 3, K.fg, 12, "right");
    for (let t = 0; t < DAY; t++) {
      const g = r.bits[t];
      x.fillStyle = bitCol(g, K); x.globalAlpha = fade(t) * (g === 0 ? 0.35 : 1); x.fillRect(X0 + t * cw + 0.5, Yb, cw - 1, rH + 4); x.globalAlpha = 1;
      if (cw > 11 && fade(t) === 1) say(x, sgn(g), X0 + t * cw + cw / 2, Yb + rH, K.bg, 9.5, "center", true);
    }
    x.strokeStyle = K.fg; x.lineWidth = 2; x.strokeRect(X0 + t0 * cw + 0.5, Y0 - 2, cw - 1, Yb + rH + 6 - Y0);
    const dec = fstr(r.f + "/" + DAY) + " " + [2, 3, 5].map((q) => "+ " + fstr(r.rings[String(q)][t0 % q])).join(" ").replace(/\+ −/g, "− ");
    say(x, "g" + subs(t0) + " = " + dec + " = " + sgn(r.bits[t0]), X0, Math.min(Y1, Yb + rH + 24), K.fg, 12.5, "left", false, true);
    // 3: the bits read back to the counts: empty and carrying ticks, the shares times thirty
    [X0, Y0, X1, Y1] = box(2, "3 · " + WD["mp.counts_back"]);
    const sofar = st.run ? t0 + 1 : DAY, E = r.bits.slice(0, sofar).filter((g) => g === 0).length, Qn = sofar - E;
    const big = Math.min(30, (Y1 - Y0) / 3.2);
    say(x, "E = " + E, X0, Y0 + big * 0.9, K.muted, big, "left", false, true);
    say(x, "Q = " + Qn, X0 + (X1 - X0) * 0.52, Y0 + big * 0.9, K.pos, big, "left", false, true);
    say(x, "30 α = " + r.E + ",  30 ω = " + r.Q, X0, Y0 + big * 0.9 + 26, K.fg, 13, "left", false, true);
    say(x, sofar === DAY ? "✓ " + WD["mp.same"] : "tick " + t0 + " / " + DAY, X0, Y0 + big * 0.9 + 48, sofar === DAY ? K.shown : K.muted, 12, "left", true);
    live("mp-live-demodulation", "E = " + r.E + ", Q = " + r.Q);
    live("mp-read-demodulation", "φ = " + ph + " → u = " + fstr(f.u) + " → (α, ω) = (" + cls.alpha + ", " + cls.omega + ") → (E, Q) = (" + r.E + ", " + r.Q + ")");
  }

  const PANEL_DRAW = { modulation: drawModulation, projection: drawProjection, stack: drawStack, screen: drawScreen, demodulation: drawDemodulation };
  const onScreen = new Set(Object.keys(PANEL_DRAW));
  if (typeof IntersectionObserver === "function") {     // while playing, only the panels in view are redrawn
    const io = new IntersectionObserver((es) => es.forEach((e) => { const k = e.target.id.replace("mp-c-", ""); if (e.isIntersecting) onScreen.add(k); else onScreen.delete(k); }));
    Object.keys(PANEL_DRAW).forEach((k) => io.observe(document.getElementById("mp-c-" + k)));
  }
  function drawPanels(all) { Object.keys(PANEL_DRAW).forEach((k) => { if (all || onScreen.has(k)) PANEL_DRAW[k](); }); }

  // ---------- controls ----------
  const play = document.getElementById("mp-play");
  if (still) play.textContent = WD["mp.play"];
  play.addEventListener("click", () => { st.run = !st.run; play.textContent = st.run ? WD["mp.pause"] : WD["mp.play"]; });
  document.getElementById("mp-multiplet").addEventListener("change", (e) => { st.mult = +e.target.value; st.root = D.multiplets[st.mult].default_root; drawAll(); });
  const speed = document.getElementById("mp-speed");
  const stc = document.getElementById("mp-st");
  let drag = null;
  stc.addEventListener("pointerdown", (e) => { drag = e.clientX; stc.setPointerCapture(e.pointerId); });
  stc.addEventListener("pointermove", (e) => { if (drag !== null) { st.yaw += (e.clientX - drag) * 0.01; drag = e.clientX; drawSt(); } });
  stc.addEventListener("pointerup", () => { drag = null; });
  function drawAll() { drawMachine(); drawModem(); drawPanels(true); drawSt(); }
  // the one clock: every layer reads st.T (and st.t, its tick of the day) and st.root
  let last = 0, acc = 0;
  function frame(ts) {
    const dt = Math.min(0.1, (ts - last) / 1000 || 0); last = ts;
    if (st.run) {
      const per = 1 / +speed.value;
      if (st.closing >= 0) {                       // the day closes: the coil curls into the ring and lands on the chart
        st.closing += dt / (4 * per);
        if (st.closing >= 1) { st.closing = -1; acc = 0; st.within = 0; st.T = (st.T + 1) % D.spacetime.ticks; st.t = tickNow(); drawMachine(); }
      } else {
        acc += dt; st.within = Math.min(1, acc / per);
        if (acc > per) {
          if (st.t === DAY - 1) { st.closing = 0; st.within = 1; }
          else { acc = 0; st.within = 0; st.T = (st.T + 1) % D.spacetime.ticks; st.t = tickNow(); drawMachine(); }
        }
      }
      drawRings(); drawModem(); drawPanels(false); drawSt();
    }
    requestAnimationFrame(frame);
  }
  const S_TICKS = D.spacetime.ticks;
  window.addEventListener("resize", drawAll);
  drawAll(); requestAnimationFrame(frame);
})();
