// The modem page: draws only. Every number is in the JSON block (holodeck/modem/build.py, from the package).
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
  function drawAll() { drawMachine(); drawModem(); drawSt(); }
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
      drawRings(); drawModem(); drawSt();
    }
    requestAnimationFrame(frame);
  }
  const S_TICKS = D.spacetime.ticks;
  window.addEventListener("resize", drawAll);
  drawAll(); requestAnimationFrame(frame);
})();
