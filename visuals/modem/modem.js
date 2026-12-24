// The modem page: draws only. Every number is in the JSON block (visuals/modem/build.py, from the package).
// Math.sin/cos below place points on circles and turn the view; Math.tanh/asin are never used: theta and phi come in.
(function () {
  "use strict";
  const D = JSON.parse(document.getElementById("modem-data").textContent);
  const WD = window.MP_WORDS;
  const DAY = D.machine.day, M = D.machine, PT = D.machine.per_tick;
  const CLS = {}; D.classes.forEach((c) => { CLS[c.E + "," + c.Q] = c; });
  // ONE route through the page: one root, one clock. T counts the year's ticks, Y the years; t = T mod 30 is the tick of the day;
  // closing (0..1) is the day's close, a short hold on the whole day before the next begins.
  // a reader who asks for less motion gets the page standing still; play starts it
  const still = typeof matchMedia === "function" && matchMedia("(prefers-reduced-motion: reduce)").matches;
  const st = { T: 0, Y: 0, t: 0, closing: -1, yaw: 0.55, yawStages: 0, yawDepth: 0.45, pitchDepth: 1.05, depthSpin: false, run: !still };
  const tickNow = () => st.T % DAY;
  const frac = (s) => { const p = String(s).split("/"); return p.length === 2 ? +p[0] / +p[1] : +p[0]; };
  const css = (n, fb) => (getComputedStyle(document.body).getPropertyValue(n) || "").trim() || fb;
  // one scheme for a bit or any signed value, everywhere on the page (the owner, 18 Dec): 0 neutral, positive orange,
  // negative blue, and red kept for the outliers +2 and -2. The chosen chronon's highlight (me) is none of these: white on
  // the dark theme, black on the light one
  const COL = () => { const dk = isDark(); return {
    fg: getComputedStyle(document.body).color, muted: css("--muted", "#888"),
    line: "rgba(128,128,128,0.35)", e: "#4a90d9", b: "#e0832f", c2: "#2e9e6b", c3: "#8e44ad", c5: "#d4a017",
    me: dk ? "#ffffff" : "#111111", zero: dk ? "#8a94a3" : "#8792a0", pos: dk ? "#ffb347" : "#d06a00", neg: dk ? "#58c4ff" : "#1f6fc0", two: dk ? "#ff6b5e" : "#c0392b",
  }; };
  // a canvas made ready for drawing. tall(w), where given, is the height the drawing needs at the canvas's own width w: the
  // height follows the layout chosen here, never a width of the window set down a second time in the stylesheet
  function fit(cv, tall) {
    const r = window.devicePixelRatio || 1, w = cv.clientWidth;
    if (tall && w) { const H = Math.round(tall(w)) + "px"; if (cv.style.height !== H) cv.style.height = H; }
    const h = cv.clientHeight;
    if (cv.width !== Math.round(w * r) || cv.height !== Math.round(h * r)) { cv.width = Math.round(w * r); cv.height = Math.round(h * r); }
    const x = cv.getContext("2d"); x.setTransform(r, 0, 0, r, 0, 0); x.clearRect(0, 0, w, h); x.taken = []; return [x, w, h];
  }
  function isDark() {   // the page's own theme, read from its background
    const m = (getComputedStyle(document.body).backgroundColor || "").match(/\d+/g);
    return m ? (+m[0] * 0.299 + +m[1] * 0.587 + +m[2] * 0.114) < 128 : false;
  }
  new MutationObserver(() => setTimeout(() => drawAll(), 30)).observe(document.documentElement, { attributes: true });
  const bitCol = (g, C) => g === 0 ? C.zero : (Math.abs(g) >= 2 ? C.two : (g > 0 ? C.pos : C.neg));

  // ---------- layer 1: the machine, a console: E8's 240 roots in eight rings of thirty, each blinking its bit ----------
  st.mult = 0; st.root = D.multiplets[0].default_root; st.within = 1;
  function rootView() { const r = M.roots[st.root], c = CLS[r.E + "," + r.Q]; return { index: st.root, r: r, theta: c.theta, u: c.u, phi: c.phi, steady: r.f + "/" + DAY }; }
  function stamp(id) { document.getElementById(id).textContent = "tick " + st.t + " · " + WD["mp.day"] + " " + (Math.floor(st.T / DAY) + 1); }
  function drawMachine() {
    const C = COL(), cv = document.getElementById("mp-machine"), [x, w, h] = fit(cv), G = D.grid, t = tickNow();
    const m = D.machine, mu = D.multiplets[st.mult], on = new Set(mu.roots), cw = w / 30, ch = h / G.length, r = Math.min(cw, ch) * 0.36;
    const dark = isDark(), K = dark ? { bg: "#0b0f14", off: "#1d2a38", sel: "#f4f4f4", beta: "#3ddc84" }
      : { bg: "#e9edf1", off: "#c3ccd6", sel: "#1b1f24", beta: "#14934d" };
    x.fillStyle = K.bg; x.fillRect(0, 0, w, h);
    G.forEach((row, i) => row.forEach((ri, j) => {
      const g = M.roots[ri].bits[t], px = cw * (j + 0.5), py = ch * (i + 0.5), sel = on.has(ri);
      x.beginPath(); x.arc(px, py, r, 0, 7);
      x.fillStyle = g === 0 ? K.off : bitCol(g, C);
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
    const C = COL(), r = M.roots[st.root], t = tickNow();
    // on a wide canvas the loop stands to the left; on a narrow one in the corner above, and the rings below it
    const lay = (W) => {
      if (W >= 760) return { h: 470, R: Math.min(470 * 0.27, W * 0.17), my: 470 * 0.62 };
      const q = Math.min(105, W * 0.17), lr = W < 480 ? 38 : 62, up = Math.max(lr < 50 ? 128 + 1.6 * q : 2 * lr + 64 + q, 2.6 * q + 12);
      return { h: up + q + 72, R: q, my: up, lr: lr };
    };
    const [x, w, h] = fit(document.getElementById("mp-rings"), (W) => lay(W).h), LAY = lay(w), narrow = w < 760, tags = [];
    const R = LAY.R, mx = w * 0.5, my = LAY.my;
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
        x.beginPath(); x.arc(px, py, rr, 0, 7); x.fillStyle = bitCol(Math.sign(fv), C);
        x.globalAlpha = at ? 1 : 0.55; x.fill(); x.globalAlpha = 1;
        if (at) { x.strokeStyle = C.fg; x.lineWidth = 2; x.stroke(); }
        if (!at) tags.push([fstr(v), px + (rr + 13) * Math.cos(a), py + (rr + 13) * Math.sin(a) + 4]);
      });
      say(x, WD["mp.ring_of"] + " " + q + " · " + sh.step_degrees + "°" + (narrow ? "" : " " + WD["mp.a_tick"]), q === 2 ? (narrow ? ox + R * 0.95 : ox - R * 0.9) : ox, q === 2 ? oy - R * 0.6 : oy + R + (narrow ? 32 : 40), col, 12.5, "center", true);
    });
    // the meeting point and the bit beside it
    x.strokeStyle = C.fg; x.lineWidth = 1.5; x.beginPath(); x.arc(mx, my, 24, 0, 7); x.setLineDash([3, 3]); x.stroke(); x.setLineDash([]);
    const g = r.bits[t], parts = [String(r.f) + "/" + DAY].concat(D.machine.shapes.map((sh) => r.rings[String(sh.carrier)][sh.meeting[t]]));
    const bx = narrow ? w * 0.13 : mx + R * 1.75, by = narrow ? my - R * 2.05 : my - R * 1.5;
    x.globalAlpha = turn; say(x, sgn(g), bx, by, bitCol(g, C), Math.round(R * 0.5), "center", true);
    say(x, "g = " + parts.join(" + ").replace(/\+ -/g, "− ").replace("-", "−"), narrow ? 4 : bx, narrow ? by + 18 : by + 22, C.fg, 12, narrow ? "left" : "center"); x.globalAlpha = 1;
    if (!narrow) { x.strokeStyle = C.line; x.beginPath(); x.moveTo(mx + 18, my - 18); x.lineTo(bx - R * 0.3, by + 30); x.stroke(); }
    if (Math.abs(g) === 2)     // the dot through the middle is this root (or its opposite): beta_t = +-alpha
      say(x, WD[g > 0 ? "mp.dot_is_root" : "mp.dot_is_opposite"], narrow ? 4 : bx, narrow ? by + 34 : by + 62, bitCol(g, C), 12.5, narrow ? "left" : "center", true);
    // the loop of thirty the three rings close together, and in its middle the direction that stands still
    const lr = narrow ? LAY.lr : Math.min(92, w * 0.09), lx = narrow ? w - lr - 12 : w * 0.115, ly = narrow ? lr + 14 : h * 0.42;
    drawLoop(x, lx, ly, lr, r, t);
    // what closes is the loop: said under it, on a narrow canvas at the foot
    if (st.closing >= 0 || t === 0) say(x, WD["mp.day_closes"] + " · ℵ³⁰ = 1", narrow ? w / 2 : lx, narrow ? h - 6 : ly + lr + 46, C.c2, 12.5, "center", true);
    tags.forEach(([v, X, Y]) => tag(x, v, X, Y, C.fg, 12, "center"));
    // the day's strip: the bits so far
    const [y, w2, h2] = fit(document.getElementById("mp-strip"));
    drawDay(y, r, t, C, 0, w2, h2);
    // the pair: this root, its opposite and their sum, each a day drawn as the strip is, on the same tick
    const [z, w3, h3] = fit(document.getElementById("mp-pair")), rows = D.pair.rows, band = h3 / rows.length, lab = 16;
    const days = [r, M.roots[D.pair.opposite[st.root]], { bits: D.pair.sum[st.root] }];
    days.forEach((day, k) => {
      say(z, rows[k], 2, k * band + 12, C.fg, 12, "left");
      drawDay(z, day, t, C, k * band + lab, w3, band - lab);
    });
  }
  // one frame as a loop: a place for each of its ticks, the bit of the chosen root there, the hand at the tick; the middle
  // does not turn: the part of the root on the still direction gives every tick the same share of the bit, f/30
  function drawLoop(x, cx, cy, R, r, t) {
    const K = PAL(), big = R > 60, at = (tt, q) => { const a = 2 * Math.PI * tt / DAY; return [cx + q * Math.sin(a), cy - q * Math.cos(a)]; };
    x.strokeStyle = K.rule; x.lineWidth = 1.2; x.beginPath(); x.arc(cx, cy, R, 0, 7); x.stroke();
    for (let tt = 0; tt < DAY; tt++) {
      const p = at(tt, R), g = r.bits[tt], now = tt === t;
      x.beginPath(); x.arc(p[0], p[1], (big ? 5.5 : 2.8) + (now ? 2 : 0), 0, 7); x.fillStyle = bitCol(g, K); x.globalAlpha = tt <= t ? (g === 0 ? 0.45 : 1) : 0.16; x.fill(); x.globalAlpha = 1;
      if (now) { x.strokeStyle = K.fg; x.lineWidth = 1.6; x.stroke(); }
    }
    const a = at(t, R * 0.74), b = at(t, R * 0.88); x.strokeStyle = K.fg; x.lineWidth = 2; x.beginPath(); x.moveTo(a[0], a[1]); x.lineTo(b[0], b[1]); x.stroke();
    x.fillStyle = K.steady; x.fillRect(cx - (big ? 3 : 2), cy - R * 0.5, big ? 6 : 4, R * 0.5);
    say(x, fstr(r.f) + "/" + DAY, cx, cy + (big ? 20 : 12), K.steady, big ? 15 : 10.5, "center", true);
    if (big) say(x, WD["mp.still"], cx, cy + 37, K.steady, 12, "center");
    say(x, WD["mp.loop_of"] + " " + DAY, cx, cy + R + (big ? 26 : 16), K.fg, big ? 13 : 11, "center", true);
  }
  // one day of bits up to tick t: a cell a tick, its bit under it, the tick's cell framed; top and h2 place the band
  function drawDay(y, r, t, C, top, w2, h2) {
    const m = D.machine, cell = w2 / DAY;
    r.bits.forEach((_, tt) => {
      const gg = r.bits[m.strip_cell_tick[tt]];
      y.fillStyle = bitCol(gg, C); y.globalAlpha = tt <= t ? (gg === 0 ? 0.35 : 1) : 0.08;
      y.fillRect(tt * cell + 1, top + 4, cell - 2, h2 - 24); y.globalAlpha = 1;
      if (tt <= t) say(y, sgn(gg), tt * cell + cell / 2, top + h2 - 6, C.fg, Math.min(11, cell * 0.76), "center");
      if (tt <= t && Math.abs(gg) === 2) { y.fillStyle = C.fg; y.beginPath(); y.moveTo(tt * cell + cell / 2 - 4, top); y.lineTo(tt * cell + cell / 2 + 4, top); y.lineTo(tt * cell + cell / 2, top + 6); y.fill(); }
    });
    y.strokeStyle = C.fg; y.lineWidth = 2; y.strokeRect(t * cell + 0.5, top + 2, cell - 1, h2 - 20);
  }

  // ---------- turning a point of space for the pictures ----------
  function rot(p, yaw, pitch) {
    const cy = Math.cos(yaw), sy = Math.sin(yaw), cp = Math.cos(pitch), sp = Math.sin(pitch);
    const X = p[0] * cy + p[2] * sy, Z = -p[0] * sy + p[2] * cy, Y = p[1] * cp - Z * sp;
    return [X, Y, Z * cp + p[1] * sp];
  }
  // ---------- layer 3: spacetime (x, y across, time up; the third direction dropped) ----------
  function drawSt() {
    const C = COL(), [x, w, h] = fit(document.getElementById("mp-st"), (W) => (W >= 600 ? 440 : 360)), f = rootView(), S = D.spacetime;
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
    tag(x, WD["mp.time"], b[0] + 4, b[1], C.muted, 11, "left");
    S.links.forEach((nj, j) => {
      const k = tmax / nj[0];
      [1, -1].forEach((sg) => {
        const e = P(nj.map((v) => sg * k * v)), o = P([0, 0, 0, 0]);
        x.strokeStyle = [C.e, C.b, C.c3, C.c5][j]; x.globalAlpha = sg > 0 ? 0.8 : 0.3; x.lineWidth = 1.4;
        x.beginPath(); x.moveTo(o[0], o[1]); x.lineTo(e[0], e[1]); x.stroke(); x.globalAlpha = 1;
        if (sg > 0) tag(x, "n" + j, e[0] + 3, e[1], [C.e, C.b, C.c3, C.c5][j], 11, "left");
      });
    });
    // where the bits land: the count laid on each link so far, a point on that link (the place is their sum)
    const cnt = f.r.places[n];
    S.links.forEach((nj, j) => { const p = P(nj.map((v) => cnt[j] * v)); x.beginPath(); x.arc(p[0], p[1], 4.5, 0, 7);
      x.fillStyle = [C.e, C.b, C.c3, C.c5][j]; x.fill(); tag(x, fstr(cnt[j]), p[0] + 6, p[1] - 4, C.fg, 11, "left"); });
    // the chronon's place, tick by tick
    x.strokeStyle = C.fg; x.lineWidth = 2; x.beginPath();
    for (let i = 0; i <= n; i++) { const p = P(path[i]); i ? x.lineTo(p[0], p[1]) : x.moveTo(p[0], p[1]); }
    x.stroke();
    const cur = P(path[n]); x.beginPath(); x.arc(cur[0], cur[1], 5, 0, 7); x.fillStyle = C.me; x.fill();
    const q = path[n], T = st.T % S.ticks, g = f.r.bits[T % DAY];
    if (n > T) { const a0 = P(path[T]); x.strokeStyle = C.me; x.lineWidth = 4; x.beginPath(); x.moveTo(a0[0], a0[1]); x.lineTo(cur[0], cur[1]); x.stroke(); }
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
    if (x.taken) x.taken.push(boxOf(x, s, X, Y, px, align));
  }
  function boxOf(x, s, X, Y, px, align) {      // the box of a text in the font already set
    const wd = x.measureText(s).width, x0 = align === "center" ? X - wd / 2 : (align === "right" ? X - wd : X);
    return [x0, Y - px * 0.72, x0 + wd, Y + px * 0.12];
  }
  // a label that belongs to a moving point: as near to its place as there is room, inside the canvas and on no other text;
  // drawn after the texts that stand still. One that finds no room is left out, and told to the tests
  const NEAR = [[0, 0]]; for (let d = 4; d <= 48; d += 4) for (let k = 0; k < 12; k++) NEAR.push([d * Math.sin(k * Math.PI / 6), -d * Math.cos(k * Math.PI / 6)]);
  function tag(x, s, X, Y, col, px, align, bold, math) {
    x.font = math ? MATHF(px) : FONT(px, bold);
    const b = boxOf(x, s, X, Y, px, align), W = x.canvas.clientWidth, H = x.canvas.clientHeight;
    const inX = b[0] < 1 ? 1 - b[0] : Math.min(0, W - 1 - b[2]), inY = b[1] < 1 ? 1 - b[1] : Math.min(0, H - 1 - b[3]);
    for (const [ex, ey] of NEAR) {
      const dx = inX + ex, dy = inY + ey, c = [b[0] + dx, b[1] + dy, b[2] + dx, b[3] + dy];
      if (c[0] < 0 || c[1] < 0 || c[2] > W || c[3] > H) continue;
      if (x.taken.some((t) => Math.min(c[2], t[2]) - Math.max(c[0], t[0]) > -1 && Math.min(c[3], t[3]) - Math.max(c[1], t[1]) > -1)) continue;
      say(x, s, X + dx, Y + dy, col, px, align, bold, math); return;
    }
    if (window.__mpContent.lost) window.__mpContent.lost.push([x.canvas.id, s]);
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
    const K = PAL(), [x, w, h] = fit(document.getElementById("mp-c-modulation"), (W) => (W >= 700 ? 420 : 700)), r = M.roots[st.root], t0 = tickNow();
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
    const names = [[1, "|P₁a|²"], [2, "|P₂a|²"], [3, "|P₃a|²"], [5, "|P₅a|²"]];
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

  // (b) projection: from Mercator's flat chart to the sphere (the owner, 18 Dec: the chart first, then the sphere): the
  // day's wave on the chart, and the same wave coiled round the sphere about the class's latitude.
  // The package has no per-tick latitude: the carriers c2 + c3 + c5 (coil.re) are drawn about the class's latitude at the
  // data's scale s, lat(t) = theta + s re(t); the chart's height of that latitude, phi(t), comes in the data (wave_phi);
  // on the sphere the quarter-shifted part (coil.im) lifts the wave off the sphere: the coil.
  function drawProjection() {
    const K = PAL(), [x, w, h] = fit(document.getElementById("mp-c-projection"), (W) => (W >= 700 ? 400 : 640)), f = rootView(), t0 = tickNow();
    const wide = w >= 700, mo = D.modem, s = mo.wave_scale, N = DAY * PT, re = f.r.coil.re, im = f.r.coil.im;
    const grown = st.closing >= 0 || !st.run ? N : Math.round((t0 + Math.min(1, st.within)) * PT);   // the wave so far
    const scx = wide ? w * 0.8 : w / 2, scy = wide ? h * 0.52 : h * 0.74, Rs = wide ? Math.min(w * 0.16, h * 0.4) : Math.min(w * 0.33, h * 0.18);
    const tilt = 0.42, lonOf = (tau) => -Math.PI + 2 * Math.PI * tau / DAY;
    const S3 = (lat, lon, rad) => {
      const q = rad || 1, X = q * Math.cos(lat) * Math.sin(lon), Y = q * Math.sin(lat), Z = q * Math.cos(lat) * Math.cos(lon);
      return [scx + Rs * X, scy - Rs * (Y * Math.cos(tilt) - Z * Math.sin(tilt)), Y * Math.sin(tilt) + Z * Math.cos(tilt)];
    };
    const curve = (fn, n, style) => {        // a closed curve on the sphere, its far side faint
      for (let i = 0; i < n; i++) {
        const a = fn(i / n), b = fn((i + 1) / n), back = (a[2] + b[2]) / 2 < 0;
        x.globalAlpha = (style.alpha || 1) * (back ? 0.3 : 1); x.strokeStyle = style.col; x.lineWidth = style.lw || 1;
        x.beginPath(); x.moveTo(a[0], a[1]); x.lineTo(b[0], b[1]); x.stroke();
      }
      x.globalAlpha = 1;
    };
    x.beginPath(); x.arc(scx, scy, Rs, 0, 7); x.fillStyle = K.grid; x.fill(); x.strokeStyle = K.rule; x.lineWidth = 1.2; x.stroke();
    for (let k = 0; k < 6; k++) curve((u) => S3(-Math.PI / 2 + Math.PI * u, k * Math.PI / 6), 40, { col: K.rule });
    curve((u) => S3(0, 2 * Math.PI * u), 60, { col: K.muted, alpha: 0.5 });
    const cl = D.classes, mine = cl.find((c) => c.u === f.u);
    cl.forEach((c) => { if (c !== mine) curve((u) => S3(c.theta, 2 * Math.PI * u), 72, { col: K.muted, lw: 1, alpha: 0.45 }); });
    curve((u) => S3(mine.theta, 2 * Math.PI * u), 72, { col: K.me, lw: 1, alpha: 0.5 });
    x.setLineDash([5, 4]); curve((u) => S3(mo.reading_theta, 2 * Math.PI * u), 72, { col: K.shown, lw: 1.5 }); x.setLineDash([]);
    // the coil round the sphere: latitude theta + s re, lifted by s im; the whole day faint, the day so far bold
    const lat = (i) => Math.max(-Math.PI / 2, Math.min(Math.PI / 2, f.theta + s * re[i]));
    const onS = (i) => S3(lat(i), lonOf(i / PT), 1 + s * im[i]);
    for (let i = 0; i < N; i++) {
      const a = onS(i), b = onS(i + 1), back = (a[2] + b[2]) / 2 < 0, done = i < grown;
      x.globalAlpha = (done ? 1 : 0.35) * (back ? 0.35 : 1); x.strokeStyle = K.me; x.lineWidth = done ? 2.2 : 1.4;
      x.beginPath(); x.moveTo(a[0], a[1]); x.lineTo(b[0], b[1]); x.stroke();
    }
    x.globalAlpha = 1;
    for (let t = 0; t < DAY; t++) {           // the bits at whole ticks, on the coil
      const p = onS(t * PT); if (p[2] < -0.05 && t !== t0) continue;
      x.globalAlpha = fade(t) * (p[2] < 0 ? 0.4 : 1); x.beginPath(); x.arc(p[0], p[1], t === t0 ? 6 : 2.6, 0, 7); x.fillStyle = bitCol(f.r.bits[t], K); x.fill(); x.globalAlpha = 1;
      if (t === t0) { x.strokeStyle = K.fg; x.lineWidth = 1.5; x.stroke(); }
    }
    say(x, WD["mp.sphere"] + " · sin θ = u", scx, wide ? h - 10 : scy + Rs + 22, K.muted, 12, "center");
    // the chart: longitude across (the day's ticks), height phi; u = 1 at the pole runs off to infinity
    const CX0 = 34, CX1 = wide ? w * 0.6 - 92 : w - 92, CY0 = 22, CY1 = wide ? h - 30 : h * 0.5 - 30, cm = (CY0 + CY1) / 2;
    const fmax = 0.95, fy = (ph) => Math.max(CY0, Math.min(CY1, cm - (CY1 - CY0) / 2 * ph / fmax)), cx = (tau) => CX0 + (CX1 - CX0) * tau / DAY;
    frameBox(x, CX0, CY0, CX1, CY1, K, null);
    for (let t = 0; t <= DAY; t += 5) { const X = cx(t); x.strokeStyle = K.rule; x.beginPath(); x.moveTo(X, CY0); x.lineTo(X, CY1); x.stroke(); say(x, String(t), X, CY1 + 13, K.muted, 10.5, "center"); }
    say(x, WD["mp.chart"] + " · tanh η = u", (CX0 + CX1) / 2, CY0 - 7, K.muted, 12, "center");
    say(x, "η", CX0 - 8, CY0 + 12, K.muted, 13, "right", false, true);
    if (!wide) say(x, "t", CX1, CY1 + 26, K.muted, 12, "right", false, true);
    // the labels in their order down the chart, at least a line apart: the chosen class's keeps its place, the others give way
    const yc = (c) => (c.phi === null ? CY0 + 4 : fy(c.phi)), down = cl.slice().sort((p, q) => frac(q.u) - frac(p.u)), LY = new Map(), at0 = down.indexOf(mine), LINE = 12;
    LY.set(mine, yc(mine));
    for (let i = at0 + 1; i < down.length; i++) LY.set(down[i], Math.max(yc(down[i]), LY.get(down[i - 1]) + LINE));
    for (let i = at0 - 1; i >= 0; i--) LY.set(down[i], Math.min(yc(down[i]), LY.get(down[i + 1]) - LINE));
    cl.forEach((c) => {
      const me = c === mine, Y = c.phi === null ? CY0 + 4 : fy(c.phi), col = me ? K.me : K.muted;
      x.strokeStyle = col; x.lineWidth = 1; x.globalAlpha = me ? 0.6 : 0.5; if (me) x.setLineDash([2, 3]);
      x.beginPath(); x.moveTo(CX0, Y); x.lineTo(CX1, Y); x.stroke(); x.setLineDash([]); x.globalAlpha = 1;
      say(x, "u = " + fstr(c.u) + (c.phi === null ? ", η → ∞" : ""), CX1 + 6, LY.get(c) + 4, col, 11, "left", me);
    });
    const ry = fy(mo.reading_phi);
    x.setLineDash([6, 4]); x.strokeStyle = K.shown; x.lineWidth = 1.6; x.beginPath(); x.moveTo(CX0, ry); x.lineTo(CX1, ry); x.stroke(); x.setLineDash([]);
    say(x, WD["mp.reading"] + ": u = " + fstr(mo.reading_u) + ", ω = " + mo.reading_omega + ", 1/αₑₘ = " + mo.inverse_alpha_reading.toFixed(0), CX0 + 6, ry + 15, K.shown, 11.5, "left", true);
    const wp = f.r.wave_phi, wy = (i) => (wp === null ? CY0 + 4 : fy(wp[i]));
    for (let i = 0; i < N; i++) {             // the wave: x the tick's place in the day, y the height of the drawn latitude
      const done = i < grown; x.strokeStyle = K.me; x.globalAlpha = done ? 1 : 0.35; x.lineWidth = done ? 2.2 : 1.4;
      x.beginPath(); x.moveTo(cx(i / PT), wy(i)); x.lineTo(cx((i + 1) / PT), wy(i + 1)); x.stroke();
    }
    x.globalAlpha = 1;
    for (let t = 0; t < DAY; t++) {
      x.globalAlpha = fade(t); x.beginPath(); x.arc(cx(t), wy(t * PT), t === t0 ? 6 : 2.6, 0, 7); x.fillStyle = bitCol(f.r.bits[t], K); x.fill(); x.globalAlpha = 1;
      if (t === t0) { x.strokeStyle = K.fg; x.lineWidth = 1.5; x.stroke(); }
    }
    if (wide) {                                // the same height, carried from the chart to the sphere's latitude
      const a = S3(f.theta, -Math.PI / 2), my = f.phi === null ? CY0 + 4 : fy(f.phi), x0 = CX1 + 92, x1 = a[0] - 5;
      x.strokeStyle = K.me; x.globalAlpha = 0.55; x.setLineDash([2, 3]); x.lineWidth = 1.2;
      x.beginPath(); x.moveTo(x0, my); x.bezierCurveTo((x0 + x1) / 2, my, (x0 + x1) / 2, a[1], x1, a[1]); x.stroke(); x.setLineDash([]);
      x.beginPath(); x.moveTo(x1 + 4, a[1]); x.lineTo(x1 - 3, a[1] - 4); x.lineTo(x1 - 3, a[1] + 4); x.closePath(); x.fillStyle = K.me; x.fill(); x.globalAlpha = 1;
    }
    const ph = f.phi === null ? "∞" : f.phi.toFixed(4), latNow = lat(t0 * PT);
    live("mp-live-projection", "u = " + fstr(f.u) + " · η = " + ph);
    live("mp-read-projection", "tick " + t0 + " · u = ω − α = " + fstr(f.u) + " · θ = " + f.theta.toFixed(4) + " · drawn θ(t) = θ + " + mo.wave_scale_str + " · " + fstr(re[t0 * PT].toFixed(3)) + " = " + latNow.toFixed(4) + " · " + WD["mp.reading"] + " u = " + fstr(mo.reading_u) + " → 1/αₑₘ = " + mo.inverse_alpha_reading.toFixed(0));
  }

  // (c) the stack: frames of E8 at E9, the chronon climbing a level for each bit; the level over a year; E9's marks
  function drawStack() {
    const K = PAL(), [x, w, h] = fit(document.getElementById("mp-c-stack"), (W) => (W >= 700 ? 520 : 700)), r = M.roots[st.root], T = st.T % D.spacetime.ticks;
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
      x.strokeStyle = here ? K.me : (zero ? K.fg : K.rule); x.lineWidth = here || zero ? 1.6 : 1; x.stroke();
      if (here || zero || nF <= 9) {
        for (let i = 0; i < 240; i++) {
          const p = at(i, n); x.beginPath(); x.arc(p[0], p[1], here || zero ? 1.7 : 1.1, 0, 7);
          x.fillStyle = mu.has(i) && here ? K.me : K.muted; x.globalAlpha = here ? 0.85 : (zero ? 0.55 : 0.3); x.fill();
        }
        x.globalAlpha = 1;
      }
      if (here || zero || (n - lo) % Math.max(1, Math.ceil(nF / 8)) === 0) say(x, "n = " + fstr(n), cxm - rx * 1.06 - 6, y + 4, here ? K.me : K.muted, 10.5, "right", here);
    }
    // the chronon's way through the stack this day: at tick t it is w^t alpha on frame n_t
    x.lineWidth = 1.4;
    const d0 = T - (T % DAY);
    for (let t = d0; t < d0 + DAY; t++) {
      const a = at(im[t], lv[t]), b = at(im[t + 1], lv[t + 1]);
      x.strokeStyle = K.me; x.globalAlpha = st.run && t >= T ? 0.1 : 0.8;
      x.beginPath(); x.moveTo(a[0], a[1]); x.lineTo(b[0], b[1]); x.stroke();
    }
    x.globalAlpha = 1;
    const cur = at(im[T], nNow), base = at(im[T], 0);
    x.setLineDash([4, 4]); x.strokeStyle = K.fg; x.lineWidth = 1.2; x.beginPath(); x.moveTo(cur[0], cur[1]); x.lineTo(base[0], base[1]); x.stroke(); x.setLineDash([]);
    x.beginPath(); x.arc(base[0], base[1], 4, 0, 7); x.strokeStyle = K.fg; x.stroke();
    x.beginPath(); x.arc(cur[0], cur[1], 6.5, 0, 7); x.fillStyle = K.me; x.fill(); x.strokeStyle = K.bg; x.lineWidth = 1.5; x.stroke();
    tag(x, "a + nδ ↦ a", (cur[0] + base[0]) / 2 + 10, (cur[1] + base[1]) / 2 + (nNow === 0 ? -14 : 4), K.fg, 13, "left", false, true);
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
    x.beginPath(); x.arc(px(T), py(lv[T]), 4.5, 0, 7); x.fillStyle = K.me; x.fill();
    say(x, fstr(hi), PX1 - 6, py(hi) + 4, K.muted, 10, "right"); if (lo !== hi) say(x, fstr(lo), PX1 - 6, py(lo) - 2, K.muted, 10, "right");
    // E9's diagram with its marks: their squares add to the year, one frame
    const DX0 = PX0, DX1 = PX1, DY0 = PY1 + 30, DY1 = h - 8;
    frameBox(x, DX0, DY0, DX1, DY1, K, "E₉ · " + WD["mp.year"] + " = Σ mᵢ² = " + SK.year);
    const cols = Math.max(...SK.pos.map((p) => p[0])) + 1, nx = (p) => DX0 + 22 + (DX1 - DX0 - 44) * p[0] / (cols - 1);
    const dyc = DY0 + (DY1 - DY0) * 0.62, nyy = (p) => dyc - p[1] * Math.min(34, (DY1 - DY0) * 0.3), rad = Math.min(12, (DX1 - DX0) / cols / 2.6);
    x.strokeStyle = K.muted; x.lineWidth = 1.4;
    SK.edges.forEach(([i, j]) => { x.beginPath(); x.moveTo(nx(SK.pos[i]), nyy(SK.pos[i])); x.lineTo(nx(SK.pos[j]), nyy(SK.pos[j])); x.stroke(); });
    SK.pos.forEach((p, i) => {
      const last = i === SK.pos.length - 1;
      x.beginPath(); x.arc(nx(p), nyy(p), rad, 0, 7); x.fillStyle = K.bg; x.fill(); x.strokeStyle = last ? K.me : K.fg; x.lineWidth = 1.4; x.stroke();
      say(x, String(SK.marks[i]), nx(p), nyy(p) + 4, last ? K.me : K.fg, 11, "center", true);
    });
    say(x, SK.marks.map((m) => m + "²").join(" + ") + " = " + SK.year + " = " + SK.links + " × " + DAY, (DX0 + DX1) / 2, DY1 - 6, K.muted, 10.5, "center");
    live("mp-live-stack", "n = " + fstr(nNow));
    live("mp-read-stack", "tick " + T + " · n = " + fstr(nNow) + " · " + WD["mp.year"] + ", (f₀, f₁, f₂, f₃) = (" + r.frame.join(", ") + ") · T = " + r.own_time + " · ⟨v, v⟩ = " + fstr(r.interval) + " · " + r.kind);
  }

  // (d) the screen: the holons shown within the disc, beside the window that decides which are shown
  function drawScreen() {
    const K = PAL(), [x, w, h] = fit(document.getElementById("mp-c-screen"), (W) => (W >= 700 ? 520 : 2 * Math.min(W * 0.46, 230) + 94 + Math.min(380, W * 0.95 + 40))), t0 = tickNow(), mu = D.multiplets[st.mult];
    const wide = w >= 700;
    const DR = wide ? Math.min(w * 0.29, h * 0.45) : Math.min(w * 0.46, 230), DXc = wide ? w * 0.32 : w / 2, DYc = wide ? h / 2 + 6 : DR + 30;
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
    x.beginPath(); x.arc(o[0], o[1], 5, 0, 7); x.strokeStyle = K.me; x.lineWidth = 2; x.stroke();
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
    x.beginPath(); x.arc(zo[0], zo[1], 4.5, 0, 7); x.strokeStyle = K.me; x.lineWidth = 2; x.stroke();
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
    const wo = Q([0, 0]), late = [];
    SCR.five.forEach((i, k) => { const q = Q(M.roots[i].hidden); x.globalAlpha = 0.7; arrow(wo, q, K.muted, 1); x.globalAlpha = 1; late.push(["a" + subs(k + 1), q[0] + 5, q[1] - 4, K.muted, 11, "left", false, true]); });
    mu.roots.forEach((i) => { const j = imgOf(i); if (j === me) return; const q = Q(M.roots[j].hidden); x.beginPath(); x.arc(q[0], q[1], 3.2, 0, 7); x.fillStyle = M.roots[j].shown ? K.shown : K.hid; x.globalAlpha = 0.7; x.fill(); x.globalAlpha = 1; });
    const qm = Q(M.roots[me].hidden), shown = M.roots[me].shown;
    x.beginPath(); x.arc(qm[0], qm[1], 6.5, 0, 7); x.fillStyle = shown ? K.shown : K.hid; x.fill(); x.strokeStyle = K.fg; x.lineWidth = 1.5; x.stroke();
    tag(x, WD[shown ? "mp.shown" : "mp.not_shown"], qm[0] + 10, qm[1] + 4, shown ? K.shown : K.hid, 12, "left", true);
    late.forEach((l) => tag(x, ...l));
    live("mp-live-screen", WD[shown ? "mp.shown" : "mp.not_shown"]);
    live("mp-read-screen", "tick " + t0 + " · x∥ = (" + M.roots[me].screen.map((v) => v.toFixed(3)).join(", ") + ") · x⊥ = (" + M.roots[me].hidden.map((v) => v.toFixed(3)).join(", ") + ") · " + WD[shown ? "mp.shown" : "mp.not_shown"]);
  }

  // the depth of the screen: the layered screen in three dimensions, every point lifted onto the sheet of its depth
  // k (D.depth, from physics.modem.screen.layers); beside it the hidden plane with one window for each depth. The eye
  // turns about the depth's axis (yaw) and tips (pitch), with no perspective: from straight above it is the flat screen.
  // Each tick of the one clock the lit edges, one chronon's shadows, pass to the next. Drag turns the view (wired with
  // the page's controls, below).
  const DP = D.depth;
  window.__mpDepth = { view: () => ({ yaw: st.yawDepth, pitch: st.pitchDepth }), drawn: null };
  function drawDepth() {
    const K = PAL(), [x, w, h] = fit(document.getElementById("mp-c-depth"), (W) => (W >= 700 ? 520 : 82 + Math.min(460, W * 0.92) + Math.min(380, W * 0.95 + 30))), T = st.T, FIVE = DP.counts.length;
    const wide = w >= 700, R = DP.radius, N = DP.count;
    const SHEET = [K.zero, K.steady, K.c2, K.c3, K.c5];      // depth 0, empty: the neutral grey; depths 1 to 4: the four parts' colours
    // the legend: beside the net on a wide canvas, a column in its corner; on a narrow one (a phone) a band of its
    // own above the net, its entries in rows, so that it lies on nothing. LB is its box
    const LX = wide ? 10 : 8, LEG = [], LB = [LX, 4, 0, 20];
    x.font = FONT(11.5, true); LB[2] = LX + x.measureText("V₅,₁ · " + WD["mp.screen_word"] + " · R = " + R + ", N = " + N).width;
    x.font = FONT(10.5);
    for (let k = 0, X = LX, Y = 36; k < FIVE; k++) {
      const s = "k = " + k + " · " + (DP.counts[k] ? DP.counts[k] : WD["mp.empty"]), tw = 15 + x.measureText(s).width;
      if (!wide && X > LX && X + tw > w - 8) { X = LX; Y += 15; }
      LEG.push([X, Y, s]); LB[2] = Math.max(LB[2], X + tw); LB[3] = Y + 4;
      if (wide) Y += 15; else X += tw + 12;
    }
    const VX0 = 0, VX1 = wide ? w * 0.63 : w, VY0 = wide ? 0 : LB[3] + 2, VY1 = wide ? h : VY0 + Math.min(460, w * 0.92);
    const cx = (VX0 + VX1) / 2, cy = (VY0 + VY1) / 2 + 8, sc = Math.min((VX1 - VX0) / 2 - 6, (VY1 - VY0) / 2 - 22) / (R * 1.04);
    const cyaw = Math.cos(st.yawDepth), syaw = Math.sin(st.yawDepth), cp = Math.cos(st.pitchDepth), sp = Math.sin(st.pitchDepth);
    const gap = 0.16 * R, mid = (FIVE - 1) / 2;
    // a point (px, py) of the screen on the sheet of depth k: across, up, and how near the eye
    const at = (px, py, k) => { const x1 = px * cyaw - py * syaw, y1 = px * syaw + py * cyaw, z = (k - mid) * gap;
      return [cx + sc * x1, cy - sc * (y1 * cp + z * sp), -y1 * sp + z * cp]; };
    // the other view of the tick (the toggle): every sheet turns in itself by the tick's angle, one sheet after the
    // other so that each can be followed; after the tick the net lies on itself and no point has changed its depth
    const spin = st.depthSpin, LAG = 0.12, sm = (u) => { u = Math.max(0, Math.min(1, u)); return u * u * (3 - 2 * u); };
    const cs = [], sn = [];
    for (let k = 0; k < FIVE; k++) { const a = spin ? DP.tick.angle * ((T % FIVE) + sm(st.within * (1 + 4 * LAG) - k * LAG)) : 0; cs.push(Math.cos(a)); sn.push(Math.sin(a)); }
    const sx = new Float32Array(N), sy = new Float32Array(N);
    for (let i = 0; i < N; i++) { const k = DP.k[i], px = DP.xy[i][0], py = DP.xy[i][1], q = at(px * cs[k] - py * sn[k], px * sn[k] + py * cs[k], k); sx[i] = q[0]; sy[i] = q[1]; }
    x.save(); x.beginPath(); x.rect(VX0, VY0, VX1 - VX0, VY1 - VY0); x.clip();
    // the sheets' rims, the far one first
    const order = [...Array(FIVE).keys()].sort((a, b) => at(0, 0, a)[2] - at(0, 0, b)[2]);
    order.forEach((k) => {
      x.beginPath();
      for (let i = 0; i <= 72; i++) { const a = i * Math.PI / 36, q = at(R * Math.cos(a), R * Math.sin(a), k); i ? x.lineTo(q[0], q[1]) : x.moveTo(q[0], q[1]); }
      x.strokeStyle = SHEET[k]; x.globalAlpha = DP.counts[k] ? 0.4 : 0.7; x.lineWidth = 1; if (!DP.counts[k]) x.setLineDash([3, 4]); x.stroke(); x.setLineDash([]);
      x.globalAlpha = 1;
    });
    // the edges: each is the shadow f_j of one chronon and goes from depth k to depth k + 1; this tick's are lit
    const lit = DP.tick.lit[T % FIVE], glow = 0.3 + 0.5 * Math.min(1, st.within * 2.5);
    x.lineWidth = Math.max(0.6, Math.min(1.3, sc * 0.05)); x.strokeStyle = K.muted; x.globalAlpha = 0.4; x.beginPath();
    DP.edges.forEach((e) => { if (e[1] === lit && !spin) return; x.moveTo(sx[e[0]], sy[e[0]]); x.lineTo(sx[e[2]], sy[e[2]]); });
    x.stroke();
    // on the light theme the lit edges are the text's near-black: there thinner and fainter, or they weigh the net down
    const dk = isDark(), LIT = dk ? { width: Math.max(1, Math.min(1.5, sc * 0.06)), alpha: glow, glow: glow, dark: dk }
      : { width: Math.max(0.7, Math.min(1.05, sc * 0.042)), alpha: glow * 0.65, glow: glow, dark: dk };
    x.lineWidth = LIT.width; x.strokeStyle = K.fg; x.globalAlpha = LIT.alpha; x.beginPath();
    DP.edges.forEach((e) => { if (e[1] !== lit || spin) return; x.moveTo(sx[e[0]], sy[e[0]]); x.lineTo(sx[e[2]], sy[e[2]]); });
    x.stroke(); x.globalAlpha = 1;
    // the points, sheet by sheet from the far one; the place of depth 0, which holds no point, a ring
    const rad = Math.max(1.3, Math.min(3.2, sc * 0.13));
    let sheets = 0;
    order.forEach((k) => {
      if (!DP.counts[k]) { const o = at(0, 0, k); x.beginPath(); x.arc(o[0], o[1], rad * 2, 0, 7); x.strokeStyle = SHEET[k]; x.lineWidth = 1.4; x.stroke(); return; }
      sheets++; x.fillStyle = SHEET[k]; x.beginPath();
      for (let i = 0; i < N; i++) { if (DP.k[i] !== k) continue; x.moveTo(sx[i] + rad, sy[i]); x.arc(sx[i], sy[i], rad, 0, 7); }
      x.fill();
    });
    x.restore();
    say(x, "V₅,₁ · " + WD["mp.screen_word"] + " · R = " + R + ", N = " + N, LX, 16, K.muted, 11.5, "left", true);
    LEG.forEach(([X, Y, s], k) => {
      x.beginPath(); x.arc(X + 5, Y - 4, 4, 0, 7);
      if (DP.counts[k]) { x.fillStyle = SHEET[k]; x.fill(); } else { x.strokeStyle = SHEET[k]; x.lineWidth = 1.4; x.stroke(); }
      say(x, s, X + 15, Y, K.muted, 10.5, "left");
    });
    say(x, WD["mp.drag_turn"], VX1 - 10, VY1 - 10, K.muted, 10.5, "right");
    let under = 0;                                             // points of the net lying under the legend
    for (let i = 0; i < N; i++) if (DP.counts[DP.k[i]] && sx[i] + rad > LB[0] && sx[i] - rad < LB[2] && sy[i] + rad > LB[1] && sy[i] - rad < LB[3]
      && sx[i] > VX0 && sx[i] < VX1 && sy[i] > VY0 && sy[i] < VY1) under++;
    window.__mpDepth.drawn = { points: N, edges: DP.edges.length, sheets: sheets, lit: lit, legend: LB, under: under,
      view: [VX0, VY0, VX1, VY1], size: [w, h], litStroke: LIT };
    // the hidden plane: the window of each depth, every point's hidden part in its sheet's colour, the five chronons'
    // hidden shadows with this tick's marked
    const WX0 = wide ? w * 0.64 : 8, WX1 = w - 8, WY0 = wide ? 8 : VY1 + 10, WY1 = h - 8;
    window.__mpDepth.drawn.plane = [WX0, WY0, WX1, WY1];
    frameBox(x, WX0, WY0, WX1, WY1, K, "V₅,₂ · " + WD["mp.hidden_plane"] + " · " + WD["mp.window"] + " W₁ … W₄");
    const wcx = (WX0 + WX1) / 2, wcy = (WY0 + WY1) / 2 + 8;
    const far = Math.max(...DP.windows.flat().concat(DP.hidden_shadows).map((p) => Math.hypot(p[0], p[1])));
    const ws = (Math.min(WX1 - WX0, WY1 - WY0 - 40) / 2 - 12) / far, Q = (p) => [wcx + p[0] * ws, wcy - p[1] * ws];
    for (let k = 0; k < FIVE; k++) {
      if (!DP.counts[k]) { x.beginPath(); x.arc(wcx, wcy, 4, 0, 7); x.strokeStyle = SHEET[k]; x.lineWidth = 1.4; x.stroke(); continue; }
      x.beginPath(); DP.windows[k].forEach((p, i) => { const q = Q(p); i ? x.lineTo(q[0], q[1]) : x.moveTo(q[0], q[1]); }); x.closePath();
      x.fillStyle = SHEET[k]; x.globalAlpha = 0.07; x.fill(); x.globalAlpha = 0.9; x.strokeStyle = SHEET[k]; x.lineWidth = 1.4; x.stroke();
      x.globalAlpha = 0.75; x.fillStyle = SHEET[k]; x.beginPath();
      for (let i = 0; i < N; i++) { if (DP.k[i] !== k) continue; const q = Q(DP.h[i]); x.rect(q[0] - 0.9, q[1] - 0.9, 1.8, 1.8); }
      x.fill(); x.globalAlpha = 1;
    }
    DP.hidden_shadows.forEach((p, j) => {
      const q = Q(p), on = j === lit, col = on ? K.fg : K.muted;
      x.strokeStyle = col; x.globalAlpha = on ? glow : 0.55; x.lineWidth = on ? 2 : 1; x.beginPath(); x.moveTo(wcx, wcy); x.lineTo(q[0], q[1]); x.stroke();
      x.beginPath(); x.arc(q[0], q[1], on ? 3.4 : 2.2, 0, 7); x.fillStyle = col; x.fill(); x.globalAlpha = 1;
      say(x, "a" + subs(j + 1), q[0] + (q[0] >= wcx ? 6 : -6), q[1] + (q[1] >= wcy ? 13 : -6), col, 11, q[0] >= wcx ? "left" : "right", on, true);
    });
    live("mp-read-depth", "tick " + tickNow() + " · " + WD["mp.lit"] + ": a" + subs(lit + 1) + " · " + WD["mp.depth_word"] + " k = "
      + DP.counts.map((c, k) => k + ": " + c).join(", "));
  }

  // (e) demodulation: the way back, from the height to the shares, from the waves to the bits, from the bits to the counts
  function drawDemodulation() {
    const K = PAL(), [x, w, h] = fit(document.getElementById("mp-c-demodulation"), (W) => (W >= 700 ? 250 : 500)), f = rootView(), r = f.r, t0 = tickNow();
    const wide = w >= 700, cls = D.classes.find((c) => c.u === f.u);
    const cols = wide ? [[8, w * 0.3], [w * 0.33, w * 0.7], [w * 0.73, w - 8]] : [[8, w - 8], [8, w - 8], [8, w - 8]];
    const rowsY = wide ? [[8, h - 8], [8, h - 8], [8, h - 8]] : [[8, h * 0.3], [h * 0.33, h * 0.68], [h * 0.71, h - 8]];
    const box = (k, title) => { frameBox(x, cols[k][0], rowsY[k][0], cols[k][1], rowsY[k][1], K, title); return [cols[k][0] + (k === 1 ? 36 : 12), rowsY[k][0] + 30, cols[k][1] - 12, rowsY[k][1] - 10]; };
    // 1: the height read back to the shares
    let [X0, Y0, X1, Y1] = box(0, "1 · " + WD["mp.shares"]);
    const ph = f.phi === null ? "∞" : f.phi.toFixed(4), lineH = Math.min(22, (Y1 - Y0) / 4.6);
    say(x, "η = " + ph, X0, Y0 + 8, K.fg, 15, "left", false, true);
    say(x, "↓  u = tanh η = " + fstr(f.u), X0, Y0 + 8 + lineH, K.fg, 13.5, "left", false, true);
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
    const big = Math.min(30, (Y1 - Y0) / 3.2, (X1 - X0) * 0.135);
    say(x, "nα = " + E, X0, Y0 + big * 0.9, K.muted, big, "left", false, true);
    say(x, "nω = " + Qn, X0 + (X1 - X0) * 0.52, Y0 + big * 0.9, K.pos, big, "left", false, true);
    say(x, "30 α = " + r.E + ",  30 ω = " + r.Q, X0, Y0 + big * 0.9 + 26, K.fg, 13, "left", false, true);
    say(x, sofar === DAY ? "✓ " + WD["mp.same"] : "tick " + t0 + " / " + DAY, X0, Y0 + big * 0.9 + 48, sofar === DAY ? K.shown : K.muted, 12, "left", true);
    live("mp-live-demodulation", "n_α = " + r.E + ", n_ω = " + r.Q);
    live("mp-read-demodulation", "η = " + ph + " → u = " + fstr(f.u) + " → (α, ω) = (" + cls.alpha + ", " + cls.omega + ") → (n_α, n_ω) = (" + r.E + ", " + r.Q + ")");
  }

  // ---------- layer 1, after the console: the Coxeter plane and the coil (from the old tick scene, rebuilt) ----------
  const easeIn = () => (st.closing >= 0 ? 1 : 1 - Math.pow(1 - Math.min(1, st.within / 0.45), 3));
  // the tick's turn drawn in the plane of E8's own Coxeter element c: the dots move by w (they dance between the rings),
  // the hand on the rim turns by c, a thirtieth of a turn a tick; c's two-gon, triangle and pentagon hang on the chosen root's ring
  function drawCoxeter() {
    const K = PAL(), [x, w, h] = fit(document.getElementById("mp-c-coxeter"), (W) => { const q = Math.min(W / 2 - 26, 230); return (W < 560 ? 36 : 18) + 2 * (q + 24) + 14; }), T = st.T % D.spacetime.ticks, t0 = tickNow();
    const e = st.run ? easeIn() : 1, mu = new Set(D.multiplets[st.mult].roots), cox = SK.cox;
    const R = Math.min(w / 2 - 26, 230), cx = w / 2, cy = (w < 560 ? 36 : 18) + R + 24;
    const radii = [...new Set(cox.map((p) => Math.hypot(p[0], p[1]).toFixed(4)))].map(Number);
    x.strokeStyle = K.rule; x.lineWidth = 1; radii.forEach((r) => { x.beginPath(); x.arc(cx, cy, r * R, 0, 7); x.stroke(); });
    // the hand of c on the rim: angle 2 pi (T + e) / 30, the direction c turns the plane
    const ang = SK.cox_turn * 2 * Math.PI * ((st.T % DAY) - (st.run ? 1 - e : 0)) / DAY;
    const hx = cx + (R + 10) * Math.cos(ang), hy = cy - (R + 10) * Math.sin(ang);
    x.strokeStyle = K.steady; x.lineWidth = 2.4; x.beginPath(); x.moveTo(cx + (R - 6) * Math.cos(ang), cy - (R - 6) * Math.sin(ang)); x.lineTo(hx, hy); x.stroke();
    x.beginPath(); x.arc(hx, hy, 4.5, 0, 7); x.fillStyle = K.steady; x.fill();
    say(x, "c", hx + 8 * Math.cos(ang), hy - 8 * Math.sin(ang) + 4, K.steady, 13, "center", true, true);
    // all 240 roots turned by c^tau, a rigid turn of the plane: the eight rings of thirty turning, each root blinking its bit
    const ca = Math.cos(ang), sa = Math.sin(ang);
    for (let i = 0; i < 240; i++) {
      if (mu.has(i)) continue;
      const p = cox[i], g = M.roots[i].bits[t0];
      x.beginPath(); x.arc(cx + (p[0] * ca - p[1] * sa) * R, cy - (p[0] * sa + p[1] * ca) * R, 2.4, 0, 7);
      x.fillStyle = bitCol(g, K); x.globalAlpha = g === 0 ? 0.28 : 0.55; x.fill(); x.globalAlpha = 1;
    }
    // the chosen particle's roots move by the tick w instead: at w^t a, between ticks on their way; they dance between
    // the rings. The chosen chronon's own ring under the tick is drawn faint.
    const im = images(st.root), L = M.roots[st.root].ring_len;
    x.strokeStyle = K.me; x.globalAlpha = 0.16; x.lineWidth = 1.2; x.beginPath();
    for (let k = 0; k <= L; k++) { const p = cox[im[k]]; k ? x.lineTo(cx + p[0] * R, cy - p[1] * R) : x.moveTo(cx + p[0] * R, cy - p[1] * R); }
    x.stroke(); x.globalAlpha = 1;
    const back = st.run ? T - 1 : T, prev = (back + D.spacetime.ticks) % D.spacetime.ticks;
    let me = null;
    mu.forEach((i) => {
      const ii = images(i), a = cox[ii[prev]], b = cox[ii[T]], k = st.run ? e : 1;
      const px = cx + (a[0] + (b[0] - a[0]) * k) * R, py = cy - (a[1] + (b[1] - a[1]) * k) * R;
      if (i === st.root) { me = [px, py]; return; }
      x.beginPath(); x.arc(px, py, 4, 0, 7); x.fillStyle = K.me; x.globalAlpha = 0.95; x.fill(); x.globalAlpha = 1;
      x.strokeStyle = K.bg; x.lineWidth = 1; x.stroke();
    });
    if (me) { x.beginPath(); x.arc(me[0], me[1], 7, 0, 7); x.fillStyle = K.me; x.fill(); x.strokeStyle = K.bg; x.lineWidth = 2; x.stroke(); }
    // c's two-gon, triangle and pentagon through the chosen root: alpha with c^15 alpha, with c^10 and c^20 alpha, and
    // with c^6 .. c^24 alpha. c turns this plane by 12 degrees, so every corner is a root of alpha's own ring of thirty,
    // and the three turn with the ring. They are c's, not the tick's: the lit dots, moved by w, leave them.
    const b0 = cox[st.root], bx = b0[0] * ca - b0[1] * sa, by = b0[0] * sa + b0[1] * ca;
    D.machine.shapes.forEach((sh) => {
      const q = sh.corners, col = CARC(K, sh.carrier);
      x.strokeStyle = col; x.lineWidth = 1.8; x.globalAlpha = 0.9; x.beginPath();
      for (let j = 0; j <= q; j++) {
        const a2 = 2 * Math.PI * j / q, X = cx + (bx * Math.cos(a2) - by * Math.sin(a2)) * R, Y = cy - (bx * Math.sin(a2) + by * Math.cos(a2)) * R;
        j ? x.lineTo(X, Y) : x.moveTo(X, Y);
      }
      x.stroke(); x.globalAlpha = 1;
    });
    x.beginPath(); x.arc(cx + bx * R, cy - by * R, 4, 0, 7); x.strokeStyle = K.fg; x.lineWidth = 1.4; x.stroke();
    say(x, WD["mp.day"] + " " + (Math.floor(st.T / DAY) + 1) + " · tick " + t0, 8, 16, K.muted, 11.5, "left", true);
    say(x, "c: 12° a tick · a, c¹⁵a · a, c¹⁰a, c²⁰a · a, c⁶a … c²⁴a", w < 560 ? 8 : w - 8, w < 560 ? 32 : 16, K.muted, 11, w < 560 ? "left" : "right");
    if (t0 === 0) say(x, "ℵ³⁰ = c³⁰ = 1", w - 8, h - 8, K.c2, 12, "right", true);
    live("mp-read-coxeter", "tick " + t0 + " · c turns the circles " + (12 * t0) + "° · the lit dots at ℵ^t a · the chosen chronon's orbit under the tick: " + L + " · " + M.roots[st.root].E + " " + WD["mp.empty"] + ", " + M.roots[st.root].Q + " " + WD["mp.carrying"]);
  }

  // the coil: the chosen chronon's ring under the tick as a circle (its phase, the one i, turns once a ring of L), and the
  // helix that climbs the stack, n_t from the data's levels, a bead for each tick's bit
  function drawCoil() {
    const K = PAL(), [x, w, h] = fit(document.getElementById("mp-c-coil"), (W) => (W >= 600 ? 330 : 600)), r = M.roots[st.root], T = st.T % D.spacetime.ticks, t0 = tickNow();
    const L = r.ring_len, lv = r.levels, e = st.run ? easeIn() : 1, tau = T - (st.run ? 1 - e : 0);
    const wide = w >= 600, ccx = wide ? w * 0.22 : w * 0.5, ccy = wide ? h * 0.5 : h * 0.24, CR = wide ? Math.min(w * 0.16, h * 0.36) : Math.min(w * 0.3, h * 0.17);
    x.strokeStyle = K.rule; x.lineWidth = 2; x.beginPath(); x.arc(ccx, ccy, CR, 0, 7); x.stroke();
    const angOf = (tt) => -Math.PI / 2 + 2 * Math.PI * tt / L;
    for (let k = 0; k < L; k++) { const a = angOf(k); x.beginPath(); x.arc(ccx + CR * Math.cos(a), ccy + CR * Math.sin(a), k === T % L ? 4.5 : 2.4, 0, 7); x.fillStyle = k === T % L ? K.me : K.muted; x.fill(); }
    const pa = angOf(((tau % L) + L) % L);
    x.strokeStyle = K.me; x.lineWidth = 2.6; x.beginPath(); x.arc(ccx, ccy, CR, -Math.PI / 2, pa < -Math.PI / 2 ? pa + 2 * Math.PI : pa); x.stroke();
    x.beginPath(); x.arc(ccx + CR * Math.cos(pa), ccy + CR * Math.sin(pa), 6.5, 0, 7); x.fillStyle = K.me; x.fill(); x.strokeStyle = K.bg; x.lineWidth = 1.5; x.stroke();
    say(x, "L = " + L, ccx, ccy - 4, K.fg, 15, "center", true, true);
    say(x, "e^(2πi t/L)", ccx, ccy + 16, K.muted, 12, "center", false, true);
    // the helix: around a straight, height the level n_t, one turn a ring
    const sx = wide ? w * 0.66 : w * 0.5, top = wide ? 24 : h * 0.48, bot = h - 22, mid = (top + bot) / 2, hr = wide ? Math.min(70, w * 0.1) : Math.min(60, w * 0.18);
    // the coil climbs at the day's mean rate, -f levels a day (n_(t+30) = n_t - f): on the stack's level at each day's end
    const hAt = (tt) => lv[0] - r.f * tt / DAY;
    const span = (bot - top) / 6, view = hAt(Math.max(0, tau)), yOf = (n) => mid - (n - view) * span;   // n up
    x.strokeStyle = K.muted; x.lineWidth = 1.4; x.beginPath(); x.moveTo(sx, top - 6); x.lineTo(sx, bot + 6); x.stroke();
    for (let n = Math.floor(view - 4); n <= Math.ceil(view + 4); n++) {
      const y = yOf(n); if (y < top - 4 || y > bot + 4) continue;
      x.strokeStyle = K.rule; x.lineWidth = 1; x.beginPath(); x.moveTo(sx - 8, y); x.lineTo(sx + 8, y); x.stroke();
      say(x, "n = " + fstr(n), sx + hr + 14, y + 4, K.muted, 11, "left");
    }
    const hp = (tt) => { const a = angOf(tt); return [sx + hr * Math.cos(a), yOf(hAt(tt)) + 10 * Math.sin(a), Math.sin(a)]; };
    const d0 = T - t0;
    for (let i = -DAY * 4; i < DAY * 12; i++) {   // the coil, the day so far bold, the rest faint
      const ta = d0 + i / 8, tb = d0 + (i + 1) / 8, a = hp(ta), b = hp(tb);
      if ((a[1] < top - 8 && b[1] < top - 8) || (a[1] > bot + 8 && b[1] > bot + 8)) continue;
      const done = ta >= d0 && tb <= tau + 1e-9;
      x.strokeStyle = done ? K.me : K.muted; x.globalAlpha = (done ? 1 : 0.3) * (a[2] < 0 ? 0.45 : 1); x.lineWidth = done ? 2.4 : 1.2;
      x.beginPath(); x.moveTo(a[0], a[1]); x.lineTo(b[0], b[1]); x.stroke();
    }
    x.globalAlpha = 1;
    for (let t = 0; t < DAY; t++) {             // the day's thirty bits as beads on the coil
      const p = hp(d0 + t), g = r.bits[t]; if (p[1] < top - 10 || p[1] > bot + 10) continue;
      x.globalAlpha = fade(t) * (p[2] < 0 ? 0.5 : 1); x.beginPath(); x.arc(p[0], p[1], t === t0 ? 6 : 3.4, 0, 7); x.fillStyle = bitCol(g, K); x.fill(); x.globalAlpha = 1;
      if (t === t0) { x.strokeStyle = K.fg; x.lineWidth = 1.5; x.stroke(); }
    }
    const yn = yOf(lv[T]);                       // the stack's level now, n_t, on the straight
    if (yn > top - 6 && yn < bot + 6) { x.strokeStyle = K.me; x.lineWidth = 3; x.beginPath(); x.moveTo(sx - 12, yn); x.lineTo(sx + 12, yn); x.stroke(); say(x, "nₜ", sx - 16, yn + 4, K.me, 12, "right", true, true); }
    say(x, WD["mp.level"] + " n", sx, top - 10 < 12 ? 12 : top - 10, K.muted, 11, "center");
    live("mp-read-coil", "tick " + t0 + " · g = " + sgn(r.bits[t0]) + " · phase " + (T % L) + "/" + L + " · n = " + fstr(lv[T]) + " · f = " + r.f + " a " + WD["mp.day"]);
  }

  // ---------- layer 1, the papers' content (24 Dec): counted, wheel, threes ----------
  // every number is in the data (_counted, _wheel, _threes in visuals/modem/build.py); __mpContent says what was drawn
  window.__mpContent = { counted: null, wheel: null, threes: null,
    lost: null,
    at: (T) => { window.__mpContent.lost = []; st.T = T; st.t = tickNow(); st.closing = -1; st.within = 1; drawAll(); } };      // for the tests: the page at a tick of its clock
  const word = (n) => WD["mp.q_" + n] || WD["mp." + n];      // a particle's name: the quarks' keys are mp.q_up, mp.q_down
  const HUE = () => (isDark() ? { even: "#4fd1c5", odd: "#f48fb1" } : { even: "#0f766e", odd: "#b0306a" });   // no sign's colour, no carrier's
  // the whole frame when it closes and on the page that stands still from the start; paused on the way, the tick it is at
  const soFar = (t) => (st.closing >= 0 || (!st.run && st.T === 0) ? DAY - 1 : t);

  // a line with p₊ and p₋ in it, the sign drawn as a small sign of its own: a subscript minus of the font is a speck
  function sayPiles(x, s, X, Y, col, px, bold) {
    s.split(/([₊₋])/).forEach((part) => {
      const sub = part === "₊" ? "+" : (part === "₋" ? "−" : null);
      if (sub) say(x, sub, X, Y + 3, col, px * 0.8, "left", true); else say(x, part, X, Y, col, px, "left", bold);
      X += x.measureText(sub || part).width + (sub ? 0.5 : 0);
    });
  }

  // one row of thirty bits squared, and what is counted from it: the squares of the even and the odd ticks along the sides
  // of a square of side E, the pairs of one of each the shaded part, four times which is m^2
  function countRow(x, K, box, title, row, upto) {
    const [X0, Y0, X1, Y1, wide] = box, H = HUE(), a = row.even[upto], b = row.odd[upto], n = D.counted.pairs[a + "," + b];
    const total = row.even[DAY - 1] + row.odd[DAY - 1];
    x.fillStyle = K.grid; x.fillRect(X0, Y0, X1 - X0, Y1 - Y0);
    say(x, title, X0 + 8, Y0 + 17, K.fg, 12.5, "left", true);
    const SX0 = X0 + 8, SX1 = wide ? X0 + (X1 - X0) * 0.54 : X1 - 8, cw = (SX1 - SX0) / DAY, by = wide ? Y1 - 48 : Y0 + 104;
    const c = Math.min(cw - 1.5, (by - Y0 - 30) / 4);
    x.strokeStyle = K.rule; x.lineWidth = 1; x.beginPath(); x.moveTo(SX0, by); x.lineTo(SX1, by); x.stroke();
    row.bits.forEach((g, t) => {
      const mid = SX0 + (t + 0.5) * cw, on = t <= upto;
      x.fillStyle = t % 2 ? H.odd : H.even; x.globalAlpha = on ? 1 : 0.16;
      for (let k = 0; k < g * g; k++) x.fillRect(mid - c / 2, by - (k + 1) * c + 1, c, c - 1.5);
      x.globalAlpha = on ? 1 : 0.4; say(x, cw > 15 ? sgn(g) : sgn(g).replace("+", ""), mid, by + 14, t % 2 ? H.odd : H.even, Math.min(11.5, cw * 0.8), "center", t === upto); x.globalAlpha = 1;
    });
    x.strokeStyle = K.fg; x.lineWidth = 1.5; x.strokeRect(SX0 + upto * cw, by - 4 * c - 3, cw, 4 * c + 21);
    say(x, "■ " + WD["mp.even_ticks"], SX0, by + 34, H.even, 11.5, "left", true);
    say(x, "■ " + WD["mp.odd_ticks"], SX0 + 96, by + 34, H.odd, 11.5, "left", true);
    const S = wide ? Math.min(Y1 - Y0 - 34, (X1 - X0) * 0.2) : Math.min(190, (X1 - X0) * 0.46), u = S / total;
    const QX = wide ? X0 + (X1 - X0) * 0.58 : X0 + 18, QY = wide ? Y0 + 24 : by + 56;
    x.strokeStyle = K.rule; x.lineWidth = 1; x.strokeRect(QX, QY, S, S);
    x.fillStyle = K.fg; x.globalAlpha = 0.16; x.fillRect(QX, QY, a * u, b * u); x.globalAlpha = 0.4; x.lineWidth = 0.6; x.strokeStyle = K.fg; x.beginPath();
    for (let i = 0; i <= a; i++) { x.moveTo(QX + i * u, QY); x.lineTo(QX + i * u, QY + b * u); }
    for (let i = 0; i <= b; i++) { x.moveTo(QX, QY + i * u); x.lineTo(QX + a * u, QY + i * u); }
    x.stroke(); x.globalAlpha = 1;
    for (let i = 0; i < a + b; i++) {              // the ticks one by one, along the top and down the side
      x.fillStyle = i < a ? H.even : H.odd; x.fillRect(QX + i * u + 0.4, QY - 8, u - 0.8, 6);
      x.fillStyle = i < b ? H.odd : H.even; x.fillRect(QX - 8, QY + i * u + 0.4, 6, u - 0.8);
    }
    if (row.delta && upto === DAY - 1) say(x, row.delta, QX + a * u / 2, QY + b * u / 2 + 6, K.fg, 17, "center", true);
    const TX = QX + S + (wide ? 26 : 14), lh = wide ? 21 : 20;
    const lines = [["p₊ = " + a, H.even], ["p₋ = " + b, H.odd], ["E = p₊ + p₋ = " + n.E, K.fg], ["p = p₊ − p₋ = " + fstr(n.p), K.fg],
      ["m² = 4 p₊p₋ = " + n.m2, K.fg], ["v = p/E = " + (n.v === null ? "·" : fstr(n.v)), K.fg]];
    lines.forEach(([s, col], k) => sayPiles(x, s, TX, QY + 6 + k * lh, col, wide ? 13.5 : 12.5, k < 2));
    say(x, n.E + "² = " + Math.abs(n.p) + "² + " + n.m2, TX, QY + 12 + lines.length * lh, upto === DAY - 1 ? K.shown : K.muted, wide ? 15 : 13, "left", true);
    return n;
  }
  function drawCounted() {
    const K = PAL(), [x, w, h] = fit(document.getElementById("mp-c-counted"), (W) => (W >= 780 ? 420 : 2 * (174 + Math.max(140, Math.min(W * 0.46, 190))) + 10)), C = D.counted, upto = soFar(tickNow()), wide = w >= 780, half = h / 2;
    const [even, odd] = C.roots[st.root], E = C.electron;
    const me = countRow(x, K, [0, 0, w, half - 5, wide], WD["mp.one_root"] + " · " + D.multiplets[st.mult].label, { bits: M.roots[st.root].bits, even: even, odd: odd }, upto);
    const el = countRow(x, K, [0, half + 5, w, h, wide], WD["mp.both_halves"], E, upto);
    window.__mpContent.counted = { root: st.root, upto: upto, electron: [E.even[upto], E.odd[upto]] };
    live("mp-read-counted", "tick " + upto + " · " + D.multiplets[st.mult].label + ": E = " + me.E + ", p = " + fstr(me.p) + ", m² = " + me.m2
      + " · " + WD["mp.electron"] + ": E = " + el.E + ", p = " + fstr(el.p) + ", m² = " + el.m2);
  }

  // the wheel of the three generations: a place's height above the line is sqrt(m); as a square beside, its area is m
  function drawWheel() {
    const K = PAL(), [x, w, h] = fit(document.getElementById("mp-c-wheel"), (V) => (V >= 930 ? 345 : 26 + 2 * Math.SQRT2 * Math.min(V * 0.137, 88) + 40 + 80 * Math.ceil(3 / Math.min(3, Math.floor(V / 245) || 1)))), W = D.wheel, wide = w >= 930, lit = st.T % W.places.length;
    const rt2 = Math.SQRT2, U = wide ? Math.min((h - 64) / (2 * rt2), w * 0.098) : Math.min(w * 0.137, 88), R = rt2 * U;
    const cx = (wide ? 24 : Math.max(8, (w - 5.83 * U - 40) / 2)) + R, top = wide ? 30 : 26, cy = top + R, zero = cy + U, HU = [K.steady, K.c5, K.c3];
    const at = (ang, r) => [cx + r * Math.sin(ang), cy - r * Math.cos(ang)];
    x.strokeStyle = K.muted; x.lineWidth = 1.4; x.beginPath(); x.arc(cx, cy, R, 0, 7); x.stroke();
    x.setLineDash([2, 3]); x.strokeStyle = K.rule; x.beginPath(); x.moveTo(cx, cy); x.lineTo(cx, cy - R); x.stroke(); x.setLineDash([]);
    // the squares: side = height, standing on the line of height nought, the heaviest first
    const rows = W.places.slice().sort((p, q) => q.height - p.height), gap = wide ? 22 : 7;
    let X = cx + R + (wide ? 34 : 10);
    const SX = {}; rows.forEach((p) => { SX[p.k] = X; X += p.height * U + gap; });
    x.strokeStyle = K.fg; x.lineWidth = 1.2; x.beginPath(); x.moveTo(cx - R - 4, zero); x.lineTo(X - gap + 12, zero); x.stroke();
    say(x, "0", cx - R - 4, zero + 13, K.muted, 11, "left");
    W.places.forEach((p) => {
      const ang = W.angle + 2 * Math.PI * p.k / W.places.length, q = at(ang, R), on = p.k === lit, col = HU[p.k], side = p.height * U, sx = SX[p.k];
      x.strokeStyle = col; x.lineWidth = on ? 3.2 : 1.8; x.beginPath(); x.moveTo(cx, cy); x.lineTo(q[0], q[1]); x.stroke();
      x.setLineDash([4, 4]); x.lineWidth = 1; x.globalAlpha = on ? 0.95 : 0.45; x.beginPath(); x.moveTo(q[0], q[1]); x.lineTo(sx, zero - side); x.stroke(); x.setLineDash([]);
      x.fillStyle = col; x.globalAlpha = on ? 0.6 : 0.25; x.fillRect(sx, zero - side, side, side); x.globalAlpha = 1; x.strokeStyle = col; x.lineWidth = 1.4; x.strokeRect(sx, zero - side, side, side);
      x.beginPath(); x.arc(q[0], q[1], on ? 7 : 5, 0, 7); x.fillStyle = col; x.fill(); x.strokeStyle = K.bg; x.lineWidth = 1.5; x.stroke();
      if (p.height * U > 40) say(x, word(p.name), sx + side / 2, zero - side / 2 + 4, K.fg, 12.5, "center", on);
      else if (side > 12) say(x, word(p.name), sx + side / 2, zero - side - 7, K.fg, 11.5, "center", on);
      else say(x, word(p.name), Math.min(w - 2, sx + side / 2 + 24), zero + 14, K.fg, 11.5, "right", on);      // too small to write on: under the line
    });
    // the wheel's angle, and the chosen particle's own where the papers give it one
    x.strokeStyle = K.fg; x.lineWidth = 1.6; x.beginPath(); x.arc(cx, cy, R * 0.5, -Math.PI / 2, -Math.PI / 2 + W.angle); x.stroke();
    say(x, "δ = " + W.phase, cx - 7, cy - R * 0.5 + 2, K.fg, 12.5, "right", true);
    const j = W.of_root[st.root], own = j === null ? null : W.own[j];
    if (own) { const p = at(own.angle, R * 1.1); x.strokeStyle = K.me; x.lineWidth = 1.6; x.setLineDash([5, 4]); x.beginPath(); x.moveTo(cx, cy); x.lineTo(p[0], p[1]); x.stroke(); x.setLineDash([]); }
    const said = WD["mp.chosen"] + " " + D.multiplets[st.mult].label + ": " + (own ? WD["mp.own_angle"] + " " + word(own.kind) + ", " + own.phase : WD["mp.no_angle"]);
    say(x, said, wide ? 8 : 4, cy + R + (wide ? 24 : 22), K.fg, 12, "left");
    // the masses beside the measured ones, with the miss
    const cols = wide ? 1 : Math.min(rows.length, Math.floor(w / 245) || 1), step = wide ? 92 : 80;      // as many entries side by side as there is room for
    rows.forEach((p, n) => {
      const on = p.k === lit, TX = wide ? Math.max(X + 26, w * 0.735) : 4 + (n % cols) * w / cols, Y = (wide ? 40 : cy + R + 52) + Math.floor(n / cols) * step;
      x.fillStyle = HU[p.k]; x.fillRect(TX, Y - 11, 4, p.formula ? 63 : 31);
      say(x, word(p.name), TX + 12, Y, K.fg, 13, "left", on);
      if (p.formula) {
        say(x, WD["mp.formula"] + " " + p.formula + " MeV", TX + 12, Y + 17, K.fg, 12, "left");
        say(x, WD["mp.measured"] + " " + p.measured + " MeV", TX + 12, Y + 33, K.fg, 12, "left");
        say(x, WD["mp.off_by"] + " " + p.off + " · 10⁻⁵, " + (p.inside ? WD["mp.within"] : p.errors_off + " " + WD["mp.errors"]), TX + 12, Y + 49, p.inside ? K.shown : K.hid, 12, "left");
      } else say(x, WD["mp.put_in"] + ": " + p.measured + " MeV, " + WD["mp.measured"], TX + 12, Y + 17, K.muted, 12, "left");
    });
    window.__mpContent.wheel = { lit: lit, own: own && own.phase };
    const p = W.places[lit];
    live("mp-read-wheel", "tick " + tickNow() + " · k = " + lit + ": " + word(p.name) + " · 1 + √2 cos(δ + 2πk/3) = " + p.height.toFixed(4) + " · " + said);
  }

  // the three numbers over the second loop: a chart of three signed columns for each particle, one colour a column
  function drawThrees() {
    const K = PAL(), [x, w, h] = fit(document.getElementById("mp-c-threes"), (W) => (W >= 700 ? 220 : 480)), H = D.threes, wide = w >= 700, lit = st.T % H.whole.three.length;
    const j = H.of_root[st.root], own = j === null ? null : H.own[j], plus = (s) => (String(s)[0] === "-" || s === "0" ? fstr(s) : "+" + s);
    const step = wide ? w / 7.2 : w / 4, u = wide ? Math.min(21, step * 0.155) : 15, sp = u * 4 / 3;
    const chart = (cx, cy, it, top, framed) => {
      if (framed) { x.strokeStyle = K.me; x.lineWidth = 2; x.strokeRect(cx - 2 * sp + 4, cy - 2 * u - 7, 4 * sp - 8, 4 * u + 32); }
      x.fillStyle = K.fg; x.globalAlpha = 0.09; x.fillRect(cx + (lit - 1) * sp - sp / 2, cy - 2 * u - 4, sp, 4 * u + 26); x.globalAlpha = 1;
      x.strokeStyle = K.muted; x.lineWidth = 1; x.beginPath(); x.moveTo(cx - 1.6 * sp, cy); x.lineTo(cx + 1.6 * sp, cy); x.stroke();
      it.three.forEach((v, k) => {
        const mx = cx + (k - 1) * sp;
        x.fillStyle = bitCol(v, K);
        for (let i = 0; i < Math.abs(v); i++) x.fillRect(mx - u / 2, v > 0 ? cy - (i + 1) * u + 1 : cy + i * u + 1, u, u - 2);
        say(x, sgn(v), mx, cy + 2 * u + 17, K.fg, 13, "center", k === lit);
      });
      top.forEach((s, k) => say(x, s, cx, cy - 2 * u - 12 - 15 * (top.length - 1 - k), k ? K.muted : K.fg, k ? 11 : 12.5, "center", !k));
      say(x, WD["mp.charge"] + " " + plus(it.charge), cx, cy + 2 * u + 38, K.muted, 11.5, "center");
    };
    const same = (it) => own !== null && own.kind === it.kind && !own.turned && own.three.join() === it.three.join();
    const T = H.terms, col = (k) => WD["mp.colour"] + " " + (k + 1);
    const names = [[word("up"), col(0)], [word("up"), col(1)], [word("down"), col(2)], [word("electron"), " "]];
    const op = (s, X, Y) => say(x, s, X, Y + 6, K.fg, 20, "center", true);
    const mine = (cx, cy) => {
      const top = [own ? word(own.kind) : D.multiplets[st.mult].label, own ? (own.turned ? WD["mp.turned_over"] : " ") : WD["mp.no_three"]];
      if (own) chart(cx, cy, own, top, true);
      else { say(x, top[0], cx, cy - 4, K.fg, 12.5, "center", true); say(x, top[1], cx, cy + 14, K.muted, 11.5, "center"); }
    };
    if (wide) {
      const cy = h / 2 - 2, cx = (k) => step * (k + 0.55);
      say(x, WD["mp.chosen"], cx(0), 16, K.muted, 11.5, "center", true);
      mine(cx(0), cy);
      x.strokeStyle = K.rule; x.lineWidth = 1; x.beginPath(); x.moveTo(step * 1.06, 10); x.lineTo(step * 1.06, h - 10); x.stroke();
      const items = [...T.slice(0, 3).map((it, k) => [it, names[k]]), [H.proton, [word("proton"), " "]], [T[3], names[3]], [H.whole, [word("nought"), " "]]];
      items.forEach(([it, top], k) => chart(cx(k + 1), cy, it, top, same(it)));
      ["+", "+", "=", "+", "="].forEach((s, k) => op(s, (cx(k + 1) + cx(k + 2)) / 2, cy));
    } else {
      const row = h / 3, cy = (k) => row * k + row / 2 - 1, cx = (k) => step * (k + 0.5);
      say(x, WD["mp.chosen"], 4, 16, K.muted, 11.5, "left", true); mine(cx(1.5), cy(0));
      T.slice(0, 3).forEach((it, k) => chart(cx(k), cy(1), it, names[k], same(it))); chart(cx(3), cy(1), H.proton, [word("proton"), " "], false);
      ["+", "+", "="].forEach((s, k) => op(s, (cx(k) + cx(k + 1)) / 2, cy(1)));
      const c3 = (k) => w * (k + 0.5) / 3;
      chart(c3(0), cy(2), H.proton, [word("proton"), " "], false); chart(c3(1), cy(2), T[3], names[3], same(T[3])); chart(c3(2), cy(2), H.whole, [word("nought"), " "], false);
      ["+", "="].forEach((s, k) => op(s, (c3(k) + c3(k + 1)) / 2, cy(2)));
    }
    window.__mpContent.threes = { lit: lit, own: own && own.three };
    const add = (xs) => xs.map((it, k) => (k ? (it.three[lit] < 0 ? "− " : "+ ") + Math.abs(it.three[lit]) : fstr(it.three[lit]))).join(" ");
    live("mp-read-threes", "tick " + (st.T % H.loop) + " / " + H.loop + " · " + col(lit) + ": " + add(T.slice(0, 3)) + " = " + fstr(H.proton.three[lit])
      + " · " + add([H.proton, T[3]]) + " = " + fstr(H.whole.three[lit]) + (own ? " · " + WD["mp.chosen"] + ": (" + own.three.map(fstr).join(", ") + ")" : ""));
  }

  // ---------- layer 3: the walk of spacetime, one step a tick, twelve steps, then again ----------
  function drawWalk() {
    const K = PAL(), [x, w, h] = fit(document.getElementById("mp-c-walk"), (W) => (W >= 600 ? 470 : 390)), WKD = D.walk, T = st.T;
    const s = st.run ? T % (WKD.steps + 1) : WKD.steps, fr = WKD.frames[s], yaw = 0.5 + 2 * Math.PI * (T + (st.run ? easeIn() : 1)) / D.spacetime.ticks;
    const sc = Math.min(w, h) * 0.35 / (WKD.steps / 2 + 0.6), cx = w / 2, cy = h / 2 + 6;
    const P = (v) => { const r = rot([v[0] / 2, v[2] / 2, v[1] / 2], yaw, 0.38); return [cx + r[0] * sc, cy - r[1] * sc, r[2]]; };
    // the cube the twelve steps can reach, and the four links' directions (+-1/2, +-1/2, +-1/2) of E12's place
    const m = WKD.steps, cub = [[-m, -m, -m], [m, -m, -m], [m, m, -m], [-m, m, -m], [-m, -m, m], [m, -m, m], [m, m, m], [-m, m, m]];
    x.strokeStyle = K.rule; x.lineWidth = 1;
    [[0, 1], [1, 2], [2, 3], [3, 0], [4, 5], [5, 6], [6, 7], [7, 4], [0, 4], [1, 5], [2, 6], [3, 7]].forEach(([a, b]) => {
      const p = P(cub[a]), q = P(cub[b]); x.beginPath(); x.moveTo(p[0], p[1]); x.lineTo(q[0], q[1]); x.stroke(); });
    D.spacetime.links.forEach((nj, j) => {
      const sg = nj.slice(1).map((v) => Math.sign(v) * s), o = P([0, 0, 0]), q = P(sg);
      x.strokeStyle = K.links[j]; x.globalAlpha = 0.6; x.lineWidth = 1.2; x.beginPath(); x.moveTo(o[0], o[1]); x.lineTo(q[0], q[1]); x.stroke(); x.globalAlpha = 1;
    });
    const pmax = Math.max(1e-9, ...fr.pts.map((p) => p[3]));
    const pts = fr.pts.map((p) => [P(p), p[3]]).sort((a, b) => a[0][2] - b[0][2]);
    pts.forEach(([q, pr]) => {
      x.beginPath(); x.arc(q[0], q[1], 1.2 + 6 * Math.sqrt(pr / pmax), 0, 7); x.fillStyle = K.me;
      x.globalAlpha = 0.15 + 0.8 * Math.sqrt(pr / pmax); x.fill();
    });
    x.globalAlpha = 1;
    say(x, "step " + s + " / " + WKD.steps, 8, 16, K.muted, 11.5, "left", true);
    live("mp-read-walk", "step " + s + " · " + fr.sites + " places · Σ p = " + fr.norm.toFixed(6) + " · rms |x| = " + fr.rms.toFixed(3));
  }

  // ---------- layer 4: the stages at E16: one stage B beside ours, A, a kind a tick; the seventy in a table; our space in 3D ----------
  // our space seen from a turning eye: a point (x, y, z) turned by yaw about the up axis and tipped by pitch, then
  // drawn in a light perspective (the old scene's view, brought back)
  function proj3(p, cx, cy, sc, yaw, pitch) {
    const q = rot([p[0], p[2], p[1]], yaw, pitch), k = 3.4 / (3.4 - q[2] * 0.55);
    return [cx + q[0] * sc * k, cy - q[1] * sc * k, q[2]];
  }
  // the stage at a tick of the one clock: the kinds in turn (4 shared, 3, 2, 1, 0), one a tick; each time round the
  // next stage of each kind
  function stageAt(tick) {
    const SG = D.stages, nk = SG.kind_order.length, list = SG.by_kind[String(SG.kind_order[tick % nk])];
    return list[Math.floor(tick / nk) % list.length];
  }
  window.__mpStages = { at: stageAt, drawn: null };
  function drawStages() {
    const K = PAL(), [x, w, h] = fit(document.getElementById("mp-c-stages"), (W) => (W >= 700 ? 540 : 920)), SG = D.stages;
    // one kind a tick of the one clock, so the page's Speed sets the pace; within the tick B's body and the shared
    // slice move out from the origin and our space turns on
    const tick = st.T + st.Y * D.spacetime.ticks, k0 = stageAt(tick), hold = st.within;
    const B = SG.stages[k0], A = new Set(SG.ours), Bs = new Set(B.links);
    // one colour for a link's part everywhere: shared with ours green, B's own orange, ours alone blue
    const SH = K.shown, BO = K.pos, AO = K.neg, col = SH;
    const role = (j, S) => (S.has(j) ? (A.has(j) ? SH : BO) : (A.has(j) ? AO : null));
    const wide = w >= 700;
    // the table: the seventy by kind, each stage a chip of eight dots (its links), the current kind and stage marked
    const TX0 = 6, TX1 = wide ? w * 0.4 : w - 6, TY0 = wide ? 8 : h * 0.47, colsMax = Math.max(...SG.kind_order.map((k) => Math.ceil(SG.by_kind[String(k)].length / Math.ceil(Math.sqrt(SG.by_kind[String(k)].length / 4)))));
    const cw = (TX1 - TX0 - 8) / colsMax, chw = cw - 4, chh = Math.max(14, Math.min(chw * 0.7, 26)), head = 19;
    const groups = [];
    let y = TY0;
    SG.kind_order.forEach((k) => {
      const list = SG.by_kind[String(k)], rows = Math.ceil(Math.sqrt(list.length / 4)), cols = Math.ceil(list.length / rows);
      const cur = k === B.shared, gh = head + rows * (chh + 4) + 4;
      if (cur) { x.fillStyle = K.grid; x.fillRect(TX0, y, TX1 - TX0, gh); x.fillStyle = K.fg; x.fillRect(TX0, y, 3, gh); }
      say(x, k + " " + WD["mp.shared"] + " · " + WD["mp.kind_" + k] + " (" + list.length + ")", TX0 + 9, y + 14, cur ? K.fg : K.muted, 12, "left", cur);
      list.forEach((si, i) => {
        const S = new Set(SG.stages[si].links), X = TX0 + 8 + (i % cols) * cw, Y = y + head + Math.floor(i / cols) * (chh + 4), me = si === k0;
        x.beginPath(); x.roundRect ? x.roundRect(X, Y, chw, chh, 3) : x.rect(X, Y, chw, chh);
        x.fillStyle = K.bg; x.fill(); x.strokeStyle = me ? K.fg : K.rule; x.lineWidth = me ? 2.2 : 1; x.stroke();
        const half = SG.n_links / 2;
        for (let j = 0; j < SG.n_links; j++) {
          const c = role(j, S), dx = X + chw * ((j % half) + 1) / (half + 1), dy = Y + chh * (Math.floor(j / half) + 1) / 3;
          x.beginPath(); x.arc(dx, dy, c ? Math.min(3, chh * 0.14) : 1.2, 0, 7); x.fillStyle = c || K.rule;
          x.globalAlpha = c === AO ? 0.6 : 1; x.fill(); x.globalAlpha = 1;
        }
      });
      groups.push({ kind: k, count: list.length, chips: list.length, current: cur });
      y += gh + 4;
    });
    window.__mpStages.drawn = { groups: groups, stage: k0, chip_dots: SG.n_links };
    // the eight links on an octagon: ours ringed, B's filled, each in its part's colour
    const ox = wide ? (TX0 + TX1) / 2 : w * 0.5, OR = wide ? Math.min(w * 0.06, (h - y) * 0.28) : Math.min(w * 0.14, (h - y) * 0.28);
    const oy = y + (h - y) * 0.46;
    for (let j = 0; j < SG.n_links; j++) {
      const a = -Math.PI / 2 + 2 * Math.PI * j / SG.n_links, X = ox + OR * Math.cos(a), Y = oy + OR * Math.sin(a);
      for (let i = j + 1; i < SG.n_links; i++) { if (!(Bs.has(i) && Bs.has(j))) continue; const b2 = -Math.PI / 2 + 2 * Math.PI * i / SG.n_links; x.strokeStyle = K.rule; x.beginPath(); x.moveTo(X, Y); x.lineTo(ox + OR * Math.cos(b2), oy + OR * Math.sin(b2)); x.stroke(); }
      const c = role(j, Bs);
      x.beginPath(); x.arc(X, Y, 8, 0, 7); x.fillStyle = Bs.has(j) ? c : K.bg; x.fill();
      x.strokeStyle = A.has(j) ? (Bs.has(j) ? K.fg : AO) : K.rule; x.lineWidth = A.has(j) ? 2.4 : 1; x.stroke();
      say(x, "n" + subs(j + 1), X + 16 * Math.cos(a), Y + 16 * Math.sin(a) + 4, K.muted, 11, "center");
    }
    say(x, "A ○ · B ●", ox + OR + 30, oy + 4, K.muted, 11.5, "left", true);
    // our space in 3D: our four links the corners of a tetrahedron; where B's links meet ours (all, a sheet, a line, a
    // point), that slice moving as fast as it does; B's body moving at its pace; the view turns a little each tick
    const X0 = wide ? w * 0.43 : 4, X1 = w - 4, Y0 = 4, Y1 = wide ? h - 4 : h * 0.45;
    frameBox(x, X0, Y0, X1, Y1, K, WD["mp.our_space"]);
    const cx = (X0 + X1) / 2, cy = Y0 + (Y1 - Y0) * 0.54, sc = Math.min(X1 - X0, Y1 - Y0) * 0.34;
    const yaw = 0.5 + (tick + st.within) * SG.turn_per_tick + st.yawStages, pitch = 0.38, P3 = (p) => proj3(p, cx, cy, sc, yaw, pitch);
    const V = SG.space, pv = V.map(P3), sh = [0, 1, 2, 3].filter((j) => Bs.has(SG.ours[j]));
    const add = (p, q, s) => [p[0] + s * q[0], p[1] + s * q[1], p[2] + s * q[2]];
    const unit = (p) => { const r = Math.hypot(p[0], p[1], p[2]); return r > 1e-12 ? [p[0] / r, p[1] / r, p[2] / r] : [0, 0, 0]; };
    const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
    const poly = (ps, fill, alpha, stroke) => {
      x.beginPath(); ps.forEach((p, i) => (i ? x.lineTo(p[0], p[1]) : x.moveTo(p[0], p[1]))); x.closePath();
      x.globalAlpha = alpha; x.fillStyle = fill; x.fill(); x.globalAlpha = 1; if (stroke) { x.strokeStyle = stroke; x.lineWidth = 1.4; x.stroke(); }
    };
    x.strokeStyle = K.rule; x.lineWidth = 1; x.beginPath();     // the unit circle about time's axis, for depth
    for (let i = 0; i <= 64; i++) { const a = 2 * Math.PI * i / 64, p = P3([Math.cos(a), Math.sin(a), 0]); i ? x.lineTo(p[0], p[1]) : x.moveTo(p[0], p[1]); }
    x.stroke();
    // the shared slice where it stands (its links' corners) ...
    if (B.shared === 4) [[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]].forEach((f) => poly(f.map((j) => pv[j]), col, 0.12));
    if (B.shared === 3) poly(sh.map((j) => pv[j]), col, 0.28, col);
    // ... and moving: from the origin as the tick begins, at its own pace along its own direction
    const go = (v) => v * hold, sd = B.slice_dir;
    if (B.shared === 3) {
      const e1 = unit([V[sh[1]][0] - V[sh[0]][0], V[sh[1]][1] - V[sh[0]][1], V[sh[1]][2] - V[sh[0]][2]]), e2 = unit(cross(sd, e1));
      const o = add([0, 0, 0], sd, go(B.slice_v));
      poly([[-1, -1], [1, -1], [1, 1], [-1, 1]].map(([a, b]) => P3(add(add(o, e1, 1.05 * a), e2, 1.05 * b))), col, 0.16, col);
    }
    if (B.shared === 2) {
      const e1 = unit([V[sh[1]][0] - V[sh[0]][0], V[sh[1]][1] - V[sh[0]][1], V[sh[1]][2] - V[sh[0]][2]]);
      const o = add([0, 0, 0], sd, go(B.slice_v)), p = P3(add(o, e1, -1.15)), q = P3(add(o, e1, 1.15));
      x.strokeStyle = col; x.lineWidth = 3; x.beginPath(); x.moveTo(p[0], p[1]); x.lineTo(q[0], q[1]); x.stroke();
    }
    if (B.shared === 1) {
      const p = P3(add([0, 0, 0], sd, go(B.slice_v)));
      x.strokeStyle = col; x.lineWidth = 1.5; x.setLineDash([3, 3]); const o3 = P3([0, 0, 0]); x.beginPath(); x.moveTo(o3[0], o3[1]); x.lineTo(p[0], p[1]); x.stroke(); x.setLineDash([]);
      x.beginPath(); x.arc(p[0], p[1], 6, 0, 7); x.fillStyle = col; x.fill();
    }
    // the tetrahedron's six edges, the shared ones bold
    for (let i = 0; i < 4; i++) for (let j = i + 1; j < 4; j++) {
      const both = sh.includes(i) && sh.includes(j);
      x.strokeStyle = both ? col : K.muted; x.globalAlpha = both ? 1 : 0.55; x.lineWidth = both ? 2.6 : 1.2;
      x.beginPath(); x.moveTo(pv[i][0], pv[i][1]); x.lineTo(pv[j][0], pv[j][1]); x.stroke(); x.globalAlpha = 1;
    }
    // B's body: its line of motion dashed, the body moving at B.v, its velocity an arrow; its size its mass beside ours
    const o3 = P3([0, 0, 0]), m0 = -frac(SG.stages[SG.by_kind[String(SG.ours.length)][0]].vv), mr = Math.sqrt(-frac(B.vv) / m0);
    if (B.v > 0) {
      const a = P3(add([0, 0, 0], B.dir, -1.05)), b = P3(add([0, 0, 0], B.dir, 1.05));
      x.strokeStyle = K.fg; x.globalAlpha = 0.5; x.setLineDash([4, 4]); x.lineWidth = 1.2; x.beginPath(); x.moveTo(a[0], a[1]); x.lineTo(b[0], b[1]); x.stroke(); x.setLineDash([]); x.globalAlpha = 1;
    }
    const b3 = add([0, 0, 0], B.dir, go(B.v)), bp = P3(b3);
    if (B.v > 0) {
      const tp = P3(add(b3, B.dir, B.v * 1.6)), an = Math.atan2(tp[1] - bp[1], tp[0] - bp[0]);
      x.strokeStyle = K.fg; x.fillStyle = K.fg; x.lineWidth = 2.2; x.beginPath(); x.moveTo(bp[0], bp[1]); x.lineTo(tp[0], tp[1]); x.stroke();
      x.beginPath(); x.moveTo(tp[0], tp[1]); x.lineTo(tp[0] - 8 * Math.cos(an - 0.45), tp[1] - 8 * Math.sin(an - 0.45)); x.lineTo(tp[0] - 8 * Math.cos(an + 0.45), tp[1] - 8 * Math.sin(an + 0.45)); x.fill();
    }
    x.beginPath(); x.arc(o3[0], o3[1], 2.5, 0, 7); x.fillStyle = K.muted; x.fill();
    x.beginPath(); x.arc(bp[0], bp[1], 7 * mr, 0, 7); x.fillStyle = K.fg; x.globalAlpha = 0.85; x.fill(); x.globalAlpha = 1;
    x.strokeStyle = BO; x.lineWidth = 2; x.stroke();
    // our four corners: shared in green, ours alone in blue
    pv.forEach((p, j) => {
      const s = sh.includes(j);
      x.beginPath(); x.arc(p[0], p[1], s ? 7 : 5, 0, 7); x.fillStyle = s ? col : K.bg; x.fill(); x.strokeStyle = s ? K.fg : AO; x.lineWidth = 1.6; x.stroke();
      say(x, "n" + subs(SG.ours[j] + 1), p[0] + (p[0] - cx) * 0.14, p[1] + (p[1] - cy) * 0.14 + 4, K.fg, 12.5, "center", true);
    });
    const slice = WD["mp.slice_" + B.shared] + (B.shared ? " · " + WD["mp.moving_at"] + " " + B.slice_v_str : "");
    say(x, B.shared + " " + WD["mp.shared"] + " · " + WD["mp.kind_" + B.shared] + (B.shared ? " · " + WD["mp.moving_at"] + " " + B.slice_v_str : ""), X0 + 8, Y0 + 32, B.shared ? col : K.muted, 12.5, "left", true);
    say(x, "B = {" + B.links.map((j) => "n" + subs(j + 1)).join(", ") + "} · v = " + B.v_str, X0 + 8, Y0 + 50, K.fg, 12, "left");
    live("mp-read-stages", "tick " + tick + " · B = {" + B.links.map((j) => "n" + (j + 1)).join(", ") + "} · " + B.shared + " shared with A: " + slice + " · v = " + B.v_str + " · overlap " + B.overlap + " · P_A T_B = (" + B.on_ours.join(", ") + ") · ⟨v, v⟩ = " + fstr(B.vv) + " · " + B.reading);
  }

  const PANEL_DRAW = { coxeter: drawCoxeter, coil: drawCoil, counted: drawCounted, wheel: drawWheel, threes: drawThrees, modulation: drawModulation, projection: drawProjection, stack: drawStack,
    screen: drawScreen, depth: drawDepth, demodulation: drawDemodulation, walk: drawWalk, stages: drawStages };
  const onScreen = new Set(Object.keys(PANEL_DRAW));
  if (typeof IntersectionObserver === "function") {     // while playing, only the panels in view are redrawn
    const io = new IntersectionObserver((es) => es.forEach((e) => { const k = e.target.id.replace("mp-c-", ""); if (e.isIntersecting) onScreen.add(k); else onScreen.delete(k); }));
    Object.keys(PANEL_DRAW).forEach((k) => io.observe(document.getElementById("mp-c-" + k)));
  }
  function drawPanels(all) { Object.keys(PANEL_DRAW).forEach((k) => { if ((all || onScreen.has(k)) && document.getElementById("mp-c-" + k).clientWidth) PANEL_DRAW[k](); }); }      // a hidden panel has no width: nothing to draw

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
  const sgc = document.getElementById("mp-c-stages");   // drag turns our space in the stages' 3D view
  let sdrag = null;
  sgc.addEventListener("pointerdown", (e) => { sdrag = e.clientX; sgc.setPointerCapture(e.pointerId); });
  sgc.addEventListener("pointermove", (e) => { if (sdrag !== null) { st.yawStages += (e.clientX - sdrag) * 0.01; sdrag = e.clientX; drawStages(); } });
  sgc.addEventListener("pointerup", () => { sdrag = null; });
  // the depth of the screen: a drag on its canvas turns the view about the depth's axis and tips it (mouse and touch)
  const dpc = document.getElementById("mp-c-depth");
  let ddrag = null;
  dpc.addEventListener("pointerdown", (e) => { ddrag = [e.clientX, e.clientY]; try { dpc.setPointerCapture(e.pointerId); } catch (err) { /* a pointer the browser does not hold */ } });
  dpc.addEventListener("pointermove", (e) => {
    if (ddrag === null) return;
    const dx = e.clientX - ddrag[0], dy = e.clientY - ddrag[1];
    if (dx) st.yawDepth += dx * 0.008;
    if (dy) st.pitchDepth = Math.max(0, Math.min(Math.PI, st.pitchDepth + dy * 0.008));
    ddrag = [e.clientX, e.clientY]; drawDepth();
  });
  dpc.addEventListener("pointerup", () => { ddrag = null; });
  dpc.addEventListener("pointercancel", () => { ddrag = null; });
  // the depth's one button: the tick seen as the sheets turning, or (off) as the lit edges passing on
  const dpb = document.getElementById("mp-b-depth");
  dpb.addEventListener("click", () => { st.depthSpin = !st.depthSpin; dpb.setAttribute("aria-pressed", String(st.depthSpin)); drawDepth(); });
  function drawAll() { drawMachine(); drawPanels(true); drawSt(); }
  // the one clock: every layer reads st.T (and st.t, its tick of the day) and st.root
  let last = 0, acc = 0;
  function frame(ts) {
    const dt = Math.min(0.1, (ts - last) / 1000 || 0); last = ts;
    if (st.run) {
      const per = 1 / +speed.value;
      if (st.closing >= 0) {                       // the day closes: the pictures hold the whole day a moment
        st.closing += dt / (4 * per);
        if (st.closing >= 1) { st.closing = -1; acc = 0; st.within = 0; st.T = (st.T + 1) % D.spacetime.ticks; if (st.T === 0) st.Y++; st.t = tickNow(); drawMachine(); }
      } else {
        acc += dt; st.within = Math.min(1, acc / per);
        if (acc > per) {
          if (st.t === DAY - 1) { st.closing = 0; st.within = 1; }
          else { acc = 0; st.within = 0; st.T = (st.T + 1) % D.spacetime.ticks; if (st.T === 0) st.Y++; st.t = tickNow(); drawMachine(); }
        }
      }
      drawRings(); drawPanels(false); drawSt();
    }
    requestAnimationFrame(frame);
  }
  const S_TICKS = D.spacetime.ticks;
  window.addEventListener("resize", drawAll);
  drawAll(); requestAnimationFrame(frame);
})();
