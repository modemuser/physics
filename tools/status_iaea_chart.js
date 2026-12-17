<script>
(function () {
  var PTS = __PTS__;
  var DEC = __DEC__;
  var AXES = __AXES__;
  var VIEW = __VIEW__;
  var WORDS = __WORDS__;
  var TIP_DEF = __TIP__;
  var cv = document.getElementById('iaeaCanvas'), tip = document.getElementById('iaeaTip');
  var ins = document.getElementById('nucInspector'), ctx = cv.getContext('2d');
  var COLS = AXES.cols, COL = {};
  COLS.forEach(function (c, k) { COL[c] = k; });
  var byKey = Object.create(null);
  PTS.forEach(function (p, i) { byKey[p[0] + ':' + p[1]] = i; });
  function key(z, n) { return byKey[z + ':' + n]; }
  var chosen = key(AXES.chosen[0], AXES.chosen[1]);
  var st = {view: AXES.default, colour: 'residual', sel: chosen === undefined ? 0 : chosen, step: 0, zoom: false};
  var ink = {};
  function readInk() {
    var cs = getComputedStyle(document.documentElement);
    Object.keys(VIEW.colours).forEach(function (k) { ink[k] = cs.getPropertyValue(VIEW.colours[k]).trim() || VIEW.fallback; });
    var fam = cs.getPropertyValue(VIEW.fontFamily).trim() || 'sans-serif';
    ink.font = VIEW.font + ' ' + fam; ink.fontAxis = VIEW.fontAxis + ' ' + fam;
  }
  function dec(i, c) { return DEC[i][COL[c]]; }
  function name(i) { var p = PTS[i]; return (AXES.symbols[p[0]] || ('Z' + p[0])) + '-' + (p[0] + p[1]); }
  function modeWord(m) {
    if (m === null || m === undefined) return WORDS.mode_none;
    return {'stable': WORDS.mode_stable, 'B-': WORDS.mode_beta, 'EC': WORDS.mode_capture, 'A': WORDS.mode_alpha}[m] || m;
  }
  function at(i) { return placeOf(zn(i)); }
  function cell() { return st.view === 'turned' ? [0.5, 2] : [1, 1]; }
  function zn(i) { return [PTS[i][0], PTS[i][1]]; }
  function modeAt(z, n, col) {
    var i = key(z, n);
    if (i !== undefined) return dec(i, col);
    return col === 'mode' ? AXES.beyond[z + ':' + n] : undefined;
  }
  function walk(i, col) {
    var p = zn(i), out = [p], seen = {};
    seen[p[0] + ':' + p[1]] = true;
    while (out.length < VIEW.maxPath) {
      var s = AXES.steps[modeAt(p[0], p[1], col)];
      if (!s) break;
      var q = [p[0] + s[0], p[1] + s[1]], k = q[0] + ':' + q[1];
      if (seen[k] || (key(q[0], q[1]) === undefined && !(col === 'mode' && k in AXES.beyond))) break;
      seen[k] = true; out.push(q); p = q;
    }
    return out;
  }
  function placeOf(p) { return st.view === 'turned' ? [(p[0] + p[1]) / 2, p[1] - p[0]] : [p[1], p[0]]; }
  function nameOf(p) { return (AXES.symbols[p[0]] || ('Z' + p[0])) + '-' + (p[0] + p[1]); }
  var extent = {};
  ['turned', 'standard'].forEach(function (v) {
    var keep = st.view; st.view = v;
    var e = {x0: Infinity, x1: -Infinity, y0: Infinity, y1: -Infinity};
    PTS.forEach(function (p, i) { var q = at(i); e.x0 = Math.min(e.x0, q[0]); e.x1 = Math.max(e.x1, q[0]); e.y0 = Math.min(e.y0, q[1]); e.y1 = Math.max(e.y1, q[1]); });
    var c = cell(); e.x0 -= c[0]; e.x1 += c[0]; e.y0 -= c[1]; e.y1 += c[1];
    extent[v] = e; st.view = keep;
  });
  function box() {
    var e = extent[st.view];
    if (!st.zoom) return e;
    var q = at(st.sel), s = VIEW.zoomSpan[st.view];
    return {x0: q[0] - s[0] / 2, x1: q[0] + s[0] / 2, y0: q[1] - s[1] / 2, y1: q[1] + s[1] / 2};
  }
  var g = null, placed = [];
  function layout() {
    var W = cv.parentElement.clientWidth, small = W < VIEW.small;
    var H = Math.max(VIEW.minH, Math.min(VIEW.maxH, Math.round(W * (small ? VIEW.aspectSmall : VIEW.aspect))));
    var dpr = window.devicePixelRatio || 1;
    cv.style.width = W + 'px'; cv.style.height = H + 'px';
    cv.width = Math.round(W * dpr); cv.height = Math.round(H * dpr);
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    var pad = small ? VIEW.padSmall : VIEW.pad, b = box();
    var pw = W - pad.L - pad.R, ph = H - pad.T - pad.B;
    g = {W: W, H: H, pad: pad, pw: pw, ph: ph, b: b, small: small,
         X: function (x) { return pad.L + (x - b.x0) / (b.x1 - b.x0) * pw; },
         Y: function (y) { return pad.T + (b.y1 - y) / (b.y1 - b.y0) * ph; }};
  }
  function label(text, x, y, opt) {
    opt = opt || {};
    ctx.font = opt.font || ink.font;
    var w = ctx.measureText(text).width, h = VIEW.fontPx, rot = !!opt.rotate;
    var bw = rot ? h : w, bh = rot ? w : h;
    var bx = opt.align === 'right' ? x - bw : opt.align === 'left' ? x : x - bw / 2;
    var by = opt.valign === 'top' ? y : opt.valign === 'bottom' ? y - bh : y - bh / 2;
    if (bx < 0 || by < 0 || bx + bw > g.W || by + bh > g.H) return false;
    for (var k = 0; k < placed.length; k++) {
      var o = placed[k];
      if (bx < o[1] + o[3] + VIEW.labelGap && o[1] < bx + bw + VIEW.labelGap && by < o[2] + o[4] + VIEW.labelGap && o[2] < by + bh + VIEW.labelGap) return false;
    }
    placed.push([text, Math.floor(bx), Math.floor(by), Math.ceil(bw), Math.ceil(bh)]);
    ctx.save();
    ctx.fillStyle = opt.colour || ink.muted;
    ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
    ctx.translate(bx + bw / 2, by + bh / 2);
    if (rot) ctx.rotate(-Math.PI / 2);
    ctx.fillText(text, 0, 0);
    ctx.restore();
    return true;
  }
  function fillFor(i) {
    var p = PTS[i];
    if (st.colour === 'residual') {
      var t = Math.max(-1, Math.min(1, p[4] / VIEW.residualEnd));
      return [t < 0 ? ink.neg : ink.pos, VIEW.alphaFloor + (1 - VIEW.alphaFloor) * Math.abs(t)];
    }
    if (st.colour === 'package' || st.colour === 'iaea') {
      var m = dec(i, st.colour === 'package' ? 'mode' : 'obs_mode');
      return [ink[m] || (m ? ink.other : ink.none), VIEW.modeAlpha];
    }
    var tp = dec(i, 't_pred'), to = dec(i, 't_obs');
    if (tp === null || to === null) return [ink.none, VIEW.modeAlpha];
    var d = Math.max(-1, Math.min(1, Math.log(tp / to) / Math.LN10 / VIEW.decadesEnd));
    return [d < 0 ? ink.neg : ink.pos, VIEW.alphaFloor + (1 - VIEW.alphaFloor) * Math.abs(d)];
  }
  function niceStep(span, target) {
    var raw = span / Math.max(2, target);
    for (var k = 0; k < VIEW.niceSteps.length; k++) if (VIEW.niceSteps[k] >= raw) return VIEW.niceSteps[k];
    return VIEW.niceSteps[VIEW.niceSteps.length - 1];
  }
  function arrow(a, b, colour, width, dashed) {
    var qa = placeOf(a), qb = placeOf(b), x0 = g.X(qa[0]), y0 = g.Y(qa[1]), x1 = g.X(qb[0]), y1 = g.Y(qb[1]);
    var ang = Math.atan2(y1 - y0, x1 - x0), len = Math.hypot(x1 - x0, y1 - y0), head = Math.min(VIEW.arrow, len / 2);
    ctx.save();
    ctx.strokeStyle = colour; ctx.fillStyle = colour; ctx.lineWidth = width;
    if (dashed) ctx.setLineDash(VIEW.dash);
    ctx.beginPath(); ctx.moveTo(x0, y0); ctx.lineTo(x1 - head * Math.cos(ang), y1 - head * Math.sin(ang)); ctx.stroke();
    ctx.setLineDash([]);
    ctx.beginPath(); ctx.moveTo(x1, y1);
    ctx.lineTo(x1 - head * Math.cos(ang - VIEW.headAngle), y1 - head * Math.sin(ang - VIEW.headAngle));
    ctx.lineTo(x1 - head * Math.cos(ang + VIEW.headAngle), y1 - head * Math.sin(ang + VIEW.headAngle));
    ctx.closePath(); ctx.fill();
    ctx.restore();
  }
  function draw() {
    readInk(); layout(); placed = [];
    var b = g.b, pad = g.pad, c = cell();
    ctx.clearRect(0, 0, g.W, g.H);
    ctx.save();
    ctx.beginPath(); ctx.rect(pad.L, pad.T, g.pw, g.ph); ctx.clip();
    var cw = Math.abs(g.X(c[0]) - g.X(0)), ch = Math.abs(g.Y(c[1]) - g.Y(0));
    PTS.forEach(function (p, i) {
      var q = at(i), f = fillFor(i);
      ctx.globalAlpha = f[1]; ctx.fillStyle = f[0];
      ctx.fillRect(g.X(q[0]) - cw / 2, g.Y(q[1]) - ch / 2, Math.max(1, cw - VIEW.cellGap), Math.max(1, ch - VIEW.cellGap));
    });
    ctx.globalAlpha = VIEW.closureAlpha; ctx.strokeStyle = ink.text; ctx.lineWidth = 1;
    AXES.closures.forEach(function (k) {
      [0, 1].forEach(function (side) {
        var first = null, last = null;
        PTS.forEach(function (p, i) { if (p[side] === k) { if (first === null) first = i; last = i; } });
        if (first === null) return;
        var a = at(first), z = at(last);
        ctx.beginPath(); ctx.moveTo(g.X(a[0]), g.Y(a[1])); ctx.lineTo(g.X(z[0]), g.Y(z[1])); ctx.stroke();
      });
    });
    ctx.globalAlpha = 1;
    if (st.view === 'turned') {
      ctx.strokeStyle = ink.frame; ctx.beginPath(); ctx.moveTo(pad.L, g.Y(0)); ctx.lineTo(pad.L + g.pw, g.Y(0)); ctx.stroke();
    }
    var obs = walk(st.sel, 'obs_mode'), pkg = walk(st.sel, 'mode');
    for (var k = 0; k + 1 < obs.length; k++) arrow(obs[k], obs[k + 1], ink.obsPath, VIEW.line, true);
    for (k = 0; k + 1 < pkg.length; k++) arrow(pkg[k], pkg[k + 1], ink.path, k === st.step ? VIEW.lineBold : VIEW.line, false);
    var cur = pkg[Math.min(st.step, pkg.length - 1)], qc = placeOf(cur);
    ctx.strokeStyle = ink.path; ctx.lineWidth = VIEW.line;
    ctx.beginPath(); ctx.arc(g.X(qc[0]), g.Y(qc[1]), VIEW.ring, 0, 2 * Math.PI); ctx.stroke();
    ctx.restore();
    ctx.strokeStyle = ink.frame; ctx.lineWidth = 1; ctx.strokeRect(pad.L, pad.T, g.pw, g.ph);
    var ax = AXES[st.view];
    label(ax.x, pad.L + g.pw / 2, g.H - VIEW.titleInset, {font: ink.fontAxis, colour: ink.text, valign: 'bottom'});
    label(ax.y, VIEW.titleInset, pad.T + g.ph / 2, {font: ink.fontAxis, colour: ink.text, rotate: true, align: 'left'});
    label(name(st.sel), g.X(at(st.sel)[0]) + VIEW.ring + VIEW.labelGap, g.Y(at(st.sel)[1]), {colour: ink.text, align: 'left'});
    var sx = niceStep(b.x1 - b.x0, Math.floor(g.pw / VIEW.tickPx)), sy = niceStep(b.y1 - b.y0, Math.floor(g.ph / VIEW.tickPx));
    ctx.strokeStyle = ink.frame;
    for (var x = Math.ceil(b.x0 / sx) * sx; x <= b.x1; x += sx) {
      ctx.beginPath(); ctx.moveTo(g.X(x), pad.T + g.ph); ctx.lineTo(g.X(x), pad.T + g.ph + VIEW.tick); ctx.stroke();
      label(String(x), g.X(x), pad.T + g.ph + VIEW.tick + 1, {valign: 'top'});
    }
    for (var y = Math.ceil(b.y0 / sy) * sy; y <= b.y1; y += sy) {
      ctx.beginPath(); ctx.moveTo(pad.L - VIEW.tick, g.Y(y)); ctx.lineTo(pad.L, g.Y(y)); ctx.stroke();
      label(String(y).replace('-', '−'), pad.L - VIEW.tick - 1, g.Y(y), {align: 'right'});
    }
    cv.dataset.labels = JSON.stringify(placed);
  }
  function fmtQ(v) { return v === null || v === undefined ? '–' : v.toFixed(2).replace('-', '−'); }
  function fmtT(v) { return v === null || v === undefined ? '–' : v.toExponential(1).replace('e+', 'e') + ' s'; }
  function chips(path, col, current) {
    return path.map(function (p, k) {
      var m = modeAt(p[0], p[1], col), more = k + 1 < path.length, i = key(p[0], p[1]);
      return '<button type="button" class="nuc-chip' + (k === current ? ' cur' : '') + '" data-i="' + (i === undefined ? '' : i) +
        '" data-k="' + k + '">' + nameOf(p) + '</button>' +
        (more ? '<span class="nuc-arrow">→<sub>' + modeWord(m) + '</sub></span>' : ' <span class="nuc-end">(' + modeWord(m) + ')</span>');
    }).join('');
  }
  function inspect() {
    var i = st.sel, p = PTS[i], z = p[0], n = p[1], A = z + n, pkg = walk(i, 'mode'), obs = walk(i, 'obs_mode');
    var rows = [[WORDS.mode_word, modeWord(dec(i, 'mode')), modeWord(dec(i, 'obs_mode'))],
                ['Q(' + WORDS.mode_beta + ') MeV', fmtQ(dec(i, 'q_B-')), fmtQ(dec(i, 'qo_B-'))],
                ['Q(' + WORDS.mode_capture + ') MeV', fmtQ(dec(i, 'q_EC')), fmtQ(dec(i, 'qo_EC'))],
                ['Q(' + WORDS.mode_alpha + ') MeV', fmtQ(dec(i, 'q_A')), fmtQ(dec(i, 'qo_A'))],
                [WORDS.half_life, dec(i, 'mode') === 'stable' ? WORDS.mode_stable : fmtT(dec(i, 't_pred')),
                 dec(i, 'obs_mode') === 'stable' ? WORDS.mode_stable : fmtT(dec(i, 't_obs'))]];
    ins.innerHTML = '<h3 class="nuc-name">' + name(i) + ' <span class="nuc-sub">Z ' + z + ' · N ' + n + ' · A/2 ' + (A / 2) +
      ' · N − Z ' + (n - z) + '</span></h3>' +
      '<table class="data nuc-table"><thead><tr><th></th><th class="num">' + WORDS.package + '</th><th class="num">' + WORDS.measured +
      '</th></tr></thead><tbody>' + rows.map(function (r) {
        return '<tr><td>' + r[0] + '</td><td class="num">' + r[1] + '</td><td class="num">' + r[2] + '</td></tr>';
      }).join('') + '</tbody></table>' +
      '<p class="nuc-path"><strong>' + WORDS.path_package + ':</strong> ' + chips(pkg, 'mode', st.step) + '</p>' +
      '<p class="nuc-path nuc-obs"><strong>' + WORDS.path_iaea + ':</strong> ' + chips(obs, 'obs_mode', -1) + '</p>';
    ins.querySelectorAll('.nuc-chip').forEach(function (btn) {
      btn.addEventListener('click', function () {
        if (btn.parentNode.classList.contains('nuc-obs')) { if (btn.dataset.i !== '') select(Number(btn.dataset.i)); return; }
        st.step = Number(btn.dataset.k); draw(); inspect();
      });
    });
  }
  function select(i) { st.sel = i; st.step = 0; draw(); inspect(); }
  function pick(ev) {
    var r = cv.getBoundingClientRect(), px = ev.clientX - r.left, py = ev.clientY - r.top, b = g.b, best = -1, bd = Infinity;
    var x = b.x0 + (px - g.pad.L) / g.pw * (b.x1 - b.x0), y = b.y1 - (py - g.pad.T) / g.ph * (b.y1 - b.y0), c = cell();
    PTS.forEach(function (p, i) {
      var q = at(i), d = Math.hypot((q[0] - x) / c[0], (q[1] - y) / c[1]);
      if (d < bd) { bd = d; best = i; }
    });
    return bd <= VIEW.pick ? best : -1;
  }
  cv.addEventListener('click', function (ev) { var i = pick(ev); if (i >= 0) select(i); });
  cv.addEventListener('mousemove', function (ev) {
    var i = pick(ev);
    if (i < 0) { tip.textContent = TIP_DEF; return; }
    var p = PTS[i];
    tip.textContent = name(i) + ' · Z ' + p[0] + ' · N ' + p[1] + ' · B: ' + WORDS.measured + ' ' + p[2].toFixed(3) + ' MeV, ' +
      WORDS.package + ' ' + p[3].toFixed(3) + ' MeV · ' + WORDS.mode_word + ': ' + WORDS.package + ' ' + modeWord(dec(i, 'mode')) +
      ', ' + WORDS.measured + ' ' + modeWord(dec(i, 'obs_mode'));
  });
  function toggles(id, options, keyName) {
    var el = document.getElementById(id);
    el.innerHTML = options.map(function (o) {
      return '<button type="button" data-v="' + o[0] + '" aria-pressed="' + (st[keyName] === o[0]) + '">' + o[1] + '</button>';
    }).join('');
    el.querySelectorAll('button').forEach(function (btn) {
      btn.addEventListener('click', function () {
        st[keyName] = btn.dataset.v;
        el.querySelectorAll('button').forEach(function (o) { o.setAttribute('aria-pressed', String(o === btn)); });
        draw();
      });
    });
  }
  toggles('nucView', [['turned', AXES.turned.label], ['standard', AXES.standard.label]], 'view');
  toggles('nucColour', [['residual', WORDS.colour_residual], ['package', WORDS.colour_package], ['iaea', WORDS.colour_iaea],
                        ['miss', WORDS.colour_miss]], 'colour');
  var zoomBtn = document.getElementById('nucZoom');
  zoomBtn.textContent = WORDS.zoom;
  zoomBtn.addEventListener('click', function () { st.zoom = !st.zoom; zoomBtn.setAttribute('aria-pressed', String(st.zoom)); draw(); });
  document.getElementById('nucBack').textContent = WORDS.step_back;
  document.getElementById('nucOn').textContent = WORDS.step_on;
  document.getElementById('nucBack').addEventListener('click', function () { st.step = Math.max(0, st.step - 1); draw(); inspect(); });
  document.getElementById('nucOn').addEventListener('click', function () {
    st.step = Math.min(walk(st.sel, 'mode').length - 1, st.step + 1); draw(); inspect();
  });
  var find = document.getElementById('nucFind');
  find.setAttribute('placeholder', WORDS.find);
  find.setAttribute('aria-label', WORDS.find);
  find.addEventListener('change', function () {
    var t = find.value.trim().toLowerCase().replace(/\s+/g, ''), m = t.match(/^(\d+),(\d+)$/), hit;
    if (m) hit = key(Number(m[1]), Number(m[2]));
    else PTS.forEach(function (p, i) { if (name(i).toLowerCase() === t || name(i).toLowerCase().replace('-', '') === t) hit = i; });
    if (hit !== undefined) select(hit);
  });
  window.addEventListener('resize', draw);
  new MutationObserver(draw).observe(document.documentElement, {attributes: true, attributeFilter: ['data-theme', 'class']});
  draw(); inspect();
})();
</script>
