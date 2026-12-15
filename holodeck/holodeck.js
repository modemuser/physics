/* Holodeck viewer: walkable big sheet + 5 live views. Zero physics in JS; draws only precomputed data/*.json. */
(function () {
  "use strict";

  var sheetData = null;
  var viewCache = {};
  var activeTimer = null;
  var activeRaf = null;
  var miniTimer = null;
  var currentAddr = null;
  var isPaused = false;

  var gridSection = document.getElementById("hd-grid-view");
  var cellSection = document.getElementById("hd-cell-view");
  var crumbEl = document.getElementById("hd-crumb");
  var edgePrevEl = document.getElementById("hd-edge-prev");
  var edgeNextEl = document.getElementById("hd-edge-next");
  var railEl = document.getElementById("hd-depth-rail");
  var stageEl = document.getElementById("hd-stage");
  var subjPrevBtn = document.getElementById("hd-subj-prev");
  var subjNextBtn = document.getElementById("hd-subj-next");

  function stopAnimations() {
    if (activeTimer !== null) {
      clearInterval(activeTimer);
      activeTimer = null;
    }
    if (activeRaf !== null) {
      cancelAnimationFrame(activeRaf);
      activeRaf = null;
    }
  }

  function themeColors() {
    var cs = getComputedStyle(document.documentElement);
    function val(name, fallback) {
      var v = cs.getPropertyValue(name);
      return v ? v.trim() : fallback;
    }
    return {
      bg: val("--bg", "#fdfcfa"),
      fg: val("--fg", "#18181b"),
      muted: val("--muted", "#5c5e66"),
      line: val("--line", "#e4e2dc"),
      panel: val("--panel", "#f7f5f0"),
      acc: val("--acc", "#1e4b82"),
      ok: val("--ok", "#166534"),
      warn: val("--warn", "#9a3412"),
      put: val("--put", "#6b21a8"),
      fontUi: val("--font-ui", "sans-serif"),
      fontMono: val("--font-mono", "monospace"),
    };
  }

  function prepCanvas(canvas, logicalW, logicalH, mobileH) {
    var dpr = Math.min(window.devicePixelRatio || 1, 2);
    var wrapW = canvas.parentElement ? canvas.parentElement.clientWidth : logicalW;
    var targetW = Math.max(260, Math.min(logicalW, wrapW || logicalW));
    var targetH = (mobileH && targetW < 560) ? mobileH : Math.round(targetW * (logicalH / logicalW));
    canvas.style.width = targetW + "px";
    canvas.style.height = targetH + "px";
    canvas.width = Math.round(targetW * dpr);
    canvas.height = Math.round(targetH * dpr);
    var ctx = canvas.getContext("2d");
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    return { ctx: ctx, w: targetW, h: targetH, colors: themeColors() };
  }

  function loadJson(url) {
    if (viewCache[url]) return Promise.resolve(viewCache[url]);
    return fetch(url)
      .then(function (r) {
        if (!r.ok) throw new Error("Failed to load " + url + " (" + r.status + ")");
        return r.json();
      })
      .then(function (data) {
        viewCache[url] = data;
        return data;
      });
  }

  function escapeHtml(s) {
    return String(s)
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;");
  }

  function formulaSummaryHtml(cell) {
    var parts = [];
    if (cell.math_html) parts.push(cell.math_html);
    if (cell.const_html) parts.push("<span class='hd-consts'>" + cell.const_html + "</span>");
    return parts.join(" · ");
  }

  function sourceLinkHtml(cell) {
    if (!cell.source) return "";
    var tag = cell.tag ? escapeHtml(cell.tag) : escapeHtml(cell.source);
    var badge = cell.claim_id
      ? "<a href='../claims/" + encodeURIComponent(cell.claim_id) + ".html'><strong>" + tag + "</strong></a>"
      : "<strong>" + tag + "</strong>";
    return "Source: " + badge + " (<code>" + escapeHtml(cell.source) + "</code>)";
  }

  // ---- Grid column filters & animated mini-preview ----
  function initGridToolbar() {
    var btns = document.querySelectorAll(".hd-filters .hd-btn");
    var coreSet = { holon: 1, holons: 1, waves: 1, projection: 1, E10: 1, E11: 1, screen: 1, lens: 1, einstein: 1, newton: 1, quantum: 1, statistical: 1 };
    var viewCols = { holon: 1, waves: 1, projection: 1, screen: 1, lens: 1 };

    function applyFilter(mode) {
      btns.forEach(function (b) {
        b.classList.toggle("is-active", b.getAttribute("data-filter") === mode);
      });
      document.querySelectorAll("[data-col]").forEach(function (el) {
        var c = el.getAttribute("data-col");
        var show = mode === "all" || (mode === "core" && coreSet[c]) || (mode === "views" && viewCols[c]);
        el.classList.toggle("hd-is-hidden", !show);
      });
      document.querySelectorAll("[data-colgrp]").forEach(function (th) {
        var grp = th.getAttribute("data-colgrp");
        if (mode === "all") {
          th.classList.remove("hd-is-hidden");
        } else if (mode === "core") {
          var ok = grp === "E8" || grp === "E9" || grp === "E10" || grp === "E11" || grp === "E12" || grp === "Views";
          th.classList.toggle("hd-is-hidden", !ok);
        } else {
          var okv = grp === "E8" || grp === "E9" || grp === "E12";
          th.classList.toggle("hd-is-hidden", !okv);
        }
      });
    }

    btns.forEach(function (b) {
      b.addEventListener("click", function () {
        applyFilter(b.getAttribute("data-filter"));
      });
    });
  }

  function startMiniPreview() {
    var cv = document.getElementById("hd-mini-canvas");
    if (!cv) return;
    loadJson("data/time__holon.json")
      .then(function (data) {
        var tickIdx = 0;
        var curRoot = data.featured[0].index;

        function draw() {
          var c = themeColors();
          var ctx = cv.getContext("2d");
          var w = cv.width;
          var h = cv.height;
          ctx.clearRect(0, 0, w, h);
          ctx.fillStyle = c.bg;
          ctx.fillRect(0, 0, w, h);

          var cx = w * 0.5;
          var cy = h * 0.52;
          var scale = Math.min(w, h) * 0.088;

          ctx.strokeStyle = c.line;
          ctx.lineWidth = 1;
          data.radii.forEach(function (rad) {
            ctx.beginPath();
            ctx.arc(cx, cy, rad * scale, 0, Math.PI * 2);
            ctx.stroke();
          });

          data.roots.forEach(function (rt) {
            var px = cx + rt.x * scale;
            var py = cy - rt.y * scale;
            ctx.fillStyle = rt.index === curRoot ? c.warn : c.muted;
            ctx.beginPath();
            ctx.arc(px, py, rt.index === curRoot ? 4.5 : 2.1, 0, Math.PI * 2);
            ctx.fill();
          });

          var active = data.roots[curRoot];
          ctx.fillStyle = c.fg;
          ctx.font = "600 13px " + c.fontUi;
          ctx.fillText("tick " + (tickIdx + 1) + " / " + data.day + " · " + active.name + " (bit " + active.bits[tickIdx] + ")", 10, 18);
        }

        draw();
        if (miniTimer !== null) clearInterval(miniTimer);
        miniTimer = setInterval(function () {
          if (!gridSection.hidden) {
            curRoot = data.roots[curRoot].next;
            tickIdx = (tickIdx + 1) % data.day;
            draw();
          }
        }, 260);
      })
      .catch(function () {});
  }

  // ---- View 1: #time/holon (Tick at E8) ----
  function renderViewTimeHolon(cell, data) {
    var selIdx = data.featured[0].index;
    var step = 0;
    isPaused = false;

    var optionsHtml = data.featured
      .map(function (f) {
        return "<option value='" + f.index + "'>" + escapeHtml(f.label) + "</option>";
      })
      .join("");

    stageEl.innerHTML =
      "<div class='hd-stage-header'>" +
      "<h2>The tick at E<sub>8</sub>: 240 roots on eight rings of thirty</h2>" +
      "<p class='hd-stage-sub'>Each step turns the whole holon by one reflection cycle W (order " + data.tick_order + "). Watch the chosen chronon trace its day of thirty ticks.</p>" +
      "<div class='hd-stage-meta'><span>" + formulaSummaryHtml(cell) + "</span><span>" + sourceLinkHtml(cell) + "</span></div>" +
      "</div>" +
      "<div class='hd-controls'>" +
      "<button type='button' id='hd-play-btn' class='hd-btn'>Pause</button>" +
      "<button type='button' id='hd-step-btn' class='hd-btn'>Step +1 tick</button>" +
      "<label>Root: <select id='hd-root-sel'>" + optionsHtml + "</select></label>" +
      "</div>" +
      "<div class='hd-canvas-wrap'><canvas id='hd-holon-cv' class='hd-canvas' width='860' height='520'></canvas></div>" +
      "<div class='hd-readout' id='hd-holon-readout'></div>";

    var cv = document.getElementById("hd-holon-cv");
    var playBtn = document.getElementById("hd-play-btn");
    var stepBtn = document.getElementById("hd-step-btn");
    var rootSel = document.getElementById("hd-root-sel");
    var readout = document.getElementById("hd-holon-readout");

    function orbitChain(startIdx) {
      var chain = [startIdx];
      var cur = startIdx;
      for (var t = 1; t < data.day; t++) {
        cur = data.roots[cur].next;
        chain.push(cur);
      }
      return chain;
    }

    var chain = orbitChain(selIdx);

    function draw() {
      var info = prepCanvas(cv, 860, 520);
      var ctx = info.ctx;
      var w = info.w;
      var h = info.h;
      var c = info.colors;

      ctx.clearRect(0, 0, w, h);
      ctx.fillStyle = c.bg;
      ctx.fillRect(0, 0, w, h);

      var stripH = 88;
      var cx = w * 0.5;
      var cy = (h - stripH) * 0.52;
      var maxR = Math.max.apply(null, data.radii);
      var scale = (Math.min(w * 0.44, (h - stripH) * 0.44)) / maxR;

      // 8 Coxeter rings
      ctx.strokeStyle = c.line;
      ctx.lineWidth = 1;
      data.radii.forEach(function (rad) {
        ctx.beginPath();
        ctx.arc(cx, cy, rad * scale, 0, Math.PI * 2);
        ctx.stroke();
      });

      // Trail of selected root's orbit up to current step
      ctx.strokeStyle = c.acc;
      ctx.lineWidth = 1.6;
      ctx.beginPath();
      for (var i = 0; i <= step; i++) {
        var rPt = data.roots[chain[i]];
        var rx = cx + rPt.x * scale;
        var ry = cy - rPt.y * scale;
        if (i === 0) ctx.moveTo(rx, ry);
        else ctx.lineTo(rx, ry);
      }
      ctx.stroke();

      // 240 roots
      var curRootIdx = chain[step];
      var orbitSet = {};
      chain.forEach(function (idx) {
        orbitSet[idx] = 1;
      });
      data.roots.forEach(function (rt) {
        var px = cx + rt.x * scale;
        var py = cy - rt.y * scale;
        var isCur = rt.index === curRootIdx;
        var inOrb = Boolean(orbitSet[rt.index]);
        ctx.fillStyle = isCur ? c.warn : inOrb ? c.acc : c.muted;
        ctx.globalAlpha = isCur ? 1.0 : inOrb ? 0.85 : 0.35;
        ctx.beginPath();
        ctx.arc(px, py, isCur ? 6.5 : inOrb ? 3.5 : 2.3, 0, Math.PI * 2);
        ctx.fill();
      });
      ctx.globalAlpha = 1.0;

      // Header text inside canvas (>= 13px)
      var baseRoot = data.roots[chain[0]];
      var curRoot = data.roots[curRootIdx];
      ctx.fillStyle = c.fg;
      ctx.font = "600 14px " + c.fontUi;
      ctx.fillText("Tick t = " + step + " / 29 · W^" + step + " (" + baseRoot.name + ") · ring " + (curRoot.ring + 1) + "/8", 14, 24);

      // 30-tick bit strip at bottom
      var padX = 16;
      var cellW = (w - 2 * padX) / 30;
      var stripY = h - 62;
      ctx.fillStyle = c.muted;
      ctx.font = "13px " + c.fontUi;
      ctx.fillText("30 ticks of a day (g_t ∈ {−1, 0, +1}):", padX, stripY - 10);

      for (var t = 0; t < 30; t++) {
        var g = baseRoot.bits[t];
        var x0 = padX + t * cellW + 1;
        var bw = Math.max(4, cellW - 2);
        var isNow = t === step;
        ctx.fillStyle = g > 0 ? c.acc : g < 0 ? c.warn : c.panel;
        ctx.fillRect(x0, stripY, bw, 28);
        ctx.strokeStyle = isNow ? c.fg : c.line;
        ctx.lineWidth = isNow ? 2 : 1;
        ctx.strokeRect(x0, stripY, bw, 28);
        if (bw >= 14) {
          ctx.fillStyle = g === 0 ? c.muted : c.bg;
          ctx.font = "600 13px " + c.fontMono;
          ctx.fillText(g > 0 ? "+" : g < 0 ? "−" : "0", x0 + bw * 0.25, stripY + 19);
        }
      }

      readout.innerHTML =
        "<div class='hd-kv'><span>Kind &amp; charges</span><strong>" + escapeHtml(baseRoot.name) + " · Q=" + escapeHtml(baseRoot.charge) + " · Y=" + escapeHtml(baseRoot.Y) + "</strong></div>" +
        "<div class='hd-kv'><span>Day counts (E, Q)</span><strong>E = " + baseRoot.E + ", Q = " + baseRoot.Q + " (B = 30)</strong></div>" +
        "<div class='hd-kv'><span>Day sum f = ⟨α, b⟩</span><strong>" + baseRoot.f + "</strong></div>" +
        "<div class='hd-kv'><span>Current bit g_" + step + "</span><strong>" + baseRoot.bits[step] + "</strong></div>";
    }

    cv.addEventListener("click", function (ev) {
      var rect = cv.getBoundingClientRect();
      var mx = ev.clientX - rect.left;
      var my = ev.clientY - rect.top;
      var w = rect.width;
      var h = rect.height;
      var stripH = 88;
      var cx = w * 0.5;
      var cy = (h - stripH) * 0.52;
      var maxR = Math.max.apply(null, data.radii);
      var scale = (Math.min(w * 0.44, (h - stripH) * 0.44)) / maxR;
      var best = -1;
      var bestD = 18 * 18;
      data.roots.forEach(function (rt) {
        var dx = cx + rt.x * scale - mx;
        var dy = cy - rt.y * scale - my;
        var d2 = dx * dx + dy * dy;
        if (d2 < bestD) {
          bestD = d2;
          best = rt.index;
        }
      });
      if (best >= 0) {
        selIdx = best;
        chain = orbitChain(selIdx);
        step = 0;
        draw();
      }
    });

    rootSel.addEventListener("change", function () {
      selIdx = parseInt(rootSel.value, 10);
      chain = orbitChain(selIdx);
      step = 0;
      draw();
    });

    playBtn.addEventListener("click", function () {
      isPaused = !isPaused;
      playBtn.textContent = isPaused ? "Play" : "Pause";
    });

    stepBtn.addEventListener("click", function () {
      isPaused = true;
      playBtn.textContent = "Play";
      step = (step + 1) % data.day;
      draw();
    });

    draw();
    activeTimer = setInterval(function () {
      if (!isPaused) {
        step = (step + 1) % data.day;
        draw();
      }
    }, 280);
  }

  // ---- View 2: #time/waves (Modulation at E9) ----
  function renderViewTimeWaves(cell, data) {
    var rootIdx = 0;
    var tickPos = 0;
    isPaused = false;

    var opts = data.roots
      .map(function (r, idx) {
        return "<option value='" + idx + "'>" + escapeHtml(r.description) + "</option>";
      })
      .join("");

    stageEl.innerHTML =
      "<div class='hd-stage-header'>" +
      "<h2>The modulation at E<sub>9</sub>: steady part and three carriers</h2>" +
      "<p class='hd-stage-sub'>Every root's thirty bits split orthogonally into the steady part (period 1) and the clocks of period 2, 3, and 5 — and sum back to g<sub>t</sub> with zero remainder.</p>" +
      "<div class='hd-stage-meta'><span>" + formulaSummaryHtml(cell) + "</span><span>" + sourceLinkHtml(cell) + "</span></div>" +
      "</div>" +
      "<div class='hd-controls'>" +
      "<button type='button' id='hd-play-btn' class='hd-btn'>Pause</button>" +
      "<label>Chronon: <select id='hd-wave-sel'>" + opts + "</select></label>" +
      "</div>" +
      "<div class='hd-canvas-wrap'><canvas id='hd-waves-cv' class='hd-canvas' width='860' height='540'></canvas></div>" +
      "<div class='hd-readout' id='hd-waves-readout'></div>";

    var cv = document.getElementById("hd-waves-cv");
    var playBtn = document.getElementById("hd-play-btn");
    var sel = document.getElementById("hd-wave-sel");
    var readout = document.getElementById("hd-waves-readout");

    function draw() {
      var info = prepCanvas(cv, 860, 540, 460);
      var ctx = info.ctx;
      var w = info.w;
      var h = info.h;
      var c = info.colors;
      var item = data.roots[rootIdx];

      ctx.clearRect(0, 0, w, h);
      ctx.fillStyle = c.bg;
      ctx.fillRect(0, 0, w, h);

      var labels = [
        { key: "bits", name: "Bits g_t (sum of 4)", color: c.fg },
        { key: "1", name: "Steady (d = 1, b_1=" + item.brightness["1"].num + "/" + item.brightness["1"].den + ")", color: c.acc },
        { key: "2", name: "Clock 2 (d = 2, b_2=" + item.brightness["2"].num + "/" + item.brightness["2"].den + ")", color: c.ok },
        { key: "3", name: "Clock 3 (d = 3, b_3=" + item.brightness["3"].num + "/" + item.brightness["3"].den + ")", color: c.warn },
        { key: "5", name: "Clock 5 (d = 5, b_5=" + item.brightness["5"].num + "/" + item.brightness["5"].den + ")", color: c.put },
      ];

      var leftPad = 14;
      var rightPad = 14;
      var plotX = leftPad;
      var plotW = w - leftPad - rightPad;
      var rowH = (h - 24) / labels.length;

      // Active tick vertical cursor
      var cursorX = plotX + (tickPos + 0.5) * (plotW / 30);
      ctx.fillStyle = c.panel;
      ctx.fillRect(cursorX - plotW / 60, 8, plotW / 30, h - 16);

      labels.forEach(function (row, idx) {
        var yTop = 12 + idx * rowH;
        var yMid = yTop + rowH * 0.64;
        var amp = rowH * 0.21;

        ctx.fillStyle = row.color;
        ctx.font = "600 13px " + c.fontUi;
        ctx.fillText(row.name, plotX, yTop + 15);

        ctx.strokeStyle = c.line;
        ctx.lineWidth = 1;
        ctx.beginPath();
        ctx.moveTo(plotX, yMid);
        ctx.lineTo(plotX + plotW, yMid);
        ctx.stroke();

        var arr = row.key === "bits" ? item.bits : item.carriers[row.key];
        var maxAbs = 1;
        arr.forEach(function (v) { if (Math.abs(v) > maxAbs) maxAbs = Math.abs(v); });
        if (row.key === "bits") {
          for (var t = 0; t < 30; t++) {
            var bx = plotX + t * (plotW / 30) + 2;
            var bw = Math.max(3, plotW / 30 - 4);
            var val = arr[t];
            var bh = (Math.abs(val) / maxAbs) * amp;
            ctx.fillStyle = t === tickPos ? c.warn : val >= 0 ? c.acc : c.warn;
            if (val === 0) {
              ctx.fillStyle = c.muted;
              ctx.fillRect(bx, yMid - 1, bw, 2);
            } else if (val > 0) {
              ctx.fillRect(bx, yMid - bh, bw, bh);
            } else {
              ctx.fillRect(bx, yMid, bw, bh);
            }
          }
        } else {
          ctx.strokeStyle = row.color;
          ctx.lineWidth = 2;
          ctx.beginPath();
          for (var t2 = 0; t2 < 30; t2++) {
            var px = plotX + (t2 + 0.5) * (plotW / 30);
            var py = yMid - arr[t2] * amp;
            if (t2 === 0) ctx.moveTo(px, py);
            else ctx.lineTo(px, py);
          }
          ctx.stroke();

          var cxNow = plotX + (tickPos + 0.5) * (plotW / 30);
          var cyNow = yMid - arr[tickPos] * amp;
          ctx.fillStyle = row.color;
          ctx.beginPath();
          ctx.arc(cxNow, cyNow, 4.5, 0, Math.PI * 2);
          ctx.fill();
        }
      });

      readout.innerHTML =
        "<div class='hd-kv'><span>Chronon</span><strong>" + escapeHtml(item.name) + " (Y=" + escapeHtml(item.Y) + ", T<sub>3</sub>=" + escapeHtml(item.T3) + ")</strong></div>" +
        "<div class='hd-kv'><span>Day sums</span><strong>f = " + item.f + ", s<sub>2</sub> = " + item.s2 + "</strong></div>" +
        "<div class='hd-kv'><span>Tick period</span><strong>lcm = " + item.period + " ticks</strong></div>" +
        "<div class='hd-kv'><span>Tick t = " + tickPos + " bit</span><strong>g_" + tickPos + " = " + item.bits[tickPos] + "</strong></div>";
    }

    sel.addEventListener("change", function () {
      rootIdx = parseInt(sel.value, 10);
      draw();
    });
    playBtn.addEventListener("click", function () {
      isPaused = !isPaused;
      playBtn.textContent = isPaused ? "Play" : "Pause";
    });

    draw();
    activeTimer = setInterval(function () {
      if (!isPaused) {
        tickPos = (tickPos + 1) % data.day;
        draw();
      }
    }, 240);
  }

  // ---- View 3: #velocity/projection (u = omega - alpha = sin theta = tanh phi) ----
  function renderViewVelocityProjection(cell, data) {
    var curveIdx = 44; // near u = -0.256 (hinge u = -1/4)
    isPaused = false;
    var dir = 1;

    var seenU = {};
    var uniqueClasses = [];
    data.classes.forEach(function (cl, idx) {
      var uKey = cl.u_num + "/" + cl.u_den;
      if (!seenU[uKey]) {
        seenU[uKey] = 1;
        uniqueClasses.push({ label: "u=" + cl.u_num + (cl.u_den > 1 ? "/" + cl.u_den : ""), clsIdx: idx });
      }
    });
    var classButtons = uniqueClasses
      .map(function (item) {
        return "<button type='button' class='hd-btn hd-cls-btn' data-cls='" + item.clsIdx + "'>" + item.label + "</button>";
      })
      .join("") + "<button type='button' class='hd-btn' id='hd-hinge-btn'>hinge u=−1/4</button>";

    stageEl.innerHTML =
      "<div class='hd-stage-header'>" +
      "<h2>The projection at E<sub>9</sub>: counts to circle, hyperbola, clock, and ruler</h2>" +
      "<p class='hd-stage-sub'>One count ratio u = ω − α lands simultaneously on the Euclidean circle (sin θ = u) and the Lorentzian hyperbola (tanh φ = u), giving clock N and ruler ψ².</p>" +
      "<div class='hd-stage-meta'><span>" + formulaSummaryHtml(cell) + "</span><span>" + sourceLinkHtml(cell) + "</span></div>" +
      "</div>" +
      "<div class='hd-controls'>" +
      "<button type='button' id='hd-play-btn' class='hd-btn'>Pause</button>" +
      "<label>Position u: <input type='range' id='hd-u-slider' min='0' max='" + (data.curve.length - 1) + "' value='" + curveIdx + "'></label>" +
      "<div style='display:flex;flex-wrap:wrap;gap:0.3rem;'>" + classButtons + "</div>" +
      "</div>" +
      "<div class='hd-canvas-wrap'><canvas id='hd-proj-cv' class='hd-canvas' width='860' height='420'></canvas></div>" +
      "<div class='hd-readout' id='hd-proj-readout'></div>";

    var cv = document.getElementById("hd-proj-cv");
    var playBtn = document.getElementById("hd-play-btn");
    var slider = document.getElementById("hd-u-slider");
    var readout = document.getElementById("hd-proj-readout");
    var activeSample = data.curve[curveIdx];

    function draw() {
      var info = prepCanvas(cv, 860, 420, 620);
      var ctx = info.ctx;
      var w = info.w;
      var h = info.h;
      var c = info.colors;
      var s = activeSample;

      ctx.clearRect(0, 0, w, h);
      ctx.fillStyle = c.bg;
      ctx.fillRect(0, 0, w, h);

      var stacked = w < 620;
      var p1 = stacked ? { x: 14, y: 14, w: w - 28, h: (h - 42) * 0.25 } : { x: 14, y: 14, w: (w - 56) / 3, h: h - 28 };
      var p2 = stacked ? { x: 14, y: p1.y + p1.h + 10, w: w - 28, h: (h - 42) * 0.36 } : { x: p1.x + p1.w + 14, y: 14, w: (w - 56) / 3, h: h - 28 };
      var p3 = stacked ? { x: 14, y: p2.y + p2.h + 10, w: w - 28, h: (h - 42) * 0.36 } : { x: p2.x + p2.w + 14, y: 14, w: (w - 56) / 3, h: h - 28 };

      [p1, p2, p3].forEach(function (box) {
        ctx.strokeStyle = c.line;
        ctx.lineWidth = 1;
        ctx.strokeRect(box.x, box.y, box.w, box.h);
      });

      // Panel 1: Shares alpha + omega = 1
      ctx.fillStyle = c.fg;
      ctx.font = "600 13.5px " + c.fontUi;
      ctx.fillText("1. Shares (α + ω = 1)", p1.x + 10, p1.y + 22);
      var barX = p1.x + 14;
      var barW = p1.w - 28;
      var barY = p1.y + p1.h * 0.44;
      var barH = 30;
      ctx.fillStyle = c.acc;
      ctx.fillRect(barX, barY, barW * s.alpha, barH);
      ctx.fillStyle = c.warn;
      ctx.fillRect(barX + barW * s.alpha, barY, barW * s.omega, barH);
      ctx.fillStyle = c.fg;
      ctx.font = "13px " + c.fontMono;
      ctx.fillText("α=" + s.alpha.toFixed(3), barX, barY + barH + 20);
      ctx.fillText("ω=" + s.omega.toFixed(3), barX + barW - 76, barY + barH + 20);

      // Panel 2: Circle (cos theta, sin theta)
      ctx.fillStyle = c.fg;
      ctx.font = "600 13.5px " + c.fontUi;
      ctx.fillText("2. Circle (u = sin θ)", p2.x + 10, p2.y + 22);
      var ccx = p2.x + p2.w * 0.34;
      var ccy = p2.y + p2.h * 0.56;
      var cr = Math.min(p2.w * 0.42, p2.h * 0.33);
      ctx.strokeStyle = c.line;
      ctx.beginPath();
      ctx.arc(ccx, ccy, cr, -Math.PI * 0.5, Math.PI * 0.5);
      ctx.stroke();
      ctx.beginPath();
      ctx.moveTo(ccx, ccy - cr - 8);
      ctx.lineTo(ccx, ccy + cr + 8);
      ctx.moveTo(ccx - 10, ccy);
      ctx.lineTo(ccx + cr + 14, ccy);
      ctx.stroke();

      var cpx = ccx + s.cos_theta * cr;
      var cpy = ccy - s.sin_theta * cr;
      ctx.strokeStyle = c.acc;
      ctx.lineWidth = 2;
      ctx.beginPath();
      ctx.moveTo(ccx, ccy);
      ctx.lineTo(cpx, cpy);
      ctx.stroke();
      ctx.fillStyle = c.warn;
      ctx.beginPath();
      ctx.arc(cpx, cpy, 5.5, 0, Math.PI * 2);
      ctx.fill();
      ctx.fillStyle = c.fg;
      ctx.font = "13px " + c.fontMono;
      ctx.fillText("θ=" + s.theta.toFixed(3), p2.x + 10, p2.y + p2.h - 12);

      // Panel 3: Hyperbola (cosh phi, sinh phi)
      ctx.fillStyle = c.fg;
      ctx.font = "600 13.5px " + c.fontUi;
      ctx.fillText("3. Hyperbola (u = tanh φ)", p3.x + 10, p3.y + 22);
      var hox = p3.x + p3.w * 0.22;
      var hoy = p3.y + p3.h * 0.56;
      var hsc = Math.min(p3.w * 0.25, p3.h * 0.16);
      ctx.strokeStyle = c.line;
      ctx.lineWidth = 1;
      ctx.beginPath();
      ctx.moveTo(hox, hoy - hsc * 2.2);
      ctx.lineTo(hox, hoy + hsc * 2.2);
      ctx.moveTo(hox - 10, hoy);
      ctx.lineTo(hox + hsc * 2.6, hoy);
      ctx.stroke();

      // Draw precomputed hyperbola branch clipped cleanly inside Panel 3
      ctx.save();
      ctx.beginPath();
      ctx.rect(p3.x + 1, p3.y + 1, p3.w - 2, p3.h - 2);
      ctx.clip();
      ctx.strokeStyle = c.acc;
      ctx.lineWidth = 1.8;
      ctx.beginPath();
      data.curve.forEach(function (pt, idx) {
        var hx = hox + pt.cosh_phi * hsc;
        var hy = hoy - pt.sinh_phi * hsc;
        if (idx === 0) ctx.moveTo(hx, hy);
        else ctx.lineTo(hx, hy);
      });
      ctx.stroke();

      var spx = hox + s.cosh_phi * hsc;
      var spy = hoy - s.sinh_phi * hsc;
      ctx.fillStyle = c.warn;
      ctx.beginPath();
      ctx.arc(spx, spy, 5.5, 0, Math.PI * 2);
      ctx.fill();
      ctx.restore();
      ctx.fillStyle = c.fg;
      ctx.font = "13px " + c.fontMono;
      ctx.fillText("φ=" + s.phi.toFixed(3), p3.x + 10, p3.y + p3.h - 12);

      readout.innerHTML =
        "<div class='hd-kv'><span>u = ω − α</span><strong>" + s.u.toFixed(4) + "</strong></div>" +
        "<div class='hd-kv'><span>Clock N = α/ω = e<sup>−2φ</sup></span><strong>" + s.N.toFixed(4) + "</strong></div>" +
        "<div class='hd-kv'><span>Ruler ψ² = (2ω)²</span><strong>" + s.psi2.toFixed(4) + "</strong></div>" +
        "<div class='hd-kv'><span>Interval Nψ² = 1 − u²</span><strong>" + s.interval.toFixed(4) + "</strong></div>";
    }

    slider.addEventListener("input", function () {
      isPaused = true;
      playBtn.textContent = "Play";
      curveIdx = parseInt(slider.value, 10);
      activeSample = data.curve[curveIdx];
      draw();
    });

    stageEl.querySelectorAll(".hd-cls-btn").forEach(function (btn) {
      btn.addEventListener("click", function () {
        isPaused = true;
        playBtn.textContent = "Play";
        var cl = data.classes[parseInt(btn.getAttribute("data-cls"), 10)];
        activeSample = cl;
        draw();
      });
    });

    var hingeBtn = document.getElementById("hd-hinge-btn");
    if (hingeBtn) {
      hingeBtn.addEventListener("click", function () {
        isPaused = true;
        playBtn.textContent = "Play";
        activeSample = data.hinge;
        draw();
      });
    }

    playBtn.addEventListener("click", function () {
      isPaused = !isPaused;
      playBtn.textContent = isPaused ? "Play" : "Pause";
    });

    draw();
    activeTimer = setInterval(function () {
      if (!isPaused) {
        curveIdx += dir;
        if (curveIdx >= data.curve.length - 1 || curveIdx <= 0) dir = -dir;
        slider.value = String(curveIdx);
        activeSample = data.curve[curveIdx];
        draw();
      }
    }, 120);
  }

  // ---- View 4: #light/screen (Spacetime at E12) ----
  function renderViewLightScreen(cell, data) {
    var readingIdx = 0;
    var angle = 0.4;
    isPaused = false;

    var btnHtml = data.readings
      .map(function (r, idx) {
        return "<button type='button' class='hd-btn hd-rd-btn" + (idx === 0 ? " is-active" : "") + "' data-rd='" + idx + "'>" + escapeHtml(r.label) + "</button>";
      })
      .join("");

    var gramRows = data.gram
      .map(function (row, i) {
        return "<tr><th>n<sub>" + i + "</sub></th>" + row.map(function (v) { return "<td class='num'>" + v + "</td>"; }).join("") + "</tr>";
      })
      .join("");

    stageEl.innerHTML =
      "<div class='hd-stage-header'>" +
      "<h2>Spacetime at E<sub>12</sub>: four null links with signature (3, 1)</h2>" +
      "<p class='hd-stage-sub'>The four links perpendicular to E<sub>8</sub> inside E<sub>12</sub> form a regular tetrahedron in space, with Gram matrix 1 − J and eigenvalues (1, 1, 1, −3).</p>" +
      "<div class='hd-stage-meta'><span>" + formulaSummaryHtml(cell) + "</span><span>" + sourceLinkHtml(cell) + "</span></div>" +
      "</div>" +
      "<div class='hd-controls'>" +
      "<button type='button' id='hd-play-btn' class='hd-btn'>Pause</button>" +
      btnHtml +
      "</div>" +
      "<div class='hd-canvas-wrap'><canvas id='hd-screen-cv' class='hd-canvas' width='860' height='400'></canvas></div>" +
      "<div class='hd-readout' id='hd-screen-readout'></div>" +
      "<div class='hd-table-wrap'><table class='hd-data-table'><thead><tr><th>Gram 1 − J</th><th class='num'>n<sub>0</sub></th><th class='num'>n<sub>1</sub></th><th class='num'>n<sub>2</sub></th><th class='num'>n<sub>3</sub></th></tr></thead><tbody>" + gramRows + "</tbody></table></div>";

    var cv = document.getElementById("hd-screen-cv");
    var playBtn = document.getElementById("hd-play-btn");
    var readout = document.getElementById("hd-screen-readout");
    var rdBtns = stageEl.querySelectorAll(".hd-rd-btn");

    function proj3(xyz, ang) {
      var ca = Math.cos(ang);
      var sa = Math.sin(ang);
      var x1 = xyz[0] * ca - xyz[2] * sa;
      var z1 = xyz[0] * sa + xyz[2] * ca;
      var y1 = xyz[1] * 0.92 - z1 * 0.34;
      return [x1, y1];
    }

    function draw() {
      var info = prepCanvas(cv, 860, 400);
      var ctx = info.ctx;
      var w = info.w;
      var h = info.h;
      var c = info.colors;
      var rd = data.readings[readingIdx];

      ctx.clearRect(0, 0, w, h);
      ctx.fillStyle = c.bg;
      ctx.fillRect(0, 0, w, h);

      var cx = w * 0.34;
      var cy = h * 0.54;
      var sc = Math.min(w, h) * 0.28;

      // Tetrahedron edges between the 4 null link spatial projections
      var pts2 = data.screen_links.map(function (lk) {
        var p = proj3([lk[1], lk[2], lk[3]], angle);
        return [cx + p[0] * sc, cy - p[1] * sc];
      });
      ctx.strokeStyle = c.line;
      ctx.lineWidth = 1.3;
      for (var i = 0; i < 4; i++) {
        for (var j = i + 1; j < 4; j++) {
          ctx.beginPath();
          ctx.moveTo(pts2[i][0], pts2[i][1]);
          ctx.lineTo(pts2[j][0], pts2[j][1]);
          ctx.stroke();
        }
      }

      // Draw each null link vector from origin
      for (var k = 0; k < 4; k++) {
        var wt = rd.counts[k];
        ctx.strokeStyle = wt !== 0 ? c.acc : c.muted;
        ctx.lineWidth = wt !== 0 ? 3 : 1.2;
        ctx.beginPath();
        ctx.moveTo(cx, cy);
        ctx.lineTo(pts2[k][0], pts2[k][1]);
        ctx.stroke();
        ctx.fillStyle = wt !== 0 ? c.warn : c.muted;
        ctx.beginPath();
        ctx.arc(pts2[k][0], pts2[k][1], wt !== 0 ? 6 : 4, 0, Math.PI * 2);
        ctx.fill();
        ctx.fillStyle = c.fg;
        ctx.font = "600 13px " + c.fontUi;
        ctx.fillText("n" + k + (wt !== 0 ? " (" + wt + ")" : ""), pts2[k][0] + 8, pts2[k][1] + 4);
      }

      // Active combined vector in 3D space
      var comb = proj3([rd.point[1], rd.point[2], rd.point[3]], angle);
      ctx.strokeStyle = c.warn;
      ctx.lineWidth = 3;
      ctx.beginPath();
      ctx.moveTo(cx, cy);
      ctx.lineTo(cx + comb[0] * sc, cy - comb[1] * sc);
      ctx.stroke();

      // Right side: (t, |x|) light-cone diagram
      var lx = w * 0.76;
      var ly = h * 0.56;
      var ls = Math.min(w * 0.16, h * 0.25);
      ctx.strokeStyle = c.line;
      ctx.lineWidth = 1.2;
      ctx.beginPath();
      ctx.moveTo(lx - ls, ly - ls);
      ctx.lineTo(lx + ls, ly + ls);
      ctx.moveTo(lx + ls, ly - ls);
      ctx.lineTo(lx - ls, ly + ls);
      ctx.stroke();
      ctx.fillStyle = c.muted;
      ctx.font = "13px " + c.fontUi;
      ctx.fillText("Light cone (q = 0)", lx - 56, ly - ls - 10);

      var rNorm = Math.sqrt(rd.point[1] * rd.point[1] + rd.point[2] * rd.point[2] + rd.point[3] * rd.point[3]);
      var pxCone = lx + rNorm * ls * 0.45;
      var pyCone = ly - rd.point[0] * ls * 0.45;
      ctx.fillStyle = c.warn;
      ctx.beginPath();
      ctx.arc(pxCone, pyCone, 6, 0, Math.PI * 2);
      ctx.fill();
      ctx.fillStyle = c.fg;
      ctx.font = "600 13.5px " + c.fontUi;
      ctx.fillText(rd.kind + " (q=" + rd.q + ")", lx - 60, ly + ls + 24);

      readout.innerHTML =
        "<div class='hd-kv'><span>Signature</span><strong>(" + data.signature[0] + ", " + data.signature[1] + ")</strong></div>" +
        "<div class='hd-kv'><span>Reading</span><strong>" + escapeHtml(rd.kind) + " (q = " + rd.q + ")</strong></div>" +
        "<div class='hd-kv'><span>Screen (t; x, y, z)</span><strong>(" + rd.point.map(function (v) { return v.toFixed(3); }).join(", ") + ")</strong></div>" +
        "<div class='hd-kv'><span>Link order</span><strong>" + data.link_order.join(" ") + "</strong></div>";
    }

    rdBtns.forEach(function (b) {
      b.addEventListener("click", function () {
        readingIdx = parseInt(b.getAttribute("data-rd"), 10);
        rdBtns.forEach(function (x) { x.classList.toggle("is-active", x === b); });
        draw();
      });
    });

    playBtn.addEventListener("click", function () {
      isPaused = !isPaused;
      playBtn.textContent = isPaused ? "Play" : "Pause";
    });

    draw();
    activeTimer = setInterval(function () {
      if (!isPaused) {
        angle += 0.04;
        draw();
      }
    }, 60);
  }

  // ---- View 5: #charge/lens (Measured comparison: 1/alpha(0) vs CODATA) ----
  function renderViewChargeLens(cell, data) {
    var cursorIdx = 14;
    isPaused = false;
    var dir = 1;

    var termRows = data.terms
      .map(function (t) {
        return (
          "<tr><td>" + escapeHtml(t.label) + "</td>" +
          "<td class='num'>" + t.mass_GeV.toPrecision(4) + "</td>" +
          "<td class='num'>" + t.weight.toFixed(3) + "</td>" +
          "<td class='num'>" + t.delta_inv_alpha.toFixed(3) + "</td></tr>"
        );
      })
      .join("");

    stageEl.innerHTML =
      "<div class='hd-stage-header'>" +
      "<h2>Measured comparison: 1/α(0) from the hinge against CODATA 2022</h2>" +
      "<p class='hd-stage-sub'>Starting from 1/α = 128 at the hinge (u = −1/4), screening by PDG charged pairs read at M<sub>Z</sub> gives 137.058 against CODATA's 137.036.</p>" +
      "<div class='hd-stage-meta'><span>" + formulaSummaryHtml(cell) + "</span><span>" + sourceLinkHtml(cell) + "</span></div>" +
      "</div>" +
      "<div class='hd-controls'>" +
      "<button type='button' id='hd-play-btn' class='hd-btn'>Pause</button>" +
      "<label>Scale μ (GeV): <input type='range' id='hd-mu-slider' min='0' max='" + (data.curve.length - 1) + "' value='" + cursorIdx + "'></label>" +
      "</div>" +
      "<div class='hd-canvas-wrap'><canvas id='hd-lens-cv' class='hd-canvas' width='860' height='360'></canvas></div>" +
      "<div class='hd-readout' id='hd-lens-readout'></div>" +
      "<div class='hd-table-wrap'><table class='hd-data-table'><thead><tr><th>Pair / term at M<sub>Z</sub></th><th class='num'>Mass (GeV)</th><th class='num'>Weight</th><th class='num'>Δ(1/α)</th></tr></thead><tbody>" + termRows + "</tbody></table></div>";

    var cv = document.getElementById("hd-lens-cv");
    var playBtn = document.getElementById("hd-play-btn");
    var slider = document.getElementById("hd-mu-slider");
    var readout = document.getElementById("hd-lens-readout");

    function draw() {
      var info = prepCanvas(cv, 860, 360);
      var ctx = info.ctx;
      var w = info.w;
      var h = info.h;
      var c = info.colors;

      ctx.clearRect(0, 0, w, h);
      ctx.fillStyle = c.bg;
      ctx.fillRect(0, 0, w, h);

      var padL = 64;
      var padR = 24;
      var padT = 28;
      var padB = 46;
      var pw = w - padL - padR;
      var ph = h - padT - padB;

      var muMin = data.curve[0].mu;
      var muMax = data.curve[data.curve.length - 1].mu;
      var yMin = 136.85;
      var yMax = 137.45;

      function xOf(mu) {
        return padL + (Math.log(mu / muMin) / Math.log(muMax / muMin)) * pw;
      }
      function yOf(v) {
        return padT + (1 - (v - yMin) / (yMax - yMin)) * ph;
      }

      // Axes
      ctx.strokeStyle = c.line;
      ctx.lineWidth = 1;
      ctx.strokeRect(padL, padT, pw, ph);

      // CODATA horizontal target line
      var yCod = yOf(data.inv_alpha_codata);
      ctx.strokeStyle = c.ok;
      ctx.setLineDash([6, 4]);
      ctx.beginPath();
      ctx.moveTo(padL, yCod);
      ctx.lineTo(padL + pw, yCod);
      ctx.stroke();
      ctx.setLineDash([]);
      ctx.fillStyle = c.ok;
      ctx.font = "600 13px " + c.fontUi;
      ctx.fillText("CODATA 2022: " + data.inv_alpha_codata.toFixed(4), Math.max(padL + 8, padL + pw - 178), yCod - 8);

      // Running curve
      ctx.strokeStyle = c.acc;
      ctx.lineWidth = 2.5;
      ctx.beginPath();
      data.curve.forEach(function (pt, idx) {
        var px = xOf(pt.mu);
        var py = yOf(pt.inv_alpha_zero);
        if (idx === 0) ctx.moveTo(px, py);
        else ctx.lineTo(px, py);
      });
      ctx.stroke();

      // M_Z marker
      var xmZ = xOf(data.masses_GeV.Z);
      var ymZ = yOf(data.inv_alpha_at_mz);
      ctx.fillStyle = c.acc;
      ctx.beginPath();
      ctx.arc(xmZ, ymZ, 5, 0, Math.PI * 2);
      ctx.fill();
      ctx.font = "13px " + c.fontUi;
      ctx.fillText("M_Z (" + data.inv_alpha_at_mz.toFixed(3) + ")", xmZ + 8, ymZ + 16);

      // Active cursor
      var cur = data.curve[cursorIdx];
      var xc = xOf(cur.mu);
      var yc = yOf(cur.inv_alpha_zero);
      ctx.fillStyle = c.warn;
      ctx.beginPath();
      ctx.arc(xc, yc, 6.5, 0, Math.PI * 2);
      ctx.fill();

      // Axis labels (>= 13px)
      ctx.fillStyle = c.muted;
      ctx.font = "13px " + c.fontMono;
      ctx.fillText("137.4", 10, yOf(137.4) + 4);
      ctx.fillText("137.0", 10, yOf(137.0) + 4);
      ctx.fillText("M_W (" + muMin.toFixed(1) + ")", padL, h - 14);
      ctx.fillText("m_t (" + muMax.toFixed(1) + " GeV)", w - padR - 118, h - 14);

      readout.innerHTML =
        "<div class='hd-kv'><span>Hinge 1/α(−1/4)</span><strong>" + data.inv_alpha_hinge.toFixed(1) + "</strong></div>" +
        "<div class='hd-kv'><span>Modem at M<sub>Z</sub></span><strong>" + data.inv_alpha_at_mz.toFixed(4) + "</strong></div>" +
        "<div class='hd-kv'><span>CODATA 2022</span><strong>" + data.inv_alpha_codata.toFixed(6) + "</strong></div>" +
        "<div class='hd-kv'><span>Cursor μ = " + cur.mu.toFixed(2) + " GeV</span><strong>" + cur.inv_alpha_zero.toFixed(4) + "</strong></div>";
    }

    slider.addEventListener("input", function () {
      isPaused = true;
      playBtn.textContent = "Play";
      cursorIdx = parseInt(slider.value, 10);
      draw();
    });

    playBtn.addEventListener("click", function () {
      isPaused = !isPaused;
      playBtn.textContent = isPaused ? "Play" : "Pause";
    });

    draw();
    activeTimer = setInterval(function () {
      if (!isPaused) {
        cursorIdx += dir;
        if (cursorIdx >= data.curve.length - 1 || cursorIdx <= 0) dir = -dir;
        slider.value = String(cursorIdx);
        draw();
      }
    }, 110);
  }

  var VIEW_RENDERERS = {
    "time/holon": renderViewTimeHolon,
    "time/waves": renderViewTimeWaves,
    "velocity/projection": renderViewVelocityProjection,
    "light/screen": renderViewLightScreen,
    "charge/lens": renderViewChargeLens,
  };

  // ---- Cell navigation & stage rendering ----
  function allRowSlugs() {
    var out = [];
    sheetData.groups.forEach(function (g) {
      g.rows.forEach(function (rs) { out.push(rs); });
    });
    return out;
  }

  function neighbourDepth(rowSlug, colKey, delta) {
    var cols = sheetData.columns;
    var idx = cols.findIndex(function (c) { return c.key === colKey; });
    for (var i = idx + delta; i >= 0 && i < cols.length; i += delta) {
      var cand = sheetData.cells[rowSlug + "/" + cols[i].key];
      if (cand && cand.kind !== "empty") return cand;
    }
    return null;
  }

  function neighbourSubject(rowSlug, colKey, delta) {
    var rows = allRowSlugs();
    var idx = rows.indexOf(rowSlug);
    var nextIdx = (idx + delta + rows.length) % rows.length;
    return sheetData.cells[rows[nextIdx] + "/" + colKey];
  }

  function renderEdge(el, targetCell, arrowLabel) {
    if (!targetCell) {
      el.hidden = true;
      el.innerHTML = "";
      return;
    }
    el.hidden = false;
    var colMeta = sheetData.columns.find(function (c) { return c.key === targetCell.col; });
    var place = colMeta.storey_label + (colMeta.layer_label !== colMeta.storey_label ? " · " + colMeta.layer_label : "");
    var preview = targetCell.kind === "na" ? "— (cannot be)" : (targetCell.math_html || targetCell.const_html || "");
    el.innerHTML =
      "<a href='#" + escapeHtml(targetCell.address) + "'>" +
      "<span><strong>" + arrowLabel + " " + escapeHtml(place) + "</strong></span>" +
      "<span>" + preview + "</span>" +
      "</a>";
  }

  function openCell(addr) {
    stopAnimations();
    var cell = sheetData.cells[addr];
    if (!cell) {
      showGrid();
      return;
    }
    currentAddr = addr;
    document.body.classList.add("hd-in-cell");
    gridSection.hidden = true;
    cellSection.hidden = false;

    var rowMeta = sheetData.rows[cell.row];
    var colMeta = sheetData.columns.find(function (c) { return c.key === cell.col; });
    var colPlace = colMeta.storey_label + (colMeta.layer_label !== colMeta.storey_label ? " · " + colMeta.layer_label : "");

    crumbEl.innerHTML =
      "<a href='#'>Big sheet</a> · <span>" + escapeHtml(rowMeta.group) + "</span> · " +
      "<strong>" + rowMeta.label_html + "</strong> · <strong>" + escapeHtml(colPlace) + "</strong> " +
      "<code>#" + escapeHtml(addr) + "</code>";

    var prevDepth = neighbourDepth(cell.row, cell.col, -1);
    var nextDepth = neighbourDepth(cell.row, cell.col, 1);
    renderEdge(edgePrevEl, prevDepth, "↑ Shallower:");
    renderEdge(edgeNextEl, nextDepth, "↓ Deeper:");

    // Depth rail across all storeys for this subject
    railEl.innerHTML = sheetData.columns
      .map(function (c) {
        var cCell = sheetData.cells[cell.row + "/" + c.key];
        var cls = "hd-rail-pill";
        if (c.key === cell.col) cls += " is-current";
        else if (cCell.kind === "view") cls += " is-view";
        else if (cCell.kind !== "empty") cls += " is-filled";
        var txt = c.layer_label || c.storey_label;
        return "<a class='" + cls + "' href='#" + escapeHtml(cCell.address) + "'>" + escapeHtml(txt) + "</a>";
      })
      .join("");

    var prevSubj = neighbourSubject(cell.row, cell.col, -1);
    var nextSubj = neighbourSubject(cell.row, cell.col, 1);
    subjPrevBtn.onclick = function () { location.hash = "#" + prevSubj.address; };
    subjNextBtn.onclick = function () { location.hash = "#" + nextSubj.address; };

    if (cell.kind === "view" && VIEW_RENDERERS[addr]) {
      stageEl.innerHTML = "<p class='meta-line'>Loading view data…</p>";
      loadJson("data/" + cell.data_file)
        .then(function (payload) {
          if (currentAddr === addr) VIEW_RENDERERS[addr](cell, payload);
        })
        .catch(function (err) {
          stageEl.innerHTML = "<p class='meta-line'>Error loading view: " + escapeHtml(err.message) + "</p>";
        });
    } else if (cell.kind === "formula") {
      stageEl.innerHTML =
        "<div class='hd-stage-header'>" +
        "<h2>" + rowMeta.label_html + " · " + escapeHtml(colPlace) + "</h2>" +
        "<p class='hd-stage-sub'>Tested cell from <code>physics.cheatsheet</code> (no interactive scene wired yet).</p>" +
        "</div>" +
        "<div class='hd-formula-box'>" +
        (cell.math_html ? "<div>" + cell.math_html + "</div>" : "") +
        (cell.const_html ? "<div class='hd-consts'>" + cell.const_html + "</div>" : "") +
        "</div>" +
        "<p class='meta-line'>" + sourceLinkHtml(cell) + "</p>";
    } else if (cell.kind === "na") {
      stageEl.innerHTML =
        "<div class='hd-stage-header'>" +
        "<h2>" + rowMeta.label_html + " · " + escapeHtml(colPlace) + "</h2>" +
        "</div>" +
        "<div class='hd-formula-box'><strong>— Cannot be at this storey</strong></div>" +
        "<p class='meta-line'>" + sourceLinkHtml(cell) + "</p>";
    } else {
      stageEl.innerHTML =
        "<div class='hd-stage-header'>" +
        "<h2>" + rowMeta.label_html + " · " + escapeHtml(colPlace) + "</h2>" +
        "</div>" +
        "<div class='hd-formula-box'><span class='meta-line'>Open cell — nothing in the package at this storey yet.</span></div>";
    }
  }

  function showGrid() {
    stopAnimations();
    currentAddr = null;
    document.body.classList.remove("hd-in-cell");
    cellSection.hidden = true;
    gridSection.hidden = false;
  }

  function routeFromHash() {
    if (!sheetData) return;
    var h = (location.hash || "").replace(/^#/, "");
    if (!h || h === "grid") {
      showGrid();
    } else if (sheetData.cells[h]) {
      openCell(h);
    } else {
      showGrid();
    }
  }

  document.addEventListener("keydown", function (ev) {
    if (!sheetData || !currentAddr) return;
    if (ev.target && /^(INPUT|SELECT|TEXTAREA)$/.test(ev.target.tagName)) return;
    var cell = sheetData.cells[currentAddr];
    if (!cell) return;
    if (ev.key === "ArrowUp") {
      var prevD = neighbourDepth(cell.row, cell.col, -1);
      if (prevD) { ev.preventDefault(); location.hash = "#" + prevD.address; }
    } else if (ev.key === "ArrowDown") {
      var nextD = neighbourDepth(cell.row, cell.col, 1);
      if (nextD) { ev.preventDefault(); location.hash = "#" + nextD.address; }
    } else if (ev.key === "ArrowLeft") {
      ev.preventDefault();
      location.hash = "#" + neighbourSubject(cell.row, cell.col, -1).address;
    } else if (ev.key === "ArrowRight") {
      ev.preventDefault();
      location.hash = "#" + neighbourSubject(cell.row, cell.col, 1).address;
    } else if (ev.key === "Escape") {
      location.hash = "#";
    } else if (ev.key === " ") {
      var pb = document.getElementById("hd-play-btn");
      if (pb) { ev.preventDefault(); pb.click(); }
    }
  });

  document.addEventListener("eu-theme", function () {
    if (currentAddr) routeFromHash();
  });

  window.addEventListener("hashchange", routeFromHash);

  initGridToolbar();
  loadJson("data/sheet.json")
    .then(function (data) {
      sheetData = data;
      startMiniPreview();
      routeFromHash();
    })
    .catch(function (err) {
      if (stageEl) stageEl.innerHTML = "<p class='meta-line'>Failed to load sheet data: " + escapeHtml(err.message) + "</p>";
    });
})();
