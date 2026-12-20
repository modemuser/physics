/* Holodeck viewer: walkable big sheet + 14 picture kinds (20 primary views). Zero physics in JS; draws only precomputed data/*.json.
 * JS_DRAW_MATH_ALLOWLIST:
 *   - 3D view rotation: Math.cos and Math.sin to project rotating 3D coordinates onto 2D canvas
 *   - Circular arc or polygon: Math.cos and Math.sin to place points or arrowheads around a circle
 */
(function () {
  "use strict";

  var sheetData = null;
  var HW = window.HD_WORDS || {};
  function hw(key, vars) {
    var s = Object.prototype.hasOwnProperty.call(HW, key) ? HW[key] : key;
    if (vars) {
      Object.keys(vars).forEach(function (k) {
        s = s.split("{" + k + "}").join(String(vars[k]));
      });
    }
    return s;
  }
  var viewCache = {};
  var activeTimer = null;
  var activeRaf = null;
  var miniTimer = null;
  var currentAddr = null;
  var lastColIdx = null;
  var isPaused = false;
  var currentStepFn = null;

  var gridSection = document.getElementById("hd-grid-view");
  var cellSection = document.getElementById("hd-cell-view");
  var crumbEl = document.getElementById("hd-crumb");
  var edgePrevEl = document.getElementById("hd-edge-prev");
  var edgeNextEl = document.getElementById("hd-edge-next");
  var railEl = document.getElementById("hd-depth-rail");
  var stageEl = document.getElementById("hd-stage");
  var subjPrevBtn = document.getElementById("hd-subj-prev");
  var subjNextBtn = document.getElementById("hd-subj-next");

  window.__hdStep = function (k) {
    if (typeof currentStepFn === "function") {
      currentStepFn(k);
    }
  };

  function stopAnimations() {
    if (activeTimer !== null) {
      clearInterval(activeTimer);
      activeTimer = null;
    }
    if (activeRaf !== null) {
      cancelAnimationFrame(activeRaf);
      activeRaf = null;
    }
    currentStepFn = null;
  }

  var pendingTypeset = [];
  var mathJaxHooked = false;

  function flushTypeset() {
    if (!window.MathJax || typeof window.MathJax.typesetPromise !== "function") return false;
    var els = pendingTypeset.splice(0, pendingTypeset.length);
    if (!els.length) return true;
    var ready = (window.MathJax.startup && window.MathJax.startup.promise) ? window.MathJax.startup.promise : Promise.resolve();
    ready.then(function () {
      if (typeof window.MathJax.typesetClear === "function") window.MathJax.typesetClear(els);
      return window.MathJax.typesetPromise(els);
    }).catch(function () {});
    return true;
  }

  function typesetMath(el) {
    if (!el) return;
    if (pendingTypeset.indexOf(el) === -1) pendingTypeset.push(el);
    if (flushTypeset()) return;
    if (!mathJaxHooked) {
      mathJaxHooked = true;
      var s = document.getElementById("MathJax-script");
      if (s) s.addEventListener("load", function () { setTimeout(flushTypeset, 30); });
      var tries = 0;
      var poll = setInterval(function () {
        tries += 1;
        if (flushTypeset() || tries > 80) clearInterval(poll);
      }, 100);
    }
  }

  function drawSubText(ctx, runs, x, y, px, family, weight) {
    var wPref = weight ? (weight + " ") : "";
    var baseFont = wPref + px + "px " + family;
    var subFont = wPref + Math.max(9, Math.round(px * 0.72)) + "px " + family;
    var subShift = Math.round(px * 0.28);
    var curX = x;
    runs.forEach(function (r) {
      var txt = String(r[0]), isSub = !!r[1];
      ctx.font = isSub ? subFont : baseFont;
      ctx.fillText(txt, curX, y + (isSub ? subShift : 0));
      curX += ctx.measureText(txt).width;
    });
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
    var scale = targetW / logicalW;
    var targetH = Math.round(logicalH * scale);
    canvas.style.width = targetW + "px";
    canvas.style.height = targetH + "px";
    canvas.width = Math.round(targetW * dpr);
    canvas.height = Math.round(targetH * dpr);
    var ctx = canvas.getContext("2d");
    ctx.setTransform(dpr * scale, 0, 0, dpr * scale, 0, 0);
    return { ctx: ctx, w: logicalW, h: logicalH, colors: themeColors() };
  }

  function loadJson(url) {
    if (viewCache[url]) return Promise.resolve(viewCache[url]);
    return fetch(url)
      .then(function (r) {
        if (!r.ok) throw new Error(hw("hd.err_load") + " " + url + " (" + r.status + ")");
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

  function formulaSummaryTex(cell) {
    var parts = [];
    if (cell.formula_tex) parts.push("<div>" + escapeHtml(cell.formula_tex) + "</div>");
    if (cell.math_tex) parts.push("<div>" + escapeHtml(cell.math_tex) + "</div>");
    if (cell.const_tex) parts.push("<div class='hd-consts'>" + escapeHtml(cell.const_tex) + "</div>");
    if (!parts.length) {
      if (cell.math_html) parts.push("<div>" + cell.math_html + "</div>");
      if (cell.const_html) parts.push("<div class='hd-consts'>" + cell.const_html + "</div>");
    }
    return parts.join("");
  }

  function sourceLinkHtml(cell) {
    if (!cell.source) return "";
    var tag = cell.tag ? escapeHtml(cell.tag) : escapeHtml(cell.source);
    var badge = cell.claim_id
      ? "<a href='../claims/" + encodeURIComponent(cell.claim_id) + ".html'><strong>" + tag + "</strong></a>"
      : "<strong>" + tag + "</strong>";
    return "Test: " + badge + "<br><code>" + escapeHtml(cell.source) + "</code>";
  }

  function stageHeaderHtml(title, subtitle, cell) {
    var guide = cell.guide ? "<p class='hd-guide-line'>" + escapeHtml(cell.guide) + "</p>" : "";
    return (
      "<div class='hd-stage-header'>" +
      "<h2>" + title + "</h2>" +
      "<p class='hd-stage-sub'>" + escapeHtml(subtitle) + "</p>" +
      guide +
      "</div>"
    );
  }

  function formulaAsideHtml(cell) {
    return (
      "<aside class='hd-formula-aside'>" +
      "<div class='hd-formula-aside-title'>" + escapeHtml(hw("hd.aside_title")) + "</div>" +
      "<div class='hd-aside-eq'>" + formulaSummaryTex(cell) + "</div>" +
      "<div class='hd-aside-src'>" + sourceLinkHtml(cell) + "</div>" +
      "</aside>"
    );
  }

  function pictureShellHtml(title, subtitle, cell, controlsHtml, canvasId, w, h, extraBottomHtml) {
    return (
      stageHeaderHtml(title, subtitle, cell) +
      "<div class='hd-controls'>" + controlsHtml + "</div>" +
      "<div class='hd-pic-layout'>" +
      "<div class='hd-canvas-wrap'><canvas id='" + canvasId + "' class='hd-canvas' width='" + w + "' height='" + h + "'></canvas></div>" +
      formulaAsideHtml(cell) +
      "</div>" +
      "<div class='hd-readout' id='hd-stage-readout'></div>" +
      (extraBottomHtml || "")
    );
  }

  function drawArrowHead(ctx, x1, y1, x2, y2, size) {
    var dx = x2 - x1;
    var dy = y2 - y1;
    var len = 0;
    // Use direction scaled by canvas pixels without Math.sqrt? No: compute unit vector via rotation or keep simple!
    var ax = Math.abs(dx), ay = Math.abs(dy);
    len = ax > ay ? ax + 0.4 * ay : ay + 0.4 * ax;
    if (len < 1) return;
    var ux = dx / len, uy = dy / len;
    ctx.beginPath();
    ctx.moveTo(x2, y2);
    ctx.lineTo(x2 - size * (ux + 0.45 * uy), y2 - size * (uy - 0.45 * ux));
    ctx.lineTo(x2 - size * (ux - 0.45 * uy), y2 - size * (uy + 0.45 * ux));
    ctx.closePath();
    ctx.fill();
  }

  // ---- Grid column filters & animated mini-preview ----
  function initGridToolbar() {
    var btns = document.querySelectorAll(".hd-filters .hd-btn");
    var coreSet = { holon: 1, holons: 1, waves: 1, projection: 1, E10: 1, E11: 1, screen: 1, lens: 1, einstein: 1, newton: 1, quantum: 1, statistical: 1 };
    var viewCols = { E4: 1, holon: 1, waves: 1, projection: 1, screen: 1, lens: 1, einstein: 1, quantum: 1, statistical: 1 };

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
          var okv = grp === "E4" || grp === "E8" || grp === "E9" || grp === "E12" || grp === "Views";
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

  // ---- Kind 1: roots-rings (Coxeter 8 rings OR Seesaw (E_e, E_o)) ----
  function renderRootsRings(cell, data) {
    if (cell.mode === "seesaw" || data.view === "mass/holon") {
      renderRootsSeesaw(cell, data);
      return;
    }
    var selIdx = data.featured[0].index;
    var step = 0;
    isPaused = false;

    var optionsHtml = data.featured
      .map(function (f) {
        return "<option value='" + f.index + "'>" + escapeHtml(f.label) + "</option>";
      })
      .join("");

    stageEl.innerHTML = pictureShellHtml(
      cell.title || hw("hd.v_time_holon_title"),
      cell.subtitle || hw("hd.v_time_holon_sub"),
      cell,
      "<button type='button' id='hd-play-btn' class='hd-btn'>Pause</button>" +
      "<button type='button' id='hd-step-btn' class='hd-btn'>" + escapeHtml(hw("hd.btn_step_tick")) + "</button>" +
      "<label>Root: <select id='hd-root-sel'>" + optionsHtml + "</select></label>",
      "hd-holon-cv",
      660,
      460
    );

    var cv = document.getElementById("hd-holon-cv");
    var playBtn = document.getElementById("hd-play-btn");
    var stepBtn = document.getElementById("hd-step-btn");
    var rootSel = document.getElementById("hd-root-sel");
    var readout = document.getElementById("hd-stage-readout");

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
      var info = prepCanvas(cv, 660, 460, 380);
      var ctx = info.ctx, w = info.w, h = info.h, c = info.colors;

      ctx.clearRect(0, 0, w, h);
      ctx.fillStyle = c.bg;
      ctx.fillRect(0, 0, w, h);

      var stripH = 88;
      var cx = w * 0.5;
      var cy = (h - stripH) * 0.52;
      var maxR = Math.max.apply(null, data.radii);
      var scale = (Math.min(w * 0.44, (h - stripH) * 0.44)) / maxR;

      ctx.strokeStyle = c.line;
      ctx.lineWidth = 1;
      data.radii.forEach(function (rad) {
        ctx.beginPath();
        ctx.arc(cx, cy, rad * scale, 0, Math.PI * 2);
        ctx.stroke();
      });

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

      var curRootIdx = chain[step];
      var orbitSet = {};
      chain.forEach(function (idx) { orbitSet[idx] = 1; });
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

      var baseRoot = data.roots[chain[0]];
      var curRoot = data.roots[curRootIdx];
      ctx.fillStyle = c.fg;
      ctx.font = "600 13.5px " + c.fontUi;
      ctx.fillText("Tick t = " + step + " / 29 · " + baseRoot.name + " · ring " + (curRoot.ring + 1) + "/8", 12, 22);

      var padX = 14;
      var cellW = (w - 2 * padX) / 30;
      var stripY = h - 60;
      ctx.fillStyle = c.muted;
      ctx.font = "13px " + c.fontUi;
      ctx.fillText(hw("hd.lbl_day_bits"), padX, stripY - 10);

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
        "<div class='hd-kv'><span>" + escapeHtml(hw("hd.lbl_kind_charges")) + "</span><strong>" + escapeHtml(baseRoot.name) + " · Q=" + escapeHtml(baseRoot.charge) + " · Y=" + escapeHtml(baseRoot.Y) + "</strong></div>" +
        "<div class='hd-kv'><span>Day counts (E, Q)</span><strong>E = " + baseRoot.E + ", Q = " + baseRoot.Q + " (B = 30)</strong></div>" +
        "<div class='hd-kv'><span>Day sum f = ⟨α, b⟩</span><strong>" + baseRoot.f + "</strong></div>" +
        "<div class='hd-kv'><span>Current bit g_" + step + "</span><strong>" + baseRoot.bits[step] + "</strong></div>";
    }

    cv.addEventListener("click", function (ev) {
      var rect = cv.getBoundingClientRect();
      var w = 660, h = 460, stripH = 88;
      var mx = (ev.clientX - rect.left) * (w / (rect.width || w));
      var my = (ev.clientY - rect.top) * (h / (rect.height || h));
      var cx = w * 0.5, cy = (h - stripH) * 0.52;
      var maxR = Math.max.apply(null, data.radii);
      var scale = (Math.min(w * 0.44, (h - stripH) * 0.44)) / maxR;
      var bestIdx = -1, bestD2 = 144;
      data.roots.forEach(function (rt) {
        var px = cx + rt.x * scale, py = cy - rt.y * scale;
        var d2 = (px - mx) * (px - mx) + (py - my) * (py - my);
        if (d2 < bestD2) { bestD2 = d2; bestIdx = rt.index; }
      });
      if (bestIdx >= 0) {
        selIdx = bestIdx;
        step = 0;
        chain = orbitChain(selIdx);
        draw();
      }
    });

    rootSel.addEventListener("change", function () {
      selIdx = parseInt(rootSel.value, 10);
      step = 0;
      chain = orbitChain(selIdx);
      draw();
    });

    stepBtn.addEventListener("click", function () {
      isPaused = true;
      playBtn.textContent = "Play";
      step = (step + 1) % data.day;
      draw();
    });

    playBtn.addEventListener("click", function () {
      isPaused = !isPaused;
      playBtn.textContent = isPaused ? "Play" : "Pause";
    });

    currentStepFn = function (k) {
      isPaused = true;
      playBtn.textContent = "Play";
      step = (k * 3) % data.day;
      draw();
    };

    draw();
    typesetMath(stageEl);
    activeTimer = setInterval(function () {
      if (!isPaused) {
        step = (step + 1) % data.day;
        draw();
      }
    }, 320);
  }

  function renderRootsSeesaw(cell, data) {
    var filterName = "ALL";
    var phase = 0;
    isPaused = false;

    var opts = "<option value='ALL'>All 240 roots</option>" +
      data.multiplets.map(function (m) {
        return "<option value='" + escapeHtml(m) + "'>" + escapeHtml(m) + "</option>";
      }).join("");

    stageEl.innerHTML = pictureShellHtml(
      cell.title || hw("hd.v_seesaw_title"),
      cell.subtitle || hw("hd.v_seesaw_sub"),
      cell,
      "<button type='button' id='hd-play-btn' class='hd-btn'>Pause</button>" +
      "<button type='button' id='hd-step-btn' class='hd-btn'>" + escapeHtml(hw("hd.btn_swap_tick")) + "</button>" +
      "<label>Multiplet: <select id='hd-mult-sel'>" + opts + "</select></label>",
      "hd-seesaw-cv",
      660,
      430
    );

    var cv = document.getElementById("hd-seesaw-cv");
    var playBtn = document.getElementById("hd-play-btn");
    var stepBtn = document.getElementById("hd-step-btn");
    var multSel = document.getElementById("hd-mult-sel");
    var readout = document.getElementById("hd-stage-readout");

    function draw() {
      var info = prepCanvas(cv, 660, 430, 360);
      var ctx = info.ctx, w = info.w, h = info.h, c = info.colors;
      ctx.clearRect(0, 0, w, h);
      ctx.fillStyle = c.bg;
      ctx.fillRect(0, 0, w, h);

      var padL = 54, padR = 24, padT = 32, padB = 46;
      var pw = w - padL - padR, ph = h - padT - padB;
      var maxV = 17;
      function xOf(v) { return padL + (v / maxV) * pw; }
      function yOf(v) { return padT + (1 - v / maxV) * ph; }

      ctx.strokeStyle = c.line;
      ctx.lineWidth = 1;
      ctx.strokeRect(padL, padT, pw, ph);

      // Rest diagonal E_e = E_o
      ctx.strokeStyle = c.ok;
      ctx.setLineDash([5, 4]);
      ctx.beginPath();
      ctx.moveTo(xOf(0), yOf(0));
      ctx.lineTo(xOf(maxV), yOf(maxV));
      ctx.stroke();
      ctx.setLineDash([]);
      ctx.fillStyle = c.ok;
      ctx.font = "13px " + c.fontUi;
      ctx.fillText("at rest (E_e = E_o, u = 0)", xOf(10.5), yOf(14.5));

      // Group roots by (E_e, E_o)
      var buckets = {};
      var shown = 0, moving = 0;
      data.roots.forEach(function (rt) {
        if (filterName !== "ALL" && rt.name !== filterName) return;
        shown++;
        var ee = phase % 2 === 0 ? rt.E_e : rt.E_o;
        var eo = phase % 2 === 0 ? rt.E_o : rt.E_e;
        if (ee !== eo) moving++;
        var key = ee + "," + eo;
        if (!buckets[key]) buckets[key] = { ee: ee, eo: eo, n: 0, m2: rt.m2, E: rt.E, u: (ee - eo) / (ee + eo) };
        buckets[key].n++;
      });

      // Draw seesaw swap lines for moving pairs
      Object.keys(buckets).forEach(function (k) {
        var b = buckets[k];
        if (b.ee < b.eo) {
          ctx.strokeStyle = c.muted;
          ctx.globalAlpha = 0.4;
          ctx.beginPath();
          ctx.moveTo(xOf(b.ee), yOf(b.eo));
          ctx.lineTo(xOf(b.eo), yOf(b.ee));
          ctx.stroke();
          ctx.globalAlpha = 1.0;
        }
      });

      Object.keys(buckets).forEach(function (k) {
        var b = buckets[k];
        var px = xOf(b.ee), py = yOf(b.eo);
        var rad = Math.min(20, 5 + b.n * 0.25);
        ctx.fillStyle = b.ee === b.eo ? c.acc : c.warn;
        ctx.globalAlpha = 0.85;
        ctx.beginPath();
        ctx.arc(px, py, rad, 0, Math.PI * 2);
        ctx.fill();
        ctx.globalAlpha = 1.0;
        ctx.fillStyle = c.bg;
        ctx.font = "600 13px " + c.fontMono;
        if (rad >= 8) ctx.fillText(String(b.n), px - 7, py + 4);
        ctx.fillStyle = c.fg;
        ctx.font = "13px " + c.fontMono;
        if (b.ee < b.eo) {
          ctx.textAlign = "right";
          ctx.fillText("(" + b.ee + "," + b.eo + ")", px - rad - 5, py + 4);
          ctx.textAlign = "left";
        } else {
          ctx.fillText("(" + b.ee + "," + b.eo + ")", px + rad + 4, py + 4);
        }
      });

      ctx.fillStyle = c.fg;
      ctx.font = "600 13.5px " + c.fontUi;
      ctx.fillText("Tick parity: " + (phase % 2 === 0 ? "even step (E_e, E_o)" : "odd step w (E_o, E_e)"), padL, 20);
      ctx.fillStyle = c.muted;
      ctx.font = "13px " + c.fontMono;
      ctx.fillText("E_e (even ticks)", padL + pw * 0.4, h - 14);
      ctx.fillText("E_o", 12, padT + ph * 0.5);

      readout.innerHTML =
        "<div class='hd-kv'><span>Selection</span><strong>" + escapeHtml(filterName) + " (" + shown + " roots)</strong></div>" +
        "<div class='hd-kv'><span>" + escapeHtml(hw("hd.lbl_rest_moving")) + "</span><strong>" + (shown - moving) + " rest · " + moving + " moving</strong></div>" +
        "<div class='hd-kv'><span>Tick action</span><strong>" + (phase % 2 === 0 ? "E_e, E_o" : "E_o, E_e (swapped)") + "</strong></div>" +
        "<div class='hd-kv'><span>Mass m² = 4 E_e E_o</span><strong>" + escapeHtml(hw("hd.lbl_kept_tick")) + "</strong></div>";
    }

    multSel.addEventListener("change", function () { filterName = multSel.value; draw(); });
    stepBtn.addEventListener("click", function () { isPaused = true; playBtn.textContent = "Play"; phase++; draw(); });
    playBtn.addEventListener("click", function () { isPaused = !isPaused; playBtn.textContent = isPaused ? "Play" : "Pause"; });
    currentStepFn = function (k) { isPaused = true; playBtn.textContent = "Play"; phase = k; draw(); };

    draw();
    typesetMath(stageEl);
    activeTimer = setInterval(function () {
      if (!isPaused) { phase++; draw(); }
    }, 900);
  }

  // ---- Kind 2: bit-strip (Modulation at E9) ----
  function renderBitStrip(cell, data) {
    var rootIdx = 0;
    var cursor = 0;
    isPaused = false;

    var optionsHtml = data.roots
      .map(function (r, idx) {
        return "<option value='" + idx + "'>" + escapeHtml(r.description) + "</option>";
      })
      .join("");

    stageEl.innerHTML = pictureShellHtml(
      cell.title || hw("hd.v_time_waves_title"),
      cell.subtitle || hw("hd.v_time_waves_sub"),
      cell,
      "<button type='button' id='hd-play-btn' class='hd-btn'>Pause</button>" +
      "<button type='button' id='hd-step-btn' class='hd-btn'>" + escapeHtml(hw("hd.btn_step_tick")) + "</button>" +
      "<label>Root: <select id='hd-wave-sel'>" + optionsHtml + "</select></label>",
      "hd-waves-cv",
      660,
      460
    );

    var cv = document.getElementById("hd-waves-cv");
    var playBtn = document.getElementById("hd-play-btn");
    var stepBtn = document.getElementById("hd-step-btn");
    var waveSel = document.getElementById("hd-wave-sel");
    var readout = document.getElementById("hd-stage-readout");

    function draw() {
      var info = prepCanvas(cv, 660, 460, 400);
      var ctx = info.ctx, w = info.w, h = info.h, c = info.colors;

      ctx.clearRect(0, 0, w, h);
      ctx.fillStyle = c.bg;
      ctx.fillRect(0, 0, w, h);

      var rt = data.roots[rootIdx];
      var padL = 96, padR = 16;
      var plotW = w - padL - padR;
      var colW = plotW / data.day;
      var lanes = [
        { label: "Total g_t", vals: rt.bits, color: c.fg, maxAbs: 1.3 },
        { label: "Steady (1)", vals: rt.carriers["1"], color: c.muted, maxAbs: 1.3 },
        { label: "Clock 2", vals: rt.carriers["2"], color: c.warn, maxAbs: 1.3 },
        { label: "Clock 3", vals: rt.carriers["3"], color: c.ok, maxAbs: 1.3 },
        { label: "Clock 5", vals: rt.carriers["5"], color: c.acc, maxAbs: 1.3 },
      ];

      var laneH = (h - 46) / lanes.length;
      lanes.forEach(function (ln, li) {
        var topY = 26 + li * laneH;
        var midY = topY + laneH * 0.56;
        var ampScale = laneH * 0.34 / ln.maxAbs;

        ctx.strokeStyle = c.line;
        ctx.lineWidth = 1;
        ctx.beginPath();
        ctx.moveTo(padL, midY);
        ctx.lineTo(w - padR, midY);
        ctx.stroke();

        ctx.fillStyle = ln.color;
        ctx.font = "600 13px " + c.fontUi;
        ctx.fillText(ln.label, 12, midY + 4);

        ctx.strokeStyle = ln.color;
        ctx.lineWidth = li === 0 ? 2.1 : 1.7;
        ctx.beginPath();
        for (var t = 0; t < data.day; t++) {
          var px = padL + (t + 0.5) * colW;
          var py = midY - ln.vals[t] * ampScale;
          if (t === 0) ctx.moveTo(px, py);
          else ctx.lineTo(px, py);
        }
        ctx.stroke();

        for (var t2 = 0; t2 < data.day; t2++) {
          var cx2 = padL + (t2 + 0.5) * colW;
          var cy2 = midY - ln.vals[t2] * ampScale;
          ctx.fillStyle = t2 === cursor ? c.warn : ln.color;
          ctx.beginPath();
          ctx.arc(cx2, cy2, t2 === cursor ? 4.5 : 2.3, 0, Math.PI * 2);
          ctx.fill();
        }
      });

      var curX = padL + (cursor + 0.5) * colW;
      ctx.strokeStyle = c.warn;
      ctx.setLineDash([4, 4]);
      ctx.beginPath();
      ctx.moveTo(curX, 20);
      ctx.lineTo(curX, h - 18);
      ctx.stroke();
      ctx.setLineDash([]);

      ctx.fillStyle = c.fg;
      ctx.font = "600 13px " + c.fontUi;
      ctx.fillText(rt.name + " · tick t = " + cursor + " · period " + rt.period, padL, 16);

      var b = rt.brightness;
      readout.innerHTML =
        "<div class='hd-kv'><span>Day sums</span><strong>f = " + rt.f + ", s₂ = " + rt.s2 + ", period = " + rt.period + "</strong></div>" +
        "<div class='hd-kv'><span>b₁ (steady)</span><strong>" + b["1"].num + "/" + b["1"].den + "</strong></div>" +
        "<div class='hd-kv'><span>b₂, b₃, b₅</span><strong>" + b["2"].num + "/" + b["2"].den + " · " + b["3"].num + "/" + b["3"].den + " · " + b["5"].num + "/" + b["5"].den + "</strong></div>" +
        "<div class='hd-kv'><span>Sum ∑b_d</span><strong>2 (exact)</strong></div>";
    }

    waveSel.addEventListener("change", function () { rootIdx = parseInt(waveSel.value, 10); cursor = 0; draw(); });
    stepBtn.addEventListener("click", function () { isPaused = true; playBtn.textContent = "Play"; cursor = (cursor + 1) % data.day; draw(); });
    playBtn.addEventListener("click", function () { isPaused = !isPaused; playBtn.textContent = isPaused ? "Play" : "Pause"; });
    currentStepFn = function (k) { isPaused = true; playBtn.textContent = "Play"; cursor = (k * 4) % data.day; draw(); };

    draw();
    typesetMath(stageEl);
    activeTimer = setInterval(function () {
      if (!isPaused) { cursor = (cursor + 1) % data.day; draw(); }
    }, 280);
  }

  // ---- Kind 3: block-235 (2 x 3 x 5 thirty-tick day block) ----
  function renderBlock235(cell, data) {
    var rootIdx = 0;
    var step = 0;
    var yaw = 0.55;
    isPaused = false;

    var opts = data.roots.map(function (r, idx) {
      return "<option value='" + idx + "'>" + escapeHtml(r.label) + "</option>";
    }).join("");

    stageEl.innerHTML = pictureShellHtml(
      cell.title || hw("hd.v_day_title"),
      cell.subtitle || hw("hd.v_day_sub"),
      cell,
      "<button type='button' id='hd-play-btn' class='hd-btn'>Pause</button>" +
      "<button type='button' id='hd-step-btn' class='hd-btn'>" + escapeHtml(hw("hd.btn_step_tick")) + "</button>" +
      "<label>Root: <select id='hd-blk-sel'>" + opts + "</select></label>",
      "hd-block-cv",
      660,
      460
    );

    var cv = document.getElementById("hd-block-cv");
    var playBtn = document.getElementById("hd-play-btn");
    var stepBtn = document.getElementById("hd-step-btn");
    var blkSel = document.getElementById("hd-blk-sel");
    var readout = document.getElementById("hd-stage-readout");

    function proj3(x, y, z, cx, cy, scale) {
      var ca = Math.cos(yaw); // DRAW-ONLY: 3D view rotation
      var sa = Math.sin(yaw); // DRAW-ONLY: 3D view rotation
      var rx = x * ca - z * sa;
      var rz = x * sa + z * ca;
      var py = y * 0.9 - rz * 0.42;
      return { x: cx + rx * scale, y: cy + py * scale, depth: rz };
    }

    function draw() {
      var info = prepCanvas(cv, 660, 460, 400);
      var ctx = info.ctx, w = info.w, h = info.h, c = info.colors;
      ctx.clearRect(0, 0, w, h);
      ctx.fillStyle = c.bg;
      ctx.fillRect(0, 0, w, h);

      var rt = data.roots[rootIdx];
      var cx = w * 0.36;
      var cy = h * 0.44;
      var scale = Math.min(w, h) * 0.088;

      // Sort 30 cells back-to-front by depth
      var items = data.cells.map(function (cl) {
        var gx = (cl.m5 - 2.0) * 1.15;
        var gy = (cl.m3 - 1.0) * 1.15;
        var gz = (cl.m2 - 0.5) * 1.35;
        var pt = proj3(gx, gy, gz, cx, cy, scale);
        return { cl: cl, pt: pt };
      });
      items.sort(function (a, b) { return a.pt.depth - b.pt.depth; });

      items.forEach(function (it) {
        var t = it.cl.t;
        var visited = t <= step;
        var isNow = t === step;
        var g = rt.bits[t];
        var r = isNow ? 15 : visited ? 11.5 : 8;
        ctx.fillStyle = isNow ? c.warn : visited ? (g > 0 ? c.acc : g < 0 ? c.put : c.muted) : c.panel;
        ctx.strokeStyle = isNow ? c.fg : c.line;
        ctx.lineWidth = isNow ? 2.2 : 1;
        ctx.beginPath();
        ctx.arc(it.pt.x, it.pt.y, r, 0, Math.PI * 2);
        ctx.fill();
        ctx.stroke();
        if (visited) {
          ctx.fillStyle = (g === 0 && !isNow) ? c.fg : c.bg;
          ctx.font = "600 13px " + c.fontMono;
          ctx.fillText(String(t), it.pt.x - (t >= 10 ? 7 : 3.5), it.pt.y + 4);
        }
      });

      ctx.fillStyle = c.fg;
      ctx.font = "600 13.5px " + c.fontUi;
      var curC = data.cells[step];
      ctx.fillText("Tick t = " + step + " -> (" + curC.m2 + ", " + curC.m3 + ", " + curC.m5 + ") mod (2,3,5)", 14, 22);

      // Right side: active clocks panel (1, 2, 3, 5)
      var rx0 = w * 0.68;
      var ry0 = 56;
      ctx.fillStyle = c.fg;
      ctx.font = "600 13.5px " + c.fontUi;
      ctx.fillText("Active clocks (" + rt.name + "):", rx0, ry0);

      [1, 2, 3, 5].forEach(function (d, idx) {
        var yy = ry0 + 30 + idx * 72;
        var br = rt.brightness[String(d)];
        var on = br.num > 0;
        ctx.fillStyle = on ? c.fg : c.muted;
        ctx.font = (on ? "600 " : "") + "13px " + c.fontUi;
        ctx.fillText("w_" + d + " (b_" + d + " = " + br.num + "/" + br.den + ")", rx0, yy);

        // Draw d cells for clock mod d
        var activeSlot = step % d;
        var cw = Math.min(34, (w - rx0 - 20) / d - 4);
        for (var s = 0; s < d; s++) {
          var bx = rx0 + s * (cw + 4);
          var by = yy + 10;
          ctx.fillStyle = (on && s === activeSlot) ? c.warn : on ? c.acc : c.panel;
          ctx.globalAlpha = on ? (s === activeSlot ? 1.0 : 0.32) : 0.45;
          ctx.fillRect(bx, by, cw, 22);
          ctx.globalAlpha = 1.0;
          ctx.strokeStyle = c.line;
          ctx.strokeRect(bx, by, cw, 22);
          ctx.fillStyle = (on && s === activeSlot) ? c.bg : c.fg;
          ctx.font = "13px " + c.fontMono;
          ctx.fillText(String(s), bx + cw * 0.35, by + 16);
        }
      });

      readout.innerHTML =
        "<div class='hd-kv'><span>Chosen root</span><strong>" + escapeHtml(rt.name) + " (period " + rt.period + ")</strong></div>" +
        "<div class='hd-kv'><span>Cell (mod 2, 3, 5)</span><strong>(" + curC.m2 + ", " + curC.m3 + ", " + curC.m5 + ") at t = " + step + "</strong></div>" +
        "<div class='hd-kv'><span>Active clocks</span><strong>" + rt.active_clocks.join(" + ") + "</strong></div>" +
        "<div class='hd-kv'><span>Current bit g_" + step + "</span><strong>" + rt.bits[step] + "</strong></div>";
    }

    blkSel.addEventListener("change", function () { rootIdx = parseInt(blkSel.value, 10); step = 0; draw(); });
    stepBtn.addEventListener("click", function () { isPaused = true; playBtn.textContent = "Play"; step = (step + 1) % data.day; draw(); });
    playBtn.addEventListener("click", function () { isPaused = !isPaused; playBtn.textContent = isPaused ? "Play" : "Pause"; });
    currentStepFn = function (k) { isPaused = true; playBtn.textContent = "Play"; step = (k * 6 + 2) % data.day; draw(); };

    draw();
    typesetMath(stageEl);
    activeTimer = setInterval(function () {
      if (!isPaused) {
        step = (step + 1) % data.day;
        yaw += 0.02;
        draw();
      }
    }, 340);
  }

  // ---- Kind 4: mercator-curve (Projection / Schwarzschild / Lens depth) ----
  function renderMercatorCurve(cell, data) {
    if (cell.mode === "schwarzschild" || data.view === "gravity/projection") {
      renderSchwarzschildCurve(cell, data);
      return;
    }
    if (cell.mode === "lens-depth" || data.view === "mass/lens") {
      renderLensDepthCurve(cell, data);
      return;
    }
    var curClassIdx = 0;
    isPaused = false;
    var optionsHtml = data.classes
      .map(function (cl, idx) {
        return "<option value='" + idx + "'>(" + cl.E_e + ", " + cl.E_o + ") · u = " + cl.u_num + "/" + cl.u_den + " · " + escapeHtml(cl.names.join(", ")) + "</option>";
      })
      .join("");

    stageEl.innerHTML = pictureShellHtml(
      cell.title || hw("hd.v_vel_proj_title"),
      cell.subtitle || hw("hd.v_vel_proj_sub"),
      cell,
      "<button type='button' id='hd-play-btn' class='hd-btn'>Pause</button>" +
      "<button type='button' id='hd-step-btn' class='hd-btn'>Next class</button>" +
      "<label>Count class: <select id='hd-proj-sel'>" + optionsHtml + "</select></label>",
      "hd-proj-cv",
      660,
      400
    );

    var cv = document.getElementById("hd-proj-cv");
    var playBtn = document.getElementById("hd-play-btn");
    var stepBtn = document.getElementById("hd-step-btn");
    var projSel = document.getElementById("hd-proj-sel");
    var readout = document.getElementById("hd-stage-readout");

    function draw() {
      var info = prepCanvas(cv, 660, 400, 360);
      var ctx = info.ctx, w = info.w, h = info.h, c = info.colors;
      ctx.clearRect(0, 0, w, h);
      ctx.fillStyle = c.bg;
      ctx.fillRect(0, 0, w, h);

      var padL = 52, padR = 24, padT = 26, padB = 42;
      var pw = w - padL - padR, ph = h - padT - padB;
      var phiMax = 2.1;
      function xOf(phi) { return padL + ((phi + phiMax) / (2 * phiMax)) * pw; }
      function yOf(u) { return padT + ((1 - u) / 2) * ph; }

      ctx.strokeStyle = c.line;
      ctx.lineWidth = 1;
      ctx.strokeRect(padL, padT, pw, ph);
      ctx.beginPath();
      ctx.moveTo(xOf(0), padT); ctx.lineTo(xOf(0), padT + ph);
      ctx.moveTo(padL, yOf(0)); ctx.lineTo(padL + pw, yOf(0));
      ctx.stroke();

      ctx.strokeStyle = c.acc;
      ctx.lineWidth = 2.4;
      ctx.beginPath();
      data.curve.forEach(function (pt, idx) {
        var px = xOf(pt.phi), py = yOf(pt.u);
        if (idx === 0) ctx.moveTo(px, py);
        else ctx.lineTo(px, py);
      });
      ctx.stroke();

      var hx = xOf(data.hinge.phi), hy = yOf(data.hinge.u);
      ctx.strokeStyle = c.put;
      ctx.lineWidth = 2;
      ctx.beginPath();
      ctx.arc(hx, hy, 6.5, 0, Math.PI * 2);
      ctx.stroke();
      ctx.fillStyle = c.put;
      ctx.font = "600 13px " + c.fontUi;
      ctx.fillText("u = −1/4 (1/α = 128)", hx + 10, hy + 16);

      data.classes.forEach(function (cl, idx) {
        var px = xOf(cl.phi), py = yOf(cl.u);
        var isSel = idx === curClassIdx;
        ctx.fillStyle = isSel ? c.warn : c.fg;
        ctx.beginPath();
        ctx.arc(px, py, isSel ? 6.5 : 3.5, 0, Math.PI * 2);
        ctx.fill();
      });

      var cur = data.classes[curClassIdx];
      ctx.fillStyle = c.fg;
      ctx.font = "600 13px " + c.fontUi;
      ctx.fillText("Class (" + cur.E_e + ", " + cur.E_o + "): u = " + cur.u_num + "/" + cur.u_den + ", φ = " + cur.phi.toFixed(3), padL + 8, padT + 18);
      ctx.fillStyle = c.muted;
      ctx.font = "13px " + c.fontMono;
      ctx.fillText("φ (rapidity)", padL + pw * 0.44, h - 12);
      ctx.fillText("u", 16, padT + ph * 0.5);

      readout.innerHTML =
        "<div class='hd-kv'><span>Sides (E_e, E_o)</span><strong>(" + cur.E_e + ", " + cur.E_o + ") · " + cur.count + " roots</strong></div>" +
        "<div class='hd-kv'><span>u = ω − α</span><strong>" + cur.u_num + "/" + cur.u_den + " = " + cur.u.toFixed(4) + "</strong></div>" +
        "<div class='hd-kv'><span>" + escapeHtml(hw("hd.lbl_clock_ruler")) + "</span><strong>N = " + cur.N.toFixed(4) + ", ψ² = " + cur.psi2.toFixed(4) + "</strong></div>" +
        "<div class='hd-kv'><span>" + escapeHtml(hw("hd.lbl_angle_rap")) + "</span><strong>θ = " + cur.theta.toFixed(4) + ", φ = " + cur.phi.toFixed(4) + "</strong></div>";
    }

    projSel.addEventListener("change", function () { curClassIdx = parseInt(projSel.value, 10); draw(); });
    stepBtn.addEventListener("click", function () { isPaused = true; playBtn.textContent = "Play"; curClassIdx = (curClassIdx + 1) % data.classes.length; projSel.value = String(curClassIdx); draw(); });
    playBtn.addEventListener("click", function () { isPaused = !isPaused; playBtn.textContent = isPaused ? "Play" : "Pause"; });
    currentStepFn = function (k) { isPaused = true; playBtn.textContent = "Play"; curClassIdx = k % data.classes.length; projSel.value = String(curClassIdx); draw(); };

    draw();
    typesetMath(stageEl);
    activeTimer = setInterval(function () {
      if (!isPaused) { curClassIdx = (curClassIdx + 1) % data.classes.length; projSel.value = String(curClassIdx); draw(); }
    }, 1100);
  }

  function renderSchwarzschildCurve(cell, data) {
    var outerPts = data.curve.filter(function (p) { return p.rho_over_M > data.horizon_rho_over_M; });
    var idx = Math.min(18, outerPts.length - 1);
    var dir = -1;
    isPaused = false;

    stageEl.innerHTML = pictureShellHtml(
      cell.title || hw("hd.v_schw_title"),
      cell.subtitle || hw("hd.v_schw_sub"),
      cell,
      "<button type='button' id='hd-play-btn' class='hd-btn'>Pause</button>" +
      "<button type='button' id='hd-step-btn' class='hd-btn'>Step ρ/M</button>" +
      "<label>" + escapeHtml(hw("hd.lbl_radius")) + " <input type='range' id='hd-schw-slider' min='0' max='" + (outerPts.length - 1) + "' value='" + idx + "'></label>",
      "hd-schw-cv",
      660,
      400
    );

    var cv = document.getElementById("hd-schw-cv");
    var playBtn = document.getElementById("hd-play-btn");
    var stepBtn = document.getElementById("hd-step-btn");
    var slider = document.getElementById("hd-schw-slider");
    var readout = document.getElementById("hd-stage-readout");

    function draw() {
      var info = prepCanvas(cv, 660, 400, 360);
      var ctx = info.ctx, w = info.w, h = info.h, c = info.colors;
      ctx.clearRect(0, 0, w, h);
      ctx.fillStyle = c.bg;
      ctx.fillRect(0, 0, w, h);

      var padL = 52, padR = 24, padT = 28, padB = 44;
      var pw = w - padL - padR, ph = h - padT - padB;
      var xMax = 4.2, yMin = -0.6, yMax = 4.5;
      function xOf(r) { return padL + (r / xMax) * pw; }
      function yOf(v) { return padT + (1 - (Math.min(yMax, Math.max(yMin, v)) - yMin) / (yMax - yMin)) * ph; }

      ctx.strokeStyle = c.line;
      ctx.strokeRect(padL, padT, pw, ph);
      ctx.beginPath();
      ctx.moveTo(padL, yOf(0)); ctx.lineTo(padL + pw, yOf(0));
      ctx.stroke();

      // Horizon line rho/M = 0.5
      var hx = xOf(0.5);
      ctx.strokeStyle = c.warn;
      ctx.setLineDash([5, 4]);
      ctx.beginPath(); ctx.moveTo(hx, padT); ctx.lineTo(hx, padT + ph); ctx.stroke();
      ctx.setLineDash([]);
      ctx.fillStyle = c.warn;
      ctx.font = "600 13px " + c.fontUi;
      ctx.fillText("horizon ρ = M/2", hx + 6, padT + 18);

      // Clock N(rho)
      ctx.strokeStyle = c.acc;
      ctx.lineWidth = 2.2;
      ctx.beginPath();
      outerPts.forEach(function (pt, i) {
        var px = xOf(pt.rho_over_M), py = yOf(pt.N);
        if (i === 0) ctx.moveTo(px, py); else ctx.lineTo(px, py);
      });
      ctx.stroke();

      // Ruler psi^2(rho)
      ctx.strokeStyle = c.ok;
      ctx.lineWidth = 2.0;
      ctx.beginPath();
      outerPts.forEach(function (pt, i) {
        var px = xOf(pt.rho_over_M), py = yOf(pt.psi2);
        if (i === 0) ctx.moveTo(px, py); else ctx.lineTo(px, py);
      });
      ctx.stroke();

      var cur = outerPts[idx];
      var mir = cur.mirror_rho_over_M;
      ctx.fillStyle = c.acc;
      ctx.beginPath(); ctx.arc(xOf(cur.rho_over_M), yOf(cur.N), 6, 0, Math.PI * 2); ctx.fill();
      ctx.fillStyle = c.ok;
      ctx.beginPath(); ctx.arc(xOf(cur.rho_over_M), yOf(cur.psi2), 5.5, 0, Math.PI * 2); ctx.fill();
      // Mirror point inside horizon on zero line
      ctx.fillStyle = c.put;
      ctx.beginPath(); ctx.arc(xOf(mir), yOf(0), 6, 0, Math.PI * 2); ctx.fill();
      ctx.beginPath(); ctx.arc(xOf(cur.rho_over_M), yOf(0), 5, 0, Math.PI * 2); ctx.fill();

      ctx.fillStyle = c.acc; ctx.font = "600 13px " + c.fontUi;
      ctx.fillText("N (clock)", w - 120, padT + 22);
      ctx.fillStyle = c.ok;
      ctx.fillText("ψ² (ruler)", w - 120, padT + 42);
      ctx.fillStyle = c.put;
      ctx.fillText("ρ & mirror M²/4ρ", w - 150, padT + 62);

      ctx.fillStyle = c.muted; ctx.font = "13px " + c.fontMono;
      ctx.fillText("ρ / M", padL + pw * 0.45, h - 12);

      readout.innerHTML =
        "<div class='hd-kv'><span>Radius ρ / M</span><strong>" + cur.rho_over_M.toFixed(3) + " (mirror " + mir.toFixed(3) + ")</strong></div>" +
        "<div class='hd-kv'><span>Clock N</span><strong>" + cur.N.toFixed(4) + "</strong></div>" +
        "<div class='hd-kv'><span>Ruler ψ²</span><strong>" + cur.psi2.toFixed(4) + "</strong></div>" +
        "<div class='hd-kv'><span>Areal radius R / M</span><strong>" + cur.R_over_M.toFixed(4) + "</strong></div>";
    }

    slider.addEventListener("input", function () { isPaused = true; playBtn.textContent = "Play"; idx = parseInt(slider.value, 10); draw(); });
    stepBtn.addEventListener("click", function () { isPaused = true; playBtn.textContent = "Play"; idx = (idx + 3) % outerPts.length; slider.value = String(idx); draw(); });
    playBtn.addEventListener("click", function () { isPaused = !isPaused; playBtn.textContent = isPaused ? "Play" : "Pause"; });
    currentStepFn = function (k) { isPaused = true; playBtn.textContent = "Play"; idx = (k * 8) % outerPts.length; slider.value = String(idx); draw(); };

    draw();
    typesetMath(stageEl);
    activeTimer = setInterval(function () {
      if (!isPaused) {
        idx += dir;
        if (idx <= 0 || idx >= outerPts.length - 1) dir = -dir;
        slider.value = String(idx);
        draw();
      }
    }, 180);
  }

  function renderLensDepthCurve(cell, data) {
    var idx = 10;
    var dir = 1;
    isPaused = false;

    stageEl.innerHTML = pictureShellHtml(
      cell.title || hw("hd.v_lens_depth_title"),
      cell.subtitle || hw("hd.v_lens_depth_sub"),
      cell,
      "<button type='button' id='hd-play-btn' class='hd-btn'>Pause</button>" +
      "<button type='button' id='hd-step-btn' class='hd-btn'>Step y</button>" +
      "<label>" + escapeHtml(hw("hd.lbl_depth")) + " <input type='range' id='hd-lensd-slider' min='0' max='" + (data.curve.length - 1) + "' value='" + idx + "'></label>",
      "hd-lensd-cv",
      660,
      400
    );

    var cv = document.getElementById("hd-lensd-cv");
    var playBtn = document.getElementById("hd-play-btn");
    var stepBtn = document.getElementById("hd-step-btn");
    var slider = document.getElementById("hd-lensd-slider");
    var readout = document.getElementById("hd-stage-readout");

    function draw() {
      var info = prepCanvas(cv, 660, 400, 360);
      var ctx = info.ctx, w = info.w, h = info.h, c = info.colors;
      ctx.clearRect(0, 0, w, h);
      ctx.fillStyle = c.bg;
      ctx.fillRect(0, 0, w, h);

      var padL = 50, padR = 24, padT = 28, padB = 42;
      var pw = w - padL - padR, ph = h - padT - padB;
      var yMax = 3.0;
      function xOf(y) { return padL + (y / yMax) * pw; }
      function yOf(v) { return padT + (1 - v / 1.08) * ph; }

      ctx.strokeStyle = c.line;
      ctx.strokeRect(padL, padT, pw, ph);

      var series = [
        { label: "w₁ = 1", fn: function (p) { return p.weights["1"]; }, color: c.muted },
        { label: "I(y) = sech² y", fn: function (p) { return p.fisher; }, color: c.fg },
        { label: "w₂ = sech⁴ y", fn: function (p) { return p.weights["2"]; }, color: c.warn },
        { label: "w₃ = sech⁶ y", fn: function (p) { return p.weights["3"]; }, color: c.ok },
        { label: "w₅ = sech¹⁰ y", fn: function (p) { return p.weights["5"]; }, color: c.acc },
        { label: "h(y) entropy", fn: function (p) { return p.entropy; }, color: c.put },
      ];

      series.forEach(function (s, si) {
        ctx.strokeStyle = s.color;
        ctx.lineWidth = 2;
        ctx.beginPath();
        data.curve.forEach(function (pt, i) {
          var px = xOf(pt.y), py = yOf(s.fn(pt));
          if (i === 0) ctx.moveTo(px, py); else ctx.lineTo(px, py);
        });
        ctx.stroke();
        ctx.fillStyle = s.color;
        ctx.font = "600 13px " + c.fontUi;
        ctx.fillText(s.label, w - 155, padT + 20 + si * 18);
      });

      var cur = data.curve[idx];
      var cx = xOf(cur.y);
      ctx.strokeStyle = c.fg;
      ctx.setLineDash([4, 4]);
      ctx.beginPath(); ctx.moveTo(cx, padT); ctx.lineTo(cx, padT + ph); ctx.stroke();
      ctx.setLineDash([]);

      series.forEach(function (s) {
        ctx.fillStyle = s.color;
        ctx.beginPath(); ctx.arc(cx, yOf(s.fn(cur)), 4.5, 0, Math.PI * 2); ctx.fill();
      });

      ctx.fillStyle = c.muted; ctx.font = "13px " + c.fontMono;
      ctx.fillText("depth y", padL + pw * 0.45, h - 12);

      readout.innerHTML =
        "<div class='hd-kv'><span>Depth y (u = tanh y)</span><strong>y = " + cur.y.toFixed(2) + " · u = " + cur.u.toFixed(4) + "</strong></div>" +
        "<div class='hd-kv'><span>Weights w₂, w₃, w₅</span><strong>" + cur.weights["2"].toFixed(3) + " · " + cur.weights["3"].toFixed(3) + " · " + cur.weights["5"].toFixed(3) + "</strong></div>" +
        "<div class='hd-kv'><span>Entropy h(y)</span><strong>" + cur.entropy.toFixed(4) + " nats</strong></div>" +
        "<div class='hd-kv'><span>Fisher I(y)</span><strong>" + cur.fisher.toFixed(4) + "</strong></div>";
    }

    slider.addEventListener("input", function () { isPaused = true; playBtn.textContent = "Play"; idx = parseInt(slider.value, 10); draw(); });
    stepBtn.addEventListener("click", function () { isPaused = true; playBtn.textContent = "Play"; idx = (idx + 5) % data.curve.length; slider.value = String(idx); draw(); });
    playBtn.addEventListener("click", function () { isPaused = !isPaused; playBtn.textContent = isPaused ? "Play" : "Pause"; });
    currentStepFn = function (k) { isPaused = true; playBtn.textContent = "Play"; idx = (k * 12) % data.curve.length; slider.value = String(idx); draw(); };

    draw();
    typesetMath(stageEl);
    activeTimer = setInterval(function () {
      if (!isPaused) {
        idx += dir;
        if (idx <= 0 || idx >= data.curve.length - 1) dir = -dir;
        slider.value = String(idx);
        draw();
      }
    }, 160);
  }

  // ---- Kind 5: links-cone (Spacetime at E12) ----
  function renderLinksCone(cell, data) {
    var angle = 0.55;
    var caseIdx = 0;
    isPaused = false;

    var optionsHtml = data.readings
      .map(function (r, idx) {
        return "<option value='" + idx + "'>" + escapeHtml(r.label) + "</option>";
      })
      .join("");

    stageEl.innerHTML = pictureShellHtml(
      cell.title || hw("hd.v_light_screen_title"),
      cell.subtitle || hw("hd.v_light_screen_sub"),
      cell,
      "<button type='button' id='hd-play-btn' class='hd-btn'>Pause</button>" +
      "<button type='button' id='hd-step-btn' class='hd-btn'>Rotate +45°</button>" +
      "<label>" + escapeHtml(hw("hd.lbl_step_reading")) + " <select id='hd-link-sel'>" + optionsHtml + "</select></label>",
      "hd-screen-cv",
      660,
      400
    );

    var cv = document.getElementById("hd-screen-cv");
    var playBtn = document.getElementById("hd-play-btn");
    var stepBtn = document.getElementById("hd-step-btn");
    var linkSel = document.getElementById("hd-link-sel");
    var readout = document.getElementById("hd-stage-readout");

    function proj3(x, y, z, cx, cy, scale) {
      var ca = Math.cos(angle); // DRAW-ONLY: 3D view rotation
      var sa = Math.sin(angle); // DRAW-ONLY: 3D view rotation
      var rx = x * ca - z * sa;
      var rz = x * sa + z * ca;
      var ry = y * 0.92 - rz * 0.36;
      return { x: cx + rx * scale, y: cy - ry * scale };
    }

    function draw() {
      var info = prepCanvas(cv, 660, 400, 360);
      var ctx = info.ctx, w = info.w, h = info.h, c = info.colors;
      ctx.clearRect(0, 0, w, h);
      ctx.fillStyle = c.bg;
      ctx.fillRect(0, 0, w, h);

      var cx = w * 0.34, cy = h * 0.52, scale = Math.min(w, h) * 0.25;
      var tips = [];
      for (var j = 0; j < 4; j++) {
        var col = data.screen_links[j];
        var p = proj3(col[1], col[2], col[3], cx, cy, scale);
        tips.push(p);
      }

      ctx.strokeStyle = c.line;
      ctx.lineWidth = 1;
      for (var a = 0; a < 4; a++) {
        for (var b = a + 1; b < 4; b++) {
          ctx.beginPath(); ctx.moveTo(tips[a].x, tips[a].y); ctx.lineTo(tips[b].x, tips[b].y); ctx.stroke();
        }
      }

      for (var j2 = 0; j2 < 4; j2++) {
        ctx.strokeStyle = j2 === 0 ? c.warn : c.acc;
        ctx.lineWidth = j2 === 0 ? 2.6 : 1.8;
        ctx.beginPath(); ctx.moveTo(cx, cy); ctx.lineTo(tips[j2].x, tips[j2].y); ctx.stroke();
        ctx.fillStyle = j2 === 0 ? c.warn : c.acc;
        ctx.beginPath(); ctx.arc(tips[j2].x, tips[j2].y, 5, 0, Math.PI * 2); ctx.fill();
        ctx.font = "600 13px " + c.fontUi;
        ctx.fillText("e_" + j2, tips[j2].x + 7, tips[j2].y - 6);
      }

      var rd = data.readings[caseIdx];
      var rp = proj3(rd.point[1], rd.point[2], rd.point[3], cx, cy, scale * 0.85);
      ctx.strokeStyle = c.ok;
      ctx.lineWidth = 2.8;
      ctx.beginPath(); ctx.moveTo(cx, cy); ctx.lineTo(rp.x, rp.y); ctx.stroke();
      ctx.fillStyle = c.ok;
      ctx.beginPath(); ctx.arc(rp.x, rp.y, 6, 0, Math.PI * 2); ctx.fill();

      var gx = w * 0.64, gy = 56;
      ctx.fillStyle = c.fg; ctx.font = "600 13.5px " + c.fontUi;
      ctx.fillText(hw("hd.lbl_gram"), gx, gy);
      ctx.font = "13px " + c.fontMono;
      data.gram.forEach(function (row, ri) {
        ctx.fillStyle = c.fg;
        ctx.fillText("[ " + row.map(function (v) { return v >= 0 ? " " + v : String(v); }).join(" ") + " ]", gx, gy + 28 + ri * 22);
      });
      ctx.fillStyle = c.muted; ctx.font = "13px " + c.fontUi;
      ctx.fillText("Eigenvalues: " + data.eigenvalues.join(", "), gx, gy + 130);
      ctx.fillText("Signature: (" + data.signature.join(", ") + ")", gx, gy + 152);
      ctx.fillText("Reading: " + rd.kind + " (q = " + rd.q.toFixed(3) + ")", gx, gy + 184);

      readout.innerHTML =
        "<div class='hd-kv'><span>" + escapeHtml(hw("hd.lbl_obs_norm")) + "</span><strong>(" + data.signature.join(", ") + ") · ⟨w,w⟩ = " + data.observer_time_norm + "</strong></div>" +
        "<div class='hd-kv'><span>" + escapeHtml(hw("hd.lbl_selected_step")) + "</span><strong>" + escapeHtml(rd.label) + " → " + rd.kind + "</strong></div>" +
        "<div class='hd-kv'><span>Point (t, x, y, z)</span><strong>(" + rd.point.map(function (v) { return v.toFixed(2); }).join(", ") + ")</strong></div>" +
        "<div class='hd-kv'><span>|x| vs |t|</span><strong>" + rd.r_norm.toFixed(2) + " vs " + Math.abs(rd.point[0]).toFixed(2) + "</strong></div>";
    }

    linkSel.addEventListener("change", function () { caseIdx = parseInt(linkSel.value, 10); draw(); });
    stepBtn.addEventListener("click", function () { isPaused = true; playBtn.textContent = "Play"; angle += 0.785; draw(); });
    playBtn.addEventListener("click", function () { isPaused = !isPaused; playBtn.textContent = isPaused ? "Play" : "Pause"; });
    currentStepFn = function (k) { isPaused = true; playBtn.textContent = "Play"; angle = 0.55 + k * 0.7; draw(); };

    draw();
    typesetMath(stageEl);
    activeTimer = setInterval(function () {
      if (!isPaused) { angle += 0.04; draw(); }
    }, 60);
  }

  // ---- Kind 6: koide-wheel (run 2609) ----
  function renderKoideWheel(cell, data) {
    var mode = "leptons";
    var stepIdx = data.lepton_step_index;
    isPaused = true;

    stageEl.innerHTML = pictureShellHtml(
      cell.title || hw("hd.koide_title"),
      cell.subtitle || hw("hd.koide_sub", { phase: data.phase_exact }),
      cell,
      "<button type='button' id='hd-koide-lep' class='hd-btn is-active'>" + escapeHtml(hw("hd.koide_btn_lep", { phase: data.phase_exact })) + "</button>" +
      "<button type='button' id='hd-koide-other' class='hd-btn'>" + escapeHtml(hw("hd.koide_btn_other")) + "</button>" +
      "<span id='hd-koide-other-ctl' class='hd-koide-other-ctl'>" +
      "<button type='button' id='hd-play-btn' class='hd-btn'>Play</button>" +
      "<button type='button' id='hd-step-btn' class='hd-btn'>Step δ</button>" +
      "<label>" + escapeHtml(hw("hd.koide_slider_lbl")) + " <input type='range' id='hd-koide-slider' min='0' max='" + (data.delta_steps.length - 1) + "' value='" + stepIdx + "'></label>" +
      "</span>",
      "hd-koide-cv",
      660,
      480
    );

    var cv = document.getElementById("hd-koide-cv");
    var lepBtn = document.getElementById("hd-koide-lep");
    var otherBtn = document.getElementById("hd-koide-other");
    var otherCtl = document.getElementById("hd-koide-other-ctl");
    var playBtn = document.getElementById("hd-play-btn");
    var stepBtn = document.getElementById("hd-step-btn");
    var slider = document.getElementById("hd-koide-slider");
    var readout = document.getElementById("hd-stage-readout");

    function fmtPct(rel) {
      var pct = rel * 100;
      var s = Math.abs(pct) < 0.01 ? pct.toFixed(4) : pct.toFixed(2);
      return (pct >= 0 ? "+" : "") + s + "%";
    }

    function syncModeUi() {
      lepBtn.classList.toggle("is-active", mode === "leptons");
      otherBtn.classList.toggle("is-active", mode !== "leptons");
      otherCtl.style.opacity = mode === "leptons" ? "0.75" : "1";
    }

    function draw() {
      syncModeUi();
      var info = prepCanvas(cv, 660, 480, 420);
      var ctx = info.ctx, w = info.w, h = info.h, c = info.colors;
      ctx.clearRect(0, 0, w, h);
      ctx.fillStyle = c.bg;
      ctx.fillRect(0, 0, w, h);

      var st = data.delta_steps[stepIdx];
      var atLeptons = mode === "leptons" || st.is_lepton;
      var cx = w * 0.25, cy = h * 0.42, rad = Math.min(w * 0.155, h * 0.23);

      // Triangle vertices & stay loops + cycle arrows
      var pts = data.vertices.map(function (v) {
        return { family: v.family, x: cx + v.x * rad, y: cy + v.y * rad, ux: v.x, uy: v.y };
      });

      for (var i = 0; i < 3; i++) {
        var a = pts[i], b = pts[(i + 1) % 3];
        ctx.strokeStyle = c.acc;
        ctx.lineWidth = 2.4;
        ctx.beginPath(); ctx.moveTo(a.x, a.y); ctx.lineTo(b.x, b.y); ctx.stroke();
        ctx.fillStyle = c.acc;
        drawArrowHead(ctx, a.x, a.y, (a.x + b.x * 2) / 3, (a.y + b.y * 2) / 3, 7);

        var lx = a.x + a.ux * 24, ly = a.y + a.uy * 24;
        ctx.strokeStyle = c.ok;
        ctx.lineWidth = 2;
        ctx.beginPath(); ctx.arc(lx, ly, 11, 0, Math.PI * 2); ctx.stroke();
      }

      pts.forEach(function (p) {
        ctx.fillStyle = c.bg;
        ctx.strokeStyle = c.fg;
        ctx.lineWidth = 2;
        ctx.beginPath(); ctx.arc(p.x, p.y, 15, 0, Math.PI * 2); ctx.fill(); ctx.stroke();
        ctx.fillStyle = c.fg;
        ctx.font = "600 13px " + c.fontUi;
        ctx.fillText("F" + p.family, p.x - 8, p.y + 5);
      });

      ctx.fillStyle = c.fg;
      ctx.font = "600 13px " + c.fontUi;
      ctx.fillText("T = d·1 + cP + c̄P⁻¹", 16, 22);
      ctx.fillStyle = atLeptons ? c.ok : c.warn;
      if (atLeptons) {
        drawSubText(
          ctx,
          [["δ = σ", false], ["e", true], [" σ", false], ["o", true], [" = " + data.phase_exact + " = " + st.delta.toFixed(4) + " (leptons)", false]],
          16,
          h - 18,
          13,
          c.fontUi,
          "600"
        );
      } else {
        ctx.fillText(
          hw("hd.lbl_other_phase") + " δ = " + st.delta.toFixed(4) + " " + hw("hd.lbl_not_lepton"),
          16,
          h - 18
        );
      }

      // Right side: equipartition + lepton mass ratios vs PDG + three modes
      var rx0 = w * 0.50, rw = w * 0.46;
      ctx.fillStyle = c.fg;
      ctx.font = "600 13px " + c.fontUi;
      ctx.fillText("Equipartition (Q = " + st.Q.toFixed(4) + " = 2/3):", rx0, 26);

      var barW = rw * 0.36;
      ctx.fillStyle = c.ok;
      ctx.fillRect(rx0, 38, barW, 14);
      ctx.fillStyle = c.acc;
      ctx.fillRect(rx0, 56, barW, 14);
      ctx.fillStyle = c.fg;
      ctx.font = "13px " + c.fontUi;
      ctx.fillText("stay 3d² = " + data.staying_weight.toFixed(1), rx0 + barW + 8, 50);
      ctx.fillText("move 6|c|² = " + data.moving_weight.toFixed(1), rx0 + barW + 8, 68);

      var rMuE = mode === "leptons" ? data.lepton_ratios.mu_over_e : st.mu_over_e;
      var rTauMu = mode === "leptons" ? data.lepton_ratios.tau_over_mu : st.tau_over_mu;
      var mMuE = data.measured_ratios.mu_over_e;
      var mTauMu = data.measured_ratios.tau_over_mu;
      var devMuE = (rMuE / mMuE) - 1;
      var devTauMu = (rTauMu / mTauMu) - 1;

      ctx.fillStyle = c.fg;
      ctx.font = "600 13px " + c.fontUi;
      ctx.fillText(
        atLeptons ? hw("hd.koide_ratios_lep") : hw("hd.koide_ratios_other"),
        rx0,
        98
      );
      ctx.fillStyle = atLeptons ? c.ok : c.fg;
      drawSubText(
        ctx,
        [["m", false], ["μ", true], ["/m", false], ["e", true], [": " + rMuE.toFixed(3) + " vs " + mMuE.toFixed(3) + " (" + fmtPct(devMuE) + ")", false]],
        rx0,
        120,
        13,
        c.fontMono,
        ""
      );
      drawSubText(
        ctx,
        [["m", false], ["τ", true], ["/m", false], ["μ", true], [": " + rTauMu.toFixed(3) + " vs " + mTauMu.toFixed(3) + " (" + fmtPct(devTauMu) + ")", false]],
        rx0,
        142,
        13,
        c.fontMono,
        ""
      );

      ctx.fillStyle = c.fg;
      ctx.font = "600 13px " + c.fontUi;
      ctx.fillText(hw("hd.koide_modes_lbl"), rx0, 178);

      data.lepton_names.forEach(function (nm, k) {
        var yy = 192 + k * 70;
        var comp = st.masses_MeV[k];
        var pdg = data.measured_masses_MeV[k];
        var cw = Math.max(4, Math.min(rw - 16, (Math.abs(st.roots[k]) / 2.6) * (rw - 16)));
        ctx.fillStyle = atLeptons ? c.ok : c.acc;
        ctx.fillRect(rx0, yy, cw, 15);
        ctx.fillStyle = c.fg;
        ctx.font = "13px " + c.fontMono;
        ctx.fillText(nm + " model: " + comp.toFixed(2) + " MeV", rx0, yy + 32);
        ctx.fillStyle = c.muted;
        ctx.fillText("PDG: " + pdg.toFixed(2) + " MeV", rx0, yy + 50);
      });

      var extraMeta = data.centre_and_arm
        ? "<div class='hd-kv'><span>Events / Triangle</span><strong>s² = " + data.events_s2.toFixed(1) + " · |x|² = " + data.centre_and_arm.x2.toFixed(4) + ", |λ|² = " + data.centre_and_arm.lambda2.toFixed(4) + "</strong></div>"
        : "";
      readout.innerHTML =
        "<div class='hd-kv'><span>Mode / Phase $\\delta$</span><strong>" +
        (atLeptons ? hw("hd.koide_note_lep", { phase: escapeHtml(data.phase_exact), val: st.delta.toFixed(5) }) : hw("hd.koide_note_other", { val: st.delta.toFixed(5) })) +
        "</strong></div>" +
        "<div class='hd-kv'><span>$m_\\mu / m_e$ (ours vs PDG)</span><strong>" + rMuE.toFixed(3) + " vs " + mMuE.toFixed(3) + " (" + fmtPct(devMuE) + ")</strong></div>" +
        "<div class='hd-kv'><span>$m_\\tau / m_\\mu$ (ours vs PDG)</span><strong>" + rTauMu.toFixed(3) + " vs " + mTauMu.toFixed(3) + " (" + fmtPct(devTauMu) + ")</strong></div>" +
        "<div class='hd-kv'><span>Koide $Q$ / Test</span><strong>" + st.Q.toFixed(6) + " (2/3) · <code>" + escapeHtml(data.test_citation) + "</code></strong></div>" +
        extraMeta;
      typesetMath(readout);
    }

    lepBtn.addEventListener("click", function () {
      mode = "leptons";
      isPaused = true;
      playBtn.textContent = "Play";
      stepIdx = data.lepton_step_index;
      slider.value = String(stepIdx);
      draw();
    });
    otherBtn.addEventListener("click", function () {
      mode = "other";
      draw();
    });
    slider.addEventListener("input", function () {
      mode = "other";
      isPaused = true;
      playBtn.textContent = "Play";
      stepIdx = parseInt(slider.value, 10);
      draw();
    });
    stepBtn.addEventListener("click", function () {
      mode = "other";
      isPaused = true;
      playBtn.textContent = "Play";
      stepIdx = (stepIdx + 1) % data.delta_steps.length;
      slider.value = String(stepIdx);
      draw();
    });
    playBtn.addEventListener("click", function () {
      mode = "other";
      isPaused = !isPaused;
      playBtn.textContent = isPaused ? "Play" : "Pause";
      draw();
    });
    currentStepFn = function (k) {
      isPaused = true;
      playBtn.textContent = "Play";
      if (k === 0) {
        mode = "leptons";
        stepIdx = data.lepton_step_index;
      } else {
        mode = "other";
        stepIdx = (data.lepton_step_index + k * 6) % data.delta_steps.length;
      }
      slider.value = String(stepIdx);
      draw();
    };

    draw();
    typesetMath(stageEl);
    activeTimer = setInterval(function () {
      if (!isPaused && mode === "other") {
        stepIdx = (stepIdx + 1) % data.delta_steps.length;
        slider.value = String(stepIdx);
        draw();
      }
    }, 280);
  }

  // ---- Kind 7: rolling-triangle (run 2608) ----
  function renderRollingTriangle(cell, data) {
    var stepIdx = 0;
    isPaused = false;

    stageEl.innerHTML = pictureShellHtml(
      cell.title || hw("hd.v_rolling_title"),
      cell.subtitle || hw("hd.v_rolling_sub"),
      cell,
      "<button type='button' id='hd-play-btn' class='hd-btn'>Pause</button>" +
      "<button type='button' id='hd-step-btn' class='hd-btn'>Step +1 roll</button>",
      "hd-roll-cv",
      660,
      440
    );

    var cv = document.getElementById("hd-roll-cv");
    var playBtn = document.getElementById("hd-play-btn");
    var stepBtn = document.getElementById("hd-step-btn");
    var readout = document.getElementById("hd-stage-readout");

    function draw() {
      var info = prepCanvas(cv, 660, 440, 390);
      var ctx = info.ctx, w = info.w, h = info.h, c = info.colors;
      ctx.clearRect(0, 0, w, h);
      ctx.fillStyle = c.bg;
      ctx.fillRect(0, 0, w, h);

      var st = data.steps[stepIdx];
      var cx = w * 0.29, cy = h * 0.52, rad = Math.min(w * 0.2, h * 0.34);

      // Pentagon outer ring
      var placePos = {};
      ctx.strokeStyle = c.line;
      ctx.lineWidth = 1.5;
      ctx.beginPath();
      data.pentagon.forEach(function (pv, i) {
        var px = cx + pv.x * rad, py = cy + pv.y * rad;
        placePos[pv.place] = { x: px, y: py };
        if (i === 0) ctx.moveTo(px, py); else ctx.lineTo(px, py);
      });
      ctx.closePath();
      ctx.stroke();

      // Active 3-corner triangle
      ctx.fillStyle = c.acc;
      ctx.globalAlpha = 0.18;
      ctx.beginPath();
      st.corners.forEach(function (crn, i) {
        var pt = placePos[crn[0]];
        if (i === 0) ctx.moveTo(pt.x, pt.y); else ctx.lineTo(pt.x, pt.y);
      });
      ctx.closePath();
      ctx.fill();
      ctx.globalAlpha = 1.0;

      ctx.strokeStyle = c.acc;
      ctx.lineWidth = 2.4;
      ctx.beginPath();
      st.corners.forEach(function (crn, i) {
        var pt = placePos[crn[0]];
        if (i === 0) ctx.moveTo(pt.x, pt.y); else ctx.lineTo(pt.x, pt.y);
      });
      ctx.closePath();
      ctx.stroke();

      var colColors = { "1": c.warn, "2": c.ok, "3": c.acc };
      var cornerMap = {};
      st.corners.forEach(function (crn) { cornerMap[crn[0]] = crn[1]; });

      data.pentagon.forEach(function (pv) {
        var pt = placePos[pv.place];
        var col = cornerMap[pv.place];
        ctx.fillStyle = col ? colColors[String(col)] : c.bg;
        ctx.strokeStyle = col ? c.fg : c.muted;
        ctx.lineWidth = col ? 2.2 : 1.5;
        ctx.beginPath(); ctx.arc(pt.x, pt.y, col ? 17 : 13, 0, Math.PI * 2); ctx.fill(); ctx.stroke();
        ctx.fillStyle = col ? c.bg : c.muted;
        ctx.font = "600 13px " + c.fontUi;
        var lbl = col ? ("P" + pv.place + "·c" + col) : ("P" + pv.place);
        ctx.fillText(lbl, pt.x - (col ? 15 : 8), pt.y + 4);
      });

      ctx.fillStyle = c.fg;
      ctx.font = "600 13.5px " + c.fontUi;
      ctx.fillText("Step s = " + st.step + " / 14 (w^" + st.tick + ")", 14, 22);
      ctx.fillStyle = c.muted;
      ctx.font = "13px " + c.fontUi;
      ctx.fillText("Empty pair: {" + st.empty.join(", ") + "}", 14, h - 14);

      // Right side: 5 places x 3 colours visit matrix
      var mx0 = w * 0.56, my0 = 46;
      ctx.fillStyle = c.fg;
      ctx.font = "600 13.5px " + c.fontUi;
      ctx.fillText(hw("hd.lbl_visits") + " 3", mx0, my0);

      var cellW = Math.min(54, (w - mx0 - 52) / 3);
      var cellH = 44;
      data.colours.forEach(function (col, ci) {
        ctx.fillStyle = colColors[String(col)];
        ctx.font = "600 13px " + c.fontUi;
        ctx.fillText("c" + col, mx0 + 44 + ci * (cellW + 6) + cellW * 0.3, my0 + 26);
      });

      data.cycle.forEach(function (pl, pi) {
        var yy = my0 + 38 + pi * (cellH + 6);
        ctx.fillStyle = c.fg;
        ctx.font = "600 13px " + c.fontUi;
        ctx.fillText("P" + pl, mx0, yy + 26);
        data.colours.forEach(function (col, ci) {
          var cnt = st.visit_counts[String(pl)][String(col)];
          var bx = mx0 + 44 + ci * (cellW + 6);
          ctx.fillStyle = cnt >= 3 ? c.ok : cnt > 0 ? c.acc : c.panel;
          ctx.globalAlpha = cnt >= 3 ? 0.85 : cnt > 0 ? 0.25 + 0.2 * cnt : 0.4;
          ctx.fillRect(bx, yy, cellW, cellH);
          ctx.globalAlpha = 1.0;
          ctx.strokeStyle = c.line;
          ctx.strokeRect(bx, yy, cellW, cellH);
          ctx.fillStyle = cnt >= 3 ? c.bg : c.fg;
          ctx.font = "600 14px " + c.fontMono;
          ctx.fillText(String(cnt), bx + cellW * 0.4, yy + 27);
        });
      });

      readout.innerHTML =
        "<div class='hd-kv'><span>Rolling element</span><strong>R = w^" + data.rolling_power + " (order " + data.period + ")</strong></div>" +
        "<div class='hd-kv'><span>Step s</span><strong>" + st.step + " (tick w^" + st.tick + ")</strong></div>" +
        "<div class='hd-kv'><span>Occupied (3)</span><strong>{" + st.occupied.join(", ") + "}</strong></div>" +
        "<div class='hd-kv'><span>Empty pair (2)</span><strong>{" + st.empty.join(", ") + "}</strong></div>";
    }

    stepBtn.addEventListener("click", function () { isPaused = true; playBtn.textContent = "Play"; stepIdx = (stepIdx + 1) % data.period; draw(); });
    playBtn.addEventListener("click", function () { isPaused = !isPaused; playBtn.textContent = isPaused ? "Play" : "Pause"; });
    currentStepFn = function (k) { isPaused = true; playBtn.textContent = "Play"; stepIdx = (k * 4) % data.period; draw(); };

    draw();
    typesetMath(stageEl);
    activeTimer = setInterval(function () {
      if (!isPaused) { stepIdx = (stepIdx + 1) % data.period; draw(); }
    }, 450);
  }

  // ---- Kind 8: curve-over-time (Hawking evaporation & Page curve; gravity entangling two bodies) ----
  function renderCurveOverTime(cell, data) {
    if (cell.mode === "gravity-entangles" || data.view === "gravity/quantum") {
      renderGravityEntangles(cell, data);
      return;
    }
    var nBits = "8";
    var progIdx = 12;
    isPaused = false;

    var opts = data.bit_choices.map(function (b) {
      return "<option value='" + b + "'" + (String(b) === nBits ? " selected" : "") + ">" + b + " " + escapeHtml(hw("hd.lbl_hole_bits_sfx")) + "</option>";
    }).join("");

    stageEl.innerHTML = pictureShellHtml(
      cell.title || hw("hd.v_evap_title"),
      cell.subtitle || hw("hd.v_evap_sub"),
      cell,
      "<button type='button' id='hd-play-btn' class='hd-btn'>Pause</button>" +
      "<button type='button' id='hd-step-btn' class='hd-btn'>Step t</button>" +
      "<label>Total bits: <select id='hd-evap-sel'>" + opts + "</select></label>",
      "hd-evap-cv",
      660,
      400
    );

    var cv = document.getElementById("hd-evap-cv");
    var playBtn = document.getElementById("hd-play-btn");
    var stepBtn = document.getElementById("hd-step-btn");
    var sel = document.getElementById("hd-evap-sel");
    var readout = document.getElementById("hd-stage-readout");

    function draw() {
      var info = prepCanvas(cv, 660, 400, 380);
      var ctx = info.ctx, w = info.w, h = info.h, c = info.colors;
      ctx.clearRect(0, 0, w, h);
      ctx.fillStyle = c.bg;
      ctx.fillRect(0, 0, w, h);

      var mPts = data.mass_curve;
      var pPts = data.page_curves[nBits];
      var maxBits = parseInt(nBits, 10);
      var tCur = mPts[progIdx].t_norm;

      // Left panel: M(t)/M0, Right panel: Page curve S(t)
      var gap = 52;
      var pW = (w - 92 - gap) * 0.5;
      var pH = h - 86;
      var lx0 = 50, rx0 = lx0 + pW + gap, py0 = 36;

      // Left panel
      ctx.strokeStyle = c.line;
      ctx.strokeRect(lx0, py0, pW, pH);
      ctx.fillStyle = c.fg;
      ctx.font = "600 13.5px " + c.fontUi;
      ctx.fillText("Mass M(t) / M₀", lx0, 22);

      ctx.strokeStyle = c.acc;
      ctx.lineWidth = 2.4;
      ctx.beginPath();
      mPts.forEach(function (pt, i) {
        var px = lx0 + pt.t_norm * pW, py = py0 + (1 - pt.m_norm) * pH;
        if (i === 0) ctx.moveTo(px, py); else ctx.lineTo(px, py);
      });
      ctx.stroke();

      var curM = mPts[progIdx];
      ctx.fillStyle = c.warn;
      ctx.beginPath(); ctx.arc(lx0 + curM.t_norm * pW, py0 + (1 - curM.m_norm) * pH, 5.5, 0, Math.PI * 2); ctx.fill();

      // Page time line on both panels
      var pxPageL = lx0 + data.page_time_share * pW;
      ctx.strokeStyle = c.ok;
      ctx.setLineDash([4, 4]);
      ctx.beginPath(); ctx.moveTo(pxPageL, py0); ctx.lineTo(pxPageL, py0 + pH); ctx.stroke();
      ctx.setLineDash([]);

      // Right panel: Page curve
      ctx.strokeStyle = c.line;
      ctx.strokeRect(rx0, py0, pW, pH);
      ctx.fillStyle = c.fg;
      ctx.font = "600 13.5px " + c.fontUi;
      ctx.fillText(hw("hd.lbl_page"), rx0, 22);

      var pxPageR = rx0 + data.page_time_share * pW;
      ctx.strokeStyle = c.ok;
      ctx.setLineDash([4, 4]);
      ctx.beginPath(); ctx.moveTo(pxPageR, py0); ctx.lineTo(pxPageR, py0 + pH); ctx.stroke();
      ctx.setLineDash([]);
      ctx.fillStyle = c.ok;
      ctx.font = "13px " + c.fontUi;
      ctx.fillText("t_Page", pxPageR - 22, py0 + 16);

      var yMaxS = maxBits * 0.55;
      ctx.strokeStyle = c.put;
      ctx.lineWidth = 2.4;
      ctx.beginPath();
      pPts.forEach(function (pt, i) {
        var px = rx0 + pt.t_norm * pW, py = py0 + (1 - pt.S_bits / yMaxS) * pH;
        if (i === 0) ctx.moveTo(px, py); else ctx.lineTo(px, py);
      });
      ctx.stroke();

      pPts.forEach(function (pt) {
        var px = rx0 + pt.t_norm * pW, py = py0 + (1 - pt.S_bits / yMaxS) * pH;
        ctx.fillStyle = pt.t_norm <= tCur ? c.warn : c.put;
        ctx.beginPath(); ctx.arc(px, py, pt.t_norm <= tCur ? 4.2 : 3, 0, Math.PI * 2); ctx.fill();
      });

      ctx.fillStyle = c.muted;
      ctx.font = "13px " + c.fontMono;
      ctx.fillText("t / t_evap", lx0 + pW * 0.35, h - 14);
      ctx.fillText("t / t_evap", rx0 + pW * 0.35, h - 14);

      var nearPage = pPts.reduce(function (best, p) {
        return Math.abs(p.t_norm - tCur) < Math.abs(best.t_norm - tCur) ? p : best;
      }, pPts[0]);

      var hawkingKv = typeof data.hawking_temperature === "number"
        ? "<div class='hd-kv'><span>T_H = κ / (2π) = 1 / (8πM)</span><strong>" + data.hawking_temperature.toFixed(5) + " (κ = " + data.kappa.toFixed(2) + ")</strong></div>"
        : "";
      readout.innerHTML =
        "<div class='hd-kv'><span>Time t / t_evap</span><strong>" + tCur.toFixed(3) + " (Page " + data.page_time_share.toFixed(4) + ")</strong></div>" +
        "<div class='hd-kv'><span>Mass M(t) / M₀</span><strong>" + curM.m_norm.toFixed(4) + "</strong></div>" +
        "<div class='hd-kv'><span>Radiation entropy</span><strong>" + nearPage.S_bits.toFixed(2) + " bits</strong></div>" +
        "<div class='hd-kv'><span>" + escapeHtml(hw("hd.lbl_hole_bits")) + "</span><strong>" + nearPage.hole_bits + " / " + nBits + "</strong></div>" +
        hawkingKv;
    }

    sel.addEventListener("change", function () { nBits = sel.value; draw(); });
    stepBtn.addEventListener("click", function () { isPaused = true; playBtn.textContent = "Play"; progIdx = (progIdx + 10) % data.mass_curve.length; draw(); });
    playBtn.addEventListener("click", function () { isPaused = !isPaused; playBtn.textContent = isPaused ? "Play" : "Pause"; });
    currentStepFn = function (k) { isPaused = true; playBtn.textContent = "Play"; progIdx = (k * 22 + 5) % data.mass_curve.length; draw(); };

    draw();
    typesetMath(stageEl);
    activeTimer = setInterval(function () {
      if (!isPaused) { progIdx = (progIdx + 1) % data.mass_curve.length; draw(); }
    }, 110);
  }

  function renderGravityEntangles(cell, data) {
    var rule = "each";
    var idx = Math.min(20, data.curve.length - 1);
    isPaused = false;

    stageEl.innerHTML = pictureShellHtml(
      cell.title || hw("hd.v_grav_q_title"),
      cell.subtitle || hw("hd.v_grav_q_sub"),
      cell,
      "<button type='button' id='hd-ge-each' class='hd-btn is-active'>" + escapeHtml(hw("hd.lbl_each_short")) + "</button>" +
      "<button type='button' id='hd-ge-read' class='hd-btn'>" + escapeHtml(hw("hd.lbl_as_read_full")) + "</button>" +
      "<button type='button' id='hd-play-btn' class='hd-btn'>Pause</button>" +
      "<button type='button' id='hd-step-btn' class='hd-btn'>Step T</button>",
      "hd-ge-cv",
      660,
      400
    );

    var cv = document.getElementById("hd-ge-cv");
    var eachBtn = document.getElementById("hd-ge-each");
    var readBtn = document.getElementById("hd-ge-read");
    var playBtn = document.getElementById("hd-play-btn");
    var stepBtn = document.getElementById("hd-step-btn");
    var readout = document.getElementById("hd-stage-readout");

    function syncBtns() {
      eachBtn.classList.toggle("is-active", rule === "each");
      readBtn.classList.toggle("is-active", rule !== "each");
    }

    function draw() {
      syncBtns();
      var info = prepCanvas(cv, 660, 400, 380);
      var ctx = info.ctx, w = info.w, h = info.h, c = info.colors;
      ctx.clearRect(0, 0, w, h);
      ctx.fillStyle = c.bg;
      ctx.fillRect(0, 0, w, h);

      var pt = data.curve[idx];
      var maxT = data.curve[data.curve.length - 1].ticks;

      // Left panel: 2x2 joint possibilities grid (a0, a1) x (b0, b1)
      var lx0 = 24, ly0 = 42, gw = w * 0.36, gh = h - 90;
      ctx.fillStyle = c.fg;
      ctx.font = "600 13.5px " + c.fontUi;
      ctx.fillText("Joint possibilities (aᵢ, bⱼ)", lx0, 22);
      ctx.strokeStyle = c.line;
      ctx.strokeRect(lx0, ly0, gw, gh);

      var cw = (gw - 24) / 2, ch = (gh - 24) / 2;
      var pairs = [
        { i: 0, j: 0, sg: "+", k: "00" },
        { i: 0, j: 1, sg: "−", k: "01" },
        { i: 1, j: 0, sg: "−", k: "10" },
        { i: 1, j: 1, sg: "+", k: "11" },
      ];
      pairs.forEach(function (pr) {
        var bx = lx0 + 8 + pr.j * (cw + 8);
        var by = ly0 + 8 + pr.i * (ch + 8);
        var arrived = pt.ticks >= data.distances[pr.k];
        ctx.fillStyle = rule === "each" ? (arrived ? c.surface || c.panel : c.bg) : c.panel;
        ctx.fillRect(bx, by, cw, ch);
        ctx.strokeStyle = rule === "each" ? (pr.sg === "+" ? c.acc : c.warn) : c.muted;
        ctx.lineWidth = arrived ? 2 : 1;
        ctx.strokeRect(bx, by, cw, ch);
        ctx.fillStyle = c.fg;
        ctx.font = "600 13px " + c.fontMono;
        ctx.fillText("(a" + pr.i + ", b" + pr.j + ") " + pr.sg, bx + 10, by + 24);
        ctx.fillStyle = c.muted;
        ctx.font = "12px " + c.fontMono;
        ctx.fillText("d=" + data.distances[pr.k], bx + 10, by + 44);
        ctx.fillStyle = arrived ? c.ok : c.muted;
        ctx.fillText(arrived ? "arrived" : "waiting", bx + 10, by + 64);
      });

      // Right panel: Concurrence |sin(Delta/2)| over ticks T
      var rx0 = lx0 + gw + 44, rw = w - rx0 - 22, rh = gh;
      ctx.strokeStyle = c.line;
      ctx.lineWidth = 1;
      ctx.strokeRect(rx0, ly0, rw, rh);
      ctx.fillStyle = c.fg;
      ctx.font = "600 13.5px " + c.fontUi;
      ctx.fillText(hw("hd.lbl_concurrence"), rx0, 22);

      // Causal onset line T = d_min
      var xMin = rx0 + (data.d_min / maxT) * rw;
      ctx.strokeStyle = c.ok;
      ctx.setLineDash([4, 4]);
      ctx.beginPath(); ctx.moveTo(xMin, ly0); ctx.lineTo(xMin, ly0 + rh); ctx.stroke();
      ctx.setLineDash([]);
      ctx.fillStyle = c.ok;
      ctx.font = "12px " + c.fontMono;
      ctx.fillText("T=d_min", xMin + 4, ly0 + 16);

      // Curve: instantaneous each possibility
      ctx.strokeStyle = c.acc;
      ctx.lineWidth = 2.2;
      ctx.beginPath();
      data.curve.forEach(function (p, i) {
        var px = rx0 + (p.ticks / maxT) * rw;
        var py = ly0 + (1 - p.concurrence_each) * rh;
        if (i === 0) ctx.moveTo(px, py); else ctx.lineTo(px, py);
      });
      ctx.stroke();

      // Curve: retarded (one link a step)
      ctx.strokeStyle = c.put;
      ctx.lineWidth = 2;
      ctx.setLineDash([5, 3]);
      ctx.beginPath();
      data.curve.forEach(function (p, i) {
        var px = rx0 + (p.ticks / maxT) * rw;
        var py = ly0 + (1 - p.concurrence_retarded) * rh;
        if (i === 0) ctx.moveTo(px, py); else ctx.lineTo(px, py);
      });
      ctx.stroke();
      ctx.setLineDash([]);

      // Curve: as read (flat 0)
      ctx.strokeStyle = c.warn;
      ctx.lineWidth = 2;
      ctx.beginPath();
      ctx.moveTo(rx0, ly0 + rh - 2);
      ctx.lineTo(rx0 + rw, ly0 + rh - 2);
      ctx.stroke();

      // Current marker
      var curX = rx0 + (pt.ticks / maxT) * rw;
      var curVal = rule === "each" ? pt.concurrence_each : pt.concurrence_read;
      var curY = ly0 + (1 - curVal) * rh;
      ctx.fillStyle = rule === "each" ? c.acc : c.warn;
      ctx.beginPath(); ctx.arc(curX, curY, 5.5, 0, Math.PI * 2); ctx.fill();

      ctx.fillStyle = c.muted;
      ctx.font = "12px " + c.fontMono;
      ctx.fillText(hw("hd.lbl_each_vs_read"), rx0, h - 14);

      readout.innerHTML =
        "<div class='hd-kv'><span>Ticks T</span><strong>" + pt.ticks + " (d_min = " + data.d_min + ")</strong></div>" +
        "<div class='hd-kv'><span>" + escapeHtml(hw("hd.lbl_yardstick")) + "</span><strong>" + pt.delta_each.toFixed(4) + " / " + pt.delta_newton.toFixed(4) + "</strong></div>" +
        "<div class='hd-kv'><span>" + escapeHtml(hw("hd.lbl_one_link_step")) + "</span><strong>" + pt.delta_retarded.toFixed(4) + "</strong></div>" +
        "<div class='hd-kv'><span>Concurrence |sin(Δ/2)|</span><strong>" + (rule === "each" ? pt.concurrence_each : pt.concurrence_read).toFixed(4) + "</strong></div>";
    }

    eachBtn.addEventListener("click", function () { rule = "each"; draw(); });
    readBtn.addEventListener("click", function () { rule = "read"; draw(); });
    stepBtn.addEventListener("click", function () { isPaused = true; playBtn.textContent = "Play"; idx = (idx + 4) % data.curve.length; draw(); });
    playBtn.addEventListener("click", function () { isPaused = !isPaused; playBtn.textContent = isPaused ? "Play" : "Pause"; });
    currentStepFn = function (k) { isPaused = true; playBtn.textContent = "Play"; idx = (k * 12 + 8) % data.curve.length; draw(); };

    draw();
    typesetMath(stageEl);
    activeTimer = setInterval(function () {
      if (!isPaused) { idx = (idx + 1) % data.curve.length; draw(); }
    }, 150);
  }

  // ---- Kind 9: horizon-focus (Jacobson local horizons, run 2605) ----
  function renderHorizonFocus(cell, data) {
    var tIdx = 1; // T_kk index
    var pulse = 0;
    isPaused = false;

    var tChoices = [0.5, 1.0, 1.5, 2.0];
    var opts = tChoices.map(function (tv, idx) {
      return "<option value='" + idx + "'" + (idx === tIdx ? " selected" : "") + ">Flux T_kk = " + tv.toFixed(1) + "</option>";
    }).join("");

    stageEl.innerHTML = pictureShellHtml(
      cell.title || hw("hd.v_jacobson_title"),
      cell.subtitle || hw("hd.v_jacobson_sub"),
      cell,
      "<button type='button' id='hd-play-btn' class='hd-btn'>Pause</button>" +
      "<button type='button' id='hd-step-btn' class='hd-btn'>Step focus</button>" +
      "<label>Flux: <select id='hd-jac-sel'>" + opts + "</select></label>",
      "hd-jac-cv",
      660,
      400
    );

    var cv = document.getElementById("hd-jac-cv");
    var playBtn = document.getElementById("hd-play-btn");
    var stepBtn = document.getElementById("hd-step-btn");
    var sel = document.getElementById("hd-jac-sel");
    var readout = document.getElementById("hd-stage-readout");

    function draw() {
      var info = prepCanvas(cv, 660, 400, 380);
      var ctx = info.ctx, w = info.w, h = info.h, c = info.colors;
      ctx.clearRect(0, 0, w, h);
      ctx.fillStyle = c.bg;
      ctx.fillRect(0, 0, w, h);

      var tVal = tChoices[tIdx];
      var matching = data.ray_bundles.filter(function (b) { return Math.abs(b.T_kk - tVal) < 1e-6; });
      var bSel = matching[pulse % matching.length];

      // Left panel: Raychaudhuri ray bundle focusing onto horizon event
      var lx0 = 24, lw = w * 0.50, py0 = 44, pH = h - 90;
      ctx.strokeStyle = c.line;
      ctx.strokeRect(lx0, py0, lw, pH);
      ctx.fillStyle = c.fg;
      ctx.font = "600 13.5px " + c.fontUi;
      ctx.fillText(hw("hd.lbl_ray_focus") + " 8π = " + data.einstein_coeff.toFixed(4), lx0, 24);

      var horizonX = lx0 + lw * 0.85;
      ctx.strokeStyle = c.warn;
      ctx.lineWidth = 2;
      ctx.beginPath(); ctx.moveTo(horizonX, py0 + 12); ctx.lineTo(horizonX, py0 + pH - 12); ctx.stroke();
      ctx.fillStyle = c.warn;
      ctx.font = "13px " + c.fontUi;
      ctx.fillText("event λ = 0", horizonX - 72, py0 + pH - 16);

      var cy = py0 + pH * 0.5;
      var spread0 = pH * 0.38;
      var spread1 = spread0 * bSel.area_ratio;
      for (var k = -3; k <= 3; k++) {
        var frac = k / 3.0;
        ctx.strokeStyle = c.acc;
        ctx.lineWidth = 1.8;
        ctx.beginPath();
        ctx.moveTo(lx0 + 18, cy + frac * spread0);
        ctx.quadraticCurveTo(lx0 + lw * 0.5, cy + frac * spread0 * 0.92, horizonX, cy + frac * spread1);
        ctx.stroke();
      }
      // Animated energy pulse crossing the horizon
      var pulseFrac = (pulse % 4) / 3.0;
      var pxPulse = lx0 + 26 + pulseFrac * (horizonX - lx0 - 30);
      ctx.fillStyle = c.ok;
      ctx.beginPath(); ctx.arc(pxPulse, cy, 7, 0, Math.PI * 2); ctx.fill();
      ctx.fillStyle = c.fg;
      ctx.font = "13px " + c.fontMono;
      ctx.fillText("δQ = " + bSel.delta_Q.toFixed(4) + ", δA = " + bSel.delta_A.toFixed(5), lx0 + 12, py0 + 22);

      // Right panel: net link flux per area (polar & bars)
      var rx0 = w * 0.58, rw = w * 0.39;
      ctx.fillStyle = c.fg;
      ctx.font = "600 13.5px " + c.fontUi;
      ctx.fillText(hw("hd.lbl_net_flux"), rx0, 24);

      var pcx = rx0 + rw * 0.48, pcy = py0 + pH * 0.42, pScale = Math.min(rw, pH) * 0.36;
      ctx.strokeStyle = c.line;
      ctx.beginPath(); ctx.arc(pcx, pcy, data.mean_flux * pScale, 0, Math.PI * 2); ctx.stroke();

      ctx.strokeStyle = c.acc;
      ctx.lineWidth = 2;
      ctx.beginPath();
      data.polar_xy.forEach(function (pt, i) {
        var px = pcx + pt.x * pScale, py = pcy - pt.y * pScale;
        if (i === 0) ctx.moveTo(px, py); else ctx.lineTo(px, py);
      });
      ctx.stroke();

      data.directions.forEach(function (d, di) {
        var yy = py0 + pH * 0.80 + di * 22;
        ctx.fillStyle = c.fg;
        ctx.font = "13px " + c.fontMono;
        ctx.fillText(d.label + ": " + d.exact + " (" + d.flux.toFixed(3) + ")", rx0, yy);
      });

      readout.innerHTML =
        "<div class='hd-kv'><span>Clausius ratio</span><strong>R_kk/T_kk = " + data.einstein_coeff.toFixed(5) + " (8π = " + data.eight_pi.toFixed(5) + ")</strong></div>" +
        "<div class='hd-kv'><span>Horizon (T, η)</span><strong>T = " + data.temperature.toFixed(4) + ", η = " + data.eta + "</strong></div>" +
        "<div class='hd-kv'><span>Patch depth λ₀</span><strong>" + bSel.lam0.toFixed(2) + " (δA = " + bSel.delta_A.toFixed(5) + ")</strong></div>" +
        "<div class='hd-kv'><span>" + escapeHtml(hw("hd.lbl_mean_flux")) + "</span><strong>" + data.mean_flux.toFixed(4) + " (√3/2)</strong></div>";
    }

    sel.addEventListener("change", function () { tIdx = parseInt(sel.value, 10); draw(); });
    stepBtn.addEventListener("click", function () { isPaused = true; playBtn.textContent = "Play"; pulse = (pulse + 1) % 4; draw(); });
    playBtn.addEventListener("click", function () { isPaused = !isPaused; playBtn.textContent = isPaused ? "Play" : "Pause"; });
    currentStepFn = function (k) { isPaused = true; playBtn.textContent = "Play"; pulse = k % 4; draw(); };

    draw();
    typesetMath(stageEl);
    activeTimer = setInterval(function () {
      if (!isPaused) { pulse = (pulse + 1) % 4; draw(); }
    }, 450);
  }

  // ---- Kind 10: measured-compare (CODATA alpha / Bell CHSH / NIST levels) ----
  function renderMeasuredCompare(cell, data) {
    if (cell.mode === "bell" || data.view === "light/quantum") {
      renderBellCompare(cell, data);
      return;
    }
    if (cell.mode === "nist-levels" || data.view === "const-hbar/lens") {
      renderNistCompare(cell, data);
      return;
    }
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

    stageEl.innerHTML = pictureShellHtml(
      cell.title || hw("hd.v_charge_lens_title"),
      cell.subtitle || hw("hd.v_charge_lens_sub"),
      cell,
      "<button type='button' id='hd-play-btn' class='hd-btn'>Pause</button>" +
      "<label>" + escapeHtml(hw("hd.lbl_mu")) + " <input type='range' id='hd-mu-slider' min='0' max='" + (data.curve.length - 1) + "' value='" + cursorIdx + "'></label>",
      "hd-lens-cv",
      660,
      360,
      "<div class='hd-table-wrap'><table class='hd-data-table'><thead><tr><th>" + escapeHtml(hw("hd.th_pair_mz")) + "</th><th class='num'>" + escapeHtml(hw("hd.th_mass_gev")) + "</th><th class='num'>Weight</th><th class='num'>Δ(1/α)</th></tr></thead><tbody>" + termRows + "</tbody></table></div>"
    );

    var cv = document.getElementById("hd-lens-cv");
    var playBtn = document.getElementById("hd-play-btn");
    var slider = document.getElementById("hd-mu-slider");
    var readout = document.getElementById("hd-stage-readout");

    function draw() {
      var info = prepCanvas(cv, 660, 360, 330);
      var ctx = info.ctx, w = info.w, h = info.h, c = info.colors;
      ctx.clearRect(0, 0, w, h);
      ctx.fillStyle = c.bg;
      ctx.fillRect(0, 0, w, h);

      var padL = 62, padR = 22, padT = 26, padB = 44;
      var pw = w - padL - padR, ph = h - padT - padB;
      var yMin = 136.85, yMax = 137.45;
      function xOfNorm(xn) { return padL + xn * pw; }
      function yOf(v) { return padT + (1 - (v - yMin) / (yMax - yMin)) * ph; }

      ctx.strokeStyle = c.line;
      ctx.strokeRect(padL, padT, pw, ph);

      var yCod = yOf(data.inv_alpha_codata);
      ctx.strokeStyle = c.ok;
      ctx.setLineDash([6, 4]);
      ctx.beginPath(); ctx.moveTo(padL, yCod); ctx.lineTo(padL + pw, yCod); ctx.stroke();
      ctx.setLineDash([]);
      ctx.fillStyle = c.ok;
      ctx.font = "600 13px " + c.fontUi;
      ctx.fillText("CODATA 2022: " + data.inv_alpha_codata.toFixed(4), Math.max(padL + 8, padL + pw - 178), yCod - 8);

      ctx.strokeStyle = c.acc;
      ctx.lineWidth = 2.5;
      ctx.beginPath();
      data.curve.forEach(function (pt, idx) {
        var px = xOfNorm(pt.x_norm), py = yOf(pt.inv_alpha_zero);
        if (idx === 0) ctx.moveTo(px, py); else ctx.lineTo(px, py);
      });
      ctx.stroke();

      var xmZ = xOfNorm(data.mz_x_norm), ymZ = yOf(data.inv_alpha_at_mz);
      ctx.fillStyle = c.acc;
      ctx.beginPath(); ctx.arc(xmZ, ymZ, 5, 0, Math.PI * 2); ctx.fill();
      ctx.font = "13px " + c.fontUi;
      ctx.fillText("M_Z (" + data.inv_alpha_at_mz.toFixed(3) + ")", xmZ + 8, ymZ + 16);

      var cur = data.curve[cursorIdx];
      ctx.fillStyle = c.warn;
      ctx.beginPath(); ctx.arc(xOfNorm(cur.x_norm), yOf(cur.inv_alpha_zero), 6.5, 0, Math.PI * 2); ctx.fill();

      ctx.fillStyle = c.muted;
      ctx.font = "13px " + c.fontMono;
      ctx.fillText("137.4", 8, yOf(137.4) + 4);
      ctx.fillText("137.0", 8, yOf(137.0) + 4);
      ctx.fillText("M_W (" + data.curve[0].mu.toFixed(1) + ")", padL, h - 14);
      ctx.fillText("m_t (" + data.curve[data.curve.length - 1].mu.toFixed(1) + " GeV)", w - padR - 118, h - 14);

      readout.innerHTML =
        "<div class='hd-kv'><span>At u = −1/4</span><strong>" + data.inv_alpha_hinge.toFixed(1) + "</strong></div>" +
        "<div class='hd-kv'><span>Modem at M_Z</span><strong>" + data.inv_alpha_at_mz.toFixed(4) + "</strong></div>" +
        "<div class='hd-kv'><span>CODATA 2022</span><strong>" + data.inv_alpha_codata.toFixed(6) + "</strong></div>" +
        "<div class='hd-kv'><span>Cursor μ = " + cur.mu.toFixed(2) + " GeV</span><strong>" + cur.inv_alpha_zero.toFixed(4) + "</strong></div>";
    }

    slider.addEventListener("input", function () { isPaused = true; playBtn.textContent = "Play"; cursorIdx = parseInt(slider.value, 10); draw(); });
    playBtn.addEventListener("click", function () { isPaused = !isPaused; playBtn.textContent = isPaused ? "Play" : "Pause"; });
    currentStepFn = function (k) { isPaused = true; playBtn.textContent = "Play"; cursorIdx = (10 + k * 14) % data.curve.length; slider.value = String(cursorIdx); draw(); };

    draw();
    typesetMath(stageEl);
    activeTimer = setInterval(function () {
      if (!isPaused) {
        cursorIdx += dir;
        if (cursorIdx >= data.curve.length - 1 || cursorIdx <= 0) dir = -dir;
        slider.value = String(cursorIdx);
        draw();
      }
    }, 110);
  }

  function renderBellCompare(cell, data) {
    var idx = 36;
    isPaused = false;

    stageEl.innerHTML = pictureShellHtml(
      cell.title || hw("hd.v_bell_title"),
      cell.subtitle || hw("hd.v_bell_sub"),
      cell,
      "<button type='button' id='hd-play-btn' class='hd-btn'>Pause</button>" +
      "<button type='button' id='hd-step-btn' class='hd-btn'>Step θ</button>" +
      "<label>" + escapeHtml(hw("hd.lbl_bell")) + " <input type='range' id='hd-bell-slider' min='0' max='" + (data.curve.length - 1) + "' value='" + idx + "'></label>",
      "hd-bell-cv",
      660,
      380
    );

    var cv = document.getElementById("hd-bell-cv");
    var playBtn = document.getElementById("hd-play-btn");
    var stepBtn = document.getElementById("hd-step-btn");
    var slider = document.getElementById("hd-bell-slider");
    var readout = document.getElementById("hd-stage-readout");

    function draw() {
      var info = prepCanvas(cv, 660, 380, 360);
      var ctx = info.ctx, w = info.w, h = info.h, c = info.colors;
      ctx.clearRect(0, 0, w, h);
      ctx.fillStyle = c.bg;
      ctx.fillRect(0, 0, w, h);

      var pt = data.curve[idx];

      // Left: two rotating analyzers
      var acx = w * 0.22, acy = h * 0.48, rad = Math.min(w * 0.14, h * 0.25);
      ctx.strokeStyle = c.line;
      ctx.beginPath(); ctx.arc(acx, acy, rad, 0, Math.PI * 2); ctx.stroke();
      // Fixed analyzer A at 0
      ctx.strokeStyle = c.ok;
      ctx.lineWidth = 3;
      ctx.beginPath(); ctx.moveTo(acx - rad, acy); ctx.lineTo(acx + rad, acy); ctx.stroke();
      // Rotating analyzer B using precomputed (bx, by)
      ctx.strokeStyle = c.warn;
      ctx.beginPath(); ctx.moveTo(acx - pt.bx * rad, acy + pt.by * rad); ctx.lineTo(acx + pt.bx * rad, acy - pt.by * rad); ctx.stroke();
      ctx.fillStyle = c.fg;
      ctx.font = "600 13px " + c.fontUi;
      ctx.fillText("θ = " + pt.angle_deg + "°", acx - 24, acy + rad + 24);

      // Right: cos 2 theta curve
      var px0 = w * 0.44, pw = w * 0.51, py0 = 32, ph = h - 78;
      ctx.strokeStyle = c.line;
      ctx.lineWidth = 1;
      ctx.strokeRect(px0, py0, pw, ph);
      function xOf(i) { return px0 + (i / (data.curve.length - 1)) * pw; }
      function yOf(v) { return py0 + ((1.15 - v) / 2.3) * ph; }

      ctx.beginPath(); ctx.moveTo(px0, yOf(0)); ctx.lineTo(px0 + pw, yOf(0)); ctx.stroke();
      ctx.strokeStyle = c.acc;
      ctx.lineWidth = 2.4;
      ctx.beginPath();
      data.curve.forEach(function (p, i) {
        if (i === 0) ctx.moveTo(xOf(i), yOf(p.corr)); else ctx.lineTo(xOf(i), yOf(p.corr));
      });
      ctx.stroke();

      ctx.fillStyle = c.warn;
      ctx.beginPath(); ctx.arc(xOf(idx), yOf(pt.corr), 6, 0, Math.PI * 2); ctx.fill();
      ctx.fillStyle = c.fg;
      ctx.font = "600 13px " + c.fontUi;
      ctx.fillText("E(0, θ) = cos 2θ = " + pt.corr.toFixed(3), px0 + 10, py0 + 20);
      ctx.fillStyle = c.ok;
      ctx.fillText("CHSH max = " + data.chsh_optimal.toFixed(4) + " > " + data.local_bound, px0 + 10, py0 + ph - 12);

      readout.innerHTML =
        "<div class='hd-kv'><span>Angle difference</span><strong>" + pt.angle_deg + "° (" + pt.angle_rad.toFixed(3) + " rad)</strong></div>" +
        "<div class='hd-kv'><span>Correlation E(0, θ)</span><strong>" + pt.corr.toFixed(4) + "</strong></div>" +
        "<div class='hd-kv'><span>CHSH peak</span><strong>" + data.chsh_optimal.toFixed(5) + " (2√2)</strong></div>" +
        "<div class='hd-kv'><span>Classical bound</span><strong>" + data.local_bound + "</strong></div>";
    }

    slider.addEventListener("input", function () { isPaused = true; playBtn.textContent = "Play"; idx = parseInt(slider.value, 10); draw(); });
    stepBtn.addEventListener("click", function () { isPaused = true; playBtn.textContent = "Play"; idx = (idx + 6) % data.curve.length; slider.value = String(idx); draw(); });
    playBtn.addEventListener("click", function () { isPaused = !isPaused; playBtn.textContent = isPaused ? "Play" : "Pause"; });
    currentStepFn = function (k) { isPaused = true; playBtn.textContent = "Play"; idx = (18 + k * 9) % data.curve.length; slider.value = String(idx); draw(); };

    draw();
    typesetMath(stageEl);
    activeTimer = setInterval(function () {
      if (!isPaused) { idx = (idx + 1) % data.curve.length; slider.value = String(idx); draw(); }
    }, 120);
  }

  function renderNistCompare(cell, data) {
    var ionIdx = 0;
    var cursor = 0;
    isPaused = false;

    var opts = data.ions.map(function (ion, idx) {
      return "<option value='" + idx + "'>" + escapeHtml(ion.spectrum) + " (Z=" + ion.Z + ", n=" + ion.total_count + ")</option>";
    }).join("");

    stageEl.innerHTML = pictureShellHtml(
      cell.title || hw("hd.v_nist_title"),
      cell.subtitle || hw("hd.v_nist_sub"),
      cell,
      "<button type='button' id='hd-play-btn' class='hd-btn'>Pause</button>" +
      "<button type='button' id='hd-step-btn' class='hd-btn'>Step level</button>" +
      "<label>Ion: <select id='hd-nist-sel'>" + opts + "</select></label>",
      "hd-nist-cv",
      660,
      400
    );

    var cv = document.getElementById("hd-nist-cv");
    var playBtn = document.getElementById("hd-play-btn");
    var stepBtn = document.getElementById("hd-step-btn");
    var sel = document.getElementById("hd-nist-sel");
    var readout = document.getElementById("hd-stage-readout");

    function draw() {
      var info = prepCanvas(cv, 660, 400, 380);
      var ctx = info.ctx, w = info.w, h = info.h, c = info.colors;
      ctx.clearRect(0, 0, w, h);
      ctx.fillStyle = c.bg;
      ctx.fillRect(0, 0, w, h);

      var ion = data.ions[ionIdx];
      var lvs = ion.levels;
      var selLv = lvs[cursor % lvs.length];

      // Left: energy ladder (NIST vs lens), Right: residual (NIST - lens)
      var lx0 = 56, lw = w * 0.42, rx0 = w * 0.56, rw = w * 0.39, py0 = 36, ph = h - 78;
      ctx.strokeStyle = c.line;
      ctx.strokeRect(lx0, py0, lw, ph);
      ctx.strokeRect(rx0, py0, rw, ph);

      ctx.fillStyle = c.fg;
      ctx.font = "600 13.5px " + c.fontUi;
      ctx.fillText(ion.spectrum + " levels (cm⁻¹)", lx0, 22);
      ctx.fillText(hw("hd.lbl_lamb_short"), rx0, 22);

      var maxE = ion.max_nist_cm1 || 1;
      lvs.forEach(function (lv, i) {
        var yy = py0 + ph - (lv.nist_cm1 / maxE) * (ph - 16) - 6;
        var isCur = i === (cursor % lvs.length);
        ctx.strokeStyle = isCur ? c.warn : c.acc;
        ctx.lineWidth = isCur ? 2.6 : 1.4;
        ctx.beginPath(); ctx.moveTo(lx0 + 12, yy); ctx.lineTo(lx0 + lw - 12, yy); ctx.stroke();
      });

      var maxDiff = Math.max(0.5, ion.lamb_1s_gap_cm1 * 1.15);
      var shown = lvs.slice(1, 10);
      var rowH = ph / (shown.length + 1);
      shown.forEach(function (lv, i) {
        var yy = py0 + 14 + i * rowH;
        var bw = Math.min(rw - 90, Math.abs(lv.diff_cm1) / maxDiff * (rw - 90));
        var isCur = (i + 1) === (cursor % lvs.length);
        ctx.fillStyle = isCur ? c.warn : c.ok;
        ctx.fillRect(rx0 + 78, yy, Math.max(3, bw), Math.max(8, rowH * 0.6));
        ctx.fillStyle = c.fg;
        ctx.font = "13px " + c.fontMono;
        ctx.fillText(lv.config + " " + lv.J, rx0 + 8, yy + 12);
      });

      readout.innerHTML =
        "<div class='hd-kv'><span>Spectrum</span><strong>" + escapeHtml(ion.spectrum) + " (" + ion.total_count + " NIST levels)</strong></div>" +
        "<div class='hd-kv'><span>Selected level</span><strong>" + escapeHtml(selLv.config) + " J=" + escapeHtml(selLv.J) + "</strong></div>" +
        "<div class='hd-kv'><span>NIST vs lens</span><strong>" + selLv.nist_cm1.toFixed(3) + " vs " + selLv.lens_cm1.toFixed(3) + " cm⁻¹</strong></div>" +
        "<div class='hd-kv'><span>1s Lamb gap</span><strong>" + ion.lamb_1s_gap_cm1.toFixed(4) + " cm⁻¹</strong></div>";
    }

    sel.addEventListener("change", function () { ionIdx = parseInt(sel.value, 10); cursor = 0; draw(); });
    stepBtn.addEventListener("click", function () { isPaused = true; playBtn.textContent = "Play"; cursor = (cursor + 1) % data.ions[ionIdx].levels.length; draw(); });
    playBtn.addEventListener("click", function () { isPaused = !isPaused; playBtn.textContent = isPaused ? "Play" : "Pause"; });
    currentStepFn = function (k) { isPaused = true; playBtn.textContent = "Play"; ionIdx = k % data.ions.length; sel.value = String(ionIdx); cursor = k % data.ions[ionIdx].levels.length; draw(); };

    draw();
    typesetMath(stageEl);
    activeTimer = setInterval(function () {
      if (!isPaused) { cursor = (cursor + 1) % data.ions[ionIdx].levels.length; draw(); }
    }, 650);
  }

  // ---- Kind 11: storey-ladder (E0..E16 & birth of numbers) ----
  function renderStoreyLadder(cell, data) {
    var storeyNum = 4;
    if (/^E(\d+)$/.test(cell.col)) {
      storeyNum = parseInt(cell.col.slice(1), 10);
    } else if (cell.col === "projection") {
      storeyNum = 9;
    } else if (cell.col === "holon" || cell.col === "holons") {
      storeyNum = 8;
    } else if (cell.col === "screen" || cell.col === "lens") {
      storeyNum = 12;
    }
    isPaused = false;

    stageEl.innerHTML = pictureShellHtml(
      cell.title || hw("hd.v_ladder_title"),
      cell.subtitle || hw("hd.v_ladder_sub"),
      cell,
      "<button type='button' id='hd-play-btn' class='hd-btn'>Pause</button>" +
      "<button type='button' id='hd-step-btn' class='hd-btn'>" + escapeHtml(hw("hd.btn_step_storey")) + "</button>" +
      "<label>" + escapeHtml(hw("hd.lbl_ladder")) + " <input type='range' id='hd-ladder-slider' min='0' max='16' value='" + storeyNum + "'></label>",
      "hd-ladder-cv",
      660,
      400
    );

    var cv = document.getElementById("hd-ladder-cv");
    var playBtn = document.getElementById("hd-play-btn");
    var stepBtn = document.getElementById("hd-step-btn");
    var slider = document.getElementById("hd-ladder-slider");
    var readout = document.getElementById("hd-stage-readout");

    function draw() {
      var info = prepCanvas(cv, 660, 400, 380);
      var ctx = info.ctx, w = info.w, h = info.h, c = info.colors;
      ctx.clearRect(0, 0, w, h);
      ctx.fillStyle = c.bg;
      ctx.fillRect(0, 0, w, h);

      var padL = 44, padR = 20, padT = 34, padB = 82;
      var pw = w - padL - padR, ph = h - padT - padB;
      var colW = pw / 17;
      var zeroY = padT + ph * 0.58;

      ctx.strokeStyle = c.line;
      ctx.beginPath(); ctx.moveTo(padL, zeroY); ctx.lineTo(padL + pw, zeroY); ctx.stroke();

      data.storeys.forEach(function (st) {
        var x = padL + st.n * colW + 2;
        var bw = Math.max(8, colW - 4);
        var detH = st.det * (ph * 0.065);
        var isCur = st.n === storeyNum;
        ctx.fillStyle = isCur ? c.warn : st.det > 0 ? c.acc : st.det === 0 ? c.ok : c.put;
        ctx.globalAlpha = isCur ? 1.0 : 0.72;
        if (st.det >= 0) ctx.fillRect(x, zeroY - detH, bw, Math.max(3, detH));
        else ctx.fillRect(x, zeroY, bw, -detH);
        ctx.globalAlpha = 1.0;

        ctx.fillStyle = isCur ? c.warn : c.muted;
        ctx.font = (isCur ? "700 " : "") + "13px " + c.fontMono;
        ctx.fillText(String(st.n), x + bw * 0.2, zeroY + (st.det >= 0 ? 18 : -8));
      });

      // Birth badges along bottom
      ctx.fillStyle = c.fg;
      ctx.font = "600 13px " + c.fontUi;
      ctx.fillText(hw("hd.lbl_number_births"), padL, h - 42);
      data.births.forEach(function (b, bi) {
        var bx = padL + bi * (pw / 6);
        var active = b.storey <= storeyNum;
        ctx.fillStyle = b.storey === storeyNum ? c.warn : active ? c.ok : c.muted;
        ctx.font = (b.storey === storeyNum ? "700 " : "") + "13px " + c.fontUi;
        ctx.fillText("E" + b.storey + ": " + b.key, bx, h - 18);
      });

      var cur = data.storeys[storeyNum];
      ctx.fillStyle = c.fg;
      ctx.font = "600 13.5px " + c.fontUi;
      ctx.fillText("E_" + cur.n + " (" + cur.name + ") · det = " + cur.det + " · sig (" + cur.signature.join(",") + ")", padL, 22);

      readout.innerHTML =
        "<div class='hd-kv'><span>Storey</span><strong>E_" + cur.n + " — " + escapeHtml(cur.name) + "</strong></div>" +
        "<div class='hd-kv'><span>" + escapeHtml(hw("hd.lbl_cartan_sig")) + "</span><strong>det = " + cur.det + " · (" + cur.signature.join(", ") + ")</strong></div>" +
        "<div class='hd-kv'><span>Roots / stretch</span><strong>" + (cur.pos_roots !== null ? (2 * cur.pos_roots) + " roots" : cur.salem_lambda !== null ? "λ = " + cur.salem_lambda.toFixed(5) : "infinite null") + "</strong></div>" +
        "<div class='hd-kv'><span>Clocks / Weyl</span><strong>" + (cur.coxeter_order ? "h = " + cur.coxeter_order + " (|W|=" + cur.weyl_order + ")" : Object.keys(cur.clocks).join(", ") || "shear / stretch") + "</strong></div>";
    }

    slider.addEventListener("input", function () { isPaused = true; playBtn.textContent = "Play"; storeyNum = parseInt(slider.value, 10); draw(); });
    stepBtn.addEventListener("click", function () { isPaused = true; playBtn.textContent = "Play"; storeyNum = (storeyNum + 1) % 17; slider.value = String(storeyNum); draw(); });
    playBtn.addEventListener("click", function () { isPaused = !isPaused; playBtn.textContent = isPaused ? "Play" : "Pause"; });
    currentStepFn = function (k) { isPaused = true; playBtn.textContent = "Play"; storeyNum = (k * 4 + 2) % 17; slider.value = String(storeyNum); draw(); };

    draw();
    typesetMath(stageEl);
    activeTimer = setInterval(function () {
      if (!isPaused) { storeyNum = (storeyNum + 1) % 17; slider.value = String(storeyNum); draw(); }
    }, 600);
  }

  // ---- Kind 12: climb-zoom (continuous E8 -> E9 -> E12 zoom animation) ----
  function renderClimbZoom(cell, data) {
    var phase = 0; // 0..2.99 across E8 (0..1), E9 (1..2), E12 (2..3)
    isPaused = false;

    stageEl.innerHTML = pictureShellHtml(
      cell.title || hw("hd.v_climb_title"),
      cell.subtitle || hw("hd.v_climb_sub"),
      cell,
      "<button type='button' id='hd-play-btn' class='hd-btn'>Pause</button>" +
      "<button type='button' id='hd-step-btn' class='hd-btn'>" + escapeHtml(hw("hd.btn_next_storey")) + "</button>" +
      "<label>" + escapeHtml(hw("hd.lbl_depth_sel")) + " <select id='hd-climb-sel'>" +
      "<option value='0.3'>" + escapeHtml(hw("hd.lbl_clock_e8")) + "</option>" +
      "<option value='1.3'>" + escapeHtml(hw("hd.lbl_clock_e9")) + "</option>" +
      "<option value='2.3'>" + escapeHtml(hw("hd.lbl_clock_e12")) + "</option>" +
      "</select></label>",
      "hd-climb-cv",
      660,
      430
    );

    var cv = document.getElementById("hd-climb-cv");
    var playBtn = document.getElementById("hd-play-btn");
    var stepBtn = document.getElementById("hd-step-btn");
    var sel = document.getElementById("hd-climb-sel");
    var readout = document.getElementById("hd-stage-readout");

    function draw() {
      var info = prepCanvas(cv, 660, 430, 380);
      var ctx = info.ctx, w = info.w, h = info.h, c = info.colors;
      ctx.clearRect(0, 0, w, h);
      ctx.fillStyle = c.bg;
      ctx.fillRect(0, 0, w, h);

      var stageIdx = Math.floor(phase) % 3;
      var frac = phase - Math.floor(phase);
      var cx = w * 0.5, cy = h * 0.52;

      // Top progress ribbon E8 -> E9 -> E12
      var labels = [hw("hd.lbl_climb_e8"), hw("hd.lbl_climb_e9"), hw("hd.lbl_climb_e12")];
      labels.forEach(function (lb, li) {
        var bx = 18 + li * ((w - 36) / 3);
        ctx.fillStyle = li === stageIdx ? c.acc : c.muted;
        ctx.font = (li === stageIdx ? "700 " : "") + "13px " + c.fontUi;
        ctx.fillText(lb, bx, 22);
      });

      if (stageIdx === 0) {
        // Zooming into E8 rings
        var zoom = 1.0 + frac * 0.55;
        var maxR = Math.max.apply(null, data.e8.radii);
        var scale = (Math.min(w, h) * 0.36 / maxR) * zoom;
        ctx.strokeStyle = c.line;
        data.e8.radii.forEach(function (rad) {
          ctx.beginPath(); ctx.arc(cx, cy, rad * scale, 0, Math.PI * 2); ctx.stroke();
        });
        var tStep = Math.floor(frac * 30);
        data.e8.roots.forEach(function (rt) {
          var px = cx + rt.x * scale, py = cy - rt.y * scale;
          if (px < -10 || px > w + 10 || py < 30 || py > h + 10) return;
          ctx.fillStyle = rt.index === data.e8.featured[0].index ? c.warn : c.acc;
          ctx.globalAlpha = rt.index === data.e8.featured[0].index ? 1.0 : 0.45;
          ctx.beginPath(); ctx.arc(px, py, rt.index === tStep ? 5 : 2.5, 0, Math.PI * 2); ctx.fill();
        });
        ctx.globalAlpha = 1.0;
      } else if (stageIdx === 1) {
        // E9 carriers unfolding across 30 ticks
        var rt9 = data.e9.roots[0];
        var padX = 44, pw = w - 2 * padX;
        var colW = pw / data.e9.day;
        var cursor = Math.floor(frac * data.e9.day);
        [
          { k: "1", col: c.muted, y: cy - 95 },
          { k: "2", col: c.warn, y: cy - 32 },
          { k: "3", col: c.ok, y: cy + 32 },
          { k: "5", col: c.acc, y: cy + 95 },
        ].forEach(function (ln) {
          ctx.strokeStyle = ln.col;
          ctx.lineWidth = 2.2;
          ctx.beginPath();
          for (var t = 0; t < data.e9.day; t++) {
            var px = padX + (t + 0.5) * colW;
            var py = ln.y - rt9.carriers[ln.k][t] * 26;
            if (t === 0) ctx.moveTo(px, py); else ctx.lineTo(px, py);
          }
          ctx.stroke();
          ctx.fillStyle = ln.col;
          ctx.font = "600 13px " + c.fontUi;
          ctx.fillText("P_" + ln.k, 10, ln.y + 4);
        });
        ctx.strokeStyle = c.fg;
        ctx.setLineDash([4, 4]);
        var cxCur = padX + (cursor + 0.5) * colW;
        ctx.beginPath(); ctx.moveTo(cxCur, 40); ctx.lineTo(cxCur, h - 24); ctx.stroke();
        ctx.setLineDash([]);
      } else {
        // E12 4 null links rotating
        var ang = 0.4 + frac * 1.8;
        var scale12 = Math.min(w, h) * 0.30;
        var ca = Math.cos(ang); // DRAW-ONLY: 3D view rotation
        var sa = Math.sin(ang); // DRAW-ONLY: 3D view rotation
        var tips = data.e12.screen_links.map(function (col) {
          var rx = col[1] * ca - col[3] * sa;
          var rz = col[1] * sa + col[3] * ca;
          var ry = col[2] * 0.9 - rz * 0.38;
          return { x: cx + rx * scale12, y: cy - ry * scale12 };
        });
        ctx.strokeStyle = c.line;
        for (var a = 0; a < 4; a++) {
          for (var b = a + 1; b < 4; b++) {
            ctx.beginPath(); ctx.moveTo(tips[a].x, tips[a].y); ctx.lineTo(tips[b].x, tips[b].y); ctx.stroke();
          }
        }
        tips.forEach(function (tp, j) {
          ctx.strokeStyle = j === 0 ? c.warn : c.acc;
          ctx.lineWidth = 2.6;
          ctx.beginPath(); ctx.moveTo(cx, cy); ctx.lineTo(tp.x, tp.y); ctx.stroke();
          ctx.fillStyle = j === 0 ? c.warn : c.acc;
          ctx.beginPath(); ctx.arc(tp.x, tp.y, 6, 0, Math.PI * 2); ctx.fill();
          ctx.font = "600 13px " + c.fontUi;
          ctx.fillText("e_" + j, tp.x + 8, tp.y - 6);
        });
      }

      readout.innerHTML =
        "<div class='hd-kv'><span>Current storey</span><strong>" + (stageIdx === 0 ? "E8 (one holon)" : stageIdx === 1 ? "E9 (the modem)" : "E12 (the screen)") + "</strong></div>" +
        "<div class='hd-kv'><span>E8 structure</span><strong>240 roots · 8 rings · W³⁰ = 1</strong></div>" +
        "<div class='hd-kv'><span>E9 decomposition</span><strong>1 ⊕ W₂ ⊕ W₃ ⊕ W₅</strong></div>" +
        "<div class='hd-kv'><span>E12 signature</span><strong>(" + data.e12.signature.join(", ") + ") · 4 null links</strong></div>";
    }

    sel.addEventListener("change", function () { isPaused = true; playBtn.textContent = "Play"; phase = parseFloat(sel.value); draw(); });
    stepBtn.addEventListener("click", function () { isPaused = true; playBtn.textContent = "Play"; phase = ((Math.floor(phase) + 1) % 3) + 0.35; draw(); });
    playBtn.addEventListener("click", function () { isPaused = !isPaused; playBtn.textContent = isPaused ? "Play" : "Pause"; });
    currentStepFn = function (k) { isPaused = true; playBtn.textContent = "Play"; phase = (k * 0.85) % 3.0; draw(); };

    draw();
    typesetMath(stageEl);
    activeTimer = setInterval(function () {
      if (!isPaused) {
        phase = (phase + 0.04) % 3.0;
        draw();
      }
    }, 80);
  }

  // ---- Kind 13: walker-cloud (Atom from signed walkers) ----
  function renderWalkerCloud(cell, data) {
    var lvlIdx = 0;
    var mode = "pure";
    var yaw = 0.55;
    var pitch = 0.30;
    var dragPt = null;
    isPaused = false;

    var opts = data.levels.map(function (lv, idx) {
      return "<option value='" + idx + "'>" + escapeHtml(lv.label) + " (Z=" + lv.Z + ", n_e=" + lv.n_e + ")</option>";
    }).join("");

    var omitRows = (data.omitted || []).map(function (om) {
      return "<div class='hd-kv'><span>" + escapeHtml(hw("hd.lbl_atom_omitted")) + " " + escapeHtml(om.name) + "</span><strong>" + escapeHtml(om.reason) + "</strong></div>";
    }).join("");

    stageEl.innerHTML = pictureShellHtml(
      cell.title || hw("hd.v_atoms_title"),
      cell.subtitle || hw("hd.v_atoms_sub"),
      cell,
      "<button type='button' id='hd-play-btn' class='hd-btn'>Pause</button>" +
      "<button type='button' id='hd-atom-pure' class='hd-btn is-active'>" + escapeHtml(hw("hd.lbl_atom_pure")) + "</button>" +
      "<button type='button' id='hd-atom-mixed' class='hd-btn'>" + escapeHtml(hw("hd.lbl_atom_mixed")) + "</button>" +
      "<label>" + escapeHtml(hw("hd.lbl_atom_level")) + " <select id='hd-atom-lvl'>" + opts + "</select></label>",
      "hd-atom-cv",
      660,
      430,
      omitRows ? "<div class='hd-readout'>" + omitRows + "</div>" : ""
    );

    var cv = document.getElementById("hd-atom-cv");
    var playBtn = document.getElementById("hd-play-btn");
    var pureBtn = document.getElementById("hd-atom-pure");
    var mixedBtn = document.getElementById("hd-atom-mixed");
    var lvlSel = document.getElementById("hd-atom-lvl");
    var readout = document.getElementById("hd-stage-readout");

    function syncBtns() {
      pureBtn.classList.toggle("is-active", mode === "pure");
      mixedBtn.classList.toggle("is-active", mode === "mixed");
    }

    function draw() {
      syncBtns();
      var info = prepCanvas(cv, 660, 430, 380);
      var ctx = info.ctx, w = info.w, h = info.h, c = info.colors;
      ctx.clearRect(0, 0, w, h);
      ctx.fillStyle = c.bg;
      ctx.fillRect(0, 0, w, h);

      var lv = data.levels[lvlIdx];
      var flat = lv[mode];
      var a = lv.link_bohr;
      var maxRank = Math.max(0, lv.n_e - 1);

      // Left panel: 3D electron cloud
      var cx = w * 0.31, cy = h * 0.52;
      var extent = lv.n_e === 1 ? 5.5 : 8.5;
      var scale = Math.min(w * 0.25, h * 0.39) / extent;
      var cyaw = Math.cos(yaw); // DRAW-ONLY: 3D view rotation
      var syaw = Math.sin(yaw); // DRAW-ONLY: 3D view rotation
      var cp = Math.cos(pitch); // DRAW-ONLY: 3D view rotation
      var sp = Math.sin(pitch); // DRAW-ONLY: 3D view rotation

      // Reference Bohr circles (2 a0 and 4 a0)
      ctx.strokeStyle = c.line;
      ctx.lineWidth = 1;
      [2, 4].forEach(function (rb) {
        ctx.beginPath();
        ctx.arc(cx, cy, rb * scale, 0, Math.PI * 2);
        ctx.stroke();
      });

      // Axes cross at nucleus
      ctx.strokeStyle = c.muted;
      ctx.globalAlpha = 0.35;
      ctx.beginPath();
      ctx.moveTo(cx - 8, cy); ctx.lineTo(cx + 8, cy);
      ctx.moveTo(cx, cy - 8); ctx.lineTo(cx, cy + 8);
      ctx.stroke();
      ctx.globalAlpha = 1.0;

      var rankCols = [c.acc, c.put, c.warn];
      var nPts = flat.length / 4;
      for (var i = 0; i < nPts; i++) {
        var x = flat[4 * i] * a;
        var y = flat[4 * i + 1] * a;
        var z = flat[4 * i + 2] * a;
        var rk = flat[4 * i + 3];
        var rx = x * cyaw - z * syaw;
        var rz = x * syaw + z * cyaw;
        var ry = y * cp - rz * sp;
        var px = cx + rx * scale;
        var py = cy - ry * scale;
        var col = rk === maxRank && lv.n_e > 1 ? rankCols[2] : (rk === 0 ? rankCols[0] : rankCols[1]);
        ctx.fillStyle = col;
        ctx.globalAlpha = (rk === maxRank || lv.n_e === 1) ? 0.52 : 0.18;
        ctx.fillRect(px - 1.3, py - 1.3, 2.6, 2.6);
      }
      ctx.globalAlpha = 1.0;

      // Nucleus dot
      ctx.fillStyle = c.fg;
      ctx.beginPath();
      ctx.arc(cx, cy, 3.2, 0, Math.PI * 2);
      ctx.fill();

      ctx.fillStyle = c.fg;
      ctx.font = "600 13.5px " + c.fontUi;
      ctx.fillText(lv.label + " (" + mode + ")", 16, 22);

      // Right panel: radial density D(r) = 4 pi r^2 rho(r)
      var rx0 = w * 0.58, rw = w * 0.38, py0 = 42, ph = h - 92;
      ctx.strokeStyle = c.line;
      ctx.lineWidth = 1;
      ctx.strokeRect(rx0, py0, rw, ph);
      ctx.fillStyle = c.fg;
      ctx.font = "600 13.5px " + c.fontUi;
      ctx.fillText(hw("hd.lbl_atom_radial") + " D(r)", rx0, 22);

      var rp = lv.radial_pure, rm = lv.radial_mixed;
      var maxD = 0.01;
      rp.D.forEach(function (v) { if (v > maxD) maxD = v; });
      rm.D.forEach(function (v) { if (v > maxD) maxD = v; });
      maxD *= 1.08;
      var rMax = rp.r[rp.r.length - 1] + (rp.r[1] - rp.r[0]) * 0.5;
      function xOf(rv) { return rx0 + (rv / rMax) * rw; }
      function yOf(dv) { return py0 + ph - (dv / maxD) * ph; }

      // Guided (mixed) dashed curve
      ctx.strokeStyle = c.muted;
      ctx.lineWidth = 1.6;
      ctx.setLineDash([4, 3]);
      ctx.beginPath();
      rm.r.forEach(function (rv, idx) {
        var px = xOf(rv), py = yOf(rm.D[idx]);
        if (idx === 0) ctx.moveTo(px, py); else ctx.lineTo(px, py);
      });
      ctx.stroke();
      ctx.setLineDash([]);

      // Pure |psi|^2 solid curve
      ctx.strokeStyle = c.warn;
      ctx.lineWidth = 2.3;
      ctx.beginPath();
      rp.r.forEach(function (rv, idx) {
        var px = xOf(rv), py = yOf(rp.D[idx]);
        if (idx === 0) ctx.moveTo(px, py); else ctx.lineTo(px, py);
      });
      ctx.stroke();

      ctx.fillStyle = c.muted;
      ctx.font = "12px " + c.fontMono;
      for (var rt = 0; rt <= 12; rt += 3) {
        ctx.fillText(String(rt), xOf(rt) - 4, py0 + ph + 16);
      }
      ctx.fillText("r / a₀", rx0 + rw * 0.40, h - 14);
      ctx.fillStyle = c.warn;
      ctx.fillText("— pure", rx0 + 10, py0 + 18);
      ctx.fillStyle = c.muted;
      ctx.fillText("-- mixed", rx0 + 76, py0 + 18);

      var radiiStr = lv.mean_ranked_radii.map(function (v) { return v.toFixed(2); }).join(", ");
      var pks = (mode === "pure" ? lv.peaks_pure : lv.peaks_mixed).map(function (v) { return v.toFixed(2); }).join(", ") || "—";
      readout.innerHTML =
        "<div class='hd-kv'><span>" + escapeHtml(hw("hd.lbl_atom_energy")) + "</span><strong>" + lv.energy_ry.toFixed(3) + " ± " + lv.se_ry.toFixed(3) + " Ry</strong></div>" +
        "<div class='hd-kv'><span>" + escapeHtml(hw("hd.lbl_atom_ess")) + "</span><strong>" + Math.round(lv.ess_pure) + " / " + lv.n_recorded + "</strong></div>" +
        "<div class='hd-kv'><span>" + escapeHtml(hw("hd.lbl_atom_radii")) + "</span><strong>[" + radiiStr + "] a₀</strong></div>" +
        "<div class='hd-kv'><span>" + escapeHtml(hw("hd.lbl_atom_peaks")) + "</span><strong>" + pks + " a₀</strong></div>";
    }

    lvlSel.addEventListener("change", function () { lvlIdx = parseInt(lvlSel.value, 10); draw(); });
    pureBtn.addEventListener("click", function () { mode = "pure"; draw(); });
    mixedBtn.addEventListener("click", function () { mode = "mixed"; draw(); });
    playBtn.addEventListener("click", function () { isPaused = !isPaused; playBtn.textContent = isPaused ? "Play" : "Pause"; });
    cv.addEventListener("pointerdown", function (ev) { dragPt = [ev.clientX, ev.clientY]; cv.setPointerCapture(ev.pointerId); });
    cv.addEventListener("pointerup", function () { dragPt = null; });
    cv.addEventListener("pointermove", function (ev) {
      if (!dragPt) return;
      yaw += (ev.clientX - dragPt[0]) * 0.01;
      pitch = Math.max(-1.4, Math.min(1.4, pitch + (ev.clientY - dragPt[1]) * 0.01));
      dragPt = [ev.clientX, ev.clientY];
      draw();
    });
    currentStepFn = function (k) { isPaused = true; playBtn.textContent = "Play"; lvlIdx = k % data.levels.length; lvlSel.value = String(lvlIdx); draw(); };

    draw();
    typesetMath(stageEl);
    activeTimer = setInterval(function () {
      if (!isPaused && !dragPt) { yaw += 0.025; draw(); }
    }, 60);
  }

  // ---- Kind 14: two-stars (Gravity on the screen, AN) ----
  function renderTwoStars(cell, data) {
    var presetIdx = data.default_preset_idx || 2;
    var frameIdx = data.default_frame_idx || 4;
    var yaw = 0.52;
    var pitch = 0.28;
    var dragPt = null;
    isPaused = true;

    var presetOpts = data.presets.map(function (p, idx) {
      return "<option value='" + idx + "'" + (idx === presetIdx ? " selected" : "") + ">M/R = " + p.M_over_R.toFixed(2) + "</option>";
    }).join("");

    var maxFr = data.presets[presetIdx].frames.length - 1;
    stageEl.innerHTML = pictureShellHtml(
      cell.title || hw("hd.v_twostars_title"),
      cell.subtitle || hw("hd.v_twostars_sub"),
      cell,
      "<button type='button' id='hd-play-btn' class='hd-btn'>" + escapeHtml(hw("hd.btn_approach")) + "</button>" +
      "<button type='button' id='hd-reset-btn' class='hd-btn'>" + escapeHtml(hw("hd.btn_apart")) + "</button>" +
      "<label>" + escapeHtml(hw("hd.lbl_sep")) + " <input type='range' id='hd-ts-d' min='0' max='" + maxFr + "' value='" + frameIdx + "'></label>" +
      "<label>" + escapeHtml(hw("hd.lbl_compact")) + " <select id='hd-ts-k'>" + presetOpts + "</select></label>",
      "hd-twostars-cv",
      660,
      430
    );

    var cv = document.getElementById("hd-twostars-cv");
    var playBtn = document.getElementById("hd-play-btn");
    var resetBtn = document.getElementById("hd-reset-btn");
    var dSlider = document.getElementById("hd-ts-d");
    var kSel = document.getElementById("hd-ts-k");
    var readout = document.getElementById("hd-stage-readout");

    function proj3(x, y, z, cx, cy, scale) {
      var cyaw = Math.cos(yaw); // DRAW-ONLY: 3D view rotation
      var syaw = Math.sin(yaw); // DRAW-ONLY: 3D view rotation
      var cp = Math.cos(pitch); // DRAW-ONLY: 3D view rotation
      var sp = Math.sin(pitch); // DRAW-ONLY: 3D view rotation
      var rx = x * cyaw - z * syaw;
      var rz = x * syaw + z * cyaw;
      var ry = y * cp - rz * sp;
      return { x: cx + rx * scale, y: cy - ry * scale };
    }

    function draw() {
      var info = prepCanvas(cv, 660, 430, 380);
      var ctx = info.ctx, w = info.w, h = info.h, c = info.colors;
      ctx.clearRect(0, 0, w, h);
      ctx.fillStyle = c.bg;
      ctx.fillRect(0, 0, w, h);

      var preset = data.presets[presetIdx];
      var fr = preset.frames[frameIdx];
      var d = fr.d_over_R;

      // Left panel: 2D axial field slice + 3D rotating wireframe stars & critical u >= 1 surface
      var lx0 = 16, lw = w * 0.54, py0 = 36, ph = h - 72;
      ctx.strokeStyle = c.line;
      ctx.lineWidth = 1;
      ctx.strokeRect(lx0, py0, lw, ph);
      ctx.fillStyle = c.fg;
      ctx.font = "600 13.5px " + c.fontUi;
      ctx.fillText(hw("hd.lbl_view_3d"), lx0, 22);

      // Draw background meridional u(x, r) field heatmap from precomputed slice_u
      var dims = data.slice_dims;
      var cw = lw / dims.nx;
      var ch = (ph * 0.45) / dims.nr;
      var midY = py0 + ph * 0.5;
      for (var ix = 0; ix < dims.nx; ix++) {
        for (var ir = 0; ir < dims.nr; ir++) {
          var uVal = fr.slice_u[ix * dims.nr + ir] * 0.001;
          if (uVal < 0.25) continue;
          var alpha = uVal >= 1.0 ? 0.55 : Math.min(0.42, (uVal - 0.25) * 0.55);
          ctx.fillStyle = uVal >= 1.0 ? c.warn : c.acc;
          ctx.globalAlpha = alpha;
          var px0 = lx0 + ix * cw;
          ctx.fillRect(px0, midY - (ir + 1) * ch, cw + 0.5, ch + 0.5);
          ctx.fillRect(px0, midY + ir * ch, cw + 0.5, ch + 0.5);
        }
      }
      ctx.globalAlpha = 1.0;

      // Overlay 3D rotating star spheres and critical u = 1 surface rings
      var cx3 = lx0 + lw * 0.5, cy3 = midY;
      var scale3 = lw / 7.2;
      [-0.5 * d, 0.5 * d].forEach(function (sx) {
        ctx.strokeStyle = c.acc;
        ctx.lineWidth = 1.2;
        ctx.globalAlpha = 0.65;
        data.sphere_rings.forEach(function (ring) {
          ctx.beginPath();
          ring.forEach(function (pt, idx) {
            var p2 = proj3(sx + pt[0], pt[1], pt[2], cx3, cy3, scale3);
            if (idx === 0) ctx.moveTo(p2.x, p2.y); else ctx.lineTo(p2.x, p2.y);
          });
          ctx.stroke();
        });
      });
      ctx.globalAlpha = 1.0;

      if (fr.crit_rings && fr.crit_rings.length) {
        ctx.strokeStyle = c.warn;
        ctx.lineWidth = 1.6;
        fr.crit_rings.forEach(function (cr, idx) {
          if (idx % 2 !== 0 && fr.crit_rings.length > 16) return;
          var xr = cr[0], rr = cr[1];
          ctx.beginPath();
          data.circle_pts.forEach(function (cp, ci) {
            var p2 = proj3(xr, rr * cp.c, rr * cp.s, cx3, cy3, scale3);
            if (ci === 0) ctx.moveTo(p2.x, p2.y); else ctx.lineTo(p2.x, p2.y);
          });
          ctx.stroke();
        });
      }

      ctx.fillStyle = c.muted;
      ctx.font = "12px " + c.fontMono;
      ctx.fillText("d/R = " + d.toFixed(2) + " · M/R = " + preset.M_over_R.toFixed(2), lx0 + 8, py0 + ph - 10);

      // Right panel: 1D axial profile u(x, 0, 0)
      var rx0 = lx0 + lw + 28, rw = w - rx0 - 16;
      ctx.strokeStyle = c.line;
      ctx.lineWidth = 1;
      ctx.strokeRect(rx0, py0, rw, ph);
      ctx.fillStyle = c.fg;
      ctx.font = "600 13.5px " + c.fontUi;
      ctx.fillText(hw("hd.lbl_axis_slice"), rx0, 22);

      var uMaxPlot = 1.85;
      function xAx(xv) { return rx0 + ((xv - dims.x_min) / (dims.x_max - dims.x_min)) * rw; }
      function yAx(uv) { return py0 + ph - (Math.min(uMaxPlot, uv) / uMaxPlot) * ph; }

      // Limit line u = 1
      var yLim = yAx(1.0);
      ctx.strokeStyle = c.warn;
      ctx.setLineDash([5, 4]);
      ctx.beginPath(); ctx.moveTo(rx0, yLim); ctx.lineTo(rx0 + rw, yLim); ctx.stroke();
      ctx.setLineDash([]);
      ctx.fillStyle = c.warn;
      ctx.font = "600 12px " + c.fontMono;
      ctx.fillText("u = 1", rx0 + 6, yLim - 6);

      // Profile curve
      ctx.strokeStyle = c.acc;
      ctx.lineWidth = 2.2;
      ctx.beginPath();
      fr.axis_profile.forEach(function (pt, idx) {
        var px = xAx(pt.x), py = yAx(pt.u);
        if (idx === 0) ctx.moveTo(px, py); else ctx.lineTo(px, py);
      });
      ctx.stroke();

      // Peak marker
      ctx.fillStyle = fr.critical ? c.warn : c.ok;
      ctx.beginPath();
      ctx.arc(xAx(fr.max_x), yAx(fr.max_u), 5.5, 0, Math.PI * 2);
      ctx.fill();

      ctx.fillStyle = c.muted;
      ctx.font = "12px " + c.fontMono;
      ctx.fillText("x / R", rx0 + rw * 0.42, h - 14);

      var critHtml = fr.critical
        ? "<span class='hd-warn-txt'>" + fr.critical_volume.toFixed(3) + " R³ (r_eq = " + fr.equiv_radius.toFixed(3) + " R)</span>"
        : escapeHtml(hw("hd.lbl_none_yet"));
      var clockOrLim = fr.critical
        ? preset.merged_limit_rho.toFixed(3) + " R"
        : fr.min_clock_N.toFixed(3);
      var clockOrLimLbl = fr.critical ? hw("hd.lbl_merged_lim") : hw("hd.lbl_min_clock");

      readout.innerHTML =
        "<div class='hd-kv'><span>" + escapeHtml(hw("hd.lbl_own_u")) + "</span><strong>" + preset.own_u.toFixed(3) + " (" + escapeHtml(hw("hd.lbl_below_lim")) + ")</strong></div>" +
        "<div class='hd-kv'><span>" + escapeHtml(hw("hd.lbl_max_u")) + "</span><strong>" + fr.max_u.toFixed(3) + " (x = " + fr.max_x.toFixed(2) + " R)</strong></div>" +
        "<div class='hd-kv'><span>" + escapeHtml(hw("hd.lbl_crit_reg")) + "</span><strong>" + critHtml + "</strong></div>" +
        "<div class='hd-kv'><span>" + escapeHtml(clockOrLimLbl) + "</span><strong>" + clockOrLim + "</strong></div>";
    }

    dSlider.addEventListener("input", function () {
      isPaused = true;
      playBtn.textContent = hw("hd.btn_approach");
      frameIdx = parseInt(dSlider.value, 10);
      draw();
    });
    kSel.addEventListener("change", function () {
      presetIdx = parseInt(kSel.value, 10);
      draw();
    });
    playBtn.addEventListener("click", function () {
      isPaused = !isPaused;
      playBtn.textContent = isPaused ? hw("hd.btn_approach") : hw("hd.btn_pause");
    });
    resetBtn.addEventListener("click", function () {
      isPaused = true;
      playBtn.textContent = hw("hd.btn_approach");
      frameIdx = data.default_frame_idx || 4;
      dSlider.value = String(frameIdx);
      draw();
    });
    cv.addEventListener("pointerdown", function (ev) { dragPt = [ev.clientX, ev.clientY]; cv.setPointerCapture(ev.pointerId); });
    cv.addEventListener("pointerup", function () { dragPt = null; });
    cv.addEventListener("pointermove", function (ev) {
      if (!dragPt) return;
      yaw += (ev.clientX - dragPt[0]) * 0.01;
      pitch = Math.max(-1.4, Math.min(1.4, pitch + (ev.clientY - dragPt[1]) * 0.01));
      dragPt = [ev.clientX, ev.clientY];
      draw();
    });
    currentStepFn = function (k) {
      isPaused = true;
      playBtn.textContent = hw("hd.btn_approach");
      frameIdx = (k * 4) % data.presets[presetIdx].frames.length;
      dSlider.value = String(frameIdx);
      draw();
    };

    draw();
    typesetMath(stageEl);
    activeTimer = setInterval(function () {
      if (!isPaused) {
        if (frameIdx < data.presets[presetIdx].frames.length - 1) {
          frameIdx += 1;
          dSlider.value = String(frameIdx);
          draw();
        } else {
          isPaused = true;
          playBtn.textContent = hw("hd.btn_approach");
        }
      }
    }, 180);
  }

  var KIND_RENDERERS = {
    "roots-rings": renderRootsRings,
    "bit-strip": renderBitStrip,
    "block-235": renderBlock235,
    "mercator-curve": renderMercatorCurve,
    "links-cone": renderLinksCone,
    "koide-wheel": renderKoideWheel,
    "rolling-triangle": renderRollingTriangle,
    "curve-over-time": renderCurveOverTime,
    "horizon-focus": renderHorizonFocus,
    "measured-compare": renderMeasuredCompare,
    "storey-ladder": renderStoreyLadder,
    "climb-zoom": renderClimbZoom,
    "walker-cloud": renderWalkerCloud,
    "two-stars": renderTwoStars,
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
    var colIdx = sheetData.columns.findIndex(function (c) { return c.key === cell.col; });
    var colMeta = sheetData.columns[colIdx];
    var colPlace = colMeta.storey_label + (colMeta.layer_label !== colMeta.storey_label ? " · " + colMeta.layer_label : "");

    stageEl.classList.remove("hd-zoom-deeper", "hd-zoom-shallower");
    if (lastColIdx !== null && lastColIdx !== colIdx) {
      void stageEl.offsetWidth;
      stageEl.classList.add(colIdx > lastColIdx ? "hd-zoom-deeper" : "hd-zoom-shallower");
    }
    lastColIdx = colIdx;

    crumbEl.innerHTML =
      "<a href='#'>Big sheet</a> · <span>" + escapeHtml(rowMeta.group) + "</span> · " +
      "<strong>" + rowMeta.label_html + "</strong> · <strong>" + escapeHtml(colPlace) + "</strong> " +
      "<code>#" + escapeHtml(addr) + "</code>";

    var prevDepth = neighbourDepth(cell.row, cell.col, -1);
    var nextDepth = neighbourDepth(cell.row, cell.col, 1);
    renderEdge(edgePrevEl, prevDepth, "↑ Shallower:");
    renderEdge(edgeNextEl, nextDepth, "↓ Deeper:");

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

    var pkind = cell.picture_kind;
    if (pkind && pkind !== "formula-only" && KIND_RENDERERS[pkind] && cell.data_file) {
      stageEl.innerHTML = "<p class='meta-line'>" + escapeHtml(hw("hd.loading")) + "</p>";
      loadJson("data/" + cell.data_file)
        .then(function (payload) {
          if (currentAddr === addr) KIND_RENDERERS[pkind](cell, payload);
        })
        .catch(function (err) {
          stageEl.innerHTML = "<p class='meta-line'>" + escapeHtml(hw("hd.err_view")) + " " + escapeHtml(err.message) + "</p>";
        });
    } else if (cell.kind === "formula" || cell.kind === "view") {
      var reasonLine = cell.reason ? "<p class='meta-line'>" + escapeHtml(cell.reason) + "</p>" : "";
      stageEl.innerHTML =
        "<div class='hd-stage-header'>" +
        "<h2>" + escapeHtml(rowMeta.latex || "") + " · " + escapeHtml(colPlace) + "</h2>" +
        "<p class='hd-stage-sub'>" + escapeHtml(hw("hd.tested_from")) + " <code>physics.observer.sheets.cheatsheet</code>.</p>" +
        "</div>" +
        "<div class='hd-formula-box'>" +
        (cell.math_tex ? "<div>" + escapeHtml(cell.math_tex) + "</div>" : (cell.math_html ? "<div>" + cell.math_html + "</div>" : "")) +
        (cell.const_tex ? "<div class='hd-consts'>" + escapeHtml(cell.const_tex) + "</div>" : (cell.const_html ? "<div class='hd-consts'>" + cell.const_html + "</div>" : "")) +
        "</div>" +
        reasonLine +
        "<p class='meta-line'>" + sourceLinkHtml(cell) + "</p>";
      typesetMath(stageEl);
    } else if (cell.kind === "na") {
      stageEl.innerHTML =
        "<div class='hd-stage-header'>" +
        "<h2>" + rowMeta.label_html + " · " + escapeHtml(colPlace) + "</h2>" +
        "</div>" +
        "<div class='hd-formula-box'><strong>" + escapeHtml(hw("hd.cannot_be")) + "</strong></div>" +
        "<p class='meta-line'>" + sourceLinkHtml(cell) + "</p>";
    } else {
      stageEl.innerHTML =
        "<div class='hd-stage-header'>" +
        "<h2>" + rowMeta.label_html + " · " + escapeHtml(colPlace) + "</h2>" +
        "</div>" +
        "<div class='hd-formula-box'><span class='meta-line'>" + escapeHtml(hw("hd.open_cell")) + "</span></div>";
    }
  }

  function showGrid() {
    stopAnimations();
    currentAddr = null;
    lastColIdx = null;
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
      if (stageEl) stageEl.innerHTML = "<p class='meta-line'>" + escapeHtml(hw("hd.err_sheet")) + " " + escapeHtml(err.message) + "</p>";
    });
})();
