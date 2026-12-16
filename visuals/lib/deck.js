(function (global) {
  "use strict";

  const TONE = Object.freeze({
    2: "rgb(240,230,90)",
    3: "rgb(70,200,235)",
    5: "rgb(230,110,230)",
    steady: "#969696"
  });

  const DIVERGING = Object.freeze(["#b2182b", "#d4d4d4", "#2166ac"]);

  const VIRIDIS = Object.freeze([
    "#440154", "#482878", "#3e4989", "#31688e", "#26828e",
    "#1f9e89", "#35b779", "#6ece58", "#b5de2b", "#fde725"
  ]);

  function _hexToRgb(hex) {
    const h = hex.replace("#", "");
    return [
      parseInt(h.slice(0, 2), 16),
      parseInt(h.slice(2, 4), 16),
      parseInt(h.slice(4, 6), 16)
    ];
  }

  function mixColor(hexA, hexB, f) {
    const t = Math.max(0, Math.min(1, f));
    const a = _hexToRgb(hexA);
    const b = _hexToRgb(hexB);
    return "#" + [0, 1, 2].map(function (i) {
      return Math.round(a[i] + (b[i] - a[i]) * t).toString(16).padStart(2, "0");
    }).join("");
  }

  function seqColor(t) {
    const f = Math.max(0, Math.min(1, t)) * (VIRIDIS.length - 1);
    const i = Math.min(Math.floor(f), VIRIDIS.length - 2);
    return mixColor(VIRIDIS[i], VIRIDIS[i + 1], f - i);
  }

  function divColor(t) {
    const f = Math.max(-1, Math.min(1, t));
    return f >= 0 ? mixColor(DIVERGING[1], DIVERGING[2], f) : mixColor(DIVERGING[1], DIVERGING[0], -f);
  }

  function cssVars() {
    const s = getComputedStyle(document.documentElement);
    const keys = ["bg", "panel", "line", "text", "muted", "a", "w", "grid", "free", "cone", "ok", "bad"];
    const out = {};
    keys.forEach(function (k) {
      out[k] = s.getPropertyValue("--" + k).trim();
    });
    return out;
  }

  function loadData(url) {
    if (typeof global.SCENE_DATA !== "undefined") {
      return Promise.resolve(global.SCENE_DATA);
    }
    return Promise.reject(new Error("no data.js"));
  }

  function loadRoots(url) {
    if (typeof global.HOLODECK_ROOTS !== "undefined") {
      return Promise.resolve(global.HOLODECK_ROOTS);
    }
    return Promise.reject(new Error("no roots.js"));
  }

  function _esc(str) {
    return String(str)
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;");
  }

  function _inlineMd(text) {
    let s = _esc(text);
    s = s.replace(/`([^`]+)`/g, "<code>$1</code>");
    s = s.replace(/\*\*([^*]+)\*\*/g, "<strong>$1</strong>");
    s = s.replace(/\*([^*]+)\*/g, "<em>$1</em>");
    s = s.replace(/\[([^\]]+)\]\(([^)]+)\)/g, function (_, label, href) {
      if (/^(https?:)?\/\//i.test(href)) return label;
      return '<a href="' + href + '">' + label + "</a>";
    });
    return s;
  }

  function markdownToHtml(md) {
    if (!md) return "";
    const lines = String(md).replace(/\r\n/g, "\n").split("\n");
    const out = [];
    let inList = false;
    let para = [];

    function flushPara() {
      if (para.length) {
        out.push("<p>" + _inlineMd(para.join(" ")) + "</p>");
        para = [];
      }
    }
    function closeList() {
      if (inList) {
        out.push("</ul>");
        inList = false;
      }
    }

    for (let i = 0; i < lines.length; i++) {
      const line = lines[i].trim();
      if (!line) {
        flushPara();
        closeList();
        continue;
      }
      const hm = line.match(/^(#{1,3})\s+(.*)$/);
      if (hm) {
        flushPara();
        closeList();
        const lvl = hm[1].length;
        out.push("<h" + lvl + ">" + _inlineMd(hm[2]) + "</h" + lvl + ">");
        continue;
      }
      if (line.startsWith("- ") || line.startsWith("* ")) {
        flushPara();
        if (!inList) {
          out.push("<ul>");
          inList = true;
        }
        out.push("<li>" + _inlineMd(line.slice(2)) + "</li>");
        continue;
      }
      closeList();
      para.push(line);
    }
    flushPara();
    closeList();
    return out.join("\n");
  }

  function renderNotes(md, target) {
    const text = typeof md === "string" ? md : (global.SCENE_NOTES || "");
    const el = target || document.querySelector(".deck-notes-body");
    if (el) {
      el.innerHTML = markdownToHtml(text);
    }
    return el;
  }

  function setTickDisplay(tick, dayLength) {
    const dLen = dayLength || 30;
    const dayPos = ((tick % dLen) + dLen) % dLen;
    const tEl = document.getElementById("deck-tick");
    const dEl = document.getElementById("deck-day-readout");
    if (tEl) tEl.textContent = String(tick).replace("-", "−");
    if (dEl) dEl.textContent = dayPos + " / " + dLen;
  }

  function fitCanvas(cv, height) {
    const dpr = global.devicePixelRatio || 1;
    const w = cv.clientWidth || parseInt(cv.getAttribute("width"), 10) || 300;
    const h = height || cv.clientHeight || parseInt(cv.getAttribute("height"), 10) || 200;
    cv.style.height = h + "px";
    const pw = Math.round(w * dpr);
    const ph = Math.round(h * dpr);
    if (cv.width !== pw || cv.height !== ph) {
      cv.width = pw;
      cv.height = ph;
    }
    const ctx = cv.getContext("2d");
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    ctx.clearRect(0, 0, w, h);
    return { ctx: ctx, width: w, height: h, dpr: dpr };
  }

  let _svgNs = null;
  function _getSvgNs(parent) {
    if (parent && parent.namespaceURI && parent.namespaceURI.indexOf("svg") !== -1) {
      return parent.namespaceURI;
    }
    if (!_svgNs) {
      const box = document.createElement("div");
      box.innerHTML = "<svg></svg>";
      _svgNs = box.firstChild.namespaceURI;
    }
    return _svgNs;
  }

  function svgEl(tag, attrs, text, parent) {
    const ns = _getSvgNs(parent);
    const el = document.createElementNS(ns, tag);
    if (attrs) {
      Object.keys(attrs).forEach(function (k) {
        if (attrs[k] !== null && attrs[k] !== undefined) {
          el.setAttribute(k, String(attrs[k]));
        }
      });
    }
    if (text !== null && text !== undefined) {
      el.textContent = String(text);
    }
    if (parent) {
      parent.appendChild(el);
    }
    return el;
  }

  function fmtNum(v, digits) {
    if (v === null || v === undefined || Number.isNaN(v)) return "–";
    if (!Number.isFinite(v)) return v > 0 ? "+∞" : "−∞";
    const d = digits === undefined ? 4 : digits;
    return Number(v).toFixed(d).replace("-", "−");
  }

  function fmtFrac(p, q) {
    if (q === undefined) return String(p).replace(/-/g, "−");
    if (q === 0) return p === 0 ? "0" : (p > 0 ? "+∞" : "−∞");
    let num = Number(p), den = Number(q);
    if (den < 0) { num = -num; den = -den; }
    let a = Math.abs(num), b = Math.abs(den);
    while (b) { const t = b; b = a % b; a = t; }
    const g = a || 1;
    num /= g; den /= g;
    return (den === 1 ? String(num) : num + "/" + den).replace("-", "−");
  }

  const rot3 = {
    mul: function (A, B) {
      return A.map(function (r) {
        return [0, 1, 2].map(function (j) {
          return r[0] * B[0][j] + r[1] * B[1][j] + r[2] * B[2][j];
        });
      });
    },
    app: function (A, p) {
      return [
        A[0][0] * p[0] + A[0][1] * p[1] + A[0][2] * p[2],
        A[1][0] * p[0] + A[1][1] * p[1] + A[1][2] * p[2],
        A[2][0] * p[0] + A[2][1] * p[1] + A[2][2] * p[2]
      ];
    },
    about: function (axis, angle) {
      const len = Math.hypot(axis[0], axis[1], axis[2]) || 1;
      const x = axis[0] / len, y = axis[1] / len, z = axis[2] / len;
      const c = Math.cos(angle), s = Math.sin(angle), C = 1 - c;
      return [
        [c + x * x * C, x * y * C - z * s, x * z * C + y * s],
        [y * x * C + z * s, c + y * y * C, y * z * C - x * s],
        [z * x * C - y * s, z * y * C + x * s, c + z * z * C]
      ];
    },
    view: function (yaw, pitch) {
      return rot3.mul(rot3.about([1, 0, 0], pitch), rot3.about([0, 1, 0], yaw));
    },
    project: function (p, V, cx, cy, scale) {
      const q = rot3.app(V, p);
      return [cx + scale * q[0], cy - scale * q[1], q[2]];
    }
  };

  function bindOrbit(el, onRot, opts) {
    const o = opts || {};
    let yaw = o.yaw !== undefined ? o.yaw : 0.55;
    let pitch = o.pitch !== undefined ? o.pitch : 0.35;
    const minPitch = o.minPitch !== undefined ? o.minPitch : -1.5;
    const maxPitch = o.maxPitch !== undefined ? o.maxPitch : 1.5;
    const sens = o.sens !== undefined ? o.sens : 0.01;
    let drag = null;
    if (el) {
      el.style.touchAction = "none";
      el.style.cursor = "grab";
      el.addEventListener("pointerdown", function (e) {
        drag = [e.clientX, e.clientY, yaw, pitch];
        if (el.setPointerCapture) el.setPointerCapture(e.pointerId);
        el.style.cursor = "grabbing";
      });
      el.addEventListener("pointermove", function (e) {
        if (!drag) return;
        yaw = drag[2] + (e.clientX - drag[0]) * sens;
        pitch = Math.max(minPitch, Math.min(maxPitch, drag[3] + (e.clientY - drag[1]) * sens));
        if (onRot) onRot(yaw, pitch, rot3.view(yaw, pitch));
      });
      const up = function () {
        drag = null;
        el.style.cursor = "grab";
      };
      el.addEventListener("pointerup", up);
      el.addEventListener("pointercancel", up);
    }
    return {
      get: function () { return { yaw: yaw, pitch: pitch, view: rot3.view(yaw, pitch) }; },
      set: function (y, p) {
        yaw = y;
        pitch = Math.max(minPitch, Math.min(maxPitch, p));
        if (onRot) onRot(yaw, pitch, rot3.view(yaw, pitch));
      }
    };
  }

  function bindControls(opts) {
    const o = opts || {};
    const onPlay = o.onPlay || function () {};
    const onStep = o.onStep || function () {};
    const onDay = o.onDay || function () { onStep(30); };
    const onReset = o.onReset || function () {};
    const onSpeed = o.onSpeed || function () {};

    const playBtn = o.playEl || document.getElementById("deck-play");
    const prevBtn = o.prevEl || document.getElementById("deck-prev");
    const nextBtn = o.nextEl || document.getElementById("deck-next");
    const dayBtn = o.dayEl || document.getElementById("deck-day");
    const resetBtn = o.resetEl || document.getElementById("deck-reset");
    const speedEl = o.speedEl || document.getElementById("deck-speed");

    if (playBtn) playBtn.addEventListener("click", function () { onPlay(); });
    if (prevBtn) prevBtn.addEventListener("click", function () { onStep(-1); });
    if (nextBtn) nextBtn.addEventListener("click", function () { onStep(1); });
    if (dayBtn) dayBtn.addEventListener("click", function () { onDay(); });
    if (resetBtn) resetBtn.addEventListener("click", function () { onReset(); });
    if (speedEl) speedEl.addEventListener("input", function (e) { onSpeed(Number(e.target.value)); });

    document.addEventListener("keydown", function (e) {
      const tag = e.target && e.target.tagName ? e.target.tagName.toUpperCase() : "";
      if (tag === "INPUT" || tag === "SELECT" || tag === "TEXTAREA") return;
      if (e.code === "Space") {
        e.preventDefault();
        onPlay();
      } else if (e.key === "ArrowRight" && e.shiftKey) {
        e.preventDefault();
        onDay();
      } else if (e.key === "ArrowRight") {
        e.preventDefault();
        onStep(1);
      } else if (e.key === "ArrowLeft") {
        e.preventDefault();
        onStep(-1);
      } else if (e.key === "r" || e.key === "R") {
        if (!e.metaKey && !e.ctrlKey && !e.altKey) {
          e.preventDefault();
          onReset();
        }
      }
    });
  }

  document.addEventListener("DOMContentLoaded", function () {
    if (typeof global.SCENE_NOTES === "string" && document.querySelector(".deck-notes-body")) {
      renderNotes(global.SCENE_NOTES);
    }
  });

  global.Deck = {
    TONE: TONE,
    DIVERGING: DIVERGING,
    VIRIDIS: VIRIDIS,
    mixColor: mixColor,
    seqColor: seqColor,
    divColor: divColor,
    cssVars: cssVars,
    loadData: loadData,
    loadRoots: loadRoots,
    markdownToHtml: markdownToHtml,
    renderNotes: renderNotes,
    setTickDisplay: setTickDisplay,
    fitCanvas: fitCanvas,
    svgEl: svgEl,
    fmtNum: fmtNum,
    fmtFrac: fmtFrac,
    rot3: rot3,
    bindOrbit: bindOrbit,
    bindControls: bindControls
  };
})(window);
