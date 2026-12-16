(function (global) {
  "use strict";

  const Deck = global.Deck;
  if (!Deck) {
    throw new Error("board.js requires deck.js to be loaded first");
  }

  function divColor(val, maxAbs) {
    if (val === null || val === undefined || Number.isNaN(val)) {
      return Deck.TONE.steady;
    }
    const m = Number(maxAbs);
    if (!Number.isFinite(m) || m <= 0) {
      return Deck.DIVERGING[1];
    }
    return Deck.divColor(Number(val) / m);
  }

  function seqColor(val, lo, hi) {
    if (val === null || val === undefined || Number.isNaN(val)) {
      return Deck.TONE.steady;
    }
    const a = Number(lo);
    const b = Number(hi);
    if (!Number.isFinite(a) || !Number.isFinite(b) || b === a) {
      return Deck.seqColor(0.5);
    }
    return Deck.seqColor((Number(val) - a) / (b - a));
  }

  const DEFAULT_VIEW_OPTIONS = [
    { id: "meas", label: "Measured" },
    { id: "ours", label: "Ours" },
    { id: "diff", label: "Difference" }
  ];

  function _normOption(opt) {
    if (typeof opt === "string") {
      return { id: opt, label: opt };
    }
    const id = opt.id !== undefined ? opt.id : opt.value;
    return {
      id: String(id),
      label: opt.label !== undefined ? String(opt.label) : String(id)
    };
  }

  function renderSwitch(container, opts) {
    const el = typeof container === "string" ? document.getElementById(container) : container;
    if (!el) return null;
    const o = opts || {};
    const options = (o.options && o.options.length ? o.options : DEFAULT_VIEW_OPTIONS).map(_normOption);
    let current = o.value !== undefined ? String(o.value) : options[0].id;
    const onChange = typeof o.onChange === "function" ? o.onChange : function () {};

    el.innerHTML = "";
    el.classList.add("board-switch");
    if (!el.getAttribute("role")) {
      el.setAttribute("role", "group");
    }

    const buttons = [];
    function updateButtons() {
      buttons.forEach(function (item) {
        item.btn.setAttribute("aria-pressed", String(item.id === current));
      });
    }

    options.forEach(function (opt) {
      const btn = document.createElement("button");
      btn.type = "button";
      btn.textContent = opt.label;
      btn.setAttribute("data-board-val", opt.id);
      btn.setAttribute("aria-pressed", String(opt.id === current));
      btn.addEventListener("click", function () {
        if (current === opt.id) return;
        current = opt.id;
        updateButtons();
        onChange(current);
      });
      el.appendChild(btn);
      buttons.push({ id: opt.id, btn: btn });
    });

    return {
      el: el,
      setValue: function (val) {
        current = String(val);
        updateButtons();
      },
      getValue: function () {
        return current;
      }
    };
  }

  function renderLegend(target, opts) {
    const el = typeof target === "string" ? document.getElementById(target) : target;
    if (!el) return null;
    const o = opts || {};
    const isDiv = o.mode === "div" || o.mode === "diverging";
    const width = o.width || 168;
    const height = o.height || 12;

    el.innerHTML = "";
    el.classList.add("board-legend");

    if (o.title) {
      const t = document.createElement("span");
      t.className = "board-legend-title";
      t.textContent = o.title;
      el.appendChild(t);
    }

    const barWrap = document.createElement("span");
    barWrap.className = "board-legend-bar";

    if (o.minLabel !== undefined && o.minLabel !== null && o.minLabel !== "") {
      const minEl = document.createElement("span");
      minEl.className = "deck-mono";
      minEl.textContent = String(o.minLabel);
      barWrap.appendChild(minEl);
    }

    const cv = document.createElement("canvas");
    const dpr = global.devicePixelRatio || 1;
    cv.style.width = width + "px";
    cv.style.height = height + "px";
    cv.width = Math.round(width * dpr);
    cv.height = Math.round(height * dpr);
    cv.setAttribute("aria-hidden", "true");
    const ctx = cv.getContext("2d");
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);

    const steps = 64;
    for (let i = 0; i < steps; i++) {
      const f = (i + 0.5) / steps;
      ctx.fillStyle = isDiv ? Deck.divColor(f * 2 - 1) : Deck.seqColor(f);
      ctx.fillRect((width * i) / steps, 0, width / steps + 0.75, height);
    }
    if (isDiv) {
      const vars = Deck.cssVars();
      ctx.fillStyle = vars.text || "#e9e7e0";
      ctx.fillRect(Math.round(width / 2) - 0.5, 0, 1, height);
    }
    barWrap.appendChild(cv);

    if (o.maxLabel !== undefined && o.maxLabel !== null && o.maxLabel !== "") {
      const maxEl = document.createElement("span");
      maxEl.className = "deck-mono";
      maxEl.textContent = String(o.maxLabel);
      barWrap.appendChild(maxEl);
    }

    el.appendChild(barWrap);

    if (o.midLabel !== undefined && o.midLabel !== null && o.midLabel !== "") {
      const midEl = document.createElement("span");
      midEl.className = "board-legend-ticks";
      midEl.textContent = "mid " + String(o.midLabel);
      el.appendChild(midEl);
    }

    return el;
  }

  function _stripPredictionClaim(text) {
    return String(text).replace(/\bpredict(?:ed|ion|ions|s)?\b/gi, "fitted");
  }

  function _formatRecords(records) {
    if (!records || (Array.isArray(records) && records.length === 0)) {
      return "not on the map";
    }
    if (Array.isArray(records)) {
      return records.join(", ");
    }
    return String(records);
  }

  function renderStatus(target, opts) {
    const el = typeof target === "string" ? document.getElementById(target) : target;
    if (!el) return null;
    const o = opts || {};

    const rawStanding = o.standing ? String(o.standing) : (o.fitted ? "Fitted" : "Computed");
    const isFit = /fit/i.test(rawStanding) || Boolean(o.fitted);
    const standingLabel = isFit ? "Fitted" : rawStanding;
    const recText = _formatRecords(o.records);

    el.innerHTML = "";

    function addItem(label, body) {
      const sp = document.createElement("span");
      const strong = document.createElement("strong");
      strong.textContent = label + ":";
      sp.appendChild(strong);
      sp.appendChild(document.createTextNode(" " + body));
      el.appendChild(sp);
    }

    const headParts = [];
    if (o.targets !== undefined && o.targets !== null && o.targets !== "") {
      headParts.push(typeof o.targets === "number" ? o.targets + " targets" : String(o.targets));
    }
    if (o.miss !== undefined && o.miss !== null && o.miss !== "") {
      headParts.push("mean miss " + String(o.miss));
    }
    if (o.fitted) {
      headParts.push(_stripPredictionClaim(o.fitted));
    }
    const headLabel = standingLabel + (recText ? " [" + recText + "]" : "");
    addItem(headLabel, headParts.join(", "));

    if (o.inputs) {
      addItem("Put in", String(o.inputs));
    }
    if (o.secondRead) {
      const sr = isFit ? _stripPredictionClaim(o.secondRead) : String(o.secondRead);
      addItem("Second read", sr);
    }

    return el;
  }

  global.Board = {
    divColor: divColor,
    seqColor: seqColor,
    renderSwitch: renderSwitch,
    renderLegend: renderLegend,
    renderStatus: renderStatus
  };
})(window);
