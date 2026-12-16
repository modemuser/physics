#!/usr/bin/env python3
"""Capture desktop (1280) and true-width phone (390) screenshots in light and dark themes via Chrome CDP.

Uses Emulation.setDeviceMetricsOverride(mobile=True) for 390px captures so macOS Chrome's minimum OS window width
does not widen or clip the phone layout. Pure Python stdlib; no external packages required.
"""
from __future__ import annotations

import argparse
import base64
import functools
import html
import http.server
import json
import os
import re
import socket
import socketserver
import struct
import subprocess
import sys
import tempfile
import threading
import time
import urllib.parse
import urllib.request

CHROME_BIN = "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"

DEFAULT_HOLODECK_CAPTURES: tuple[tuple[str, str, str], ...] = (
    ("grid", "holodeck/index.html", "Holodeck grid (walkable big sheet)"),
    ("view1-tick", "holodeck/index.html#time/holon", "View 1: Tick at E8 (240 roots on 8 rings of 30)"),
    ("view2-modulation", "holodeck/index.html#time/waves", "View 2: Modulation at E9 (steady + clocks 2, 3, 5)"),
    ("view3-projection", "holodeck/index.html#velocity/projection", "View 3: Projection at E9 (u = omega - alpha = sin theta = tanh phi)"),
    ("view4-spacetime", "holodeck/index.html#light/screen", "View 4: Spacetime at E12 (4 null links, signature (3, 1))"),
    ("view5-measured", "holodeck/index.html#charge/lens", "View 5: Measured comparison (1/alpha(0) from u = -1/4)"),
    ("home", "index.html", "Homepage (true-width check)"),
)

BATCH12_HOLODECK_CAPTURES: tuple[tuple[str, str, str], ...] = (
    ("grid", "holodeck/index.html", "Holodeck grid (walkable big sheet)"),
    ("pic01-climb", "holodeck/index.html#share-chi/holon", "Picture 1: The climb (E8 -> E9 -> E12)"),
    ("pic02-block235", "holodeck/index.html#daleth-day/waves", "Picture 2: The day as a 2 x 3 x 5 block"),
    ("pic03-koide", "holodeck/index.html#const-lepton-ratios/waves", "Picture 3: Koide wheel (Q = 2/3, leptons vs PDG)"),
    ("pic04-rolling", "holodeck/index.html#gimel-hour/waves", "Picture 4: Triangle rolling in pentagon (15 steps)"),
    ("pic05-evaporation", "holodeck/index.html#gravity/statistical", "Picture 5: Hawking evaporation and the Page curve"),
    ("pic06-jacobson", "holodeck/index.html#gravity/einstein", "Picture 6: Einstein's equations from local horizons (8 pi)"),
    ("pic07-seesaw", "holodeck/index.html#mass/holon", "Picture 7: Seesaw (E_e, E_o) of 240 roots"),
    ("pic08-schwarzschild", "holodeck/index.html#gravity/projection", "Picture 8: Schwarzschild clock, ruler, and inversion"),
    ("pic09-lensdepth", "holodeck/index.html#mass/lens", "Picture 9: Lens in depth (clocks fading, entropy, Fisher)"),
    ("pic10-ladder", "holodeck/index.html#time/E4", "Picture 10: E-series ladder (E0..E16) and number births"),
    ("pic11-bell", "holodeck/index.html#light/quantum", "Picture 11: Bell pair correlation and CHSH 2 sqrt 2"),
    ("pic12-nist", "holodeck/index.html#const-hbar/lens", "Picture 12: Hydrogen-like lens levels vs NIST"),
)

BATCH13_CAPTURES: tuple[tuple[str, str, str], ...] = (
    ("home-top", "index.html", "Homepage top: title, subtitle, abstract, glances"),
    ("home-glances", "index.html#where-it-stands", "Where it stands: five glances and editions"),
    ("status-iaea", "status/iaea.html", "Status: IAEA nuclei"),
    ("status-nist", "status/nist.html", "Status: NIST atoms"),
    ("status-pdg", "status/pdg.html", "Status: PDG particles"),
    ("status-codata", "status/codata.html", "Status: CODATA constants"),
    ("status-planck", "status/planck.html", "Status: Planck cosmology"),
    ("drilldown-entry", "status/pdg.html#pdg-muon_electron_ratio", "Drill-down: PDG muon/electron ratio entry"),
    ("koide-view", "holodeck/index.html#const-lepton-ratios/waves", "Koide view opened at leptons phase (2/9)"),
)

BATCH14_CAPTURES: tuple[tuple[str, str, str], ...] = (
    ("home-glances", "index.html#where-it-stands", "Homepage: five live glances and section 1.1 table"),
    ("status-codata", "status/codata.html#Rydberg-constant-times-hc-in-eV", "Status CODATA with Rydberg drill-down open"),
    ("status-pdg", "status/pdg.html#mu-MASS", "Status PDG with muon mass drill-down open"),
    ("status-nist", "status/nist.html#H-first-ionization-energy", "Status NIST with H I ionization drill-down open"),
    ("status-iaea", "status/iaea.html#binding-of-Z-10-N-11", "Status IAEA with Ne-21 binding drill-down open"),
    ("status-planck", "status/planck.html#H0", "Status Planck with H0 drill-down open"),
    ("hd-einstein", "holodeck/index.html#gravity/einstein", "Holodeck: gravity/einstein (Jacobson)"),
    ("hd-statistical", "holodeck/index.html#gravity/statistical", "Holodeck: gravity/statistical (Hawking + Page)"),
    ("hd-rolling", "holodeck/index.html#gimel-hour/waves", "Holodeck: gimel-hour/waves (rolling triangle)"),
    ("hd-lepton-holons", "holodeck/index.html#const-lepton-ratios/holons", "Holodeck: const-lepton-ratios/holons (Koide)"),
    ("hd-gravity-quantum", "holodeck/index.html#gravity/quantum", "Holodeck: gravity/quantum (gravity entangles)"),
    ("letter-top", "letter.html", "Rewritten letter: first page"),
    ("letter-masses", "letter.html#sec:masses", "Rewritten letter: masses section"),
    ("letter-collapsed", "letter.html", "Numbered sections collapse: letter all collapsed"),
    ("letter-one-open", "letter.html", "Numbered sections collapse: letter with one section open"),
)

BATCH15_CAPTURES: tuple[tuple[str, str, str], ...] = (
    ("home-ladder-glances", "index.html#where-it-stands", "Where it stands: Ladder of scales and five glances"),
    ("status-pdg", "status/pdg.html#mu-MASS", "Status PDG: Standard Model, multiplets, and particle drawer"),
    ("status-iaea", "status/iaea.html#binding-of-Z-10-N-11", "Status IAEA: nuclide chart with diverging deviation"),
    ("status-nist", "status/nist.html#hydrogen-1s-2S-J-1-2", "Status NIST: periodic table and Hydrogen (n, l) diagram"),
    ("status-codata", "status/codata.html#Rydberg-constant-times-hc-in-eV", "Status CODATA: 5-band mosaic with SI defining at top"),
    ("status-planck", "status/planck.html#H0", "Status Planck: universe budget bar and parameter error bars"),
    ("koide-view", "holodeck/index.html#const-lepton-ratios/waves", "Koide view: leptons phase sigma_e sigma_o = 2/9"),
    ("article-sheets", "article.html#the-sheets", "Article: The sheets with pan-zoom Big Sheet"),
    ("letter-sheets", "letter.html#the-sheets", "Letter: The sheets with condensed tables"),
    ("big-sheet", "sheets/cheatsheet-big.html", "Sheets: pan-zoom Big Sheet"),
)

BATCH16_CAPTURES: tuple[tuple[str, str, str], ...] = (
    ("front-page", "index.html", "Front page: 6 top sections, Where it stands glances without ladder"),
    ("status-glances", "status/index.html", "Status: five glances with typical deviation and per-dataset scale"),
    ("status-iaea", "status/iaea.html", "Status IAEA: scaled to +/-1.23% showing shell closures"),
    ("status-nist", "status/nist.html", "Status NIST: scaled to +/-8.25% periodic table"),
    ("folded-sections", "letter.html", "Folding toggles on right of numbered section titles"),
    ("sheets-index", "sheets/index.html", "Sheets: 3 matching sheets and related links once"),
    ("sheets-unskewed", "sheets/cheatsheet-unskewed.html", "Sheets: unskewed HTML view beside PDF"),
    ("method-map", "method.html", "Method: sub-menu carrying Map and Crystal"),
    ("one-map", "progress.html", "Map: moved under Method"),
    ("koide-view", "holodeck/index.html#const-lepton-ratios/waves", "Koide view: MathJax delta = sigma_e sigma_o = 2/9 and subscripts"),
    ("pdg-mu-mass", "status/pdg.html#mu-MASS", "PDG mu MASS drill-down: matching dimensionless ratio and entry reference"),
)

BATCH17_CAPTURES: tuple[tuple[str, str, str], ...] = (
    ("method-subnav", "method.html", "Method: sub-menu with Progress and Proofs"),
    ("progress", "progress.html", "Progress: records through time"),
    ("proofs", "proofs.html", "Proofs: Lean theorem graph"),
    ("status", "status/index.html", "Status: NIST glance and card with Lamb shift"),
    ("status-nist", "status/nist.html", "NIST: hydrogen Lamb shift, Hartree-Fock, and chart colours"),
    ("holodeck-tick", "holodeck/index.html#time/holon", "Holodeck: tick w at the holon"),
    ("holodeck-rolling", "holodeck/index.html#gimel-hour/waves", "Holodeck: rolling element R = w^hour w^(day/5) and tick w"),
)

BATCH18_CAPTURES: tuple[tuple[str, str, str], ...] = (
    ("front-card", "index.html#start-here", "Front page: newcomer card to The theories on one map"),
    ("book-map", "book.html#the-theories-on-one-map", "Book: The theories on one map"),
    ("status", "status/index.html", "Status: overview and scoreboard glances"),
    ("progress-est", "progress.html#H-153", "Progress: established results (H-153 Chandrasekhar's limit)"),
)

BATCH19_CAPTURES: tuple[tuple[str, str, str], ...] = (
    ("book-overflow", "book.html#first-atom", "Book at 390 px: section 19.1 (formerly 482 px overflow)"),
    ("progress-est", "progress.html#H-174", "Progress: established results (H-174 Newton inverse-square limit)"),
)

BATCH21_CAPTURES: tuple[tuple[str, str, str], ...] = (
    ("home-laws-obs", "index.html#laws-and-observations", "Where it stands: Laws and Observations glances"),
    ("status-laws", "status/laws.html", "Status: Named laws grouped by book chapter"),
    ("status-observations", "status/observations.html", "Status: Established observations grouped by book chapter"),
)

BATCH22_CAPTURES: tuple[tuple[str, str, str], ...] = (
    ("home-stands", "index.html#where-it-stands", "Home: Where it stands (Laws & Observations before 5 datasets, no doubling)"),
    ("laws-all", "status/laws.html", "Status Laws: summary table + chapter rows"),
    ("laws-open", "status/laws.html#state=open", "Status Laws: filtered to open"),
    ("obs-all", "status/observations.html", "Status Observations: all rows"),
    ("obs-not-evaded", "status/observations.html#state=not-evaded", "Status Observations: filtered to 5 no-go holds"),
    ("laws-screen", "status/laws.html#screen-figure", "Status Laws: holographic quasicrystal screen figure"),
)

BATCH23_CAPTURES: tuple[tuple[str, str, str], ...] = (
    ("progress", "progress.html", "Progress: records through time and records graph"),
    ("proofs", "proofs.html", "Proofs: Lean theorem graph"),
    ("book", "book.html", "Book: second bar and claim marks"),
    ("tools-tables", "sheets/index.html", "Tools: Tables overview"),
)

_SCROLL_DRILLDOWN_JS = (
    "(function () {"
    "  var p = document.querySelector('.sb-entry-panel');"
    "  if (p && !p.hidden) p.scrollIntoView({block: 'center', behavior: 'instant'});"
    "  return true;"
    "})()"
)

BATCH14_ACTIONS: dict[str, str] = {
    "status-codata": _SCROLL_DRILLDOWN_JS,
    "status-pdg": _SCROLL_DRILLDOWN_JS,
    "status-nist": _SCROLL_DRILLDOWN_JS,
    "status-iaea": _SCROLL_DRILLDOWN_JS,
    "status-planck": _SCROLL_DRILLDOWN_JS,
    "letter-collapsed": (
        "(function () {"
        "  var b = document.querySelector('[data-sec-action=\"collapse\"]');"
        "  if (b) b.click();"
        "  var c = document.querySelector('.sec-controls');"
        "  if (c) c.scrollIntoView({block: 'start', behavior: 'instant'});"
        "  return true;"
        "})()"
    ),
    "letter-one-open": (
        "(function () {"
        "  var b = document.querySelector('[data-sec-action=\"collapse\"]');"
        "  if (b) b.click();"
        "  var t = document.querySelector('button.sec-toggle');"
        "  if (t) t.click();"
        "  var c = document.querySelector('.sec-controls');"
        "  if (c) c.scrollIntoView({block: 'start', behavior: 'instant'});"
        "  return true;"
        "})()"
    ),
}

BATCH15_ACTIONS: dict[str, str] = {
    "home-ladder-glances": "(function(){var el=document.getElementById('where-it-stands');if(el)el.scrollIntoView({block:'start',behavior:'instant'});return true;})()",
    "status-pdg": "(function(){var dr=document.getElementById('sb-pdg-drawer');if(dr)dr.scrollIntoView({block:'start',behavior:'instant'});return true;})()",
    "status-iaea": _SCROLL_DRILLDOWN_JS,
    "status-nist": "(function(){var dr=document.getElementById('sb-nist-h-drawer');if(dr&&!dr.hidden)dr.scrollIntoView({block:'start',behavior:'instant'});return true;})()",
    "status-codata": _SCROLL_DRILLDOWN_JS,
    "status-planck": _SCROLL_DRILLDOWN_JS,
    "article-sheets": "(function(){var el=document.getElementById('the-sheets');if(el)el.scrollIntoView({block:'start',behavior:'instant'});return true;})()",
    "letter-sheets": "(function(){var el=document.getElementById('the-sheets');if(el)el.scrollIntoView({block:'start',behavior:'instant'});return true;})()",
}

BATCH16_ACTIONS: dict[str, str] = {
    "folded-sections": (
        "(function () {"
        "  var b = document.querySelector('[data-sec-action=\"collapse\"]');"
        "  if (b) b.click();"
        "  var t = document.querySelector('button.sec-toggle');"
        "  if (t) t.click();"
        "  var c = document.querySelector('.sec-controls');"
        "  if (c) c.scrollIntoView({block: 'start', behavior: 'instant'});"
        "  return true;"
        "})()"
    ),
    "pdg-mu-mass": _SCROLL_DRILLDOWN_JS,
    "status-iaea": "(function(){var el=document.getElementById('scoreboard');if(el)el.scrollIntoView({block:'start',behavior:'instant'});return true;})()",
    "status-nist": "(function(){var el=document.getElementById('scoreboard');if(el)el.scrollIntoView({block:'start',behavior:'instant'});return true;})()",
}

BATCH17_ACTIONS: dict[str, str] = {
    "status": "(function(){var el=document.getElementById('where-it-stands');if(el)el.scrollIntoView({block:'start',behavior:'instant'});return true;})()",
    "status-nist": "(function(){var el=document.getElementById('scoreboard');if(el)el.scrollIntoView({block:'start',behavior:'instant'});return true;})()",
}

BATCH18_ACTIONS: dict[str, str] = {
    "front-card": "(function(){var el=document.getElementById('start-here');if(el)el.scrollIntoView({block:'center',behavior:'instant'});return true;})()",
    "book-map": "(function(){var el=document.getElementById('the-theories-on-one-map');if(el){el.scrollIntoView({block:'start',behavior:'instant'});window.scrollBy(0,-64);}return true;})()",
}

BATCH19_ACTIONS: dict[str, str] = {
    "book-overflow": "(function(){var ps=document.querySelectorAll('.wb p');for(var i=0;i<ps.length;i++){if(ps[i].textContent.indexOf('The 1s runs')>=0){ps[i].scrollIntoView({block:'center',behavior:'instant'});return true;}}var el=document.getElementById('first-atom');if(el){el.scrollIntoView({block:'start',behavior:'instant'});window.scrollBy(0,-64);}return true;})()",
}


BATCH22_ACTIONS: dict[str, str] = {
    "laws-screen": "(function(){var el=document.getElementById('screen-figure');if(el){el.scrollIntoView({block:'center',behavior:'instant'});}return true;})()",
}


def build_device_metrics(width: int, height: int, dpr: int = 2) -> dict:
    """Return CDP Emulation.setDeviceMetricsOverride kwargs; mobile=True below 500px bypasses macOS min window width."""
    w, h = int(width), int(height)
    return {
        "width": w,
        "height": h,
        "deviceScaleFactor": int(dpr),
        "mobile": w <= 500,
    }


def add_theme_param(path: str, theme: str) -> str:
    """Insert theme=<theme> before any #hash fragment in a site-relative path."""
    base, sep_hash, frag = path.partition("#")
    sep_q = "&" if "?" in base else "?"
    updated = f"{base}{sep_q}theme={urllib.parse.quote(theme)}"
    return f"{updated}{sep_hash}{frag}" if sep_hash else updated


class _QuietHandler(http.server.SimpleHTTPRequestHandler):
    def log_message(self, format: str, *args) -> None:  # noqa: A002
        return

    def do_GET(self) -> None:
        if self.path.split("?", 1)[0] == "/favicon.ico":
            fpath = os.path.join(self.directory, "favicon.ico")
            if not os.path.isfile(fpath):
                self.send_response(204)
                self.end_headers()
                return
        super().do_GET()


class _ThreadingHTTPServer(socketserver.ThreadingMixIn, http.server.HTTPServer):
    daemon_threads = True
    allow_reuse_address = True


class _CDPClient:
    """Minimal RFC 6455 WebSocket client for Chrome DevTools Protocol."""

    def __init__(self, ws_url: str) -> None:
        parsed = urllib.parse.urlparse(ws_url)
        host = parsed.hostname or "127.0.0.1"
        port = parsed.port or 80
        path = parsed.path or "/"
        if parsed.query:
            path += "?" + parsed.query
        self.sock = socket.create_connection((host, port), timeout=30)
        key = base64.b64encode(os.urandom(16)).decode("ascii")
        req = (
            f"GET {path} HTTP/1.1\r\n"
            f"Host: {host}:{port}\r\n"
            "Upgrade: websocket\r\n"
            "Connection: Upgrade\r\n"
            f"Sec-WebSocket-Key: {key}\r\n"
            "Sec-WebSocket-Version: 13\r\n\r\n"
        )
        self.sock.sendall(req.encode("ascii"))
        buf = b""
        while b"\r\n\r\n" not in buf:
            chunk = self.sock.recv(4096)
            if not chunk:
                raise RuntimeError("WebSocket handshake closed unexpectedly")
            buf += chunk
        header, rest = buf.split(b"\r\n\r\n", 1)
        if b"101 " not in header.splitlines()[0]:
            raise RuntimeError(f"WebSocket upgrade failed: {header!r}")
        self._rx = bytearray(rest)
        self._msg_id = 0
        self.events: list[dict] = []

    def close(self) -> None:
        try:
            self._send_frame(0x8, b"")
        except OSError:
            pass
        try:
            self.sock.close()
        except OSError:
            pass

    def _read_exact(self, n: int) -> bytes:
        while len(self._rx) < n:
            chunk = self.sock.recv(65536)
            if not chunk:
                raise RuntimeError("WebSocket connection closed while reading")
            self._rx.extend(chunk)
        out = bytes(self._rx[:n])
        del self._rx[:n]
        return out

    def _send_frame(self, opcode: int, payload: bytes) -> None:
        mask = os.urandom(4)
        header = bytearray([0x80 | (opcode & 0x0F)])
        n = len(payload)
        if n < 126:
            header.append(0x80 | n)
        elif n < 65536:
            header.append(0x80 | 126)
            header.extend(struct.pack("!H", n))
        else:
            header.append(0x80 | 127)
            header.extend(struct.pack("!Q", n))
        header.extend(mask)
        masked = bytes(b ^ mask[i % 4] for i, b in enumerate(payload))
        self.sock.sendall(bytes(header) + masked)

    def _recv_message(self) -> str:
        chunks: list[bytes] = []
        while True:
            b0, b1 = self._read_exact(2)
            fin = bool(b0 & 0x80)
            opcode = b0 & 0x0F
            length = b1 & 0x7F
            if length == 126:
                (length,) = struct.unpack("!H", self._read_exact(2))
            elif length == 127:
                (length,) = struct.unpack("!Q", self._read_exact(8))
            if b1 & 0x80:
                mask = self._read_exact(4)
                raw = self._read_exact(length)
                data = bytes(b ^ mask[i % 4] for i, b in enumerate(raw))
            else:
                data = self._read_exact(length)
            if opcode == 0x8:
                raise RuntimeError("WebSocket closed by Chrome")
            if opcode == 0x9:
                self._send_frame(0xA, data)
                continue
            if opcode == 0xA:
                continue
            chunks.append(data)
            if fin:
                return b"".join(chunks).decode("utf-8")

    def call(self, method: str, params: dict | None = None) -> dict:
        self._msg_id += 1
        cid = self._msg_id
        payload = json.dumps({"id": cid, "method": method, "params": params or {}}).encode("utf-8")
        self._send_frame(0x1, payload)
        while True:
            msg = json.loads(self._recv_message())
            if "id" in msg and msg["id"] == cid:
                if "error" in msg:
                    raise RuntimeError(f"CDP {method} error: {msg['error']}")
                return msg.get("result", {})
            self.events.append(msg)


def _start_server(site_dir: str) -> tuple[_ThreadingHTTPServer, int]:
    handler = functools.partial(_QuietHandler, directory=site_dir)
    srv = _ThreadingHTTPServer(("127.0.0.1", 0), handler)
    port = srv.server_address[1]
    t = threading.Thread(target=srv.serve_forever, daemon=True)
    t.start()
    return srv, port


def _start_chrome(chrome_bin: str, user_data_dir: str) -> tuple[subprocess.Popen, int]:
    cmd = [
        chrome_bin,
        "--headless=new",
        "--disable-gpu",
        "--no-sandbox",
        "--remote-debugging-port=0",
        f"--user-data-dir={user_data_dir}",
        "--window-size=1280,900",
        "--disable-background-timer-throttling",
        "--disable-renderer-backgrounding",
        "about:blank",
    ]
    proc = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
    assert proc.stderr is not None
    deadline = time.time() + 15.0
    while time.time() < deadline:
        line = proc.stderr.readline()
        if not line:
            if proc.poll() is not None:
                raise RuntimeError(f"Chrome exited early with code {proc.returncode}")
            continue
        m = re.search(r"DevTools listening on ws://127\.0\.0\.1:(\d+)/", line)
        if m:
            return proc, int(m.group(1))
    proc.kill()
    raise RuntimeError("Timed out waiting for Chrome DevTools listening port")


def _wait_ready(cdp: _CDPClient, wait_ms: int) -> None:
    deadline = time.time() + 15.0
    while time.time() < deadline:
        res = cdp.call(
            "Runtime.evaluate",
            {
                "expression": "document.readyState",
                "returnByValue": True,
            },
        )
        if res.get("result", {}).get("value") == "complete":
            break
        time.sleep(0.05)
    cdp.call(
        "Runtime.evaluate",
        {
            "expression": "document.fonts ? document.fonts.ready.then(() => true) : true",
            "awaitPromise": True,
            "returnByValue": True,
        },
    )
    cdp.call(
        "Runtime.evaluate",
        {
            "expression": (
                "Promise.race(["
                "(window.MathJax && window.MathJax.startup && window.MathJax.startup.promise) "
                "? window.MathJax.startup.promise : Promise.resolve(), "
                "new Promise(r => setTimeout(r, 3500))"
                "]).then(() => true)"
            ),
            "awaitPromise": True,
            "returnByValue": True,
        },
    )
    time.sleep(wait_ms / 1000.0)


def _stitch_four_frames(cdp: _CDPClient, b64_frames: list[str]) -> bytes:
    """Stitch 4 PNG base64 frames into a single horizontal contact-sheet PNG via Chrome canvas."""
    js_arr = json.dumps(b64_frames)
    expr = (
        "(async () => {"
        f"  const frames = {js_arr};"
        "  const imgs = await Promise.all(frames.map(b => new Promise((res, rej) => {"
        "    const im = new Image();"
        "    im.onload = () => res(im);"
        "    im.onerror = rej;"
        "    im.src = 'data:image/png;base64,' + b;"
        "  })));"
        "  const fw = 640;"
        "  const fh = Math.round(imgs[0].height * (fw / imgs[0].width));"
        "  const pad = 12;"
        "  const cv = document.createElement('canvas');"
        "  cv.width = imgs.length * fw + (imgs.length + 1) * pad;"
        "  cv.height = fh + 2 * pad;"
        "  const ctx = cv.getContext('2d');"
        "  ctx.fillStyle = '#f3f1eb';"
        "  ctx.fillRect(0, 0, cv.width, cv.height);"
        "  imgs.forEach((im, idx) => {"
        "    const x = pad + idx * (fw + pad);"
        "    ctx.drawImage(im, x, pad, fw, fh);"
        "    ctx.fillStyle = 'rgba(24,24,27,0.82)';"
        "    ctx.fillRect(x + 8, pad + 8, 74, 24);"
        "    ctx.fillStyle = '#fdfcfa';"
        "    ctx.font = '600 13px sans-serif';"
        "    ctx.fillText('Frame ' + (idx + 1), x + 16, pad + 24);"
        "  });"
        "  return cv.toDataURL('image/png').split(',')[1];"
        "})()"
    )
    res = cdp.call("Runtime.evaluate", {"expression": expr, "awaitPromise": True, "returnByValue": True})
    return base64.b64decode(res["result"]["value"])


def write_index(out_dir: str, rows: list[dict], strips: list[dict] | None = None, title: str = "Holodeck screenshots") -> None:
    strip_cards = []
    for s in (strips or []):
        fname = html.escape(s["file"])
        label = html.escape(s["label"])
        strip_cards.append(
            f"<figure class='strip'><img src='{fname}' alt='{label} 4-frame strip' loading='lazy'>"
            f"<figcaption><strong>{label}</strong> · 4-frame strip (<code>{fname}</code>)</figcaption></figure>"
        )
    cards = []
    for r in rows:
        fname = html.escape(r["file"])
        label = html.escape(r["label"])
        sw = r["scrollWidth"]
        iw = r["innerWidth"]
        badge = f"scrollWidth {sw}/{iw}px"
        cards.append(
            f"<figure><img src='{fname}' alt='{label} ({r['width']}px {r['theme']})' loading='lazy'>"
            f"<figcaption><strong>{label}</strong> · {r['width']}px · {html.escape(r['theme'])} · "
            f"<code>{badge}</code> (<code>{fname}</code>)</figcaption></figure>"
        )
    strips_section = (
        f"<h2>4-frame animation strips ({len(strip_cards)})</h2><div class='strip-grid'>{''.join(strip_cards)}</div>"
        if strip_cards else ""
    )
    page = (
        "<!DOCTYPE html><html lang='en'><head><meta charset='utf-8'>"
        f"<title>{html.escape(title)}</title>"
        "<style>"
        "body{font-family:ui-sans-serif,-apple-system,sans-serif;margin:24px auto;max-width:1440px;padding:0 16px;background:#f7f5f0;color:#18181b}"
        "h1{font-size:20px;margin:0 0 8px}h2{font-size:17px;margin:24px 0 12px}p.meta{font-size:13px;color:#5c5e66;margin:0 0 18px}"
        ".grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(390px,1fr));gap:18px}"
        ".strip-grid{display:grid;grid-template-columns:1fr;gap:18px;margin-bottom:24px}"
        "figure{margin:0;background:#fff;border:1px solid #e4e2dc;padding:10px}"
        "img{max-width:100%;height:auto;display:block;border:1px solid #eceae4}"
        "figcaption{font-size:13px;color:#5c5e66;margin-top:8px;line-height:1.4}"
        "</style></head><body>"
        f"<h1>{html.escape(title)} ({len(rows)} captures)</h1>"
        "<p class='meta'>Desktop 1280px and true-width phone 390px (CDP mobile emulation), light and dark themes.</p>"
        f"{strips_section}<h2>Desktop &amp; phone captures</h2><div class='grid'>{''.join(cards)}</div></body></html>"
    )
    with open(os.path.join(out_dir, "index.html"), "w", encoding="utf-8") as f:
        f.write(page)


def run_captures(
    site_dir: str,
    out_dir: str,
    captures: tuple[tuple[str, str, str], ...] = DEFAULT_HOLODECK_CAPTURES,
    widths: tuple[int, ...] = (1280, 390),
    themes: tuple[str, ...] = ("light", "dark"),
    wait_ms: int = 1200,
    check_width: bool = False,
    capture_strips: bool = False,
    title: str = "Holodeck screenshots",
    chrome_bin: str = CHROME_BIN,
    actions: dict[str, str] | None = None,
) -> list[dict]:
    os.makedirs(out_dir, exist_ok=True)
    srv, http_port = _start_server(site_dir)
    results: list[dict] = []
    strips: list[dict] = []
    errors: list[str] = []
    with tempfile.TemporaryDirectory() as profile_dir:
        proc, dbg_port = _start_chrome(chrome_bin, profile_dir)
        cdp: _CDPClient | None = None
        try:
            targets = json.loads(urllib.request.urlopen(f"http://127.0.0.1:{dbg_port}/json/list", timeout=10).read())
            page_tgt = next((t for t in targets if t.get("type") == "page" and "webSocketDebuggerUrl" in t), None)
            if page_tgt is None:
                page_tgt = json.loads(urllib.request.urlopen(f"http://127.0.0.1:{dbg_port}/json/new?about:blank", timeout=10).read())
            cdp = _CDPClient(page_tgt["webSocketDebuggerUrl"])
            cdp.call("Page.enable")
            cdp.call("Runtime.enable")
            cdp.call("Log.enable")
            cdp.call("Network.enable")

            for slug, path, label in captures:
                for w in widths:
                    h = 900 if w >= 900 else 844
                    for theme in themes:
                        cdp.events.clear()
                        cdp.call("Page.navigate", {"url": "about:blank"})
                        time.sleep(0.05)
                        cdp.call("Emulation.setDeviceMetricsOverride", build_device_metrics(w, h, 2))
                        cdp.call(
                            "Emulation.setEmulatedMedia",
                            {"media": "screen", "features": [{"name": "prefers-color-scheme", "value": theme}]},
                        )
                        target_url = f"http://127.0.0.1:{http_port}/{add_theme_param(path, theme)}"
                        cdp.call("Page.navigate", {"url": target_url})
                        _wait_ready(cdp, wait_ms)

                        if actions and slug in actions:
                            cdp.call(
                                "Runtime.evaluate",
                                {"expression": actions[slug], "returnByValue": True},
                            )
                            time.sleep(0.15)

                        metrics = cdp.call(
                            "Runtime.evaluate",
                            {
                                "expression": (
                                    "({innerWidth: window.innerWidth, "
                                    "scrollWidth: document.documentElement.scrollWidth, "
                                    "bodyScrollWidth: document.body ? document.body.scrollWidth : 0, "
                                    "theme: document.documentElement.getAttribute('data-theme') || ''})"
                                ),
                                "returnByValue": True,
                            },
                        ).get("result", {}).get("value", {})

                        iw = int(metrics.get("innerWidth", 0))
                        sw = int(metrics.get("scrollWidth", 0))
                        shot = cdp.call("Page.captureScreenshot", {"format": "png", "fromSurface": True})
                        fname = f"{slug}-{w}-{theme}.png"
                        with open(os.path.join(out_dir, fname), "wb") as f:
                            f.write(base64.b64decode(shot["data"]))
                        if actions and slug in actions:
                            cdp.call(
                                "Runtime.evaluate",
                                {
                                    "expression": (
                                        "try { Object.keys(localStorage).forEach(function (k) {"
                                        "  if (k.indexOf('eu-sections:') === 0) localStorage.removeItem(k);"
                                        "}); } catch (e) {} true;"
                                    ),
                                    "returnByValue": True,
                                },
                            )

                        if capture_strips and "#" in path and w == 1280 and theme == "light":
                            b64_frames = []
                            for fk in range(4):
                                cdp.call(
                                    "Runtime.evaluate",
                                    {"expression": f"window.__hdStep && window.__hdStep({fk}); true", "returnByValue": True},
                                )
                                time.sleep(0.08)
                                fshot = cdp.call("Page.captureScreenshot", {"format": "png", "fromSurface": True})
                                b64_frames.append(fshot["data"])
                            strip_bytes = _stitch_four_frames(cdp, b64_frames)
                            sname = f"{slug}-strip.png"
                            with open(os.path.join(out_dir, sname), "wb") as f:
                                f.write(strip_bytes)
                            strips.append({"slug": slug, "label": label, "file": sname})
                            print(f"captured {sname} (4 frames)", flush=True)

                        for ev in cdp.events:
                            mname = ev.get("method", "")
                            p = ev.get("params", {})
                            if mname == "Log.entryAdded" and p.get("entry", {}).get("level") == "error":
                                errors.append(f"{fname}: Log error: {p['entry'].get('text', '')}")
                            elif mname == "Runtime.exceptionThrown":
                                errors.append(f"{fname}: JS exception: {p.get('exceptionDetails', {}).get('text', '')}")
                            elif mname == "Network.loadingFailed":
                                req_url = p.get("blockedReason") or p.get("errorText", "")
                                if "net::ERR_NAME_NOT_RESOLVED" not in req_url and "net::ERR_INTERNET_DISCONNECTED" not in req_url:
                                    errors.append(f"{fname}: Network failed: {p.get('errorText', '')}")

                        if check_width and (iw != w or sw > w):
                            errors.append(f"{fname}: width check failed (innerWidth={iw}, scrollWidth={sw}, want <={w})")

                        results.append(
                            {
                                "slug": slug,
                                "path": path,
                                "label": label,
                                "width": w,
                                "theme": theme,
                                "file": fname,
                                "innerWidth": iw,
                                "scrollWidth": sw,
                            }
                        )
                        print(f"captured {fname}: innerWidth={iw} scrollWidth={sw} theme={metrics.get('theme')}", flush=True)
        finally:
            if cdp is not None:
                cdp.close()
            proc.terminate()
            try:
                proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                proc.kill()
            srv.shutdown()
            srv.server_close()

    write_index(out_dir, results, strips=strips, title=title)
    if errors:
        for e in errors:
            print("ERROR:", e, file=sys.stderr)
        raise SystemExit(1)
    return results


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--site", default="site", help="Built site directory (default: site)")
    ap.add_argument("--out", required=True, help="Output directory for PNG screenshots and index.html")
    ap.add_argument("--wait-ms", type=int, default=1200, help="Wait ms after page load before capture")
    ap.add_argument("--check-width", action="store_true", help="Fail if innerWidth != target or scrollWidth > target")
    ap.add_argument("--batch12", action="store_true", help="Capture Batch 12 (12 new pictures + grid + 4-frame strips)")
    ap.add_argument("--batch13", action="store_true", help="Capture Batch 13 (front page, glances, 5 status pages, drilldown, Koide view)")
    ap.add_argument("--batch14", action="store_true", help="Capture Batch 14 (glances, 5 status drilldowns, 5 holodeck views, rewritten letter, collapse states)")
    ap.add_argument("--batch15", action="store_true", help="Capture Batch 15 (ladder, 5 glances, dataset pictures & drawers, Koide, paper sheets)")
    ap.add_argument("--batch16", action="store_true", help="Capture Batch 16 (6-section nav, right toggles, unskewed HTML, per-dataset status, Koide MathJax, PDG mu MASS)")
    ap.add_argument("--batch17", action="store_true", help="Capture Batch 17 (Progress, Proofs, NIST Lamb shift, tick w)")
    ap.add_argument("--batch19", action="store_true", help="Capture Batch 19 (book 390 px overflow site, Progress established results)")
    ap.add_argument("--batch21", action="store_true", help="Capture Batch 21 (Laws and Observations glances and status pages)")
    ap.add_argument("--batch22", action="store_true", help="Capture Batch 22 (order, no doubling, filtered and unfiltered views)")
    ap.add_argument("--batch23", action="store_true", help="Capture Batch 23 (Progress, Proofs, Book, Tools)")
    ap.add_argument("--only", nargs="+", default=None, help="Filter captures by slug")
    ap.add_argument("--batch18", action="store_true", help="Capture Batch 18 (front newcomer card, The theories on one map, Status, Progress established)")
    a = ap.parse_args(argv)
    acts: dict[str, str] | None = None
    if a.batch23:
        caps, acts, title = BATCH23_CAPTURES, None, "Batch 23 screenshots"
    elif a.batch22:
        caps, acts, title = BATCH22_CAPTURES, BATCH22_ACTIONS, "Batch 22 screenshots"
    elif a.batch21:
        caps, acts, title = BATCH21_CAPTURES, None, "Batch 21 screenshots"
    elif a.batch19:
        caps, acts, title = BATCH19_CAPTURES, BATCH19_ACTIONS, "Batch 19 screenshots"
    elif a.batch18:
        caps, acts, title = BATCH18_CAPTURES, BATCH18_ACTIONS, "Batch 18 screenshots"
    elif a.batch17:
        caps, acts, title = BATCH17_CAPTURES, BATCH17_ACTIONS, "Batch 17 screenshots"
    elif a.batch16:
        caps, acts, title = BATCH16_CAPTURES, BATCH16_ACTIONS, "Batch 16 screenshots"
    elif a.batch15:
        caps, acts, title = BATCH15_CAPTURES, BATCH15_ACTIONS, "Batch 15 screenshots"
    elif a.batch14:
        caps, acts, title = BATCH14_CAPTURES, BATCH14_ACTIONS, "Batch 14 screenshots"
    elif a.batch13:
        caps, title = BATCH13_CAPTURES, "Batch 13 screenshots"
    elif a.batch12:
        caps, title = BATCH12_HOLODECK_CAPTURES, "Batch 12 screenshots"
    else:
        caps, title = DEFAULT_HOLODECK_CAPTURES, "Batch 11 screenshots"
    if a.only:
        want = set(a.only)
        caps = tuple(c for c in caps if c[0] in want)
    run_captures(
        site_dir=os.path.abspath(a.site),
        out_dir=os.path.abspath(a.out),
        captures=caps,
        wait_ms=a.wait_ms,
        check_width=a.check_width,
        capture_strips=a.batch12,
        title=title,
        actions=acts,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
