#!/usr/bin/env python3
"""The status nuclear chart in a browser (site/status/iaea.html, built): headless Chrome on the file, no server.

Targets (each a test below), at 1280 and at 390 wide, for a reader who asks for less motion:
  - the chart's canvas carries ink (at least half a per cent of its pixels) and fits the page: nothing scrolls sideways;
  - no two labels drawn on the chart overlap, and none leaves the canvas (the page lists what it drew on the canvas's
    data-labels);
  - the chosen nucleus (uranium-238 when the page opens) shows its decay path: the package's mode and half-life beside
    the IAEA's, and the path's steps.

    python tools/test_status_chart.py [--site site]

Without a built site (site/status/iaea.html) or without Chrome the tests look at nothing and pass, as
tools/test_site_meta.py's browser tests do.
"""
from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "src", "python"))

from physics.tests.targets import run_module  # noqa: E402

SITE = os.environ.get("SITE_DIR", os.path.join(ROOT, "site"))
if "--site" in sys.argv:
    SITE = sys.argv[sys.argv.index("--site") + 1]
CHROME = os.environ.get("CHROME_BIN", "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome")
PAGE = os.path.join(SITE, "status", "iaea.html")

_PROBE = """
<script>
window.addEventListener('load', function () { setTimeout(function () {
  var out = {canvases: [], scroll: document.documentElement.scrollWidth, inner: window.innerWidth};
  Array.from(document.querySelectorAll('canvas')).forEach(function (c) {
    var r = c.getBoundingClientRect(), d = c.getContext('2d').getImageData(0, 0, c.width, c.height).data, n = 0, k = 0;
    for (var i = 3; i < d.length; i += 4 * 13) { k++; if (d[i] > 0) n++; }
    out.canvases.push({id: c.id, ink: n / k, w: r.width, left: r.left, right: r.right,
                       labels: JSON.parse(c.dataset.labels || '[]'), cw: c.clientWidth, ch: c.clientHeight});
  });
  var ins = document.getElementById('nucInspector');
  out.inspector = ins ? ins.innerText : '';
  parent.postMessage(JSON.stringify(out), '*');
}, 600); });
</script>
"""


_FRAME = """<!doctype html><html><body style="margin:0">
<iframe src="{src}" style="border:0;width:{w}px;height:2400px"></iframe>
<script>window.addEventListener('message', function (e) {{ document.body.setAttribute('data-probe', e.data); }});</script>
</body></html>"""


def frame_page(width: int, probe: bool = True) -> tuple[str, list[str]]:
    """Write a copy of the page (with the probe appended) and a frame holding it at this width (headless Chrome keeps
    its window at least 500 wide; the frame gives the page its width); return the frame's path and the files to
    remove. The page's own media queries see the frame's width."""
    assert os.path.isfile(PAGE), f"build the site first: {PAGE}"
    html = open(PAGE, encoding="utf-8").read()
    if probe:
        html = html.replace("</body>", _PROBE + "</body>")
    copy = os.path.join(os.path.dirname(PAGE), f"_probe_iaea_{width}.html")
    frame = os.path.join(os.path.dirname(PAGE), f"_frame_iaea_{width}.html")
    open(copy, "w", encoding="utf-8").write(html)
    open(frame, "w", encoding="utf-8").write(_FRAME.format(src=os.path.basename(copy), w=width))
    return frame, [copy, frame]


def chrome(args: list[str], width: int) -> str:
    """Headless Chrome on a file, for a reader who asks for less motion; no server, no port."""
    user = tempfile.mkdtemp(prefix="status-chart-")
    try:
        return subprocess.run([CHROME, "--headless=new", "--disable-gpu", "--no-first-run", "--hide-scrollbars",
                               "--force-prefers-reduced-motion", f"--user-data-dir={user}",
                               "--allow-file-access-from-files", f"--window-size={max(width, 500)},2400",
                               "--virtual-time-budget=6000", *args],
                              capture_output=True, text=True, timeout=120).stdout
    finally:
        shutil.rmtree(user, ignore_errors=True)


def _probe(width: int) -> dict:
    """Open the page in a frame of this width in headless Chrome; return what the probe found."""
    frame, files = frame_page(width)
    try:
        out = chrome(["--dump-dom", "file://" + frame], width)
    finally:
        for f in files:
            os.remove(f)
    m = re.search(r'data-probe="([^"]*)"', out)
    assert m, "the probe did not run"
    import html as H
    return json.loads(H.unescape(m.group(1)))


def _overlaps(boxes: list[list[float]]) -> list[tuple]:
    bad = []
    for i, a in enumerate(boxes):
        for b in boxes[i + 1:]:
            if a[0] < b[0] + b[2] and b[0] < a[0] + a[2] and a[1] < b[1] + b[3] and b[1] < a[1] + a[3]:
                bad.append((a, b))
    return bad


def _check(width: int) -> str | None:
    if not os.path.isfile(PAGE):
        return f"expected failure: {os.path.relpath(PAGE, ROOT)} not built (run tools/build_site.sh --fast)"
    if not os.path.isfile(CHROME):
        return "expected failure: Chrome not installed"
    p = _probe(width)
    assert p["scroll"] <= p["inner"], f"{width}: the page scrolls sideways ({p['scroll']} > {p['inner']})"
    charts = [c for c in p["canvases"] if c["id"] == "iaeaCanvas"]
    assert charts, "no chart canvas"
    for c in p["canvases"]:
        if c["w"] > 150:
            assert c["ink"] >= 0.005, (width, c["id"], c["ink"])
        assert c["right"] <= p["inner"] + 0.5, (width, c["id"], c["right"])
    chart = charts[0]
    boxes = [b[1:] for b in chart["labels"]]
    assert len(boxes) >= 6, (width, len(boxes))
    assert not _overlaps(boxes), (width, _overlaps(boxes)[:3])
    for t, x, y, w, h in chart["labels"]:
        assert x >= 0 and y >= 0 and x + w <= chart["cw"] + 0.5 and y + h <= chart["ch"] + 0.5, (width, t, x, y, w, h)
    ins = p["inspector"]
    for word in ("U-238", "Package", "IAEA", "Q", "half-life", "→"):
        assert word in ins, (width, word, ins[:300])
    return None


def test_the_chart_at_1280() -> str | None:
    return _check(1280)


def test_the_chart_at_390() -> str | None:
    return _check(390)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
