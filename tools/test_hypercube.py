"""The hypercube page opens in the view a reader wants (Tom, 16 Dec).

"What I always do when I get to that page is switch on standard view, then press play again. Then I switch off the
odd class corners and the axis doubled. And the laws off. The in-between laws off. And that's it. This should be the
standard view." And: "rotate the cube without transforming the tesseract around the vertical axis": play turns
the 3D view about the vertical axis (yaw) and leaves the six 4D angles where the standard view put them.

    python tools/test_hypercube.py
"""
from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import pathlib
import tempfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / "src" / "python"))

import hypercube  # noqa: E402
from site_common import SITE_TITLE  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parents[1]
OFF = {"corner-even", "corner-odd", "axis", "laws", "between"}   # Tom: "we can even switch the even corners off"


def _page() -> str:
    return hypercube.render(hypercube.data())


def _layer_defaults(page: str) -> dict[str, bool]:
    return {k: v == "true" for k, v in re.findall(r'\["([\w-]+)", "[^"]*", (true|false), "--[\w]+"\]', page)}


def test_the_layers_open_as_the_reader_sets_them() -> None:
    d = _layer_defaults(_page())
    assert d, "no layer table found"
    assert all(not d[k] for k in OFF), {k: d[k] for k in OFF}
    assert d["switch"], "the cube of switches is shown, as the standard view shows it"
    assert d["root"] and d["edges"]


def test_the_page_opens_in_the_standard_view_and_plays() -> None:
    page = _page()
    assert "let playing = true" in page
    assert not re.search(r"\bang\[\d\] = 0\.\d+;", page), "the page opens at the standard view's angles, all zero"
    assert re.search(r"yaw = 0\.5,\s*pitch = 0\.28", page), "the standard view's yaw and pitch at load"


def test_play_turns_the_view_about_the_vertical_axis_only() -> None:
    page = _page()
    loop = page[page.index("} else if (playing) {") + len("} else if (playing) {"):]
    loop = loop[:loop.index("}")]
    assert "yaw +=" in loop, "play turns the view about the vertical axis"
    assert "ang[" not in loop, "play leaves the tesseract's 4D angles alone"


def test_the_standard_view_button_keeps_playing() -> None:
    page = _page()
    body = page[page.index("function standardView() {"):]
    body = body[:body.index("\n}")]
    assert "playing = false" not in body, "the reader presses play again after it today; it keeps playing"


def test_site_hypercube_lives_at_hypercube_index() -> None:
    hc_path = ROOT / "site" / "hypercube" / "index.html"
    assert hc_path.is_file(), f"missing {hc_path}"
    page = hc_path.read_text(encoding="utf-8")
    title = re.search(r"<title>(.*?)</title>", page, re.S)
    assert title and "The cube of physics as a hypercube" in title.group(1) and SITE_TITLE in title.group(1)
    assert "<nav class='sitenav'" in page
    assert "class='breadcrumb'" not in page
    assert ':root[data-theme="dark"]' in page
    blob = re.search(r'<script type="application/json" id="data">(.*?)</script>', page, re.S)
    assert blob, "missing embedded JSON data"
    assert json.loads(blob.group(1).replace("<\\/", "</")) == hypercube.data()


def test_sheets_has_no_hypercube_page() -> None:
    sheets_dir = ROOT / "site" / "sheets"
    assert sheets_dir.is_dir(), f"missing {sheets_dir}"
    assert not (sheets_dir / "hypercube.html").exists(), "old site/sheets/hypercube.html must not exist"
    for p in sorted(sheets_dir.glob("*.html")):
        txt = p.read_text(encoding="utf-8", errors="replace")
        assert "The cube of physics as a hypercube" not in txt, f"{p} is the hypercube page"
        assert "http-equiv='refresh'" not in txt.lower() and 'http-equiv="refresh"' not in txt.lower(), (
            f"{p} must not be a redirect"
        )


def test_no_html_page_under_site_links_to_old_hypercube_path() -> None:
    site_dir = ROOT / "site"
    assert site_dir.is_dir(), f"missing {site_dir}"
    sheets_dir = site_dir / "sheets"
    bad: list[str] = []
    for p in sorted(site_dir.rglob("*.html")):
        txt = p.read_text(encoding="utf-8", errors="replace")
        if "sheets/hypercube.html" in txt:
            bad.append(f"{p.relative_to(ROOT)}: mentions sheets/hypercube.html")
        if sheets_dir in p.parents and ("href='hypercube.html'" in txt or 'href="hypercube.html"' in txt):
            bad.append(f"{p.relative_to(ROOT)}: links to hypercube.html")
    assert not bad, "; ".join(bad)


CHROME = "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"
SIZES = ((1280, 1000), (390, 900))
VIEWS = (("bits", ""), ("tick", "#tick"))
MAX_SHARE = 0.15                 # the most two labels may overlap: 15 per cent of the smaller one's area


def _labels(page: pathlib.Path, width: int, height: int, anchor: str) -> list[dict]:
    """the label boxes the page drew in its last frame (window.__hcLabels, written into #hc-labels when the address
    asks for it with ?labels), in headless Chrome on a file:// path, standing still (?still) at the view's own
    standard view"""
    with tempfile.TemporaryDirectory() as prof:
        out = subprocess.run([CHROME, "--headless=new", "--disable-gpu", "--no-first-run", "--no-default-browser-check",
                              f"--user-data-dir={prof}", f"--window-size={width},{height}",
                              "--virtual-time-budget=1500", "--dump-dom", page.as_uri() + "?still&labels" + anchor],
                             capture_output=True, text=True, timeout=90).stdout
    m = re.search(r'<script type="application/json" id="hc-labels">(.*?)</script>', out, re.S)
    assert m, "the page exposes no label boxes"
    return json.loads(m.group(1))


def _overlap(a: dict, b: dict) -> float:
    w = min(a["x"] + a["w"], b["x"] + b["w"]) - max(a["x"], b["x"])
    h = min(a["y"] + a["h"], b["y"] + b["h"]) - max(a["y"], b["y"])
    return max(w, 0) * max(h, 0) / min(a["w"] * a["h"], b["w"] * b["h"])


def test_no_two_labels_overlap() -> None:
    """Guard (17 Dec, the crowding in the bits and tick views): at 1280 and 390 wide, in the bits view and the tick
    view at their standard view, no two drawn text labels overlap by more than 15 per cent of the smaller one's
    area."""
    if not os.path.exists(CHROME):
        print("skip: no Chrome")
        return
    bad = []
    with tempfile.TemporaryDirectory() as tmp:
        page = hypercube.write(pathlib.Path(tmp) / "hypercube.html")
        for (w, h), (name, anchor) in ((s, v) for s in SIZES for v in VIEWS):
            boxes = _labels(page, w, h, anchor)
            assert boxes, (name, w)
            for i, a in enumerate(boxes):
                for b in boxes[i + 1:]:
                    share = _overlap(a, b)
                    if share > MAX_SHARE:
                        bad.append(f"{name} at {w}: {a['t']!r} over {b['t']!r} ({share:.0%})")
    assert not bad, f"{len(bad)} overlaps: " + "; ".join(bad[:12])


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k)
    return 0


if __name__ == "__main__":
    sys.exit(main())
