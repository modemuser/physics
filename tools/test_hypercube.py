"""The hypercube page opens in the view a reader wants (the owner, 16 Dec).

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
OFF = {"corner-even", "corner-odd", "axis", "laws", "between"}   # the owner: "we can even switch the even corners off"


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


def test_the_page_opens_in_the_si_view() -> None:
    """Target (the owner, 18 Dec: "I want the SI thing to be the default because it's very pretty"): with no anchor the
    cube opens over the SI's base units; the bits view is one click away and at #bits."""
    page = _page()
    assert 'let view = "SI"' in page, "the script's starting view is not SI"
    assert re.search(r'value="SI" checked', page), "the SI radio is not the checked one"
    assert re.search(r'<h1 data-view="SI">', page) and re.search(r'<h1 data-view="bits" hidden>', page), \
        "the SI heading is not the one shown before the script runs"
    assert '"#bits"' in page, "the bits view has no anchor of its own"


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
VIEWS = (("bits", "#bits"), ("bits inverted", "&invert#bits"), ("tick", "#tick"))
MAX_SHARE = 0.15                 # the most two labels may overlap: 15 per cent of the smaller one's area


def _labels(page: pathlib.Path, width: int, height: int, anchor: str) -> list[dict]:
    """the label boxes the page drew in its last frame (window.__hcLabels), in headless Chrome on a file:// path,
    standing still (?still) at the view's own standard view"""
    boxes = _probe(page, width, height, "return window.__hcLabels;", "?still&labels" + anchor, wait_ms=1500)
    assert isinstance(boxes, list), boxes
    return boxes


def _overlap(a: dict, b: dict) -> float:
    w = min(a["x"] + a["w"], b["x"] + b["w"]) - max(a["x"], b["x"])
    h = min(a["y"] + a["h"], b["y"] + b["h"]) - max(a["y"], b["y"])
    return max(w, 0) * max(h, 0) / min(a["w"] * a["h"], b["w"] * b["h"])


def test_no_two_labels_overlap() -> str | None:
    """Guard (17 Dec, the crowding in the bits and tick views): at 1280 and 390 wide, in the bits view (as drawn and
    inverted) and the tick view's tree, no two drawn text labels overlap by more than 15 per cent of the smaller one's
    area."""
    if not os.path.exists(CHROME):
        return "expected failure: Chrome not installed"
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
    return None


# ---- the page in the browser: width, invert, the tick's tree (17 Dec) ----

MIN_WINDOW = 500                 # headless Chrome's narrowest window; a narrower screen is an iframe of that width


def _probe(page: pathlib.Path, width: int, height: int, js: str, query: str = "", wait_ms: int = 900) -> object:
    """Load a copy of a page on a file:// path (its relative addresses resolved against the page's own folder by a
    <base>), run js (a function body returning a value) wait_ms after load, and return its value. A width below
    headless Chrome's narrowest window is a frame of that width in a host page, which the copy tells its value by
    postMessage. No server and no port: headless Chrome reads the files and dumps the DOM."""
    raw = page.read_text(encoding="utf-8")
    base = f'<base href="{page.parent.as_uri()}/">'
    probe = ("<script>addEventListener('load',function(){setTimeout(async function(){var r;"
             f"try{{r=await (async function(){{{js}}})();}}catch(e){{r={{error:String(e)}}}}"
             "var t=JSON.stringify(r===undefined?null:r);if(parent!==window){parent.postMessage(t,'*');return;}"
             "var p=document.createElement('pre');p.id='__probe';p.textContent=t;"
             f"document.body.appendChild(p);}},{wait_ms});}});</script>")
    raw = re.sub(r"<head>", "<head>" + base, raw, count=1)
    raw = raw.replace("</body>", probe + "</body>", 1)
    with tempfile.TemporaryDirectory() as tmp:
        copy = pathlib.Path(tmp) / "probe.html"
        copy.write_text(raw, encoding="utf-8")
        url = copy.as_uri() + query
        if width < MIN_WINDOW:
            host = pathlib.Path(tmp) / "host.html"
            host.write_text(
                "<!DOCTYPE html><html><body style='margin:0'>"
                f"<iframe src='{url}' style='border:0;width:{width}px;height:{height}px'></iframe>"
                "<script>addEventListener('message',function(e){var p=document.createElement('pre');p.id='__probe';"
                "p.textContent=e.data;document.body.appendChild(p);});</script></body></html>", encoding="utf-8")
            url = host.as_uri()
        with tempfile.TemporaryDirectory() as prof:
            out = subprocess.run([CHROME, "--headless=new", "--disable-gpu", "--no-first-run",
                                  "--no-default-browser-check", "--force-device-scale-factor=2", f"--user-data-dir={prof}",
                                  f"--window-size={max(width, MIN_WINDOW)},{height}",
                                  f"--virtual-time-budget={wait_ms + 4000}", "--dump-dom", url],
                                 capture_output=True, text=True, timeout=240).stdout
    m = re.search(r'<pre id="__probe">(.*?)</pre>', out, re.S)
    assert m, f"the probe did not run on {page}"
    import html as _html
    return json.loads(_html.unescape(m.group(1)))


SITE = ROOT / "site"
HC = SITE / "hypercube" / "index.html"
BOX = "var r=document.querySelector(%r).getBoundingClientRect();return r.width;"
# every element shown in <main> ends inside the screen, except inside a box that scrolls on its own
INSIDE = ("var W=document.documentElement.clientWidth,bad=[];"
          "document.querySelectorAll('main *').forEach(function(e){if(e.closest('.tree-scroll,#moves'))return;"
          "if(e.offsetParent===null&&getComputedStyle(e).position!=='fixed')return;"
          "var r=e.getBoundingClientRect();if(r.width&&r.right>W+1)bad.push(e.tagName+(e.id?'#'+e.id:'')+' '+Math.round(r.right));});"
          "return {sw:document.documentElement.scrollWidth,W:W,bad:bad.slice(0,8)};")


def _site_skip_reason() -> str | None:
    if not os.path.exists(CHROME):
        return "expected failure: Chrome not installed"
    if not (HC.is_file() and (SITE / "index.html").is_file() and (SITE / "method.html").is_file()):
        return "expected failure: site/ not built (build the site first)"
    return None


def test_the_page_is_no_wider_than_the_sites_other_pages() -> str | None:
    """Target (the owner, 17 Dec: "It takes the full width of the page, unlike everything else"): at 1280 wide the page's
    main content box is no wider than the home page's (.site-wrap) or the method page's (.wbpage)."""
    if skip := _site_skip_reason():
        return skip
    home = _probe(SITE / "index.html", 1280, 900, BOX % ".site-wrap")
    method = _probe(SITE / "method.html", 1280, 900, BOX % ".wbpage")
    hc = _probe(HC, 1280, 900, BOX % "main")
    assert hc <= min(home, method) + 0.5, (hc, home, method)
    return None


def test_nothing_runs_past_the_right_edge_at_390() -> str | None:
    """Target (the last car's note: at 390 the title and the canvas ran past the right edge): at 390 wide, in the bits
    view and the tick view, the page is no wider than the screen and nothing in <main> ends right of it (a box that
    scrolls on its own, the tree and the table of moves, excepted)."""
    if skip := _site_skip_reason():
        return skip
    for anchor in ("", "#tick"):
        r = _probe(HC, 390, 900, INSIDE, "?still" + anchor)
        assert r["sw"] <= r["W"] and not r["bad"], (anchor, r)
    return None


def test_the_invert_button_toggles_and_back() -> str | None:
    """Target: the invert button is there and labelled; a click turns the drawing into the switches' basis (pressed,
    the interpolation at 1), a second click back (unpressed, at 0)."""
    if skip := _site_skip_reason():
        return skip
    js = ("var b=document.getElementById('invert'),w=function(t){return new Promise(function(f){setTimeout(f,t)})};"
          "var out=[b.textContent,b.getAttribute('aria-pressed'),window.__hcInv];b.click();await w(1600);"
          "out.push(b.getAttribute('aria-pressed'),window.__hcInv,document.body.classList.contains('inverted'));"
          "b.click();await w(1600);out.push(b.getAttribute('aria-pressed'),window.__hcInv,"
          "document.body.classList.contains('inverted'));return out;")
    out = _probe(HC, 1280, 900, js, "?still", wait_ms=300)
    assert out == ["invert", "false", 0, "true", 1, True, "false", 0, False], out
    return None


def test_the_tick_view_draws_no_tesseract() -> str | None:
    """Target (the owner, 17 Dec: "I have a simple picture like a tree in mind"): in the tick view the tesseract's canvas,
    its rotation planes, its 4-D slider and the invert button are hidden; the flat tree is shown."""
    if skip := _site_skip_reason():
        return skip
    js = ("var vis=function(s){var e=document.querySelector(s);if(!e)return null;var r=e.getBoundingClientRect();"
          "return e.offsetParent!==null&&r.width>0&&r.height>0;};"
          "return [vis('#c'),vis('#planes'),vis('#p4row'),vis('#invert'),vis('#tree')];")
    assert _probe(HC, 1280, 900, js, "?still#tick") == [False, False, False, False, True]
    assert _probe(HC, 1280, 900, js, "?still") == [True, True, True, True, False]
    return None


def main() -> int:
    from physics.tests.targets import run_module
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
