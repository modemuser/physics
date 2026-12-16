"""The hypercube page opens in the view a reader wants (Tom, 16 Dec).

"What I always do when I get to that page is switch on standard view, then press play again. Then I switch off the
odd class corners and the axis doubled. And the laws off. The in-between laws off. And that's it. This should be the
standard view." And: "rotate the cube without transforming the tesseract around the vertical axis": play turns
the 3D view about the vertical axis (yaw) and leaves the six 4D angles where the standard view put them.

    python tools/test_hypercube.py
"""
from __future__ import annotations

import json
import re
import sys
import pathlib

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


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k)
    return 0


if __name__ == "__main__":
    sys.exit(main())
