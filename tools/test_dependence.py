"""The dependence page: which setting of the ledger reaches which part of the package (the owner, 18 Dec).

"This dependence picture should become a page under tools, because we will do this again, and it's now part of our
procedure, part of our method." The page draws the table of the ledger's fuzz run (tools/fuzz_ledger.py) as a heatmap:
rows the settings that turn at least one test red, columns the parts of the package in the sides' order, a cell the
number of distinct tests of that part turned red by any alternative of the setting (the union over its alternatives).

Targets, each a test:
    the page's matrix is the run's table, recomputed here from its singles, cell by cell
    every fuzzable setting of the run stands on the page: in the heatmap or in the list of settings that moved nothing
    the parts stand in the sides' order (physics.sides), then laws, collision and the rest
    the page is reachable from Tools (SITE_SECTIONS) and its words come from paper/site-words.tex
    at 390 wide nothing runs past the right edge; at 1280 and 390 no two labels overlap; axe finds no serious or
    critical violation, light or dark (headless Chrome on file:// only: no server, no port)

    python tools/test_dependence.py
"""
from __future__ import annotations

import ast
import html
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
from collections import defaultdict

TOOLS = pathlib.Path(__file__).resolve().parent
ROOT = TOOLS.parent
sys.path.insert(0, str(TOOLS))
sys.path.insert(0, str(ROOT / "src" / "python"))

SITE = ROOT / "site"
PAGE = SITE / "dependence.html"
CHROME = "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"
MIN_WINDOW = 500                 # headless Chrome's narrowest window; a narrower screen is an iframe of that width
MAX_SHARE = 0.15                 # the most two labels may overlap: 15 per cent of the smaller one's area


def _dep():
    import build_dependence_page
    return build_dependence_page


def _run() -> dict:
    import fuzz_ledger
    return json.loads(pathlib.Path(fuzz_ledger.DEFAULT_OUT).read_text(encoding="utf-8"))


def _part(test: str) -> str:
    """the part of a red test: the first segment after physics.tests (math, machine, modem, observer, laws,
    collision); a module straight under tests, or any other folder, is 'other'"""
    seg = test.split("::")[0].split(".")
    known = ("math", "machine", "modem", "observer", "laws", "collision")
    return seg[2] if len(seg) > 3 and seg[2] in known else "other"


def _expected() -> tuple[dict[str, dict[str, int]], dict[str, int], list[str]]:
    """(matrix of the load-bearing settings, targets reached per setting, the settings that turn nothing red),
    recomputed from the run's singles: a test counts once per setting, whichever alternative turned it red."""
    data = _run()
    red: dict[str, set[str]] = defaultdict(set)
    reached: dict[str, set[str]] = defaultdict(set)
    for r in data["singles"]:
        red[r["setting"]].update(t.split(" (")[0] for t in r["red"])
        reached[r["setting"]].update(r["reached"])
    matrix: dict[str, dict[str, int]] = {}
    for s, tests in red.items():
        if tests:
            row: dict[str, int] = defaultdict(int)
            for t in tests:
                row[_part(t)] += 1
            matrix[s] = dict(row)
    quiet = [m["setting"] for m in data["settings"] if m["setting"] not in matrix]
    return matrix, {s: len(v) for s, v in reached.items()}, quiet


def _page() -> str:
    dep = _dep()
    return dep.render(dep.load())


def _cells(page: str) -> dict[str, dict[str, int]]:
    """the heatmap's cells as the page draws them (data-setting, data-part, data-n on each cell)"""
    out: dict[str, dict[str, int]] = defaultdict(dict)
    for s, p, n in re.findall(r"<g class='cell' data-setting='([^']+)' data-part='([^']+)' data-n='(\d+)'", page):
        out[html.unescape(s)][html.unescape(p)] = int(n)
    return dict(out)


# ---- the data -------------------------------------------------------------------------------------------------------

def test_the_matrix_is_the_runs_table() -> None:
    matrix, _reached, _quiet = _expected()
    got = _cells(_page())
    assert set(got) == set(matrix), (sorted(set(matrix) - set(got))[:5], sorted(set(got) - set(matrix))[:5])
    parts = _dep().parts()
    bad = [(s, p, got[s].get(p), matrix[s].get(p, 0)) for s in matrix for p in parts if got[s].get(p) != matrix[s].get(p, 0)]
    assert not bad, f"{len(bad)} cells differ, e.g. {bad[:6]}"


def test_the_reached_column_is_the_runs_table() -> None:
    _matrix, reached, _quiet = _expected()
    got = {html.unescape(s): int(n) for s, n in re.findall(r"<g class='reach' data-setting='([^']+)' data-n='(\d+)'", _page())}
    assert got == {s: reached.get(s, 0) for s in got} and set(got) == set(_expected()[0]), got


def test_rows_run_from_most_red_to_least() -> None:
    matrix, _r, _q = _expected()
    order = re.findall(r"<g class='row' data-setting='([^']+)'", _page())
    totals = [sum(matrix[html.unescape(s)].values()) for s in order]
    assert totals == sorted(totals, reverse=True), totals[:10]


def test_every_fuzzable_setting_stands_on_the_page() -> None:
    matrix, _reached, quiet = _expected()
    page = _page()
    on_map = set(_cells(page))
    listed = {html.unescape(s) for s in re.findall(r"<tr class='quiet' data-setting='([^']+)'", page)}
    listed |= {html.unescape(s) for s in re.findall(r"<li class='free' data-setting='([^']+)'", page)}
    every = {m["setting"] for m in _run()["settings"]}
    assert on_map == set(matrix) and listed == set(quiet), (sorted(listed ^ set(quiet))[:6])
    assert on_map | listed == every and not (on_map & listed), sorted(every - on_map - listed)


def test_the_near_misses_are_the_runs() -> None:
    near = sorted((r["setting"], r["alt_str"], len(r["reached"]), len({t.split(" (")[0] for t in r["red"]}))
                  for r in _run()["singles"] if r["reached"] and r["red"])
    got = sorted((html.unescape(s), html.unescape(a), int(n), int(k)) for s, a, n, k in re.findall(
        r"<tr class='near' data-setting='([^']+)' data-alt='([^']*)' data-reached='(\d+)' data-red='(\d+)'", _page()))
    assert got == near, (got[:3], near[:3])


def test_the_page_says_how_many_red_tests_have_moved_since_the_run() -> None:
    """The table keeps the run's test paths; the page counts the red tests that no longer stand there today."""
    red = {t.split(" (")[0] for r in _run()["singles"] for t in r["red"]}

    def stands(t: str) -> bool:
        mod, _, fn = t.partition("::")
        p = ROOT / "src" / "python" / (mod.replace(".", "/") + ".py")
        if not p.is_file():
            return False
        return fn == "<module>" or re.search(rf"^\s*(async )?def {re.escape(fn)}\(", p.read_text(encoding="utf-8"), re.M) is not None

    moved = sum(1 for t in red if not stands(t))
    m = re.search(r"data-moved='(\d+)'", _page())
    assert (int(m.group(1)) if m else 0) == moved, (m and m.group(1), moved)


def test_the_parts_stand_in_the_sides_order() -> None:
    from physics import sides
    dep = _dep()
    tests = ROOT / "src" / "python" / "physics" / "tests"
    folders = [p.split(".")[1] for p in sides.SIDES if p.count(".") == 1 and sides.SIDES[p] == p.split(".")[1]
               and (tests / p.split(".")[1]).is_dir()]
    assert dep.parts() == folders + ["laws", "collision", "other"], dep.parts()
    heads = re.findall(r"<text class='colhead'[^>]*>([^<]+)</text>", _page())
    assert heads[:len(dep.parts())] == dep.parts(), heads


# ---- the site -------------------------------------------------------------------------------------------------------

def test_the_page_is_under_tools() -> None:
    from site_common import SITE_SECTIONS, nav_section_for, section_line
    tools = next(s for s in SITE_SECTIONS if s[0] == "tools")
    keys = [k for k, _lab, _a in tools[3]]
    assert "dependence" in keys and keys.index("dependence") == keys.index("feynman") + 1, keys
    assert dict((k, a) for k, _l, a in tools[3])["dependence"] == "dependence.html"
    assert nav_section_for("dependence.html") == "tools"
    assert "aria-current='page'" in section_line("tools", "dependence")
    nav = (ROOT / "docs" / "SITE-NAV.md").read_text(encoding="utf-8")
    assert "Feynman diagrams · Dependence`" in nav, "docs/SITE-NAV.md's Tools row"
    assert "build_dependence_page.py" in (TOOLS / "build_site.sh").read_text() and \
        "build_dependence_page.py" in (TOOLS / "build_fast.py").read_text()


def test_the_words_come_from_site_words() -> None:
    from site_words import load_raw, sw_html
    keys = [k for k in load_raw() if k.startswith("dep.")]
    assert len(keys) >= 10, keys
    page = _page()
    src = (TOOLS / "build_dependence_page.py").read_text(encoding="utf-8")
    unused = [k for k in keys if f"'{k}'" not in src and f'"{k}"' not in src]
    assert not unused, f"site words never used: {unused}"
    for k in ("dep.title", "dep.lead", "dep.lead_method", "dep.cap_cell", "dep.sec_quiet", "dep.sec_near"):
        assert sw_html(k) in page, k
    # no free prose in the builder: no string of four plain words in a row outside the docstrings and comments
    tree = ast.parse(src)
    docs = {id(n.body[0].value) for n in ast.walk(tree)
            if isinstance(n, (ast.Module, ast.FunctionDef, ast.ClassDef)) and n.body and isinstance(n.body[0], ast.Expr)
            and isinstance(getattr(n.body[0], "value", None), ast.Constant)}
    prose = [n.value for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, str)
             and id(n) not in docs and re.search(r"(?<![\w.-])[A-Za-z]+ [a-z]+ [a-z]+ [a-z]+(?![\w(-])",
                                                 re.sub(r"<[^>]+>|\{[^}]*\}", " ", n.value))]
    assert not prose, f"prose in the builder: {prose[:3]}"


def test_the_built_page_is_the_rendered_one() -> None:
    assert PAGE.is_file(), "build the site first (tools/build_site.sh --fast)"
    built = PAGE.read_text(encoding="utf-8")
    assert _cells(built) == _cells(_page())
    assert "<p class='subnav'>" in built and "aria-current='page'" in built


# ---- in the browser (headless Chrome on a file:// path) ---------------------------------------------------------------

def _probe(page: pathlib.Path, width: int, height: int, js: str, query: str = "", wait_ms: int = 900,
           head: str = "") -> object:
    """Load a copy of a page on a file:// path, run js (a function body returning a value) wait_ms after load and
    return its value; a width below headless Chrome's narrowest window is an iframe of that width in a host page."""
    raw = page.read_text(encoding="utf-8")
    base = f'<base href="{page.parent.as_uri()}/">'
    probe = ("<script>addEventListener('load',function(){setTimeout(async function(){var r;"
             f"try{{r=await (async function(){{{js}}})();}}catch(e){{r={{error:String(e)}}}}"
             "var t=JSON.stringify(r===undefined?null:r);if(parent!==window){parent.postMessage(t,'*');return;}"
             "var p=document.createElement('pre');p.id='__probe';p.textContent=t;"
             f"document.body.appendChild(p);}},{wait_ms});}});</script>")
    raw = re.sub(r"<head>", "<head>" + base, raw, count=1)
    raw = raw.replace("</head>", head + "</head>", 1).replace("</body>", probe + "</body>", 1)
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
                                  "--no-default-browser-check", f"--user-data-dir={prof}",
                                  f"--window-size={max(width, MIN_WINDOW)},{height}",
                                  f"--virtual-time-budget={wait_ms + 8000}", "--dump-dom", url],
                                 capture_output=True, text=True, timeout=300).stdout
    m = re.search(r'<pre id="__probe">(.*?)</pre>', out, re.S)
    assert m, f"the probe did not run on {page}"
    return json.loads(html.unescape(m.group(1)))


def _have_site() -> bool:
    if not os.path.exists(CHROME):
        print("skip: no Chrome")
        return False
    assert PAGE.is_file() and (SITE / "site.css").is_file(), "build the site first (tools/build_site.sh --fast)"
    return True


INSIDE = ("var W=document.documentElement.clientWidth,bad=[];"
          "document.querySelectorAll('main *, .site-wrap *').forEach(function(e){if(e.closest('.table-scroll'))return;"
          "if(e.closest('details:not([open])'))return;"
          "if(e.offsetParent===null&&!(e instanceof SVGElement))return;"
          "var r=e.getBoundingClientRect();if(r.width&&r.right>W+1)bad.push(e.tagName+(e.id?'#'+e.id:'')+' '+Math.round(r.right));});"
          "return {sw:document.documentElement.scrollWidth,W:W,bad:bad.slice(0,8)};")

LABELS = ("var out=[];document.querySelectorAll('svg.dep text').forEach(function(t){var r=t.getBoundingClientRect();"
          "if(r.width&&r.height)out.push({t:t.textContent,x:r.x,y:r.y,w:r.width,h:r.height});});return out;")


def _overlap(a: dict, b: dict) -> float:
    w = min(a["x"] + a["w"], b["x"] + b["w"]) - max(a["x"], b["x"])
    h = min(a["y"] + a["h"], b["y"] + b["h"]) - max(a["y"], b["y"])
    return max(w, 0) * max(h, 0) / min(a["w"] * a["h"], b["w"] * b["h"])


def test_nothing_runs_past_the_right_edge_at_390() -> None:
    if not _have_site():
        return
    r = _probe(PAGE, 390, 900, INSIDE)
    assert r["sw"] <= r["W"] and not r["bad"], r


def test_no_two_labels_overlap() -> None:
    if not _have_site():
        return
    bad = []
    for w in (1280, 390):
        boxes = _probe(PAGE, w, 900, LABELS)
        assert isinstance(boxes, list) and len(boxes) > 100, (w, boxes if not isinstance(boxes, list) else len(boxes))
        for i, a in enumerate(boxes):
            for b in boxes[i + 1:]:
                if _overlap(a, b) > MAX_SHARE:
                    bad.append(f"at {w}: {a['t']!r} over {b['t']!r}")
    assert not bad, f"{len(bad)} overlaps: " + "; ".join(bad[:10])


def test_axe_finds_no_serious_or_critical_violation() -> None:
    if not _have_site():
        return
    import axe_check
    js_path = axe_check.find_axe()
    if not js_path:
        print("skip: axe-core is not on this machine (set AXE_JS)")
        return
    src = pathlib.Path(js_path).read_text(encoding="utf-8").replace("</script", "<\\/script")
    run = ("var r=await axe.run(document,{resultTypes:['violations']});"
           "return r.violations.filter(function(v){return v.impact==='serious'||v.impact==='critical';})"
           ".map(function(v){return v.id+': '+v.nodes.slice(0,3).map(function(n){return n.target.join(' ');}).join(', ');});")
    for query in ("?theme=light", "?theme=dark"):
        got = _probe(PAGE, 1280, 900, run, query, wait_ms=600, head=f"<script>{src}</script>")
        assert got == [], (query, got)


def main() -> int:
    failed = 0
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            try:
                t()
                print("ok", k)
            except Exception as e:  # noqa: BLE001
                failed += 1
                print("FAIL", k, f"{type(e).__name__}: {str(e)[:300]}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
