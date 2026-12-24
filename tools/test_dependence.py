"""The dependence page: which setting of the ledger reaches which part of the package (the owner, 18 Dec).

"This dependence picture should become a page under tools, because we will do this again, and it's now part of our
procedure, part of our method." The page draws the table of the ledger's fuzz run (tools/fuzz_ledger.py) as a heatmap:
rows the settings that turn at least one test red, columns the parts of the package in the sides' order, a cell the
number of distinct tests of that part turned red by any alternative of the setting (the union over its alternatives).

Redrawn from run 2795 (the owner, 18 Dec: "redraw the dependence page"), which corrected run 2785's table (three
crashes it had dropped) and added a traced read graph, a mutation score by side and a covering array of pairs. On the
pairs that rescue each other: "a strong lead, aren't they? Maybe we should sort them like that."

Targets, each a test:
    the page's matrix is run 2795's corrected table, recomputed here from its singles, cell by cell; the three
    alternatives run 2785 missed are named
    the column of reach is the traced read graph's, setting by setting
    right after the heatmap, the pairs that rescue each other: grouped by setting pair, sorted by how many rescues,
    each with its alternatives, its tests as marks and its kind; the share of the covering array that ran is said
    the other interactions are counted, collapsed
    the mutation score by side is the corrected table's; the settings no test reads link their targets
    the header names runs 2785 and 2795 and the commands that repeat them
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


RUN = ROOT / "sims" / "run2795"                       # the run the page is drawn from
PREV = ROOT / "sims" / "run2785" / "ledger_fuzz.json"  # the run it corrected


def _json(name: str) -> dict:
    return json.loads((RUN / name).read_text(encoding="utf-8"))


def _run() -> dict:
    return _json("ledger_fuzz_incremental.json")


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


# ---- run 2795: the corrected table, the read graph, the rescues, the mutation score ---------------------------------

def _red_alts(data: dict) -> set[tuple[str, str]]:
    return {(r["setting"], r["alt_str"]) for r in data["singles"] if r["red"]}


def test_the_page_is_drawn_from_run_2795s_corrected_table() -> None:
    matrix, _r, _q = _expected()
    page = _page()
    expected_lb = len({r["setting"] for r in _run()["singles"] if r["red"]})
    before = {r["setting"] for r in json.loads(PREV.read_text(encoding="utf-8"))["singles"] if r["red"]}
    assert len(matrix) == expected_lb == 78 and len(matrix) > len(before), (len(matrix), expected_lb, len(before))
    assert len(re.findall(r"<g class='row' data-setting=", page)) == len(matrix)
    m = re.search(r"data-lb='(\d+)' data-lb-before='(\d+)'", page)
    assert m and (int(m.group(1)), int(m.group(2))) == (len(matrix), len(before)), (m and m.groups(), len(before))


def test_the_three_once_hidden_kills_are_named() -> None:
    old = json.loads(PREV.read_text(encoding="utf-8"))
    hidden = sorted(_red_alts(_run()) - _red_alts(old))
    assert len(hidden) == 3, hidden
    m = re.search(r"<p class='dep-cap' data-hidden='(\d+)'>(.*?)</p>", _page(), re.S)
    assert m and int(m.group(1)) == len(hidden), m and m.group(1)
    text = html.unescape(re.sub(r"<[^>]+>", "", m.group(2)))
    for s, a in hidden:
        assert s in text and a in text, (s, a, text)


def test_the_read_column_is_the_traced_read_graph() -> None:
    reads = _json("read_graph.json")["setting_to_test_modules"]
    page = _page()
    got = {html.unescape(s): int(n) for s, n in re.findall(r"<g class='read' data-setting='([^']+)' data-n='(\d+)'", page)}
    matrix, _r, _q = _expected()
    assert set(got) == set(matrix), sorted(set(matrix) ^ set(got))[:5]
    bad = {s: (n, len(reads.get(s, ()))) for s, n in got.items() if n != len(reads.get(s, ()))}
    assert not bad, bad
    cmp_ = _json("read_graph.json")["comparison_run2785"]
    # the reach the static list hid (16 listed) was 188 test modules through the dictionary until it computed lazily
    # (18 Dec): now only the chart's own readers (13 in read_graph.json, 24 Dec; fewer than the static list, which
    # counts imports: the deformation, rotor, white dwarf, ion and superconductor tests import the chart and read no
    # chart_layer, checked with the disk cache off)
    chart_cmp = cmp_["per_setting"]["chart_layer"]
    # tolerance: upper bound 30 catches any regression back to the 188-module eager-dictionary fanout (exact traced count is 13)
    assert 0 < got["chart_layer"] == chart_cmp["traced_modules"] < 30, (got["chart_layer"], chart_cmp)
    cap = re.search(r"<p class='dep-cap' data-traced='(\d+)' data-static='(\d+)'>", page)
    assert cap and (int(cap.group(1)), int(cap.group(2))) == (cmp_["total_traced_module_pairs"],
                                                              cmp_["total_static_union_pairs"]), cap and cap.groups()


def _side_of() -> dict[str, str]:
    import mutation_score
    reads = _json("read_graph.json")["setting_to_modules"]
    return {m["setting"]: mutation_score._setting_primary_side(m["setting"], m.get("used_by", []), reads.get(m["setting"], []))
            for m in _run()["settings"]}


def _family(a: str, b: str) -> str:
    fa, fb = a.split("_", 1)[0], b.split("_", 1)[0]
    return fa if "_" in a and "_" in b and fa == fb else ""


def _rescues() -> list[dict]:
    """The covering array's rescues grouped by setting pair, most first: each a test that one setting of the pair turns
    red alone and that passes when both are changed together."""
    kinds = {m["setting"]: m["kind"] for m in _run()["settings"]}
    side = _side_of()
    groups: dict[tuple[str, str], list] = defaultdict(list)
    for e in _json("covering_array.json")["epistatic_pairs"]:
        tests = [m.split(": ", 1)[1] for m in e["mark_interactions"] if m.startswith("rescued: ")]
        if tests:
            (s1, a1), (s2, a2) = sorted([(e["s1"], e["a1"]), (e["s2"], e["a2"])])
            groups[(s1, s2)].append((a1, a2, e["module"], tests))
    out = []
    for (s1, s2), alts in groups.items():
        tags = []
        if kinds[s1] == kinds[s2] == "numerics":
            tags.append("numerics")
        if _family(s1, s2):
            tags.append("family")
        tags.append("across" if side[s1] != side[s2] else "side")
        out.append({"pair": f"{s1}+{s2}", "n": sum(len(t) for *_x, t in alts), "alts": len(alts),
                    "tests": sum(len(t) for *_x, t in alts), "tags": tags})
    out.sort(key=lambda g: (-g["n"], g["pair"]))
    return out


def _sections(page: str) -> list[str]:
    return re.findall(r"<section id=\"([^\"]+)\"", page)


def test_the_rescues_come_right_after_the_heatmap() -> None:
    secs = _sections(_page())
    assert secs[:2] == ["map", "rescues"], secs


def test_the_rescues_are_the_covering_arrays_sorted_by_count() -> None:
    want = _rescues()
    cov_rescues = [e for e in _json("covering_array.json")["epistatic_pairs"]
                   if any(m.startswith("rescued: ") for m in e["mark_interactions"])]
    distinct_pairs = {tuple(sorted((e["s1"], e["s2"]))) for e in cov_rescues}
    assert len(want) == len(distinct_pairs) == 25 and sum(g["alts"] for g in want) == len(cov_rescues) == 38, (
        len(want), len(distinct_pairs), sum(g["alts"] for g in want), len(cov_rescues)
    )
    page = _page()
    got = [(html.unescape(p), int(n), int(k), t.split()) for p, n, k, t in re.findall(
        r"<li class='rescue' data-pair='([^']+)' data-n='(\d+)' data-alts='(\d+)' data-tags='([^']*)'", page)]
    assert [(g["pair"], g["n"], g["alts"], g["tags"]) for g in want] == got, (got[:3], want[:3])
    assert want[0]["pair"] == "reading_share+weak_per_day", want[0]
    # every rescued test is cited as a [T] mark, never by its raw name
    blocks = re.findall(r"<li class='rescue' .*?</ul></li>", page, re.S)
    assert len(blocks) == len(want)
    for b, g in zip(blocks, want):
        n_marks = sum(max(1, len(re.findall(r"<a href=", m))) for m in re.findall(r"<span class='wbmk wbmk-T'>(.*?)</span>", b, re.S))
        assert n_marks == g["tests"], (g["pair"], n_marks, g["tests"])
        assert not re.search(r"\btest_[a-z0-9_]+", re.sub(r"<[^>]+>", " ", b)), g["pair"]


def test_in_every_rescue_one_setting_alone_turns_the_test_red() -> None:
    red = {(r["setting"], r["alt_str"]): {t.split(" (")[0] for t in r["red"]} for r in _run()["singles"]}
    one = both = 0
    for e in _json("covering_array.json")["epistatic_pairs"]:
        for m in e["mark_interactions"]:
            if m.startswith("rescued: "):
                t = m.split(": ", 1)[1]
                k = (t in red[(e["s1"], e["a1"])]) + (t in red[(e["s2"], e["a2"])])
                one += k == 1
                both += k == 2
    m = re.search(r"data-rescues='(\d+)' data-one='(\d+)' data-both='(\d+)'", _page())
    assert m and tuple(map(int, m.groups())) == (one + both, one, both), (m and m.groups(), one, both)


def test_the_rescue_caption_says_how_much_of_the_covering_array_ran() -> None:
    ex = _json("covering_array.json")["execution"]
    design = _json("covering_array.json")["design"]
    m = re.search(r"<p class='dep-cap' data-rows='(\d+)' data-of='(\d+)'>", _page())
    assert m and (int(m.group(1)), int(m.group(2))) == (ex["rows_executed"], design["n_rows"]), m and m.groups()


def test_the_other_interactions_are_counted_and_collapsed() -> None:
    pairs = _json("covering_array.json")["epistatic_pairs"]
    rescue = [e for e in pairs if any(m.startswith("rescued: ") for m in e["mark_interactions"])]
    other = [e for e in pairs if e not in rescue]
    together = [e for e in other if any(m.startswith("synergy_red: ") for m in e["mark_interactions"])]
    m = re.search(r"<details class='dep-other' data-all='(\d+)' data-rescue='(\d+)' data-together='(\d+)' "
                  r"data-numbers='(\d+)'>", _page())
    assert m and tuple(map(int, m.groups())) == (len(pairs), len(rescue), len(together), len(other) - len(together)), \
        (m and m.groups())


def test_the_mutation_score_by_side_is_the_corrected_tables() -> None:
    side = _side_of()
    alts: dict[str, int] = defaultdict(int)
    killed: dict[str, int] = defaultdict(int)
    for r in _run()["singles"]:
        alts[side[r["setting"]]] += 1
        killed[side[r["setting"]]] += bool(r["red"])
    corrected = _json("mutation_score.json")["corrected_including_crash_kills"]["overall"]
    assert (sum(killed.values()), sum(alts.values())) == (corrected["killed_alts"], corrected["total_alts"]) == (145, 184)
    got = {s: (int(k), int(a)) for s, k, a in re.findall(
        r"<tr class='side' data-side='([^']+)' data-killed='(\d+)' data-alts='(\d+)'", _page())}
    assert got == {s: (killed[s], alts[s]) for s in alts}, got


def test_the_settings_no_test_reads_link_their_targets() -> None:
    """The run found three settings no physics test read; each links its targets as marks: the tests that read it now
    (the read graph), else the expected failure that waits for one; and says how many tests its alternatives turn red
    where it was fuzzed again once read."""
    untested = sorted(v["setting"] for v in _json("mutation_score.json")["slack_verdicts"] if v["verdict"] == "untested")
    assert untested == ["ecg_basis", "echo_reflectivity", "echo_surface_links"], untested
    reads = _json("read_graph.json")["setting_to_physics_tests"]
    since: dict[str, set[str]] = defaultdict(set)
    if (RUN / "three_settings_fuzz.json").is_file():
        for r in _json("three_settings_fuzz.json")["singles"]:
            since[r["setting"]].update(t.split(" (")[0] for t in r["red"])
    items = re.findall(r"<li class='untested' data-setting='([^']+)' data-red='(\d*)'>(.*?)</li>", _page(), re.S)
    assert sorted(html.unescape(s) for s, _r, _b in items) == untested, items
    for s, red, body in items:
        hrefs = re.findall(r"<a href='([^']+)'", re.search(r"<span class='wbmk wbmk-T'>(.*?)</span>", body, re.S).group(1))
        want = reads.get(s) or ["test_se_mutation"]
        assert len(hrefs) == len(want), (s, hrefs, want)
        for h, t in zip(hrefs, sorted(want)):
            assert t.split("::")[0].rsplit(".", 1)[-1] + ".py#L" in h, (s, h, t)
        assert red == (str(len(since[s])) if s in since else ""), (s, red)
    assert all(since[s] for s in untested), {s: len(since[s]) for s in untested}   # each is load-bearing once read


def test_the_header_names_both_runs_and_lists_no_commands() -> None:
    """The header names the run and the one it corrects; it lists no shell commands (the owner, 18 Dec: they read
    like instructions to an agent; each tool's own docstring says how it is run)."""
    head = re.search(r"<header class=\"hero\">(.*?)</header>", _page(), re.S).group(1)
    text = re.sub(r"<[^>]+>", " ", head)
    assert "2785" in text and "2795" in text, text
    assert "PYTHONPATH=" not in head and "dep-cmds" not in head, "the header lists shell commands"


# ---- the site -------------------------------------------------------------------------------------------------------

def test_the_page_is_under_tools() -> None:
    """Dependence sits under Tools, is marked aria-current='page', and is wired into build_site.sh / build_fast.py.
    (Full Tools submenu order and docs/SITE-NAV.md row are checked in tools/test_site_data.py::check_tools_section.)"""
    from site_common import SITE_SECTIONS, nav_section_for, section_line
    tools = next(s for s in SITE_SECTIONS if s[0] == "tools")
    keys = [k for k, _lab, _a in tools[3]]
    assert "dependence" in keys and keys.index("dependence") == keys.index("feynman") + 1, keys
    assert dict((k, a) for k, _l, a in tools[3])["dependence"] == "dependence.html"
    assert nav_section_for("dependence.html") == "tools"
    assert "aria-current='page'" in section_line("tools", "dependence")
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
    import site_meta
    built = PAGE.read_text(encoding="utf-8")
    rendered = _page()
    assert built in (rendered, site_meta.decorate("dependence.html", rendered)), (
        "site/dependence.html differs from rendered build_dependence_page output"
    )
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


def _browser_skip_reason() -> str | None:
    assert PAGE.is_file() and (SITE / "site.css").is_file(), "build the site first (tools/build_site.sh --fast)"
    if not os.path.exists(CHROME):
        return "expected failure: Chrome not installed"
    return None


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


def test_nothing_runs_past_the_right_edge_at_390() -> str | None:
    if skip := _browser_skip_reason():
        return skip
    r = _probe(PAGE, 390, 900, INSIDE)
    assert r["sw"] <= r["W"] and not r["bad"], r
    return None


def test_no_two_labels_overlap() -> str | None:
    if skip := _browser_skip_reason():
        return skip
    bad = []
    for w in (1280, 390):
        boxes = _probe(PAGE, w, 900, LABELS)
        assert isinstance(boxes, list) and len(boxes) > 100, (w, boxes if not isinstance(boxes, list) else len(boxes))
        for i, a in enumerate(boxes):
            for b in boxes[i + 1:]:
                if _overlap(a, b) > MAX_SHARE:
                    bad.append(f"at {w}: {a['t']!r} over {b['t']!r}")
    assert not bad, f"{len(bad)} overlaps: " + "; ".join(bad[:10])
    return None


def test_axe_finds_no_serious_or_critical_violation() -> str | None:
    if skip := _browser_skip_reason():
        return skip
    import axe_check
    js_path = axe_check.find_axe()
    if not js_path:
        return "expected failure: axe-core is not on this machine (set AXE_JS)"
    src = pathlib.Path(js_path).read_text(encoding="utf-8").replace("</script", "<\\/script")
    run = ("var r=await axe.run(document,{resultTypes:['violations']});"
           "return r.violations.filter(function(v){return v.impact==='serious'||v.impact==='critical';})"
           ".map(function(v){return v.id+': '+v.nodes.slice(0,3).map(function(n){return n.target.join(' ');}).join(', ');});")
    for query in ("?theme=light", "?theme=dark"):
        got = _probe(PAGE, 1280, 900, run, query, wait_ms=600, head=f"<script>{src}</script>")
        assert got == [], (query, got)
    return None


def main() -> int:
    from physics.tests.targets import run_module
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
