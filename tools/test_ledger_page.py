#!/usr/bin/env python3
"""The ledger page: every setting of physics.config, listed once with its kind (the owner, 18 Dec).

"We talk a lot about the ledger. Where's the ledger on the site? ... it certainly earns a submenu spot ... It should
be more visible. We don't have to hide anything." So site/ledger.html (tools/build_ledger_page.py) lists the package's
one ledger, read from physics.config at build time, under Method beside the method's essay.

Targets (each a test below; tools/test_site_data.py runs them all through check()):
  - the page is built, under Method right after the essay, in both builds and promised in registry/urls.json;
  - it opens with an abstract of three paragraphs (what the ledger is, why we keep it, how to read the page), and
    the words "not in the run" stand nowhere on it (the owner, 18 Dec: "What the fuck's not in the run?");
  - it lists EVERY setting of physics.config exactly once, each with the anchor #<setting name> and its kind, and
    names no setting the package does not have;
  - the order is measured: the settings the dependence run can swap (put in, interpretation, ansatz, numerics) come
    first, by the number of tests their alternatives turn red (recomputed here from the dependence run's own loader),
    largest first, ties in the ledger's order; the settings with nothing to swap in (given, borrowed, found) follow
    in a group of their own, by the number of places that use them; tick_element stands where the data puts it;
  - the settings at or above the builder's cut (TILE_MIN tests red) are tiles, the others rows that open; a tile's
    headline number is the dependence run's and links to the setting's row on dependence.html (the anchor is there);
    the dependence page's setting names link back to entries of this page;
  - every value is the package's value now, exact, in data-value and in the opened entry; the face of a tile or row
    shows no float of more than FACE_DIGITS significant digits;
  - the kind chips' counts are the package's (config.counts_by_kind(), what config.ledger() prints), and the price
    list's counts are config.PRICES';
  - every entry cites the setting's own line of config.py as an [S] mark;
  - with its scripts stripped the page still holds every setting's whole entry; the one script is inline, parses,
    and opens the entry a link lands on (#<setting name>);
  - every table stands in the site's scroll wrapper (no overflow on a phone);
  - every word the page shows comes from paper/site-words.tex (keys led.*): no prose typed in the builder;
  - the method page's section on the ledger links to this page.

    python tools/test_ledger_page.py
"""
from __future__ import annotations

import ast
import html
import json
import pathlib
import re
import shutil
import subprocess
import sys

sys.dont_write_bytecode = True
TOOLS = pathlib.Path(__file__).resolve().parent
ROOT = TOOLS.parent
sys.path.insert(0, str(TOOLS))
sys.path.insert(0, str(ROOT / "src" / "python"))

SITE = ROOT / "site"
PAGE_NAME = "ledger.html"
# an entry: a tile (<article class='led-tile'>) or a row (<details class='led-row'>), with its id, kind and form
ENTRY_RE = re.compile(r"<(article|details) class='led-(tile|row) led-set' id='([^']+)' data-kind='([^']+)'"
                      r" data-group='(swap|fixed)'[^>]*>(.*?)</\1><!--/led-set-->", re.S)
VAL_RE = re.compile(r"<span class='led-val' data-value='([^']*)'>(.*?)</span><!--/val-->", re.S)
FLOAT_RE = re.compile(r"(?<![\w.])-?\d+\.\d+(?:e[+-]?\d+)?(?![\w.]*\d)")


def _led():
    import build_ledger_page
    return build_ledger_page


def _page(site: pathlib.Path | None = None) -> str:
    p = (site or SITE) / PAGE_NAME
    assert p.is_file(), f"{p.relative_to(ROOT)} is missing: build the site first (tools/build_site.sh --fast)"
    return p.read_text(encoding="utf-8")


def _plain(fragment: str) -> str:
    return " ".join(html.unescape(re.sub(r"<[^>]+>", " ", fragment)).split())


def _entries(page: str) -> list[dict]:
    """The page's entries in the order they stand: name, kind, form (tile or row), group (swap or fixed), body, and
    the face (what shows before the entry is opened: a row's summary, a tile without its folded entry)."""
    out = []
    for _tag, form, name, kind, group, body in ENTRY_RE.findall(page):
        if form == "row":
            face = body.split("</summary>", 1)[0]
        else:
            face = re.sub(r"<details class='led-more'.*?</details><!--/led-more-->", " ", body, flags=re.S)
        out.append({"name": name, "kind": kind, "form": form, "group": group, "body": body, "face": face})
    return out


def _red() -> tuple[dict[str, int], set[str], str]:
    """The dependence run, read here by its own loader: each setting's count of red tests (the union over its
    alternatives, as the dependence page counts it), the settings the run tried, and the run's number."""
    import build_dependence_page as dep
    data = dep.load()
    a = dep.analyse(data)
    red = {r["setting"]: r["total"] for r in a["rows"]} | {r["setting"]: 0 for r in a["quiet"]}
    tried = {m["setting"] for m in data["settings"]}
    red.update({n: 0 for n in tried if n not in red})
    return red, tried, data["_run"]


def _want_order() -> tuple[list[str], list[str]]:
    """The order the data gives: the swappable settings by red tests (largest first; one the run has not swapped
    last), then the others by the number of places that use them; ties in the ledger's order."""
    from physics import config
    import build_dependence_page as dep
    red, _tried, _run = _red()
    place = {n: i for i, n in enumerate(config.SETTINGS)}
    swap = [s for s in config.SETTINGS.values() if s.kind in dep.KINDS]
    fixed = [s for s in config.SETTINGS.values() if s.kind not in dep.KINDS]
    swap.sort(key=lambda s: (-red.get(s.name, -1), place[s.name]))
    # found first (the owner, 19 Dec: a law since found in the structure is the remarkable one), then given, borrowed
    rank = {"found": 0, "given": 1, "borrowed": 2}
    fixed.sort(key=lambda s: (rank[s.kind], -len(s.used_by), place[s.name]))
    return [s.name for s in swap], [s.name for s in fixed]


def test_the_page_is_under_method() -> None:
    from site_common import SITE_SECTIONS, nav_section_for, section_line
    method = next(s for s in SITE_SECTIONS if s[0] == "method")
    assert [lab for _k, lab, _a in method[3]] == ["Method", "Ledger", "Proofs", "Progress"], method[3]
    assert dict((k, a) for k, _l, a in method[3])["ledger"] == PAGE_NAME
    assert nav_section_for(PAGE_NAME) == "method"
    assert "aria-current='page'" in section_line("method", "ledger")
    nav = (ROOT / "docs" / "SITE-NAV.md").read_text(encoding="utf-8")
    assert "`Method · Ledger · Proofs · Progress`" in nav, "docs/SITE-NAV.md's Method row"
    page = _page()
    assert "<a href='ledger.html' aria-current='page'>Ledger</a>" in page, "the second bar marks Ledger"
    for script in ("build_site.sh", "build_fast.py"):
        assert "build_ledger_page.py" in (TOOLS / script).read_text(encoding="utf-8"), script
    urls = json.loads((ROOT / "registry" / "urls.json").read_text(encoding="utf-8"))["urls"]
    assert "https://physics.misera.org/ledger.html" in urls, "registry/urls.json does not promise ledger.html"


def test_the_abstract_stands_first_in_three_paragraphs() -> None:
    from site_words import sw_html
    page = _page()
    m = re.search(r"<div class='led-abstract'>(.*?)</div>", page, re.S)
    assert m, "no abstract"
    paras = re.findall(r"<p\b[^>]*>(.*?)</p>", m.group(1), re.S)
    assert len(paras) == 3, f"the abstract has {len(paras)} paragraphs, not three"
    from build_ledger_page import _words
    for (key, n), para in zip((("abs_what", 2), ("abs_why", 3), ("abs_read", 3)), paras):
        assert _words(*(f"led.{key}_{i}" for i in range(1, n + 1)), run=_red()[2]) in para, key
    assert sw_html("led.lead_measured") in paras[0], "the sentence on measured values is kept, in the first paragraph"
    assert sw_html("led.lead_measured").startswith("Measured values are never typed"), sw_html("led.lead_measured")
    assert "dependence.html" in paras[1], "the second paragraph links the dependence page"
    assert m.start() < page.index("data-group="), "the abstract stands above the settings"
    words = _plain(m.group(1)).lower()
    for w in ("computation", "simulation", "simulate"):
        assert w not in words, f"the abstract says {w!r}"
    assert 120 <= len(words.split()) <= 260, len(words.split())


def test_not_in_the_run_is_said_nowhere() -> None:
    from site_words import load_raw
    page = _page().lower()
    for phrase in ("not in the run", "not yet in the run"):
        assert phrase not in page, f"the page says {phrase!r}"
        assert not [k for k, v in load_raw().items() if k.startswith("led.") and phrase in v.lower()], phrase
    # a swappable setting the last run did not cover says, in plain words, that it was added after that run
    from site_words import sw
    led = _led()
    _red_now, _tried, run = _red()
    said = _plain(led.reach_words("a_new_setting", "put in", {"run": run, "red": {}, "tried": set()}, 1))
    assert said == sw("led.dep_new", run=run) and "added after" in said and run in said, said


def test_every_setting_stands_once_with_its_anchor_and_kind() -> None:
    from physics import config
    page = _page()
    entries = _entries(page)
    names = [e["name"] for e in entries]
    missing = [n for n in config.SETTINGS if n not in names]
    extra = [n for n in names if n not in config.SETTINGS]
    twice = sorted({n for n in names if names.count(n) > 1})
    assert not missing, f"settings of physics.config not on the page: {missing}"
    assert not extra, f"the page names settings the package does not have: {extra}"
    assert not twice, f"settings listed more than once: {twice}"
    assert len(names) == len(config.SETTINGS) == page.count("<!--/led-set-->"), (len(names), len(config.SETTINGS))
    wrong = [(e["name"], e["kind"]) for e in entries if config.SETTINGS[e["name"]].kind != e["kind"]]
    assert not wrong, f"settings under another kind than the package's: {wrong}"
    for e in entries:                                          # the kind is shown as a tag on the face
        tag = re.search(r"<span class='led-tag' data-kind='([^']+)'>(.*?)</span>", e["face"], re.S)
        assert tag and tag.group(1) == e["kind"] and _plain(tag.group(2)) == e["kind"], e["name"]
    ids = re.findall(r"\bid='([^']+)'", page) + re.findall(r'\bid="([^"]+)"', page)
    assert len(ids) == len(set(ids)), f"ids used twice: {sorted({i for i in ids if ids.count(i) > 1})}"


def test_the_order_is_the_dependence_runs() -> None:
    from physics import config
    import build_dependence_page as dep
    led = _led()
    red, _tried, _run = _red()
    entries = _entries(_page())
    swap = [e for e in entries if e["group"] == "swap"]
    fixed = [e for e in entries if e["group"] == "fixed"]
    assert [e["group"] for e in entries] == ["swap"] * len(swap) + ["fixed"] * len(fixed), "the groups are mixed"
    assert all(e["kind"] in dep.KINDS for e in swap) and not any(e["kind"] in dep.KINDS for e in fixed)
    assert {e["kind"] for e in fixed} == {"given", "borrowed", "found"}, {e["kind"] for e in fixed}
    counts = [red.get(e["name"], -1) for e in swap]
    assert counts == sorted(counts, reverse=True), "the swappable settings are not in non-increasing order of red tests"
    assert [e["kind"] for e in fixed] == sorted((e["kind"] for e in fixed), key=["found", "given", "borrowed"].index), \
        "found comes first, then given, then borrowed"
    for kind in ("found", "given", "borrowed"):
        users = [len(config.SETTINGS[e["name"]].used_by) for e in fixed if e["kind"] == kind]
        assert users == sorted(users, reverse=True), f"the {kind} settings are not ordered by their users"
    want_swap, want_fixed = _want_order()
    assert [e["name"] for e in swap] == want_swap, "ties among the swappable settings are not in the ledger's order"
    assert [e["name"] for e in fixed] == want_fixed, "ties among the other settings are not in the ledger's order"
    # tick_element (the order of the nine reflections' element) stands where the data puts it: here, first
    at = want_swap.index("tick_element")
    assert [e["name"] for e in entries].index("tick_element") == at, at
    assert at == 0 and red["tick_element"] == max(red.values()), (at, red["tick_element"])
    assert want_swap.index("reflection_order") <= 2, want_swap[:4]
    # the cut: a tile for each swappable setting that turns at least TILE_MIN tests red, a row for every other
    for e in entries:
        tile = e["group"] == "swap" and red.get(e["name"], -1) >= led.TILE_MIN
        assert e["form"] == ("tile" if tile else "row"), (e["name"], e["form"], red.get(e["name"]))
    n_tiles = sum(e["form"] == "tile" for e in entries)
    assert 8 <= n_tiles <= 24, n_tiles
    page = _page()
    assert f"data-n-tiles='{n_tiles}' data-tile-min='{led.TILE_MIN}'" in page, "the cut is not stated on the page"
    assert page.index("id='reach'") < page.index("id='rest'") < page.index("id='fixed'"), "the three groups' order"


def test_each_reach_is_the_dependence_runs_number() -> None:
    from physics import config
    from site_words import sw
    import build_dependence_page as dep
    red, tried, run = _red()
    dep_page = (SITE / "dependence.html").read_text(encoding="utf-8")
    dep_ids = set(re.findall(r"\bid='([^']+)'", dep_page))
    a = dep.analyse(dep.load())
    with_row = {r["setting"] for r in a["rows"]} | {r["setting"] for r in a["quiet"]}
    n_linked = 0
    for e in _entries(_page()):
        name = e["name"]
        cell = re.search(r"<span class='led-reach'( data-red='(\d+)')?( data-users='(\d+)')?>(.*?)</span><!--/reach-->",
                         e["face"], re.S)
        assert cell, f"{name}: no reach on its face"
        words = _plain(cell.group(5))
        if e["group"] == "fixed":
            n = len(config.SETTINGS[name].used_by)
            assert cell.group(2) is None and int(cell.group(4)) == n and "<a " not in cell.group(5), name
            assert words == sw("led.users_one" if n == 1 else "led.users", n=n), (name, words)
        elif name in red:
            n = red[name]
            assert cell.group(2) is not None and int(cell.group(2)) == n, (name, cell.group(2), n)
            href = re.search(r"<a href='dependence\.html#([^']+)'", cell.group(5))
            assert href and href.group(1) in dep_ids, (name, href)
            if name in with_row:
                assert href.group(1) == dep.row_id(name), (name, href.group(1))
                n_linked += 1
            if e["form"] == "tile":                            # the headline: the number, then what it counts
                big = re.search(r"<b class='led-n'>(\d+)</b>", cell.group(5))
                assert big and int(big.group(1)) == n, (name, big)
                assert words == f"{n} " + sw("led.tile_red_one" if n == 1 else "led.tile_red"), (name, words)
            else:
                key = "led.dep_quiet" if n == 0 else "led.dep_red_one" if n == 1 else "led.dep_red"
                assert words == sw(key, n=n), (name, words)
        else:
            assert cell.group(2) is None and "<a " not in cell.group(5), name
            assert words == sw("led.dep_new", run=run), (name, words)
    assert n_linked == len(with_row) >= 50, (n_linked, len(with_row))
    # and back: the dependence page's setting names link to entries of this page
    here = {e["name"] for e in _entries(_page())}
    back = re.findall(r"href='ledger\.html#([^']+)'", dep_page)
    assert set(back) >= with_row, sorted(with_row - set(back))[:5]
    assert not [b for b in back if b not in here], [b for b in back if b not in here][:5]


def test_every_value_is_the_packages_and_reads_easily() -> None:
    from fractions import Fraction
    from physics import config
    led = _led()
    bad, long_floats = [], []
    for e in _entries(_page()):
        name = e["name"]
        m = VAL_RE.search(e["face"])
        assert m, f"{name}: no value on its face"
        want = led.show_value(config.SETTINGS[name].value)
        exact = re.search(r"<span class='led-exact'>(.*?)</span><!--/exact-->", e["body"], re.S)
        if html.unescape(m.group(1)) != want or not exact or " ".join(want.split()) not in _plain(exact.group(1)):
            bad.append((name, want[:60]))
        shown = [m.group(2)] + re.findall(r"<span class='led-alt'>(.*?)</span><!--/alt-->", e["face"], re.S)
        for frag in shown:
            for tok in FLOAT_RE.findall(_plain(frag)):
                digits = re.sub(r"e[+-]?\d+$", "", tok).replace("-", "").replace(".", "").lstrip("0")
                if len(digits) > led.FACE_DIGITS:
                    long_floats.append((name, tok))
            assert len(_plain(frag)) <= led.FACE_LONG + 2, (name, _plain(frag))
    assert not bad, f"values that are not the package's: {bad[:5]}"
    assert not long_floats, f"long floats on a face: {long_floats[:6]}"
    assert led.show_value(Fraction(1, 4)) == "1/4" and led.show_value((Fraction(1, 2), 3)) == "(1/2, 3)"
    assert led.show_value({"a": Fraction(-2, 15)}) == "{a: -2/15}" and led.show_value(True) == "True"
    assert "Fraction(" not in _page().split("<body", 1)[1], "a value shows Python's Fraction(...)"
    # the face's own formatter: a float of more than FACE_DIGITS significant digits is rounded and marked as rounded;
    # short floats, fractions and whole numbers stand as they are; a closed form is shown only where the price has it
    assert led.FACE_DIGITS == 6
    assert led.face_value(1836.152673426) == "≈ 1836.15" and led.face_value(0.0072973525643314245) == "≈ 0.00729735"
    assert led.face_value(5.28) == "5.28" and led.face_value(Fraction(3, 8)) == "3/8" and led.face_value(30) == "30"
    assert led.face_value((0.5, 2.2245662000000004)) == "(0.5, ≈ 2.22457)"
    turn = led.face_value(config.SETTINGS["turn"].value, "turn")
    assert config.PRICES["turn"].form in turn and "≈ 6.28319" in turn, turn
    assert led.face_value(config.SETTINGS["alpha_em"].value, "alpha_em") == "≈ 0.00729735", "a measured value has no form"


def test_the_kind_chips_count_as_the_package_does() -> None:
    from physics import config
    from site_words import sw_html
    page = _page()
    chips = re.findall(r"<button type='button' class='led-chip[^']*' data-kind='([^']*)' data-n='(\d+)'[^>]*>(.*?)</button>",
                       page, re.S)
    got = {k: int(n) for k, n, _b in chips if k}
    assert got == config.counts_by_kind(), (got, config.counts_by_kind())
    assert list(got) == list(config._VALID_KINDS), list(got)
    total = [int(n) for k, n, _b in chips if not k]
    assert total == [len(config.SETTINGS)] and total[0] == sum(got.values()), total
    for k, n, body in chips:                                   # each chip shows its own number
        assert _plain(body).split()[-1] == n, (k, n, _plain(body))
    printed = dict(re.findall(r"^  (\S.*?)\s*: (\d+)$", config.ledger(), re.M))   # what config.ledger() prints
    assert {k: int(printed[k]) for k in got} == got and int(printed["total"]) == total[0], printed
    for k in got:                                              # what each kind is, said once, in the method's words
        slug = k.replace(" ", "_")
        assert page.count(f"<dd>{sw_html(f'led.kind_{slug}')}</dd>") == 1, k
    prices = {c: int(n) for c, n in re.findall(r"<tr class='led-price' data-class='([^']+)' data-n='(\d+)'", page)}
    assert prices == {c: sum(1 for p in config.PRICES.values() if p.number == c) for c in config.NUMBER_CLASSES}, prices


def test_every_entry_cites_its_line_of_the_source() -> None:
    lines = (ROOT / "src" / "python" / "physics" / "config.py").read_text(encoding="utf-8").splitlines()
    bad = []
    for e in _entries(_page()):
        m = re.search(r"<span class='wbmk wbmk-S'>\[<a href='https://github\.com/modemuser/physics/blob/main/"
                      r"src/python/physics/config\.py#L(\d+)' title='config · ([^']+)'", e["body"])
        if not m or html.unescape(m.group(2)) != e["name"] or f'name="{e["name"]}"' not in lines[int(m.group(1)) - 1]:
            bad.append(e["name"])
    assert not bad, f"entries whose [S] mark is not the setting's own line of config.py: {bad[:8]}"
    assert len(_entries(_page())) >= 150


def _said(test: str) -> str:
    """A test's name as its [T] mark titles it: in words."""
    return re.split(r"::|\.", test)[-1].removeprefix("test_").replace("_", " ")


def test_nothing_of_the_first_version_is_lost_and_nothing_needs_a_script() -> None:
    """With every script stripped the document still holds each setting's whole entry: its meaning, what would
    remove it, its price, its users, the test that found it and the targets it reaches."""
    from physics import config
    page = re.sub(r"<script\b.*?</script>", " ", _page(), flags=re.S)
    entries = {e["name"]: e for e in _entries(page)}
    assert len(entries) == len(config.SETTINGS)
    short = []
    for name, s in config.SETTINGS.items():
        body = entries[name]["body"]
        text = _plain(body)
        head = " ".join(s.meaning.split())[:40]
        ok = head in text and name in text
        ok = ok and (not s.to_find or " ".join(s.to_find.split())[:30] in text)
        ok = ok and (name not in config.PRICES or __import__("site_words").sw(f"led.class_{config.PRICES[name].number}") in text)
        ok = ok and body.count("class='wbmk wbmk-S'") >= 1 + (1 if s.used_by else 0)
        ok = ok and all(_said(t) in body or t.split("::")[-1] in body for t in ((s.found_by,) if s.found_by else ()) + s.reaches)
        ok = ok and all(" ".join(_led().show_value(x).split())[:40] in text for x in s.alternatives)
        if not ok:
            short.append(name)
    assert not short, f"entries that lost part of what the first version showed: {short[:8]}"
    own = page.split('<header class="hero">', 1)[1].split("<section id='code'", 1)[0]
    hidden = [t for t in re.findall(r"<[a-z][^>]*\shidden(?:=[^>]*)?>", own)
              if not t.startswith(("<input ", "<p class='led-none'"))]
    assert not hidden, f"hidden without a script, other than the filter's own controls: {hidden[:3]}"


def test_the_script_is_inline_parses_and_opens_the_entry_a_link_lands_on() -> None:
    page = _page()
    body = page.split("id='led-filter'", 1)[1]
    scripts = [s for s in re.findall(r"<script>(.*?)</script>", body, re.S) if "led-set" in s]
    assert len(scripts) == 1, len(scripts)
    js = scripts[0]
    assert "location.hash" in js and "hashchange" in js and ".open = true" in js, "no opening of the entry at the hash"
    assert "data-kind" in js or "dataset.kind" in js, "the chips do not filter by kind"
    assert "<script src=" not in body.split("</main>")[0], "the page's own script must be inline"
    node = shutil.which("node")
    assert node, "node is needed to parse the page's script"
    stub = (ROOT / "tools" / "test_ledger_page.js").read_text(encoding="utf-8")
    r = subprocess.run([node, "-e", stub, js], capture_output=True, text=True)
    assert r.returncode == 0 and r.stdout.strip().endswith("ok"), (r.stdout[-300:], r.stderr[-600:])


def test_every_table_scrolls_on_a_phone() -> None:
    page = _page()
    tables = [m.start() for m in re.finditer(r"<table\b", page)]
    assert len(tables) >= 1, len(tables)
    for pos in tables:
        assert page[:pos].rstrip().endswith("<div class='table-scroll'>"), page[pos - 60:pos + 40]


def test_the_labels_are_a_readers() -> None:
    """Target (the owner, 19 Dec): given is a unit, not textbook physics; among the classes of number "whole" reads
    "integer" beside rational and algebraic; and a switch is a choice, not a number."""
    from site_words import sw
    page = _page()
    assert sw("led.kind_given").startswith("a unit"), sw("led.kind_given")
    assert sw("led.class_whole") == "integer" and sw("led.class_switch") == "a choice, not a number"
    rows = dict(re.findall(r"<tr class='led-price' data-class='([^']+)' data-n='\d+'><td>([^<]*)</td>", page))
    assert rows["whole"] == "integer" and rows["switch"] == "a choice, not a number", rows


def test_the_words_come_from_site_words() -> None:
    from site_words import load_raw, sw_html
    keys = [k for k in load_raw() if k.startswith("led.")]
    assert len(keys) >= 20 and "nav.ledger" in load_raw(), keys
    src = (TOOLS / "build_ledger_page.py").read_text(encoding="utf-8")
    families = re.findall(r"(led\.\w+_)\{", src)                     # words read as f"led.kind_{...}"
    unused = [k for k in keys if f"'{k}'" not in src and f'"{k}"' not in src
              and not any(k.startswith(f) for f in families)]
    assert not unused, f"site words never used: {unused}"
    page = _page()
    for k in ("led.title", "led.lead_measured", "led.sec_reach", "led.sec_rest", "led.sec_fixed", "led.f_none"):
        assert sw_html(k) in page, k
    n_fixed = sum(e["group"] == "fixed" for e in _entries(page))
    assert __import__("build_ledger_page")._words("led.cap_fixed_1", "led.cap_fixed_2", n=n_fixed) in page, "the sentence on why some settings have no count"
    # no free prose in the builder: no string of four plain words in a row outside the docstrings and comments
    tree = ast.parse(src)
    docs = {id(n.body[0].value) for n in ast.walk(tree)
            if isinstance(n, (ast.Module, ast.FunctionDef, ast.ClassDef)) and n.body and isinstance(n.body[0], ast.Expr)
            and isinstance(getattr(n.body[0], "value", None), ast.Constant)}
    prose = [n.value for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, str)
             and id(n) not in docs and re.search(r"(?<![\w.-])[A-Za-z]+ [a-z]+ [a-z]+ [a-z]+(?![\w(-])",
                                                 re.sub(r"<[^>]+>|\{[^}]*\}", " ", n.value))]
    assert not prose, f"prose in the builder: {prose[:3]}"


def test_the_method_page_links_the_ledger() -> None:
    p = SITE / "method.html"
    if not p.is_file():
        return
    txt = p.read_text(encoding="utf-8")
    art = txt.split('<article class="wb">', 1)[1].split("</article>", 1)[0]
    sec = art[art.find('id="rule-2"'):art.find('id="rule-3"')]
    assert sec.count('<a href="ledger.html">ledger</a>') == 1, "method.html's section 2 links the ledger once"


def check(site_dir: str | None = None) -> None:
    """Every target above, raising on the first that fails (tools/test_site_data.py calls this)."""
    global SITE
    if site_dir:
        SITE = pathlib.Path(site_dir)
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()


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
