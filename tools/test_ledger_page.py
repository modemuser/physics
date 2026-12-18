#!/usr/bin/env python3
"""The ledger page: every setting of physics.config, listed once with its kind (the owner, 18 Dec).

"We talk a lot about the ledger. Where's the ledger on the site? ... it certainly earns a submenu spot ... It should
be more visible. We don't have to hide anything." So site/ledger.html (tools/build_ledger_page.py) lists the package's
one ledger, read from physics.config at build time, under Method beside the method's essay.

Targets (each a test below; tools/test_site_data.py runs them all through check()):
  - the page is built, under Method right after the essay, in both builds and promised in registry/urls.json;
  - it lists EVERY setting of physics.config exactly once, in the ledger's own order, each row with the anchor
    #<setting name>, and names no setting the package does not have;
  - the counts by kind on the page are the package's (config.counts_by_kind(), what config.ledger() prints);
  - every value shown is the package's value now under the page's own formatter (build_ledger_page.show_value);
  - every row cites the setting's own line of config.py as an [S] mark;
  - where the dependence run covers a setting, the row links to its row on dependence.html (the anchor is there) and
    says how many tests its alternatives turn red, the number the dependence page draws; a setting the run does not
    cover says so; the dependence page's setting names link back to rows of this page;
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
import sys

sys.dont_write_bytecode = True
TOOLS = pathlib.Path(__file__).resolve().parent
ROOT = TOOLS.parent
sys.path.insert(0, str(TOOLS))
sys.path.insert(0, str(ROOT / "src" / "python"))

SITE = ROOT / "site"
PAGE_NAME = "ledger.html"
ROW_RE = re.compile(r"<tr class='led-set' id='([^']+)' data-kind='([^']+)'[^>]*>(.*?)</tr>", re.S)
VAL_RE = re.compile(r"<td class='led-val' data-value='([^']*)'>(.*?)</td>", re.S)


def _led():
    import build_ledger_page
    return build_ledger_page


def _page(site: pathlib.Path = SITE) -> str:
    p = site / PAGE_NAME
    assert p.is_file(), f"{p.relative_to(ROOT)} is missing: build the site first (tools/build_site.sh --fast)"
    return p.read_text(encoding="utf-8")


def _plain(fragment: str) -> str:
    return " ".join(html.unescape(re.sub(r"<[^>]+>", " ", fragment)).split())


def _rows(page: str) -> list[tuple[str, str, str]]:
    return ROW_RE.findall(page)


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


def test_every_setting_stands_once_in_the_ledgers_order() -> None:
    from physics import config
    rows = _rows(_page())
    names = [n for n, _k, _b in rows]
    want = [s.name for k in config._VALID_KINDS for s in config.by_kind(k)]
    assert sorted(want) == sorted(config.SETTINGS), "by_kind does not cover the package's settings"
    missing = [n for n in want if n not in names]
    extra = [n for n in names if n not in config.SETTINGS]
    twice = sorted({n for n in names if names.count(n) > 1})
    assert not missing, f"settings of physics.config not on the page: {missing}"
    assert not extra, f"the page names settings the package does not have: {extra}"
    assert not twice, f"settings listed more than once: {twice}"
    assert names == want, "the page's order is not the ledger's own"
    wrong = [(n, k) for n, k, _b in rows if config.SETTINGS[n].kind != k]
    assert not wrong, f"settings under another kind than the package's: {wrong}"
    page = _page()
    ids = re.findall(r"\bid='([^']+)'", page) + re.findall(r'\bid="([^"]+)"', page)
    assert len(ids) == len(set(ids)), f"ids used twice: {sorted({i for i in ids if ids.count(i) > 1})}"


def test_the_counts_by_kind_are_the_packages() -> None:
    from physics import config
    page = _page()
    got = {k: int(n) for k, n in re.findall(r"<tr class='led-kind' data-kind='([^']+)' data-n='(\d+)'", page)}
    assert got == config.counts_by_kind(), (got, config.counts_by_kind())
    assert list(got) == list(config._VALID_KINDS), list(got)
    total = re.search(r"<tr class='led-total' data-n='(\d+)'", page)
    assert total and int(total.group(1)) == len(config.SETTINGS) == sum(got.values()), total
    for k, n in got.items():                                   # each printed number is the row's own
        row = re.search(rf"<tr class='led-kind' data-kind='{re.escape(k)}' data-n='{n}'[^>]*>(.*?)</tr>", page, re.S)
        assert row and re.search(rf"<td class='num'>{n}</td>", row.group(1)), k
    printed = dict(re.findall(r"^  (\S.*?)\s*: (\d+)$", config.ledger(), re.M))   # what config.ledger() prints
    assert {k: int(printed[k]) for k in got} == got and int(printed["total"]) == int(total.group(1)), printed
    prices = {c: int(n) for c, n in re.findall(r"<tr class='led-price' data-class='([^']+)' data-n='(\d+)'", page)}
    assert prices == {c: sum(1 for p in config.PRICES.values() if p.number == c) for c in config.NUMBER_CLASSES}, prices


def test_every_value_is_the_packages_under_the_pages_formatter() -> None:
    from physics import config
    led = _led()
    bad = []
    for name, _kind, body in _rows(_page()):
        m = VAL_RE.search(body)
        assert m, f"{name}: no value cell"
        want = led.show_value(config.SETTINGS[name].value)
        shown = _plain(m.group(2))
        if html.unescape(m.group(1)) != want or " ".join(want.split()) not in shown:
            bad.append((name, want[:60], shown[:60]))
    assert not bad, f"values that are not the package's: {bad[:5]}"
    from fractions import Fraction
    assert led.show_value(Fraction(1, 4)) == "1/4" and led.show_value((Fraction(1, 2), 3)) == "(1/2, 3)"
    assert led.show_value({"a": Fraction(-2, 15)}) == "{a: -2/15}" and led.show_value(True) == "True"
    assert "Fraction(" not in _page().split("<body", 1)[1], "a value shows Python's Fraction(...)"


def test_every_row_cites_its_line_of_the_source() -> None:
    lines = (ROOT / "src" / "python" / "physics" / "config.py").read_text(encoding="utf-8").splitlines()
    bad = []
    for name, _kind, body in _rows(_page()):
        m = re.search(r"<span class='wbmk wbmk-S'>\[<a href='https://github\.com/modemuser/physics/blob/main/"
                      r"src/python/physics/config\.py#L(\d+)' title='config · ([^']+)'", body)
        if not m or html.unescape(m.group(2)) != name or f'name="{name}"' not in lines[int(m.group(1)) - 1]:
            bad.append(name)
    assert not bad, f"rows whose [S] mark is not the setting's own line of config.py: {bad[:8]}"


def test_the_dependence_run_is_linked_where_it_covers_a_setting() -> None:
    from physics import config
    from site_words import sw
    import build_dependence_page as dep
    data = dep.load()
    a = dep.analyse(data)
    red = {r["setting"]: r["total"] for r in a["rows"]} | {r["setting"]: 0 for r in a["quiet"]}
    tried = {m["setting"] for m in data["settings"]}
    dep_page = (SITE / "dependence.html").read_text(encoding="utf-8")
    dep_ids = set(re.findall(r"\bid='([^']+)'", dep_page))
    n_linked = 0
    for name, _kind, body in _rows(_page()):
        cell = re.search(r"<td class='led-dep'( data-red='(\d+)')?>(.*?)</td>", body, re.S)
        assert cell, f"{name}: no dependence cell"
        if name in red:
            assert cell.group(2) is not None and int(cell.group(2)) == red[name], (name, cell.group(2), red[name])
            href = re.search(r"<a href='dependence\.html#([^']+)'", cell.group(3))
            assert href and href.group(1) == dep.row_id(name) and href.group(1) in dep_ids, (name, href)
            n_linked += 1
        else:
            assert cell.group(2) is None and "<a " not in cell.group(3), name
            word = "led.dep_new" if name in tried or config.SETTINGS[name].kind in dep.KINDS else "led.dep_out"
            assert _plain(cell.group(3)) == sw(word), (name, _plain(cell.group(3)))
    assert n_linked == len(red) >= 50, (n_linked, len(red))
    # and back: the dependence page's setting names link to rows of this page
    here = {n for n, _k, _b in _rows(_page())}
    back = re.findall(r"href='ledger\.html#([^']+)'", dep_page)
    assert set(back) >= set(red), sorted(set(red) - set(back))[:5]
    assert not [b for b in back if b not in here], [b for b in back if b not in here][:5]


def test_every_table_scrolls_on_a_phone() -> None:
    page = _page()
    tables = [m.start() for m in re.finditer(r"<table\b", page)]
    assert len(tables) >= 8, len(tables)
    for pos in tables:
        assert page[:pos].rstrip().endswith("<div class='table-scroll'>"), page[pos - 60:pos + 40]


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
    for k in ("led.title", "led.lead", "led.lead_once", "led.lead_measured", "led.sec_counts"):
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
