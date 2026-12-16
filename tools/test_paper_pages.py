"""The papers' web pages read cleanly (Tom, 16 Dec).

  * a book chapter ends with its pager (previous, contents, next) right after the text, then its references:
    "the book navigation should come at the bottom of the text and then the references";
  * no level line in the text: the four levels are in the section bar, so the line under the subtitle
    ("One work at four lengths ...") is not repeated in the middle of the page;
  * a formula on its own line has room above and below, as it had when MathJax drew it (about 1em): "they have no
    margin, top and bottom, and they look squashed";
  * a sized bracket that carries a power (\\Big)^2) is drawn at its size, as the opening one is;
  * a formula on its own line never scrolls sideways: formulas set side by side with a wide space (\\qquad) break
    there onto the next line when the column is narrow ("horizontal scrolling. That won't work");
  * a bar | or a double bar \\| is spaced as TeX spaces it, as an ordinary symbol: no gap inside |x| or ||R||
    ("the brackets and parentheses have space in them");
  * a PDF's links to the other levels go to the site, physics.misera.org, not an old address (no redirects).

    python tools/test_paper_pages.py        (reads the built site/; scripts/webbook.py builds it)
"""
from __future__ import annotations

import glob
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SITE = os.path.join(ROOT, "site")
PAGES = ("note.html", "letter.html", "article.html", "book.html", "questions.html", "answers.html")


def _level_sentences() -> list[str]:
    raw = open(os.path.join(ROOT, "paper", "levels.tex"), encoding="utf-8").read()
    return [s.strip() for s in re.findall(r"\\emph\{([^{}]+)\}", raw)]


def test_the_pager_comes_before_the_references() -> None:
    bad = []
    for path in sorted(glob.glob(os.path.join(SITE, "book", "*.html"))):
        t = open(path, encoding="utf-8").read()
        pager, refs = t.find('class="wbpager"'), t.find("wbrefs")
        if pager < 0:
            bad.append(os.path.basename(path) + ": no pager")
        elif refs >= 0 and pager > refs:
            bad.append(os.path.basename(path) + ": pager after the references")
    assert not bad, bad


def test_no_level_line_in_the_text() -> None:
    sentences = _level_sentences()
    bad = []
    for name in PAGES:
        path = os.path.join(SITE, name)
        if not os.path.exists(path):
            continue
        t = open(path, encoding="utf-8").read()
        bad += [f"{name}: {s[:40]}" for s in sentences if s in t]
    assert not bad, bad


def test_display_formulas_have_room() -> None:
    css = open(os.path.join(SITE, "site.css"), encoding="utf-8").read()
    m = re.search(r'math\[display="block"\][^{]*\{([^}]*)\}', css)
    assert m, "no rule for math[display=\"block\"] in site/site.css"
    margin = re.search(r"margin:\s*([\d.]+)em\s+(?:0|auto)(?:\s+([\d.]+)em)?", m.group(1))
    assert margin, m.group(1)
    top, bottom = float(margin.group(1)), float(margin.group(2) or margin.group(1))
    # more above than below: a formula's own depth (sums' limits, subscripts) already opens the space below it
    assert top >= 1.25 and bottom >= 0.8, (top, bottom)


def test_a_sized_bracket_with_a_power_stretches() -> None:
    # \Big)^2: pandoc makes the bracket the base of an msup, where Chrome does not stretch it ("a bracket problem")
    pat = re.compile(r"<(msup|msub|msubsup)><mo[^>]*\bminsize=")
    # and every sized bracket keeps its form: without it a closing bracket is spaced as an opening one ("space in them")
    formless = re.compile(r"<mo(?![^>]*\bform=)[^>]*\bminsize=")
    bad = []
    for path in [os.path.join(SITE, n) for n in PAGES] + sorted(glob.glob(os.path.join(SITE, "book", "*.html"))):
        if os.path.exists(path):
            t = open(path, encoding="utf-8").read()
            n = len(pat.findall(t)) + len(formless.findall(t))
            if n:
                bad.append(f"{os.path.relpath(path, SITE)}: {n}")
    assert not bad, bad


_TAG = re.compile(r"<(/?)([a-z]+)\b[^>]*?(/?)>")


def _wide_spaces_at_top(math_inner: str) -> int:
    """\\qquad spaces (<mspace width="2.0em">) at the top level of a display formula (inside its one outer mrow)."""
    depth, n = 0, 0
    for m in _TAG.finditer(math_inner):
        close, name, selfclose = m.group(1), m.group(2), m.group(3)
        if name == "mspace" and not close and depth <= 1 and 'width="2.0em"' in m.group(0):
            n += 1
        if name == "mspace":
            continue
        if close:
            depth -= 1
        elif not selfclose:
            depth += 1
    return n


def test_no_display_formula_is_set_side_by_side_in_one_piece() -> None:
    bad = []
    for path in [os.path.join(SITE, n) for n in PAGES] + sorted(glob.glob(os.path.join(SITE, "book", "*.html"))):
        if not os.path.exists(path):
            continue
        t = open(path, encoding="utf-8").read()
        n = sum(1 for m in re.finditer(r'<math display="block">(.*?)</math>', t, re.S) if _wide_spaces_at_top(m.group(1)))
        if n:
            bad.append(f"{os.path.relpath(path, SITE)}: {n}")
    css = open(os.path.join(SITE, "site.css"), encoding="utf-8").read()
    assert ".eqrow" in css and "flex-wrap: wrap" in css.split(".eqrow", 1)[1][:300], "no wrapping row for split formulas"
    assert not bad, bad


def test_bars_have_no_space_inside() -> None:
    pat = re.compile(r"<mo(?![^>]*\blspace=\"0\")[^>]*>(?:\||\u2225|\u2016)</mo>")
    bad = []
    for path in [os.path.join(SITE, n) for n in PAGES] + sorted(glob.glob(os.path.join(SITE, "book", "*.html"))):
        if os.path.exists(path):
            n = len(pat.findall(open(path, encoding="utf-8").read()))
            if n:
                bad.append(f"{os.path.relpath(path, SITE)}: {n}")
    assert not bad, bad


def test_the_pdfs_link_the_site() -> None:
    raw = open(os.path.join(ROOT, "paper", "levels.tex"), encoding="utf-8").read()
    url = re.search(r"\\newcommand\{\\levelurl\}\{([^}]+)\}", raw).group(1)
    assert url.startswith("https://physics.misera.org/"), url


def main() -> int:
    failed = 0
    for name, fn in sorted((n, f) for n, f in globals().items() if n.startswith("test_")):
        try:
            fn()
            print("ok", name)
        except AssertionError as e:
            failed += 1
            print("FAIL", name, "--", str(e)[:200])
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
