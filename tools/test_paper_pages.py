"""The papers' web pages read cleanly (Tom, 16 Dec).

  * a book chapter ends with its pager (previous, contents, next) right after the text, then its references:
    "the book navigation should come at the bottom of the text and then the references";
  * no level line in the text: the four levels are in the section bar, so the line under the subtitle
    ("One work at four lengths ...") is not repeated in the middle of the page;
  * a formula on its own line has room above and below, as it had when MathJax drew it (about 1em): "they have no
    margin, top and bottom, and they look squashed";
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
    margin = re.search(r"margin:\s*([\d.]+)em\s+(?:0|auto)", m.group(1))
    assert margin and float(margin.group(1)) >= 0.8, m.group(1)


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
