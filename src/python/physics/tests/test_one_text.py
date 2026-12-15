"""All text comes from LaTeX only (procedure, rule 16, 15 Dec).

The title, the subtitle and the abstract are written once, in paper/title.tex and paper/abstract.tex; the four levels
(note, letter, article, book) \\input them, and the site, the tools and the package read them. Nobody holds a copy: a
wording decision is made by editing the .tex, nowhere else.

    test_title_file_defines_title_and_subtitle      paper/title.tex defines \\worktitle and \\worksubtitle
    test_every_level_takes_its_title_from_it        each level \\input{title} and sets \\title from the two macros
    test_no_copy_of_the_abstract_outside_latex      the abstract's sentences appear in no source outside paper/
    test_no_copy_of_the_title_outside_latex         TARGET: the site reads the title from paper/title.tex (next site batch)
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

from physics.tests.targets import expected_failure, run_module

ROOT = Path(__file__).resolve().parents[4]          # the repository (this file is src/python/physics/tests/)
PAPER = ROOT / "paper"
LEVELS = ("note", "letter", "article", "book")
# Sources that may never hold a copy of the text (generated output such as site/ and docs/MAP*.md is not a source).
SOURCE_DIRS = ("tools", "scripts", "holodeck", "src")
SOURCE_FILES = ("README.md", "METHOD.md", "CONTRIBUTING.md", "AGENTS.md")
SUFFIXES = {".py", ".html", ".js", ".css", ".md", ".json", ".txt", ".tex"}

_ACCENTS = {r'\"o': "ö", r'\"a': "ä", r'\"u': "ü", r"\'e": "é"}


def _plain(tex: str) -> str:
    for k, v in _ACCENTS.items():
        tex = tex.replace(k, v)
    return re.sub(r"\s+", " ", tex).strip()


def _macro(name: str) -> str:
    raw = (PAPER / "title.tex").read_text(encoding="utf-8")
    m = re.search(r"\\newcommand\{\\" + name + r"\}\{(.*?)\}\s*$", raw, re.M)
    assert m, f"paper/title.tex defines no \\{name}"
    return _plain(m.group(1))


def _sources():
    for d in SOURCE_DIRS:
        for p in (ROOT / d).rglob("*"):
            if p.is_file() and p.suffix in SUFFIXES and "__pycache__" not in p.parts:
                yield p
    for f in SOURCE_FILES:
        if (ROOT / f).is_file():
            yield ROOT / f


def _holders(text: str) -> list[str]:
    me = Path(__file__).resolve()
    out = []
    for p in _sources():
        if p.resolve() == me:
            continue
        try:
            body = re.sub(r"\s+", " ", p.read_text(encoding="utf-8", errors="ignore"))
        except OSError:
            continue
        if text in body:
            out.append(str(p.relative_to(ROOT)))
    return out


def test_title_file_defines_title_and_subtitle() -> None:
    assert (PAPER / "title.tex").is_file(), "paper/title.tex is missing"
    assert _macro("worktitle") and _macro("worksubtitle")


def test_every_level_takes_its_title_from_it() -> None:
    title, subtitle = _macro("worktitle"), _macro("worksubtitle")
    for lv in LEVELS:
        raw = (PAPER / f"{lv}.tex").read_text(encoding="utf-8")
        assert re.search(r"^\\input\{title\}", raw, re.M), f"{lv}.tex does not \\input{{title}}"
        m = re.search(r"^\\title\{(.*)\}\s*$", raw, re.M)
        assert m and "\\worktitle" in m.group(1) and "\\worksubtitle" in m.group(1), f"{lv}.tex: \\title not from the macros"
        assert title not in _plain(m.group(1)) and subtitle not in _plain(m.group(1)), f"{lv}.tex: a typed copy"


def test_no_copy_of_the_abstract_outside_latex() -> None:
    raw = (PAPER / "abstract.tex").read_text(encoding="utf-8")
    text = "\n".join(l for l in raw.splitlines() if not l.lstrip().startswith("%"))
    sentences = [s.strip() for s in re.split(r"(?<=\.)\s+", _plain(text)) if len(s.strip()) > 40 and "$" not in s]
    assert sentences, "no sentence found in the abstract"
    held = {s[:60]: _holders(s) for s in sentences}
    bad = {k: v for k, v in held.items() if v}
    assert not bad, f"copies of the abstract outside paper/: {bad}"


@expected_failure("tools/site_common.py and scripts/one_map_template.html still type the title and subtitle; "
                  "the site reading paper/title.tex is the next site batch")
def test_no_copy_of_the_title_outside_latex() -> None:
    for name in ("worktitle", "worksubtitle"):
        held = _holders(_macro(name))
        assert not held, f"\\{name} copied in {held}"


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
