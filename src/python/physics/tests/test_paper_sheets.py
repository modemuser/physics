"""The sheets in the papers (paper/OUTLINE.md, "The sheets (appendix)"; procedure, rule 15).

Every level ends, after the references, with "The sheets": the cheat sheets of physics.observer.sheets.cheatsheet, generated into
paper/sheets/*.tex by tools/paper_sheets.py, never typed. Each sheet is its own small A3 document (sheet-*.tex),
compiled before the papers; the papers bring its pages in with pdfpages (pages-*.tex). The article (and the book)
carry the full sheets, the letter (and the note) the condensed ones.

    test_the_generated_sheets_are_current                 regenerating paper/sheets/ changes no byte
    test_the_article_and_the_letter_end_with_the_sheets   after \\bibliography: \\clearpage, "The sheets", the pages
    test_the_sheets_hold_no_number_the_cells_do_not_give  the generator adds layout only
    test_the_sheets_pass_the_forbidden_word_check         tools/check_forbidden.py's rules on every generated file
"""
from __future__ import annotations

import importlib.util
import re
import sys
from pathlib import Path
from types import ModuleType

from physics.observer.sheets import cheatsheet as C
from physics.tests.targets import run_module

ROOT = Path(__file__).resolve().parents[4]          # the repository (this file is src/python/physics/tests/)
PAPER = ROOT / "paper"
SHEETS = PAPER / "sheets"
FRAMES = {"article": "pages-full", "letter": "pages-condensed"}

# Layout: what a generated file may hold besides the cheat sheet's own cells and words. Lengths, column counts,
# colours and stretches, page selections and the storey labels E_n (a column's name, not a value).
LAYOUT = re.compile(
    r"-?\d+(?:\.\d+)?\s*(?:cm|mm|pt|bp|em|ex)\b"
    r"|\\multicolumn\{\d+\}"
    r"|\\arraystretch\}\{[\d.]+\}"
    r"|\{(?:rgb|gray)\}\{[\d.,\s]+\}"
    r"|pages=[\d,\-]*"
    r"|\\newcommand\{\\\w+\}\[\d\]|#\d"
    r"|E_\{?\d+\}?|\bE\d+\b|\ba3paper\b"
    r"|\\(?:tiny|scriptsize|footnotesize|small|normalsize|large|Large|LARGE|huge|Huge)\b"
)


def _tool(name: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(name, str(ROOT / "tools" / f"{name}.py"))
    assert spec is not None and spec.loader is not None, name
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _cheatsheet_strings() -> list[str]:
    """Every string the cheat sheet holds that a sheet may print: the cells (whole, split into mathematics and
    constants, the constants bold where they pop, and each piece), the row and column labels, the series cells."""
    out: set[str] = set()
    rows = [r for _, rs in C.BIG_GROUPS for r in rs]
    for r in rows:
        out.add(r)
        out.add(C.BIG_LABEL.get(r, r))
        for k, n, lab in C.BIG_COLUMNS:
            out.add(lab)
            c = C.big_cell(r, k, n)
            if c:
                for part in (c[0], c[1], C._pop(k, c[1])):
                    out.add(part)
                    out.update(p for p in part.split(", ") if _whole_formula(p))
    for table in (C.ROWS, C.THINGS, C.CONSTANTS, C.SERIES, C.UNITS, C.STAR):
        for name, row in table.items():
            if isinstance(name, str):                    # SERIES and UNITS are keyed by the storey's number
                out.add(name)
            for cell in row.values():
                if isinstance(cell, tuple) and cell and isinstance(cell[0], str):
                    out.add(C.fill(cell[0]))                     # as drawn: the pointers filled
    for col in C.COLUMNS + C.SERIES_COLUMNS:
        out.update(col)
    for title, _ in C.BIG_GROUPS:
        out.add(title)
    out.update(lab for _, lab in C.STAR_COLUMNS)
    out.update(lab for _, lab, _ in C.CONDENSED_COLUMNS)
    out.update(lab for _, lab in C.CONDENSED_SERIES)
    return sorted((s for s in out if s and s != C.NA), key=len, reverse=True)


def _whole_formula(piece: str) -> bool:
    """a piece of a joined cell that is whole formulas: it opens and closes math, never a fragment such as '$6'"""
    return piece.startswith("$") and piece.endswith("$") and piece.count("$") % 2 == 0 and len(piece) > 1


def _residue(tex: str, strings: list[str]) -> str:
    """what is left of a generated file when every cheat-sheet string and every piece of layout is taken out"""
    for s in strings:
        tex = tex.replace(s, " ")
    return LAYOUT.sub(" ", tex)


def test_the_generated_sheets_are_current() -> None:
    """paper/sheets/*.tex is what tools/paper_sheets.py writes today: regenerating changes no byte, and nothing else
    stands there (the compiled sheet-*.pdf are build output, ignored by git)."""
    gen = _tool("paper_sheets").generate()
    assert set(gen) == {"sheet-full.tex", "sheet-big.tex", "sheet-condensed.tex", "pages-full.tex", "pages-condensed.tex"}
    on_disk = {p.name for p in SHEETS.glob("*.tex")}
    assert on_disk == set(gen), sorted(on_disk ^ set(gen))
    for name, text in gen.items():
        assert (SHEETS / name).read_bytes() == text.encode("utf-8"), f"paper/sheets/{name} is stale: run tools/paper_sheets.py"
    ignore = (ROOT / ".gitignore").read_text(encoding="utf-8")
    assert "/paper/sheets/*.pdf" in ignore


def test_the_article_and_the_letter_end_with_the_sheets() -> None:
    """After \\bibliography{refs}: \\clearpage, the heading "The sheets", then the pages (the article the full sheets,
    the letter the condensed); the pages include every sheet the generator compiles, and pdfpages is loaded."""
    for level, pages in FRAMES.items():
        tex = (PAPER / f"{level}.tex").read_text(encoding="utf-8")
        tail = tex[tex.index(r"\bibliography{refs}"):]
        order = [r"\bibliography{refs}", r"\clearpage", r"\section*{The sheets}", rf"\input{{sheets/{pages}}}", r"\end{document}"]
        at = [tail.find(s) for s in order]
        assert all(i >= 0 for i in at) and at == sorted(at), (level, dict(zip(order, at)))
    full = (SHEETS / "pages-full.tex").read_text(encoding="utf-8")
    condensed = (SHEETS / "pages-condensed.tex").read_text(encoding="utf-8")
    assert "{sheets/sheet-full.pdf}" in full and "{sheets/sheet-big.pdf}" in full
    assert "{sheets/sheet-condensed.pdf}" in condensed and "sheet-full" not in condensed
    assert r"\includepdf" in full and r"\includepdf" in condensed
    assert r"\usepackage{pdfpages}" in (PAPER / "levels.tex").read_text(encoding="utf-8")


def test_the_sheets_hold_no_number_the_cells_do_not_give() -> None:
    """The generator adds layout only. The full sheets are the cheat sheet's own documents, byte for byte
    (render, render_big); the condensed sheets are render_condensed, and with every cheat-sheet cell and label taken
    out no digit is left but layout; the pages that bring them into the papers hold layout only."""
    assert (SHEETS / "sheet-full.tex").read_text(encoding="utf-8") == C.render()
    assert (SHEETS / "sheet-big.tex").read_text(encoding="utf-8") == C.render_big()
    condensed = (SHEETS / "sheet-condensed.tex").read_text(encoding="utf-8")
    assert condensed == C.render_condensed()
    strings = _cheatsheet_strings()
    for name, tex in (("sheet-condensed.tex", condensed),
                      ("pages-full.tex", (SHEETS / "pages-full.tex").read_text(encoding="utf-8")),
                      ("pages-condensed.tex", (SHEETS / "pages-condensed.tex").read_text(encoding="utf-8"))):
        left = re.findall(r".{0,30}\d.{0,30}", _residue(tex, strings))
        assert not left, (name, left[:5])


def test_the_sheets_pass_the_forbidden_word_check() -> None:
    """tools/check_forbidden.py's rules (the forbidden words, the allow-list masks) on every generated file."""
    F = _tool("check_forbidden")
    files = sorted(SHEETS.glob("*.tex"))
    assert {p.name for p in files} >= {"sheet-full.tex", "sheet-big.tex", "sheet-condensed.tex"}, "nothing generated yet"
    for p in files:
        rel = p.relative_to(ROOT).as_posix()
        txt = F.mask_allowlisted(rel, p.read_text(encoding="utf-8"))
        hits = [m.group(0) for m in F.FORB_CI_RE.finditer(txt)] + [m.group(0) for m in F.FORB_CS_RE.finditer(txt)]
        assert not hits, (rel, hits)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
