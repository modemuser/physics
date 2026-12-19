#!/usr/bin/env python3
"""The README's front: the work's title, subtitle and abstract, from their one source.

    python3 tools/readme_front.py            write the block between the two markers in README.md
    python3 tools/readme_front.py --check    exit 1 if the README's block is not what the sources give

The title and subtitle are paper/title.tex, the abstract paper/abstract.tex (its comment lines dropped); nobody types
a copy into the README. GitHub renders the abstract's formulas ($...$) as they stand.
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BEGIN = "<!-- front: written by tools/readme_front.py from paper/title.tex and paper/abstract.tex -->"
END = "<!-- /front -->"
_ACCENTS = {r'\"o': "ö", r'\"{o}': "ö", r'\"a': "ä", r'\"u': "ü", r"\'e": "é"}


def _plain(tex: str) -> str:
    for k, v in _ACCENTS.items():
        tex = tex.replace(k, v)
    return re.sub(r"\s+", " ", tex.replace(r"\%", "%")).strip()


def _macro(name: str) -> str:
    raw = (ROOT / "paper" / "title.tex").read_text(encoding="utf-8")
    m = re.search(r"\\newcommand\{\\" + name + r"\}\{(.*?)\}\s*$", raw, re.M)
    if not m:
        raise ValueError(f"paper/title.tex defines no \\{name}")
    return _plain(m.group(1))


def abstract_paragraphs() -> list[str]:
    raw = (ROOT / "paper" / "abstract.tex").read_text(encoding="utf-8")
    text = "\n".join(ln for ln in raw.splitlines() if not ln.lstrip().startswith("%"))
    return [_plain(p) for p in re.split(r"\n\s*\n", text.strip()) if p.strip()]


def front() -> str:
    lines = [BEGIN, f"# {_macro('worktitle')}", "", f"*{_macro('worksubtitle')}*", ""]
    for p in abstract_paragraphs():
        lines += [f"> {p}", ">"]
    lines[-1] = ""
    lines.append(END)
    return "\n".join(lines)


def main() -> int:
    path = ROOT / "README.md"
    text = path.read_text(encoding="utf-8")
    m = re.search(re.escape(BEGIN) + r".*?" + re.escape(END), text, re.S)
    if not m:
        print("README.md has no front block (the two markers)")
        return 1
    if "--check" in sys.argv:
        if m.group(0) != front():
            print("README.md: the front block is not what paper/title.tex and paper/abstract.tex give; "
                  "run tools/readme_front.py")
            return 1
        return 0
    path.write_text(text[:m.start()] + front() + text[m.end():], encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main())
