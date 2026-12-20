#!/usr/bin/env python3
"""The README's front: the work's title, subtitle and abstract, and the line on where it stands, from their sources.

    python3 tools/readme_front.py            write the block between the two markers in README.md
    python3 tools/readme_front.py --check    exit 1 if the README's block is not what the sources give

The title and subtitle are paper/title.tex, the abstract paper/abstract.tex (its comment lines dropped); nobody types
a copy into the README. GitHub renders the abstract's formulas ($...$) as they stand. The standing line counts the
observations in registry/established.json (reached: filled or escaped, as Status counts it) and takes the targets not
reached from paper/counts.tex.
"""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BEGIN = "<!-- front: written by tools/readme_front.py from paper/title.tex and paper/abstract.tex -->"
END = "<!-- /front -->"
S_BEGIN = "<!-- standing: written by tools/readme_front.py from registry/established.json and paper/counts.tex -->"
S_END = "<!-- /standing -->"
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


def standing() -> str:
    est = json.loads((ROOT / "registry" / "established.json").read_text(encoding="utf-8"))
    reached = sum(1 for r in est if r.get("state") in ("filled", "escaped"))
    part = sum(1 for r in est if r.get("state") == "part")
    counts = (ROOT / "paper" / "counts.tex").read_text(encoding="utf-8")
    open_targets = re.search(r"\\newcommand\{\\nTargetsTotal\}\{(\d+)\}", counts).group(1)
    line = (f"**Where it stands:** of {len(est)} published observations listed as targets, {reached} are reached and "
            f"{part} in part; {open_targets} targets are not reached, each a failing test that states its target. "
            "The live counts, law by law and field by field, are on "
            "[the status page](https://physics.misera.org/status/).")
    return "\n".join((S_BEGIN, line, S_END))


def main() -> int:
    path = ROOT / "README.md"
    text = path.read_text(encoding="utf-8")
    stale = []
    for begin, end, want, what in ((BEGIN, END, front(), "front"), (S_BEGIN, S_END, standing(), "standing")):
        m = re.search(re.escape(begin) + r".*?" + re.escape(end), text, re.S)
        if not m:
            print(f"README.md has no {what} block (the two markers)")
            return 1
        if m.group(0) != want:
            stale.append(what)
            text = text[:m.start()] + want + text[m.end():]
    if "--check" in sys.argv:
        if stale:
            print(f"README.md: the {' and '.join(stale)} block is not what the sources give; run tools/readme_front.py")
            return 1
        return 0
    path.write_text(text, encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main())
