"""Bind the unskewed cheat sheet: the machine (the storeys, no units), the views (the cube of theories) and the
rotation (the links into SI), one PDF, sheets/cheatsheet-unskewed.pdf.

    python3 tools/cheatsheet_unskewed.py           # rebuild each sheet, then bind
    python3 tools/cheatsheet_unskewed.py --bind    # bind the PDFs as they are

The old pair, sheets/cheatsheet.pdf and sheets/cheatsheet-big.pdf, stays: the big sheet is the skewed view of the same
cube, drawn toward the textbooks; this one is drawn from the machine out.
"""
from __future__ import annotations

import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
PARTS = ("machine", "views", "rotation")


def main(argv: list[str]) -> int:
    out = ROOT / "sheets"
    if "--bind" not in argv:
        for part in PARTS:
            subprocess.run([sys.executable, str(ROOT / "tools" / f"{part}_sheet.py")], check=True)
    pdfs = sorted(p for part in PARTS for p in out.glob(f"{part}*.pdf") if p.stem.split("-")[0] == part)
    ordered = [p for part in PARTS for p in pdfs if p.stem.split("-")[0] == part]
    target = out / "cheatsheet-unskewed.pdf"
    subprocess.run(["pdfunite", *map(str, ordered), str(target)], check=True)
    print(" + ".join(p.name for p in ordered), "->", target)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
