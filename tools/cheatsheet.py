"""Build the cheat sheets of holon theory (the map of the code) into sheets/cheatsheet.pdf, and the big sheet into sheets/cheatsheet-big.pdf.

    python3 tools/cheatsheet.py

First resolves every cell against the suite (tests/observer/sheets/test_cheatsheet.py), then writes sheets/cheatsheet.tex from
physics.observer.sheets.cheatsheet.render() and compiles it with tectonic. Prints the filled and open cells of each sheet.
"""
from __future__ import annotations

import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src" / "python"))

from physics.observer.sheets import cheatsheet as C                       # noqa: E402
from physics.tests.observer.sheets import test_cheatsheet                 # noqa: E402


def main() -> int:
    test_cheatsheet.test_every_cell_points_at_a_test_or_a_function()
    test_cheatsheet.test_the_cube_has_eight_corners_whose_laws_point_at_tests()
    out = ROOT / "sheets"
    out.mkdir(exist_ok=True)
    (out / "cheatsheet.tex").write_text(C.render())
    subprocess.run(["tectonic", "-X", "compile", "cheatsheet.tex"], cwd=out, check=True, capture_output=True)
    (out / "cheatsheet-big.tex").write_text(C.render_big())
    subprocess.run(["tectonic", "-X", "compile", "cheatsheet-big.tex"], cwd=out, check=True, capture_output=True)
    for name, rows in (("series", C.SERIES), ("concepts", C.ROWS), ("things", C.THINGS), ("constants", C.CONSTANTS)):
        cells = [c for r in rows.values() for k, c in r.items() if k != "ties"]
        na = sum(c is not None and c[0] == C.NA for c in cells)
        print(f"{name}: {len(rows)} rows, {sum(c is not None for c in cells) - na} filled, {sum(c is None for c in cells)} open, "
              f"{na} cannot be")
    laws = [c for r in C.CUBE.values() for c in r.values()]
    print(f"cube: {len(C.CUBE)} corners, {sum(c is not None for c in laws)} laws filled, {sum(c is None for c in laws)} open, "
          f"{len(C.CUBE_DIAGONALS)} pure numbers")
    rows = [r for _, rs in C.BIG_GROUPS for r in rs]
    filled = sum(C.big_cell(r, k, n) is not None for r in rows for k, n, _ in C.BIG_COLUMNS)
    total = len(rows) * len(C.BIG_COLUMNS)
    print(f"big sheet: {filled} of {total} cells filled")
    print(out / "cheatsheet.pdf", out / "cheatsheet-big.pdf")
    return 0


if __name__ == "__main__":
    sys.exit(main())
