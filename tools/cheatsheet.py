"""Build the cheat sheets of holon theory (the map of the code) into sheets/cheatsheet.pdf.

    python3 tools/cheatsheet.py

First resolves every cell against the suite (tests/test_cheatsheet.py), then writes sheets/cheatsheet.tex from
physics.cheatsheet.render() and compiles it with tectonic. Prints the filled and open cells of each sheet.
"""
from __future__ import annotations

import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src" / "python"))

from physics import cheatsheet as C                       # noqa: E402
from physics.tests import test_cheatsheet                 # noqa: E402


def main() -> int:
    test_cheatsheet.test_every_cell_points_at_a_test_or_a_function()
    out = ROOT / "sheets"
    out.mkdir(exist_ok=True)
    (out / "cheatsheet.tex").write_text(C.render())
    subprocess.run(["tectonic", "-X", "compile", "cheatsheet.tex"], cwd=out, check=True, capture_output=True)
    for name, rows in (("series", C.SERIES), ("concepts", C.ROWS), ("things", C.THINGS), ("constants", C.CONSTANTS)):
        cells = [c for r in rows.values() for k, c in r.items() if k != "ties"]
        na = sum(c is not None and c[0] == C.NA for c in cells)
        print(f"{name}: {len(rows)} rows, {sum(c is not None for c in cells) - na} filled, {sum(c is None for c in cells)} open, "
              f"{na} cannot be")
    print(out / "cheatsheet.pdf")
    return 0


if __name__ == "__main__":
    sys.exit(main())
