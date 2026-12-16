"""Build the views sheet (Okun's cube with heat, 16 cells, every axis in the modem's u) into sheets/views.pdf.

    python3 tools/views_sheet.py

Writes sheets/views.tex from physics.observer.sheets.views_sheet.render() and compiles it with tectonic. Prints every cell (its names, its
laws, or the literature's theory where no law of cube.LAWS stands) and the in-between laws.
"""
from __future__ import annotations

import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src" / "python"))

from physics.observer.sheets import views_sheet as V                      # noqa: E402


def main() -> int:
    out = ROOT / "sheets"
    out.mkdir(exist_ok=True)
    (out / "views.tex").write_text(V.render())
    r = subprocess.run(["tectonic", "-X", "compile", "views.tex"], cwd=out, capture_output=True, text=True)
    if r.returncode:
        print(r.stdout[-3000:], r.stderr[-3000:])
        return r.returncode
    cs = V.corners()
    print(f"{len(cs)} cells, {sum(bool(c.laws) for c in cs)} with laws, {sum(bool(c.names) for c in cs)} named by laws or "
          f"an algebra, {len(V.LITERATURE)} by the literature")
    for c in cs:
        lit = V.LITERATURE.get(c.u)
        names = ", ".join(c.names) or (f"[literature] {lit.name}" if lit else "-")
        print(" ", c.u, "|", names, "|", ", ".join(c.laws) or "-")
    for b in V.in_between():
        print("  in-between:", b.law, b.u, "along", b.axis)
    print(out / "views.pdf")
    return 0


if __name__ == "__main__":
    sys.exit(main())
