"""Build the views sheet (the cube of physics unwrapped, every axis in the modem's u) into sheets/views.pdf.

    python3 tools/views_sheet.py

Writes sheets/views.tex from physics.views_sheet.render() and compiles it with tectonic. Prints the corners that hold
laws, the named theories and the in-between laws.
"""
from __future__ import annotations

import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src" / "python"))

from physics import views_sheet as V                      # noqa: E402


def main() -> int:
    out = ROOT / "sheets"
    out.mkdir(exist_ok=True)
    (out / "views.tex").write_text(V.render())
    r = subprocess.run(["tectonic", "-X", "compile", "views.tex"], cwd=out, capture_output=True, text=True)
    if r.returncode:
        print(r.stdout[-3000:], r.stderr[-3000:])
        return r.returncode
    cs = V.corners()
    print(f"{len(cs)} corners, {sum(bool(c.laws) for c in cs)} with laws, {sum(bool(c.names) for c in cs)} named")
    for c in cs:
        if c.laws or c.names:
            print(" ", c.u, "|", ", ".join(c.names) or "-", "|", ", ".join(c.laws) or "-")
    for b in V.in_between():
        print("  in-between:", b.law, b.u, "along", b.axis)
    print(out / "views.pdf")
    return 0


if __name__ == "__main__":
    sys.exit(main())
