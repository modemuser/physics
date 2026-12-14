"""Build the rotation sheet (run 2561): the units' frame on one page, and each textbook quantity rotated from the links
into SI, into sheets/rotation.pdf.

    python3 tools/rotation_sheet.py

Writes sheets/rotation.tex from physics.rotation_sheet.render() and compiles it with tectonic.
"""
from __future__ import annotations

import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src" / "python"))

from physics import rotation_sheet as R                     # noqa: E402


def main() -> int:
    out = ROOT / "sheets"
    out.mkdir(exist_ok=True)
    (out / "rotation.tex").write_text(R.render())
    subprocess.run(["tectonic", "-X", "compile", "rotation.tex"], cwd=out, check=True, capture_output=True)
    print(f"{len(R.points())} points, {len(R.quantities())} rows")
    print(out / "rotation.pdf")
    return 0


if __name__ == "__main__":
    sys.exit(main())
