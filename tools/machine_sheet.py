"""Build the machine sheet (run 2563) into sheets/machine.pdf: the core E0..E9 and the extended storeys E10..E16, no units.

    python3 tools/machine_sheet.py

Writes sheets/machine.tex from physics.observer.sheets.machine_sheet.render() and compiles it with tectonic. Prints the entries per
storey and per concept, and what stays off.
"""
from __future__ import annotations

import pathlib
import subprocess
import sys
from collections import Counter

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src" / "python"))

from physics.observer.sheets import machine_sheet as M                    # noqa: E402


def main() -> int:
    out = ROOT / "sheets"
    out.mkdir(exist_ok=True)
    (out / "machine.tex").write_text(M.render())
    subprocess.run(["tectonic", "-X", "compile", "machine.tex"], cwd=out, check=True, capture_output=True)
    per = Counter(e[0] for e in M.entries())
    print("entries per storey:", ", ".join(f"E{n} {per[n]}" for n in M.STOREYS), f"(total {sum(per.values())})")
    for concept, birth in M.CONCEPTS:
        at = [e[0] for e in M.entries() if e[1] == concept]
        print(f"  {concept}: born E{birth}; at " + ", ".join(f"E{n}" for n in at))
    print("numbers shown:", sum(len(M.values(e[2])) for e in M.entries()))
    for kind, rows in M.left_off().items():
        print(f"off, {kind}: {sum(n for _, n, _ in rows)} in {len(rows)} rows")
    print(f"off, no test: {len(M.NO_TEST)}")
    print(out / "machine.pdf")
    return 0


if __name__ == "__main__":
    sys.exit(main())
