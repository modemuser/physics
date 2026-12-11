"""Run 2263: Feynman-Kac atom on the four links, Wick rotation, signed 2p, and Helium [CRY-NEW-26..28].

Usage:
    PYTHONPATH=src/python .venv/bin/python sims/run2263/run.py
"""
from __future__ import annotations

import json
from pathlib import Path

from physics import fk

HERE = Path(__file__).resolve().parent


def main() -> None:
    results = fk.run_all_experiments()
    report = fk.format_report(results)
    print(report)
    (HERE / "out.txt").write_text(report + "\n", encoding="utf-8")
    (HERE / "results.json").write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    fk.write_summary_svg(results, HERE / "fk_atom.svg")


if __name__ == "__main__":
    main()
