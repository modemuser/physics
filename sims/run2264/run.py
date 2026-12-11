"""Run 2264: Helium exchange splittings and Lithium three-walker CI."""

from __future__ import annotations

import json
from pathlib import Path

from physics import manybody


def main() -> None:
    out_dir = Path(__file__).resolve().parent
    results = manybody.run_2264_experiments()
    report = manybody.format_report_2264(results)
    (out_dir / "out.txt").write_text(report + "\n", encoding="utf-8")
    (out_dir / "results.json").write_text(
        json.dumps(results, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    manybody.write_summary_svg_2264(results, out_dir / "splittings.svg")
    print(report)


if __name__ == "__main__":
    main()
