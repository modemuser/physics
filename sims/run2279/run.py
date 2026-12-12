"""Run 2279: physics.light on the nucleus picture (CRY-1872/1873)."""
from __future__ import annotations

import json
from pathlib import Path

from physics import light_nucleus


def main() -> None:
    res = light_nucleus.run_light_nucleus_audit()
    lines = [
        "=== RUN 2279: LIGHT AND THE NUCLEUS (COUNTS ONLY) ===",
        "",
        "1. Lit vs dark census under physics.light:",
    ]
    for name, info in res["census"].items():
        lines.append(
            f"  {name:16s}: n={info['count']:2d}, lit={info['lit']:2d}, dark={info['dark']:2d}, {info['YT3Q_counts']}"
        )
    lines.append(f"  closed fours (n={res['closed_four_count']}): total charges = {res['closed_four_total_charges']}")
    lines.append("")
    lines.append("2. Closed-four transitions:")
    lines.append(f"  (a) Diagonal light pairs: {res['diagonal_light_pairs']}")
    lines.append(f"  (b) Single light ends: {res['single_light_ends']}")
    lines.append(f"  (c) Glued pairs (movers chi_i - chi_j): {res['glued_pairs_movers']}")
    lines.append("")
    lines.append("3. Energy carrier:")
    lines.append(f"  {res['energy_carrier_note']}")

    report = "\n".join(lines) + "\n"
    out_dir = Path("sims/run2279")
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "out.txt").write_text(report, encoding="utf-8")
    (out_dir / "results.json").write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
    print(report, end="")


if __name__ == "__main__":
    main()
