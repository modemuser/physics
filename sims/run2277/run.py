"""Run 2277: exploratory meeting-rate candidates for alpha."""
from __future__ import annotations

import json
from pathlib import Path

from physics import alpha_rate


def main() -> None:
    res = alpha_rate.run_alpha_candidates()
    lines = [
        "=== RUN 2277: ALPHA AS A MEETING RATE (ONE EXPLORATORY ROUND) ===",
        f"lambda_12 = {res['lambda_12']:.10f}",
        f"guide (not fitted): alpha_em = {res['alpha_guide']:.10f} (1/alpha = {res['alpha_guide_inv']:.6f})",
        "",
    ]
    for key in ("left_electron_eL", "right_electron_neg_chi"):
        grp = res[key]
        s = grp["sample"]
        lines.append(f"[{grp['group']}] ({grp['root_count']} roots)")
        lines.append(f"  all equal? C1={grp['all_equal_C1']} {grp['C1_distinct']}, C2={grp['all_equal_C2']} {grp['C2_distinct']}, C3={grp['all_equal_C3']}")
        lines.append(f"  sample counts: +chi={s['cnt_pos_chi']}, -chi={s['cnt_neg_chi']}, +u2={s['cnt_pos_u2']}, -u2={s['cnt_neg_u2']}")
        lines.append(
            f"  C1 = {s['C1_exact']} = {s['C1_float']:.8f} (1/C1 = {s['C1_inv']:.4f}, C1/guide = {s['C1_over_guide']:.3f})"
            if s["C1_inv"] is not None
            else f"  C1 = {s['C1_exact']} = 0 (C1/guide = 0)"
        )
        lines.append(
            f"  C2 = {s['C2_exact']} = {s['C2_float']:.8f} (1/C2 = {s['C2_inv']:.4f}, C2/guide = {s['C2_over_guide']:.3f})"
            if s["C2_inv"] is not None
            else f"  C2 = {s['C2_exact']} = 0 (C2/guide = 0)"
        )
        lines.append(
            f"  C3 = lambda_12^-{s['k_miss_chi0']} = {s['C3_float']:.8f} (1/C3 = {s['C3_inv']:.4f}, C3/guide = {s['C3_over_guide']:.3f}; k_meet={s['k_meet_chi0']}, pair0={s['k_meet_pair0']})"
        )
        lines.append("")

    report = "\n".join(lines)
    out_dir = Path("sims/run2277")
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "out.txt").write_text(report, encoding="utf-8")
    (out_dir / "results.json").write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
    print(report, end="")


if __name__ == "__main__":
    main()
