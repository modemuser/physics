#!/usr/bin/env python3
"""
T6 TheEntropyAndTheStep:
Compute lattice spacing a / l_P, comparison to 2.287 l_P bound (and 1.1435 l_P), and B(M)
for all E8 240-label field counts under Reading A and Reading B using Batch 20 S6 prefactors.
"""
import json
import math
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parent

C0_MAP = {
    "W_wilson_r0.5": 0.19217,
    "W_wilson_r1.0": 0.10229,
    "W_local_r0.0": 0.40117,
}

A_BOUND = 2.287
A_AXIS = 1.1435

FIELD_CONTENT = [
    ("Bench: 1 Dirac (2 Weyl-2comp)", 2),
    ("Bench: 16 Weyl-2comp (1 gen SO(10))", 16),
    ("ReadA: SM fermions 3x15 Weyl (no nu_R)", 45),
    ("ReadA: SM fermions 3x16 Weyl (with nu_R)", 48),
    ("ReadA: SM closed C_1 (128 wires / 2 = 64 pairs)", 64),
    ("ReadA: SM full (48 Weyl + 24 gauge hel + 2 Higgs)", 74),
    ("ReadB: E8 root pairs (120 chi = 240/2)", 120),
    ("ReadB: E8 all 240 roots (240 2-comp)", 240),
    ("ReadB: E8 full 248 adjoint", 248),
]


def main():
    results = []
    lines = [
        "=== T6 THE ENTROPY AND THE STEP (vs bound a <= 2.287 l_P, CRY-582) ===",
        f"Prefactors c_0 per 2-comp Weyl mode (Batch 20 S6): {C0_MAP}",
        "",
        f"{'Species / Reading':48s} | {'N_2c':>4s} | {'a/l_P(r=.5)':>11s} | {'In <=2.287?':>11s} | {'a/l_P(r=1)':>10s} | {'B/M (4/a, r=.5)':>15s}",
        "-" * 115,
    ]
    for label, n2 in FIELD_CONTENT:
        row = {"label": label, "N_2comp": n2, "regulators": {}}
        for rname, c0 in C0_MAP.items():
            a_lp = math.sqrt(4.0 * n2 * c0)
            row["regulators"][rname] = {
                "c0": c0,
                "a_over_lP": a_lp,
                "inside_2_287": a_lp <= A_BOUND,
                "inside_1_1435": a_lp <= A_AXIS,
                "B_over_M_4_over_a": 4.0 / a_lp,
                "S_cells_per_M2_lP": (16.0 * math.pi) / (a_lp ** 2),
            }
        results.append(row)
        r05 = row["regulators"]["W_wilson_r0.5"]
        r10 = row["regulators"]["W_wilson_r1.0"]
        lines.append(
            f"{label:48s} | {n2:4d} | {r05['a_over_lP']:11.4f} | {str(r05['inside_2_287']):>11s} | "
            f"{r10['a_over_lP']:10.4f} | {r05['B_over_M_4_over_a']:15.4f}"
        )

    lines += ["", "Max 2-component modes inside a <= 2.287 l_P:"]
    max_modes = {}
    for rname, c0 in C0_MAP.items():
        nmax = int(math.floor((A_BOUND ** 2) / (4.0 * c0)))
        max_modes[rname] = nmax
        lines.append(f"  {rname:15s}: N_2comp <= {nmax} (Dirac <= {nmax // 2})")

    out = {"a_bound_lP": A_BOUND, "a_axis_lP": A_AXIS, "max_2comp_inside_bound": max_modes, "rows": results}
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))
    txt = "\n".join(lines) + "\n"
    (OUT_DIR / "out.txt").write_text(txt)
    print(txt)


if __name__ == "__main__":
    main()
