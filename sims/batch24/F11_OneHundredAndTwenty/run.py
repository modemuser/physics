#!/usr/bin/env python3
"""F11: 4 x 30 = 120 vs affine squared marks 120 and mark-weighted count X (Machine side)."""
import importlib.util
import json
from collections import Counter
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
spec_f6 = importlib.util.spec_from_file_location("F6_mod", HERE.parent / "F6_QuaternionTurnsOfE8" / "run.py")
F6 = importlib.util.module_from_spec(spec_f6)
spec_f6.loader.exec_module(F6)

C = np.array(F6.C_E8, dtype=np.int64)
ROOTS = np.array(F6.gen_roots(), dtype=np.int64)
I8 = np.eye(8, dtype=np.int64)
refl_col = lambda r: I8 - np.outer(r, C @ r)
THETA = np.array([2, 3, 4, 6, 5, 4, 3, 2], dtype=np.int64)
THETA7 = np.array([2, 2, 3, 4, 3, 2, 1, 0], dtype=np.int64)
S0 = [refl_col(I8[k]) for k in range(8)]
dayVec = np.array([3, 6, 8, 15, 10, 6, 3, 1], dtype=np.int64)


def gram4(bs):
    return [[int(u @ C @ v) for v in bs] for u in bs]


def main():
    # Marks from HalfSteps.lean: Wt(w) = 2w0 + 3w1 + 4w2 + 6w3 + 5w4 + 4w5 + 3w6 + 2w7, closing mark 1
    e8_marks = np.array([2, 3, 4, 6, 5, 4, 3, 2], dtype=np.int64)
    affine_marks = [1, 2, 3, 4, 6, 5, 4, 3, 2]
    assert sum(m * m for m in affine_marks) == 120

    wt_vals = [int(r @ e8_marks) for r in ROOTS]
    assert min(wt_vals) == -119 and max(wt_vals) == 119

    # 1. Latch fixed vectors & Gram
    H_latch = [I8, S0[0], S0[0] @ S0[1], S0[1]]
    b_latch = [h @ dayVec for h in H_latch]
    G_latch = gram4(b_latch)

    # 2. F9 W7_8^3 fixed vectors & Gram
    W7_8 = refl_col(THETA7) @ S0[6] @ S0[5] @ S0[0] @ S0[4] @ S0[2] @ S0[1] @ S0[3]
    g_f9 = np.linalg.matrix_power(W7_8, 3)
    b_f9 = [np.linalg.matrix_power(g_f9, j) @ dayVec for j in range(4)]
    G_f9 = gram4(b_f9)

    # 3. Four-day frame sums (Delta n = sum_j f_j, Delta X = 120 * Delta n)
    # Latch: (F, F - p c1, F - p c1 - q c2, F - q c2), sum = 4F - 2 p c1 - 2 q c2 = 2 * twoA (always even!)
    latch_sums = [sum(int(r @ C @ bk) for bk in b_latch) for r in ROOTS]
    f9_sums_g0 = [sum(int(r @ C @ bk) for bk in b_f9) for r in ROOTS]
    # Note for per-chi F9 feeding chi itself to (g^j W g^-j) with fixed theta:
    # sum_j q_j = f(chi) * sum_j <g^j dayVec, theta>; for h=1 on theta -> 4.
    f9_theta_sum = sum(int(bk @ C @ THETA) for bk in b_f9)

    # Also compare sum of squared marks (60 + 60 = 120) vs sum of squared lengths (4 * 30 = 120)
    # Wait: what is the pairing <dayVec, dayVec> = 30 vs ||b_latch[0]+...+b_latch[3]||^2?
    sum_vec = sum(b_latch)
    sum_vec_sq = int(sum_vec @ C @ sum_vec)
    # Check sum_vec_f9 too
    sum_vec_f9 = sum(b_f9)
    sum_vec_f9_sq = int(sum_vec_f9 @ C @ sum_vec_f9)

    res = {
        "affine_marks": affine_marks,
        "sum_sq_affine_marks": 120,
        "Wt_min_max_on_240": [min(wt_vals), max(wt_vals)],
        "Latch_Gram": G_latch,
        "Latch_trace": int(np.trace(G_latch)),
        "Latch_sum_b_norm_sq": sum_vec_sq,
        "F9_W7_8_3_Gram": G_f9,
        "F9_W7_8_3_trace": int(np.trace(G_f9)),
        "F9_sum_b_norm_sq": sum_vec_f9_sq,
        "Latch_4day_sum_hist": dict(sorted(Counter(latch_sums).items())),
        "Latch_4day_sum_all_even": all(s % 2 == 0 for s in latch_sums),
        "Latch_Delta_X_div_120_equals_1_count": sum(1 for s in latch_sums if s == 1),
        "F9_fixed_g0_4day_sum_hist": dict(sorted(Counter(f9_sums_g0).items())),
        "F9_theta_4day_sum_for_chi_eq_theta": f9_theta_sum,
    }
    with open(HERE / "results.json", "w") as f:
        json.dump(res, f, indent=2)
    with open(HERE / "out.txt", "w") as f:
        for k, v in res.items():
            f.write(f"{k}: {v}\n")
    print("F11 ok:", res)


if __name__ == "__main__":
    main()
