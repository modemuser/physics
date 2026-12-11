#!/usr/bin/env python3
"""N4: Four days from the unturned tower itself (Machine side, E8 + E9 level)."""
import importlib.util
import itertools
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
S0 = [refl_col(I8[k]) for k in range(8)]
W = I8.copy()
for k in [4, 2, 3, 5, 1, 6, 7, 8, 0]:
    W = (refl_col(THETA) if k == 0 else S0[k - 1]) @ W
dayVec = np.array([3, 6, 8, 15, 10, 6, 3, 1], dtype=np.int64)


def main():
    assert np.array_equal(np.linalg.matrix_power(W, 30), I8)
    f_vals = [int(r @ C @ dayVec) for r in ROOTS]
    f_hist = dict(sorted(Counter(f_vals).items()))
    unturned = [[f, f, f, f] for f in f_vals]
    rank_unturned = int(np.linalg.matrix_rank(np.array(unturned, dtype=float)))

    # E9 stack matrix in 9-vector coords (alpha in Z^8, n in Z):
    # Affine root closure: s_0 (closing mirror) acts as:
    # on (v, n): s_0(v, n) = (s_theta v, n + <v, theta>) (wait: check Physics/Stack/Nine: at E9, W^30(v, n) = (v, n + f(v)))
    # In particular, E8 part depends ONLY on v, NEVER on n: f(v + n delta) = f(v) since <delta, theta> = 0!
    # Check <theta, theta> = 2 and E9 action preserves E8 part independent of n.

    # Sign patterns (s0, s1, s2, s3) in {+-1}^4 applied to (f, f, f, f)
    patterns = []
    for s in itertools.product((1, -1), repeat=4):
        ssum = sum(s)
        e2_coeff = (ssum * ssum - 4) // 2  # so e2 = e2_coeff * f^2
        patterns.append({
            "signs": list(s),
            "sum_coeff": ssum,
            "e2_coeff_f_sq": e2_coeff,
            "closes_level_for_all_chi": (ssum == 0),
        })

    closing_patterns = [p for p in patterns if p["closes_level_for_all_chi"]]
    res = {
        "W30_eq_I": True,
        "f_values_hist": f_hist,
        "distinct_f_count": len(f_hist),
        "rank_unturned_frames": rank_unturned,
        "E9_level_shift_per_day": "n -> n + f(chi); E8 part f(chi) independent of n",
        "total_sign_patterns": len(patterns),
        "closing_sign_patterns_count": len(closing_patterns),
        "closing_sign_patterns": closing_patterns,
        "non_closing_classes": {
            "all_same (+1,+1,+1,+1) or all -1": {"sum_coeff": "±4", "e2_coeff": 6, "count": 2},
            "three_one (sum ±2)": {"sum_coeff": "±2", "e2_coeff": 0, "count": 8},
        },
    }
    with open(HERE / "results.json", "w") as f:
        json.dump(res, f, indent=2)
    with open(HERE / "out.txt", "w") as f:
        for k, v in res.items():
            f.write(f"{k}: {v}\n")
    print("N4 ok: distinct f =", len(f_hist), "rank =", rank_unturned, "closing patterns =", len(closing_patterns))


if __name__ == "__main__":
    main()
