#!/usr/bin/env python3
"""Q1: What 'the next chi' is and ring-of-30 frame sequences (Machine side)."""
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
NR = len(ROOTS)
IDX = {tuple(r.tolist()): i for i, r in enumerate(ROOTS)}
ROOT_SET = set(IDX.keys())
I8 = np.eye(8, dtype=np.int64)
refl_col = lambda r: I8 - np.outer(r, C @ r)
THETA = np.array([2, 3, 4, 6, 5, 4, 3, 2], dtype=np.int64)
S0 = [refl_col(I8[k]) for k in range(8)]
W = I8.copy()
for k in [4, 2, 3, 5, 1, 6, 7, 8, 0]:
    W = (refl_col(THETA) if k == 0 else S0[k - 1]) @ W
W_PERM = [IDX[tuple((W @ r).tolist())] for r in ROOTS]
dayVec = np.array([3, 6, 8, 15, 10, 6, 3, 1], dtype=np.int64)
H_LATCH = [I8, S0[0], S0[0] @ S0[1], S0[1]]
B_LATCH = [h @ dayVec for h in H_LATCH]
FRAMES = np.column_stack([ROOTS @ C @ b for b in B_LATCH])  # (240, 4)


def main():
    # Build all 23 W-rings
    seen = set()
    rings = []
    for i in range(NR):
        if i in seen:
            continue
        ring = []
        cur = i
        while cur not in seen:
            seen.add(cur)
            ring.append(cur)
            cur = W_PERM[cur]
        rings.append(ring)
    assert len(rings) == 23

    rings30 = [r for r in rings if len(r) == 30]
    assert len(rings30) == 2

    r30_summaries = []
    for idx_r, ring in enumerate(rings30):
        seq = FRAMES[ring]  # (30, 4)
        diffs = np.roll(seq, -1, axis=0) - seq
        rsum = seq.sum(axis=0)
        f0 = int(seq[0, 0])
        assert np.all(diffs[:, 0] == 0)  # f(W chi) == f(chi) always!
        # Check exact ring sum formula: sum = f(chi) * [30, 26, 17, 21]!
        assert np.array_equal(rsum, np.array([30, 26, 17, 21]) * f0)
        r30_summaries.append({
            "ring_idx": idx_r,
            "start_root": ROOTS[ring[0]].tolist(),
            "f_val": f0,
            "period": 30,
            "ring_sum": rsum.tolist(),
            "first_5_frames": seq[:5].tolist(),
            "first_5_diffs": diffs[:5].tolist(),
        })

    # Also verify exact algebraic ring sum over EVERY ring of length L:
    # (30/L) * sum_{r in ring} FRAMES[r] == f(r) * [30, 26, 17, 21], i.e. sum == (L * f / 30) * [30, 26, 17, 21]
    all_ring_sums_ok = True
    for ring in rings:
        L = len(ring)
        f0 = int(FRAMES[ring[0], 0])
        rsum = FRAMES[ring].sum(axis=0)
        if not np.array_equal(30 * rsum, L * f0 * np.array([30, 26, 17, 21])):
            all_ring_sums_ok = False

    # Candidate (iii): closed triple partners (beta in rl such that -(chi + beta) in rl, equivalently <chi, beta> == -1)
    G_MM = ROOTS @ C @ ROOTS.T
    triple_partner_counts = [int(np.sum(G_MM[i] == -1)) for i in range(NR)]
    assert set(triple_partner_counts) == {56}

    res = {
        "num_rings": len(rings),
        "ring30_count": len(rings30),
        "ring30_summaries": r30_summaries,
        "all_rings_sum_formula_exact": all_ring_sums_ok,
        "stack_level_plus1_frame_change": "zero (same E8 root => identical latchFrame)",
        "closed_triple_partners_per_chi": 56,
        "closed_triple_choices": "56 partners (28 unordered triples) per chi; none singled out by W",
    }
    with open(HERE / "results.json", "w") as f:
        json.dump(res, f, indent=2)
    with open(HERE / "out.txt", "w") as f:
        for k, v in res.items():
            f.write(f"{k}: {v}\n")
    print("Q1 ok:", res["all_rings_sum_formula_exact"], "ring30 sums:", [x["ring_sum"] for x in r30_summaries])


if __name__ == "__main__":
    main()
