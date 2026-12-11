#!/usr/bin/env python3
"""F8: Perpendicular square candidates from the tower (Machine side, E8 only)."""
import json
import sys
from collections import Counter, defaultdict
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "F6_QuaternionTurnsOfE8"))
import run as F6  # noqa: E402

C = np.array(F6.C_E8, dtype=np.int64)
ROOTS = np.array(F6.gen_roots(), dtype=np.int64)  # (240, 8)
NR = len(ROOTS)
IDX = {tuple(r.tolist()): i for i, r in enumerate(ROOTS)}
I8 = np.eye(8, dtype=np.int64)
refl_col = lambda r: I8 - np.outer(r, C @ r)
THETA = np.array([2, 3, 4, 6, 5, 4, 3, 2], dtype=np.int64)
S_TH = refl_col(THETA)
S1 = [None] + [refl_col(I8[k]) for k in range(8)]
W = I8.copy()
for k in [4, 2, 3, 5, 1, 6, 7, 8, 0]:
    W = (S_TH if k == 0 else S1[k]) @ W

dayVec = np.array([3, 6, 8, 15, 10, 6, 3, 1], dtype=np.int64)
F_VALS = ROOTS @ C @ dayVec
G_MM = ROOTS @ C @ ROOTS.T  # (240, 240)
W_PERM = [IDX[tuple((W @ r).tolist())] for r in ROOTS]


def main():
    # Verify 126 perp roots (63 squares) per chi
    perp_lists = [np.where(G_MM[i] == 0)[0] for i in range(NR)]
    assert all(len(p) == 126 for p in perp_lists)

    # Candidate 1: nearest root(s) in perp(chi) to perp part u = W chi - (<W chi, chi>/2) chi
    # Note: for beta perp chi, ||beta - u||^2 = 2 + ||u||^2 - 2 <beta, u> = 2 + ||u||^2 - 2 <beta, W chi>.
    # So minimizing distance to u is maximizing <W chi, beta> over beta perp chi!
    cand1_tie_signed = Counter()
    cand1_tie_abs = Counter()
    cand1_max_ip = Counter()
    for i in range(NR):
        wi = W_PERM[i]
        vals = G_MM[wi, perp_lists[i]]
        mx = int(vals.max())
        cand1_max_ip[mx] += 1
        cand1_tie_signed[int(np.sum(vals == mx))] += 1
        avals = np.abs(vals)
        amx = int(avals.max())
        cand1_tie_abs[int(np.sum(avals == amx))] += 1

    # Candidate 2: W-rings and k with <chi, W^k chi> = 0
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

    ring_table = []
    by_len = defaultdict(list)
    any_4k_eq_L = False
    for r_id, ring in enumerate(rings):
        L = len(ring)
        i0 = ring[0]
        perp_ks = [k for k in range(1, L) if int(G_MM[i0, ring[k]]) == 0]
        has_4k = any(4 * k == L for k in perp_ks)
        any_4k_eq_L |= has_4k
        # Also check whether two distinct roots W^k chi and W^m chi in the ring are negations of each other
        neg_i0 = IDX[tuple((-ROOTS[i0]).tolist())]
        is_self_neg = neg_i0 in ring
        by_len[(L, tuple(perp_ks), is_self_neg)].append(r_id)
        ring_table.append({"ring_id": r_id, "length": L, "perp_k": perp_ks, "self_neg": is_self_neg})

    len_summary = []
    for (L, pk, sn), rids in sorted(by_len.items()):
        len_summary.append({
            "length": L,
            "num_rings": len(rids),
            "num_roots": len(rids) * L,
            "perp_k": list(pk),
            "num_perp_k": len(pk),
            "self_neg": sn,
            "four_k_eq_L": any(4 * k == L for k in pk),
        })

    # Candidate 3: from theta: maximize <theta, beta> over beta perp chi
    th_idx = IDX[tuple(THETA.tolist())]
    cand3_signed = Counter()
    cand3_abs = Counter()
    for i in range(NR):
        vals = G_MM[th_idx, perp_lists[i]]
        mx = int(vals.max())
        cand3_signed[int(np.sum(vals == mx))] += 1
        amx = int(np.abs(vals).max())
        cand3_abs[int(np.sum(np.abs(vals) == amx))] += 1

    res = {
        "perp_roots_per_chi": 126,
        "squares_per_chi": 63,
        "cand1_Wchi_perp_signed_ties": dict(sorted(cand1_tie_signed.items())),
        "cand1_Wchi_perp_abs_ties": dict(sorted(cand1_tie_abs.items())),
        "cand1_max_ip_vals": dict(sorted(cand1_max_ip.items())),
        "cand2_ring_summary": len_summary,
        "cand2_any_4k_eq_L": any_4k_eq_L,
        "cand3_theta_signed_ties": dict(sorted(cand3_signed.items())),
        "cand3_theta_abs_ties": dict(sorted(cand3_abs.items())),
    }
    with open(HERE / "results.json", "w") as f:
        json.dump(res, f, indent=2)
    with open(HERE / "out.txt", "w") as f:
        for k, v in res.items():
            f.write(f"{k}: {v}\n")
    print("F8 ok:", res)


if __name__ == "__main__":
    main()
