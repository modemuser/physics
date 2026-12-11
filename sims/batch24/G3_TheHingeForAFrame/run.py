#!/usr/bin/env python3
"""G3: The Hinge For A Frame (Observer side, a reading)."""

import importlib.util
import json
import math
from collections import Counter
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
spec_q1 = importlib.util.spec_from_file_location("Q1_mod", HERE.parent / "Q1_TheNextChi" / "run.py")
Q1 = importlib.util.module_from_spec(spec_q1)
spec_q1.loader.exec_module(Q1)

C = Q1.C
ROOTS = Q1.ROOTS
W = Q1.W
I8 = Q1.I8
FRAMES = Q1.FRAMES
OUT_DIR = HERE

THETA = np.array([2, 3, 4, 6, 5, 4, 3, 2], dtype=np.int64)


def s_mat(idx):
    e = np.zeros(8, dtype=np.int64)
    e[idx] = 1
    return I8 - np.outer(e, C @ e)


def hinge_coords(n_empty, n_bit):
    alpha = n_empty / 30.0
    omega = n_bit / 30.0
    if n_empty <= 0 or n_bit <= 0:
        return None
    u = omega - alpha
    theta_h = math.asin(max(-1.0, min(1.0, u)))
    phi_h = 0.5 * math.log(omega / alpha)
    N_clk = alpha / omega
    return {
        "n_empty": int(n_empty),
        "n_bit": int(n_bit),
        "alpha": alpha,
        "omega": omega,
        "u": u,
        "theta_rad": theta_h,
        "phi": phi_h,
        "N": N_clk,
    }


def main():
    S0 = s_mat(0)
    S1 = s_mat(1)
    # Four latch elements: I, S0, S0 S1, S1
    gs = [I8, S0, S0 @ S1, S1]
    assert np.array_equal(S0 @ S1, S1 @ S0)
    # Four reading roots (all == THETA because S0 THETA = S1 THETA = THETA!)
    thetas = [g @ THETA for g in gs]
    assert all(np.array_equal(th, THETA) for th in thetas)
    # Four conjugated towers W_k = g W g^-1 (since g^2 = I, g^-1 = g)
    Ws = [g @ W @ g for g in gs]
    # Precompute powers W_k^t for t = 1..30
    W_pows = []
    for Wk in Ws:
        pows = []
        P = I8.copy()
        for t in range(1, 31):
            P = Wk @ P
            pows.append(P)
        assert np.array_equal(P, I8)
        W_pows.append(pows)

    records = []
    same_counts_all4 = 0
    different_heights = 0
    boundary_roots = 0
    unique_bit_tuples = Counter()
    pair_counts = Counter()

    for idx, r in enumerate(ROOTS):
        bit_counts = []
        empty_counts = []
        hinges = []
        any_boundary = False
        for k in range(4):
            # tick t=1..30 bit: <W_k^t r, theta_k>
            bits = [int((W_pows[k][t] @ r) @ C @ thetas[k]) for t in range(30)]
            nb = sum(1 for b in bits if b != 0)
            ne = 30 - nb
            bit_counts.append(nb)
            empty_counts.append(ne)
            hc = hinge_coords(ne, nb)
            if hc is None:
                any_boundary = True
            hinges.append(hc)
            pair_counts[(ne, nb)] += 1

        if any_boundary:
            boundary_roots += 1
        if len(set(bit_counts)) == 1:
            same_counts_all4 += 1
        else:
            different_heights += 1

        unique_bit_tuples[tuple(bit_counts)] += 1
        records.append({
            "idx": idx,
            "root": [int(x) for x in r],
            "frame": [int(x) for x in FRAMES[idx]],
            "bit_counts": bit_counts,
            "empty_counts": empty_counts,
            "hinges": hinges,
        })

    # Distinct Hinge table entries (empty, bit) sorted
    distinct_pairs_table = []
    for (ne, nb), cnt in sorted(pair_counts.items()):
        hc = hinge_coords(ne, nb)
        distinct_pairs_table.append({
            "n_empty": int(ne),
            "n_bit": int(nb),
            "occurrences_across_240x4": int(cnt),
            "hinge": hc,
        })

    # Alternative counts in a frame:
    # (1) positive vs negative day sums in a frame (out of 4 days):
    pos_neg_zero_4 = Counter()
    for f in FRAMES:
        np_ = int(np.sum(f > 0))
        nn_ = int(np.sum(f < 0))
        nz_ = int(np.sum(f == 0))
        pos_neg_zero_4[(np_, nn_, nz_)] += 1

    # Also check representative distinct (bit_counts) patterns with full 4-day Hinge values
    rep_patterns = []
    seen_t = set()
    for rec in records:
        bt = tuple(rec["bit_counts"])
        if bt not in seen_t:
            seen_t.add(bt)
            rep_patterns.append({
                "bit_counts": list(bt),
                "empty_counts": rec["empty_counts"],
                "sample_frame": rec["frame"],
                "phi_4": [round(h["phi"], 6) if h else None for h in rec["hinges"]],
                "theta_4": [round(h["theta_rad"], 6) if h else None for h in rec["hinges"]],
                "N_4": [round(h["N"], 6) if h else None for h in rec["hinges"]],
                "count_roots": int(unique_bit_tuples[bt]),
            })

    out = {
        "convention": "alpha = n_empty/30, omega = n_bit/30, u = omega - alpha, phi = (1/2) ln(omega/alpha), theta = arcsin(u), N = alpha/omega (Batch20 ThreeCoordinates.Hinge)",
        "total_roots": len(ROOTS),
        "boundary_roots": boundary_roots,
        "roots_same_bit_count_all4": same_counts_all4,
        "roots_differing_heights_across_4": different_heights,
        "distinct_bit_count_quadruples": len(unique_bit_tuples),
        "distinct_pairs_table": distinct_pairs_table,
        "pos_neg_zero_in_frame_hist": {f"{k[0]}+/{k[1]}-/{k[2]}0": v for k, v in sorted(pos_neg_zero_4.items())},
        "rep_patterns": rep_patterns,
    }
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2) + "\n")

    lines = [
        f"total_roots: {len(ROOTS)}, boundary_roots: {boundary_roots}",
        f"same_counts_all4: {same_counts_all4}, differing_heights_across_4: {different_heights}",
        f"distinct_bit_count_quadruples: {len(unique_bit_tuples)}",
        "",
        "Distinct day share levels (n_empty, n_bit) -> (alpha, omega, theta, phi, N):",
    ]
    for d in distinct_pairs_table:
        h = d["hinge"]
        if h is not None:
            lines.append(
                f"  empty={d['n_empty']:2d}, bit={d['n_bit']:2d} (x{d['occurrences_across_240x4']:3d}): "
                f"alpha={h['alpha']:.4f}, omega={h['omega']:.4f}, theta={h['theta_rad']:+.6f}, phi={h['phi']:+.6f}, N={h['N']:.6f}"
            )
        else:
            lines.append(f"  empty={d['n_empty']:2d}, bit={d['n_bit']:2d} (x{d['occurrences_across_240x4']:3d}): BOUNDARY")
    lines.append("")
    lines.append("Distinct 4-day bit-count patterns (sorted by n_bit quadruple):")
    for rp in sorted(rep_patterns, key=lambda x: x["bit_counts"]):
        lines.append(
            f"  bits={rp['bit_counts']} (x{rp['count_roots']:2d}) sample_F={rp['sample_frame']} -> phi={rp['phi_4']} N={rp['N_4']}"
        )
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    print(f"G3 ok: same4={same_counts_all4}, diff4={different_heights}, boundary={boundary_roots}, levels={len(distinct_pairs_table)}")


if __name__ == "__main__":
    main()
