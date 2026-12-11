#!/usr/bin/env python3
"""F7: W does not single out (I, J, K); conjugacy class 362,880 and 16 histograms (Machine side)."""
import json
import sys
from collections import Counter
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "F6_QuaternionTurnsOfE8"))
import run as F6  # noqa: E402

C = np.array(F6.C_E8, dtype=np.int64)
S = [np.array(F6.s_mat(i), dtype=np.int64) for i in range(8)]
# Outward Coxeter element W from TickIsThreeClocks / L1:
# Let's check order from L1: W = s0 s1 s2 s3 s4 s5 s6 s7 vs TickIsThreeClocks order!
# In TickIsThreeClocks, dayVec = [3, 6, 8, 15, 10, 6, 3, 1]. Let's match exact W such that W dayVec == dayVec.
# Standard outward product in TickIsThreeClocks: prod_i s_i or specific order; check both.
def find_W():
    # Outward 9-reflection product from L2 / TickIsThreeClocks: STD = [4, 2, 3, 5, 1, 6, 7, 8, 0]
    dayVec = np.array([3, 6, 8, 15, 10, 6, 3, 1], dtype=np.int64)
    theta = np.array([2, 3, 4, 6, 5, 4, 3, 2], dtype=np.int64)
    I8 = np.eye(8, dtype=np.int64)
    refl_col = lambda r: I8 - np.outer(r, C @ r)
    S_th = refl_col(theta)
    S1 = [None] + [refl_col(I8[k]) for k in range(8)]
    order = [4, 2, 3, 5, 1, 6, 7, 8, 0]
    W = I8.copy()
    for k in order:
        W = (S_th if k == 0 else S1[k]) @ W
    assert np.array_equal(W @ dayVec, dayVec)
    return W, order


def main():
    W, w_order = find_W()
    Wi = np.round(np.linalg.inv(W.astype(float))).astype(np.int64)
    assert np.array_equal(W @ Wi, np.eye(8, dtype=np.int64))
    I_m = np.array(F6.I_m, dtype=np.int64) if hasattr(F6, "I_m") else None

    # Load F6 matrices from results.json
    f6_data = json.loads((HERE.parent / "F6_QuaternionTurnsOfE8" / "results.json").read_text())
    I_m = np.array(f6_data["I"], dtype=np.int64)
    J_m = np.array(f6_data["J"], dtype=np.int64)
    K_m = np.array(f6_data["K"], dtype=np.int64)
    dayVec = np.array([3, 6, 8, 15, 10, 6, 3, 1], dtype=np.int64)

    # 1. Single triple checks vs W
    commutes = {
        nm: bool(np.array_equal(W @ M, M @ W))
        for nm, M in (("I", I_m), ("J", J_m), ("K", K_m))
    }
    pm_set = [I_m, -I_m, J_m, -J_m, K_m, -K_m]
    permutes = {
        nm: any(np.array_equal(W @ M @ Wi, T) for T in pm_set)
        for nm, M in (("I", I_m), ("J", J_m), ("K", K_m))
    }
    V4 = np.stack([dayVec, I_m @ dayVec, J_m @ dayVec, K_m @ dayVec], axis=0)
    WV4 = np.stack([W @ v for v in V4], axis=0)
    span_rank_before = int(np.linalg.matrix_rank(V4.astype(float)))
    span_rank_after = int(np.linalg.matrix_rank(np.vstack([V4, WV4]).astype(float)))
    maps_V4_to_itself = (span_rank_after == 4)

    # 2. BFS over W(E8) conjugacy class of ordered pairs (I, J)
    Ii = I_m.astype(np.int8)
    Ji = J_m.astype(np.int8)
    Si = [g.astype(np.int8) for g in S]
    seen = {Ii.tobytes() + Ji.tobytes()}
    pairs = [(Ii, Ji)]
    frontier = [0]
    while frontier:
        nf = []
        for idx in frontier:
            a, b = pairs[idx]
            for g in Si:
                a2 = g @ a @ g
                b2 = g @ b @ g
                key = a2.tobytes() + b2.tobytes()
                if key not in seen:
                    seen.add(key)
                    pairs.append((a2, b2))
                    nf.append(len(pairs) - 1)
        frontier = nf
    del seen
    NP = len(pairs)
    assert NP == 362880, f"Expected 362880, got {NP}"

    roots = np.array(F6.gen_roots(), dtype=np.int64)  # (240, 8)
    CR = C @ roots.T  # (8, 240)
    IA = np.array([p[0] for p in pairs], dtype=np.int64)
    JA = np.array([p[1] for p in pairs], dtype=np.int64)

    hist_sum_e2 = Counter()
    hist_quad = Counter()
    w_maps_span_count = 0
    w_fixes_basis_count = 0
    w_commutes_triple_count = 0
    w_permutes_triple_count = 0

    CH = 20000
    for s in range(0, NP, CH):
        Ia = IA[s:s + CH]
        Ja = JA[s:s + CH]
        Ka = np.einsum("nij,njk->nik", Ia, Ja)
        Ib = Ia @ dayVec
        Jb = Ja @ dayVec
        Kb = Ka @ dayVec
        # q_0 = <chi, b>, q_1 = -<chi, I b>, q_2 = -<chi, J b>, q_3 = -<chi, K b>
        q0 = np.broadcast_to(dayVec @ CR, (len(Ib), 240))
        q1 = -(Ib @ CR)
        q2 = -(Jb @ CR)
        q3 = -(Kb @ CR)
        q = np.stack([q0, q1, q2, q3], axis=2)  # (n, 240, 4)
        S1 = q.sum(axis=2)
        E2 = (S1 * S1 - (q * q).sum(axis=2)) // 2
        key = np.sort(S1 * 100000 + E2, axis=1)
        hbytes = np.ascontiguousarray(key).view(np.dtype((np.void, key.dtype.itemsize * 240))).ravel()
        for hb in hbytes:
            hist_sum_e2[bytes(hb)] += 1

        # Also check W action on V4 across all 362880 triples
        WIb = Ib @ W.T
        WJb = Jb @ W.T
        WKb = Kb @ W.T
        w_fixes_basis_count += int(np.sum(np.all(WIb == Ib, axis=1) & np.all(WJb == Jb, axis=1) & np.all(WKb == Kb, axis=1)))
        # Exact rank check: only run SVD on candidates? Vectorize: project out b, Ib, Jb, Kb!
        # Since C-Gram of (b, Ib, Jb, Kb) is always 30 * I_4 (isometries of C!),
        # W v lies in span(b, Ib, Jb, Kb) iff ||W v||_C^2 == sum_k (<W v, u_k>_C)^2 / 30!
        # Wait: <u_j, u_k>_C = 30 delta_{jk}, and <W Ib, W Ib>_C = 30!
        # So W Ib in span(V) iff (sum_k <W Ib, u_k>_C^2 == 900)! Exact integer arithmetic!
        bC = dayVec @ C
        IbC = Ib @ C
        JbC = Jb @ C
        KbC = Kb @ C
        for vecW in (WIb, WJb, WKb):
            p0 = vecW @ bC
            p1 = np.sum(vecW * IbC, axis=1)
            p2 = np.sum(vecW * JbC, axis=1)
            p3 = np.sum(vecW * KbC, axis=1)
            if vecW is WIb:
                in_span = (p0 * p0 + p1 * p1 + p2 * p2 + p3 * p3 == 900)
            else:
                in_span &= (p0 * p0 + p1 * p1 + p2 * p2 + p3 * p3 == 900)
        w_maps_span_count += int(np.sum(in_span))

        comm_ok = (
            np.all((W @ Ia.transpose(1, 0, 2)).transpose(1, 0, 2) == np.einsum("nij,jk->nik", Ia, W), axis=(1, 2))
            if False else None
        )
        # Simpler batched matrix check for commutes:
        WIa = np.einsum("ij,njk->nik", W, Ia)
        IaW = np.einsum("nij,jk->nik", Ia, W)
        WJa = np.einsum("ij,njk->nik", W, Ja)
        JaW = np.einsum("nij,jk->nik", Ja, W)
        w_commutes_triple_count += int(np.sum(np.all(WIa == IaW, axis=(1, 2)) & np.all(WJa == JaW, axis=(1, 2))))

    res = {
        "W_order_nodes": w_order,
        "F6_commutes_W": commutes,
        "F6_permutes_W": permutes,
        "F6_V4_rank": span_rank_before,
        "F6_V4_plus_WV4_rank": span_rank_after,
        "F6_W_maps_V4_to_itself": maps_V4_to_itself,
        "class_size": NP,
        "distinct_sum_e2_histograms": len(hist_sum_e2),
        "histogram_counts": sorted(hist_sum_e2.values(), reverse=True),
        "class_w_maps_span_count": w_maps_span_count,
        "class_w_fixes_basis_count": w_fixes_basis_count,
        "class_w_commutes_count": w_commutes_triple_count,
    }
    with open(HERE / "results.json", "w") as f:
        json.dump(res, f, indent=2)
    with open(HERE / "out.txt", "w") as f:
        for k, v in res.items():
            f.write(f"{k}: {v}\n")
    print("F7 ok:", NP, "triples,", len(hist_sum_e2), "histograms, w_maps_span:", w_maps_span_count, "w_commutes:", w_commutes_triple_count)


if __name__ == "__main__":
    main()
