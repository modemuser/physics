#!/usr/bin/env python3
"""F10: Comparison of Latch frame vs F9 conjugated E7 turns and choice counts (Machine side)."""
import importlib.util
import itertools
import json
import random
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
I8 = np.eye(8, dtype=np.int64)
refl_col = lambda r: I8 - np.outer(r, C @ r)
THETA = np.array([2, 3, 4, 6, 5, 4, 3, 2], dtype=np.int64)
THETA7 = np.array([2, 2, 3, 4, 3, 2, 1, 0], dtype=np.int64)
S_TH = refl_col(THETA)
S0 = [refl_col(I8[k]) for k in range(8)]
W = I8.copy()
for k in [4, 2, 3, 5, 1, 6, 7, 8, 0]:
    W = (S_TH if k == 0 else S0[k - 1]) @ W
dayVec = np.array([3, 6, 8, 15, 10, 6, 3, 1], dtype=np.int64)


def mord(M, cap=40):
    X = M.copy()
    for n in range(1, cap + 1):
        if np.array_equal(X, I8):
            return n
        X = M @ X
    return None


def inv_int(M):
    inv = np.rint(np.linalg.inv(M.astype(float))).astype(np.int64)
    assert np.array_equal(M @ inv, I8)
    return inv


def main():
    # 1. Count edges on E7 + theta7 and check acyclic orientations (128)
    # Nodes 0..6 plus node 7 = theta7
    e7_nodes = [I8[i] for i in range(7)] + [THETA7]
    e7_refls = [refl_col(v) for v in e7_nodes]
    edges_78 = []
    for i in range(8):
        for j in range(i + 1, 8):
            ip = int(e7_nodes[i] @ C @ e7_nodes[j])
            if ip != 0:
                edges_78.append((i, j, ip))
    assert len(edges_78) == 7  # tree -> 2^7 = 128 acyclic orientations

    # Generate all 128 acyclic orientations of this tree (topological sort induced by direction on each edge)
    distinct_w78 = set()
    distinct_w78_3 = set()
    w78_orders = Counter()
    for bits in itertools.product((0, 1), repeat=7):
        # Build DAG: edge (u,v): bit=0 means u->v, bit=1 means v->u
        adj = {i: [] for i in range(8)}
        indeg = {i: 0 for i in range(8)}
        for (u, v, _), b in zip(edges_78, bits):
            if b == 0:
                adj[u].append(v)
                indeg[v] += 1
            else:
                adj[v].append(u)
                indeg[u] += 1
        # Topological sort (Kahn's): any linear extension of a DAG gives the SAME Coxeter element (commuting independent nodes)!
        order = []
        avail = [i for i in range(8) if indeg[i] == 0]
        while avail:
            x = avail.pop(0)
            order.append(x)
            for y in adj[x]:
                indeg[y] -= 1
                if indeg[y] == 0:
                    avail.append(y)
        assert len(order) == 8
        M = I8.copy()
        for k in order:
            M = e7_refls[k] @ M
        ord_M = mord(M)
        w78_orders[ord_M] += 1
        M3 = np.linalg.matrix_power(M, 3)
        distinct_w78.add(M.tobytes())
        distinct_w78_3.add(M3.tobytes())

    # 2. Construct shortest BFS conjugators h_chi in W(E8) with h_chi * THETA == chi
    th_tup = tuple(THETA.tolist())
    h_map = {th_tup: I8.copy()}
    fr = [th_tup]
    while fr:
        nf = []
        for r in fr:
            M_r = h_map[r]
            arr_r = np.array(r, dtype=np.int64)
            for g in S0:
                q = tuple((g @ arr_r).tolist())
                if q not in h_map:
                    h_map[q] = g @ M_r
                    nf.append(q)
        fr = nf
    assert len(h_map) == 240

    # Baseline g0 = W7_8^3
    W7_8 = e7_refls[7] @ S0[6] @ S0[5] @ S0[0] @ S0[4] @ S0[2] @ S0[1] @ S0[3]
    g0 = np.linalg.matrix_power(W7_8, 3)

    # Check exact law: for ANY g fixing chi, daySum_{(g^j W g^-j)}(chi) = f(chi) * <g^j dayVec, theta>
    F_vals = [int(r @ C @ dayVec) for r in ROOTS]
    rng = random.Random(2410)
    e7_gens = S0[:7]
    # Sample 40 random elements k in W(E7) to measure conjugator dependence per chi
    k_samples = [I8.copy()]
    for _ in range(40):
        km = I8.copy()
        for _ in range(30):
            km = e7_gens[rng.randrange(7)] @ km
        k_samples.append(km)

    per_chi_distinct = []
    fixed_h_frames = []
    # Also test feeding all 240 roots to a SINGLE g0-conjugated frame (W_j = g0^j W g0^-j, fixed theta):
    fixed_g0_frames_theta_fixed = [
        tuple(sum(
            int((np.linalg.matrix_power(np.linalg.matrix_power(g0, j) @ W @ np.linalg.matrix_power(inv_int(g0), j), t + 1) @ r) @ C @ THETA)
            for t in range(30)
        ) for j in range(4))
        for r in ROOTS
    ]
    for i, r in enumerate(ROOTS):
        h = h_map[tuple(r.tolist())]
        seen_frames = set()
        for idx_k, k in enumerate(k_samples):
            hk = h @ k
            hki = inv_int(hk)
            g = hk @ g0 @ hki
            assert np.array_equal(g @ r, r)
            # Four day sums on r under W_j = g^j W g^-j (theta fixed):
            # Exact identity: daySum_{W_j}(r) = f(r) * <g^j dayVec, theta>
            bs = [np.linalg.matrix_power(g, j) @ dayVec for j in range(4)]
            q = tuple(F_vals[i] * int(bk @ C @ THETA) for bk in bs)
            # Verify against explicit 30-tick sum on sample roots
            if idx_k == 0 and i % 16 == 0:
                gi = inv_int(g)
                for j in range(4):
                    gj = np.linalg.matrix_power(g, j)
                    gji = np.linalg.matrix_power(gi, j)
                    Wj = gj @ W @ gji
                    cur = r.copy()
                    s30 = 0
                    for _ in range(30):
                        cur = Wj @ cur
                        s30 += int(cur @ C @ THETA)
                    assert s30 == q[j]
            seen_frames.add(q)
            if idx_k == 0:
                fixed_h_frames.append(q)
        per_chi_distinct.append(len(seen_frames))

    # Latch frame comparison from L2
    latch_frames = []
    for r in ROOTS:
        F = int(r @ C @ dayVec)
        p = int(r @ C @ I8[0])
        q = int(r @ C @ I8[1])
        latch_frames.append((F, F - p * (-2), F - p * (-2) - q * (-3), F - q * (-3)))

    res = {
        "E7_plus_theta7_edges": [[u, v, ip] for u, v, ip in edges_78],
        "E7_plus_theta7_acyclic_orientations": 128,
        "W7_8_orders_over_128": dict(w78_orders),
        "distinct_W7_8_over_128": len(distinct_w78),
        "distinct_W7_8_cubed_over_128": len(distinct_w78_3),
        "latch_choices": 0,
        "latch_distinct_frames_240": len(set(latch_frames)),
        "F9_fixed_h_distinct_frames_240": len(set(fixed_h_frames)),
        "F9_fixed_h_rank_240": int(np.linalg.matrix_rank(np.array(fixed_h_frames, dtype=float))),
        "F9_fixed_g0_theta_fixed_distinct_240": len(set(fixed_g0_frames_theta_fixed)),
        "F9_fixed_g0_theta_fixed_rank_240": int(np.linalg.matrix_rank(np.array(fixed_g0_frames_theta_fixed, dtype=float))),
        "F9_f_zero_roots_count": sum(1 for fv in F_vals if fv == 0),
        "F9_per_chi_distinct_over_41_k_hist": dict(sorted(Counter(per_chi_distinct).items())),
    }
    with open(HERE / "results.json", "w") as f:
        json.dump(res, f, indent=2)
    with open(HERE / "out.txt", "w") as f:
        for k, v in res.items():
            f.write(f"{k}: {v}\n")
    print("F10 ok:", res)


if __name__ == "__main__":
    main()
