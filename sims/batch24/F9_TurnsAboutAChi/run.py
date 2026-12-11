#!/usr/bin/env python3
"""F9: Order-4 elements in W(E7) = Stab(theta) and Batch14 W7_8^3 (Machine side, E8 only)."""
import json
import random
import sys
from collections import Counter
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "F6_QuaternionTurnsOfE8"))
import run as F6  # noqa: E402

C = np.array(F6.C_E8, dtype=np.int64)
ROOTS = np.array(F6.gen_roots(), dtype=np.int64)
NR = len(ROOTS)
IDX = {tuple(r.tolist()): i for i, r in enumerate(ROOTS)}
I8 = np.eye(8, dtype=np.int64)
refl_col = lambda r: I8 - np.outer(r, C @ r)
THETA = np.array([2, 3, 4, 6, 5, 4, 3, 2], dtype=np.int64)
S_TH = refl_col(THETA)
S0 = [refl_col(I8[k]) for k in range(8)]  # 0-based: S0[0]..S0[7]
# W from L2: STD = [4, 2, 3, 5, 1, 6, 7, 8, 0] in 1-based -> 0-based [3, 1, 2, 4, 0, 5, 6, 7, theta]
W = I8.copy()
for k in [4, 2, 3, 5, 1, 6, 7, 8, 0]:
    W = (S_TH if k == 0 else S0[k - 1]) @ W

dayVec = np.array([3, 6, 8, 15, 10, 6, 3, 1], dtype=np.int64)

# theta7 = highest root of E7 (nodes 0..6)
THETA7 = np.array([2, 2, 3, 4, 3, 2, 1, 0], dtype=np.int64)
assert int(THETA7 @ C @ THETA7) == 2
for i in range(7):
    assert int(I8[i] @ C @ THETA) == 0
assert int(I8[7] @ C @ THETA) == 1
assert int(THETA7 @ C @ THETA) == 0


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


def char_sig(M):
    tr = int(np.trace(M))
    evals = np.linalg.eigvals(M.astype(float))
    m_1 = int(np.sum(np.abs(evals - 1.0) < 1e-6))
    m_neg1 = int(np.sum(np.abs(evals + 1.0) < 1e-6))
    m_i = int(np.sum(np.abs(evals - 1j) < 1e-6))
    # Cycle type on 240 roots
    perm = [IDX[tuple((M @ r).tolist())] for r in ROOTS]
    seen = [False] * NR
    cyc = []
    for i in range(NR):
        if not seen[i]:
            L = 0
            c = i
            while not seen[c]:
                seen[c] = True
                c = perm[c]
                L += 1
            cyc.append(L)
    return (tr, m_1, m_neg1, m_i, tuple(sorted(Counter(cyc).items())))


def analyze_g(name, g):
    assert mord(g) == 4
    fixes_theta = bool(np.array_equal(g @ THETA, THETA))
    assert fixes_theta
    gi = inv_int(g)
    # Four vectors b, g b, g^2 b, g^3 b
    bs = [I8 @ dayVec, g @ dayVec, (g @ g) @ dayVec, (g @ g @ g) @ dayVec]
    G = [[int(u @ C @ v) for v in bs] for u in bs]
    lengths = [G[i][i] for i in range(4)]

    # Decompose b = c * theta + b_perp, where c = <b, theta> / <theta, theta> = <b, theta>/2 = 1/2
    b_dot_th = int(dayVec @ C @ THETA)  # = 1
    # Check 2 * b_perp = 2 * b - theta (integer!)
    two_b_perp = 2 * dayVec - b_dot_th * THETA
    assert int(two_b_perp @ C @ THETA) == 0
    g2_on_b_perp_is_neg = bool(np.array_equal((g @ g) @ two_b_perp, -two_b_perp))

    # Towers g^k W g^-k
    towers_ord30 = []
    for k in range(4):
        gk = np.linalg.matrix_power(g, k)
        gki = np.linalg.matrix_power(gi, k)
        Wk = gk @ W @ gki
        towers_ord30.append(mord(Wk) == 30)

    # Four day sums for every root alpha:
    # Note daySum_{W_k}(alpha) = sum_{t=1}^{30} <W_k^t alpha, theta> = <alpha, dayVec_{W_k}> = <alpha, g^k dayVec>
    # Wait: check BOTH <alpha, g^k dayVec> and <g^-k alpha, dayVec> (equal since g preserves C!)
    Q = np.column_stack([ROOTS @ C @ bk for bk in bs])  # (240, 4)
    rank_Q = int(np.linalg.matrix_rank(Q.astype(float)))
    distinct_Q = len({tuple(row.tolist()) for row in Q})

    # Check if Q satisfies q0 + q2 == q1 + q3 (the square pattern (A+a, A+b, A-a, A-b)):
    is_square_pattern = bool(np.all(Q[:, 0] + Q[:, 2] == Q[:, 1] + Q[:, 3]))
    # Note q0 + q2 == q1 + q3 iff (b + g^2 b - g b - g^3 b) == 0!
    sum_alt_zero = bool(np.array_equal(bs[0] + bs[2], bs[1] + bs[3]))
    # Check if q = (A+a, A+b, A-a, A-b) with A = <alpha, theta>/2 * <b, theta> (constant along theta):
    is_g2_neg_on_bperp = g2_on_b_perp_is_neg

    return {
        "name": name,
        "sig": {
            "trace": char_sig(g)[0],
            "mult_1": char_sig(g)[1],
            "mult_neg1": char_sig(g)[2],
            "mult_i": char_sig(g)[3],
            "cycles": [list(x) for x in char_sig(g)[4]],
        },
        "fixes_theta": fixes_theta,
        "Gram_b_gb_g2b_g3b": G,
        "lengths": lengths,
        "b_dot_theta": b_dot_th,
        "g2_eq_neg1_on_b_perp": is_g2_neg_on_bperp,
        "g2_b_eq_theta_minus_b": bool(np.array_equal(bs[2], THETA - dayVec)),
        "towers_order_30": towers_ord30,
        "rank_over_240": rank_Q,
        "distinct_4tuples_over_240": distinct_Q,
        "is_square_pattern_q0_q2_eq_q1_q3": is_square_pattern,
        "b_plus_g2b_eq_gb_plus_g3b": sum_alt_zero,
        "sample_q_theta": Q[IDX[tuple(THETA.tolist())]].tolist(),
        "sample_q_e0": Q[IDX[tuple(I8[0].tolist())]].tolist(),
    }


def main():
    # 1. Batch14 W7_8 = reflVec(theta7) * s6 * s5 * s0 * s4 * s2 * s1 * s3
    W7_8 = refl_col(THETA7) @ S0[6] @ S0[5] @ S0[0] @ S0[4] @ S0[2] @ S0[1] @ S0[3]
    assert mord(W7_8) == 12
    g_W7_8_3 = np.linalg.matrix_power(W7_8, 3)

    # 2. Sample W(E7) heavily to find all order-4 classes (compare with Carter/Frame types)
    # Plus check W(E7) elements explicitly generated by products of orthogonal reflections (up to 4 reflections)
    # Wait: every involution / order-4 element in Weyl group of E7 comes from signed Carter graphs on E7,
    # or can be sampled with random words of varying lengths + conjugations!
    rng = random.Random(2409)
    e7_gens = S0[:7]
    classes = {}

    def record(M):
        if mord(M) == 4:
            sig = char_sig(M)
            if sig not in classes:
                classes[sig] = M

    # Deterministic small products + W7_8^3 + standard E7 Coxeter power? (Coxeter number of E7 is 18 -> no order 4 power!)
    record(g_W7_8_3)
    # Products of length 2..7 of simple reflections and root reflections of E7
    # First find the 126 roots of E7 (last coord == 0)
    e7_roots = [r for r in ROOTS if r[7] == 0]
    assert len(e7_roots) == 126
    e7_refls = [refl_col(r) for r in e7_roots]

    # Sample products of E7 simple reflections and root reflections
    for length in (2, 3, 4, 5, 6, 7, 10, 15, 25, 50):
        for _ in range(1500):
            M = I8.copy()
            src = e7_gens if length >= 10 else e7_refls
            for _ in range(length):
                M = src[rng.randrange(len(src))] @ M
            record(M)

    # Also test pairs of non-orthogonal roots in A2/A3/B2? In simply-laced E7:
    # A3 simple Coxeter product s_a s_b s_c has order 4!
    # Check standard A3 = <s0, s2, s3> -> (s0 s2 s3) has order 4!
    record(S0[0] @ S0[2] @ S0[3])

    analyzed_classes = []
    for idx_c, sig in enumerate(sorted(classes.keys())):
        info = analyze_g(f"E7_class_{idx_c}", classes[sig])
        info["is_W7_8_3_class"] = (sig == char_sig(g_W7_8_3))
        analyzed_classes.append(info)

    w78_info = analyze_g("W7_8^3", g_W7_8_3)

    res = {
        "W7_8_order": mord(W7_8),
        "W7_8_cubed": w78_info,
        "num_order4_classes_found": len(analyzed_classes),
        "classes": analyzed_classes,
    }
    with open(HERE / "results.json", "w") as f:
        json.dump(res, f, indent=2)
    with open(HERE / "out.txt", "w") as f:
        f.write(f"W7_8 order: {res['W7_8_order']}\n")
        f.write(f"W7_8^3 analysis:\n")
        for k, v in w78_info.items():
            f.write(f"  {k}: {v}\n")
        f.write(f"\nE7 order-4 classes found ({len(analyzed_classes)}):\n")
        for c in analyzed_classes:
            f.write(
                f"  {c['name']}: trace={c['sig']['trace']}, mult(1,-1,i)=({c['sig']['mult_1']},{c['sig']['mult_neg1']},{c['sig']['mult_i']}), "
                f"g2_neg_bperp={c['g2_eq_neg1_on_b_perp']}, sq_pat={c['is_square_pattern_q0_q2_eq_q1_q3']}, "
                f"rank={c['rank_over_240']}, distinct={c['distinct_4tuples_over_240']}, is_W7_8^3={c['is_W7_8_3_class']}\n"
                f"    Gram={c['Gram_b_gb_g2b_g3b']}\n"
            )
    print("F9 ok:", len(analyzed_classes), "classes; W7_8^3 mult_i:", w78_info["sig"]["mult_i"], "g2_neg_bperp:", w78_info["g2_eq_neg1_on_b_perp"])


if __name__ == "__main__":
    main()
