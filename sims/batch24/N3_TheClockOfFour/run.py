#!/usr/bin/env python3
"""N3: Order-4 elements from E7, E6, D4, and the 4-cycle of copies (Machine side, E8 only)."""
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
I8 = np.eye(8, dtype=np.int64)
refl_col = lambda r: I8 - np.outer(r, C @ r)
THETA = np.array([2, 3, 4, 6, 5, 4, 3, 2], dtype=np.int64)
THETA7 = np.array([2, 2, 3, 4, 3, 2, 1, 0], dtype=np.int64)
THETA6 = np.array([1, 2, 2, 3, 2, 1, 0, 0], dtype=np.int64)
S0 = [refl_col(I8[k]) for k in range(8)]
S_TH = refl_col(THETA)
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


def eval_turn(name, g):
    assert mord(g) == 4
    evals = np.linalg.eigvals(g.astype(float))
    m1 = int(np.sum(np.abs(evals - 1.0) < 1e-6))
    mneg1 = int(np.sum(np.abs(evals + 1.0) < 1e-6))
    mi = int(np.sum(np.abs(evals - 1j) < 1e-6))
    fixed_roots = int(sum(1 for r in ROOTS if np.array_equal(g @ r, r)))
    fixes_theta = bool(np.array_equal(g @ THETA, THETA))
    # g^2 == -1 on fixed_roots^perp? Check if mneg1 == 0!
    g2_neg1_on_perp_of_fixed = (mneg1 == 0)

    bs = [np.linalg.matrix_power(g, j) @ dayVec for j in range(4)]
    G = [[int(u @ C @ v) for v in bs] for u in bs]
    Q = np.column_stack([ROOTS @ C @ bk for bk in bs])
    rank_Q = int(np.linalg.matrix_rank(Q.astype(float)))
    distinct_Q = len({tuple(row.tolist()) for row in Q})
    sq_pat = bool(np.all(Q[:, 0] + Q[:, 2] == Q[:, 1] + Q[:, 3]))
    # Check turns_about_fixed_chi: does g fix a root chi and rotate everything perpendicular to chi (i.e. mult(1)=1)?
    fixes_exactly_1_line = (m1 == 1)
    return {
        "name": name,
        "mult_1_neg1_i": [m1, mneg1, mi],
        "fixed_roots_count": fixed_roots,
        "fixes_theta": fixes_theta,
        "g2_neg1_on_fixed_perp": g2_neg1_on_perp_of_fixed,
        "fixes_exactly_1_line": fixes_exactly_1_line,
        "Gram_b": G,
        "rank_240": rank_Q,
        "distinct_240": distinct_Q,
        "is_square_q0q2_eq_q1q3": sq_pat,
    }


def main():
    # 1. E7: W7_8^3
    W7_8 = refl_col(THETA7) @ S0[6] @ S0[5] @ S0[0] @ S0[4] @ S0[2] @ S0[1] @ S0[3]
    assert mord(W7_8) == 12
    g_e7 = np.linalg.matrix_power(W7_8, 3)

    # 2. E6: W6_8 (order 6) vs c6^3 (order 4)
    W6_8 = refl_col(THETA6) @ S0[5] @ S0[0] @ S0[4] @ S0[2] @ S0[1] @ S0[3]
    assert mord(W6_8) == 6
    c6 = S0[0] @ S0[1] @ S0[2] @ S0[3] @ S0[4] @ S0[5]
    assert mord(c6) == 12
    g_e6 = np.linalg.matrix_power(c6, 3)

    # 3. D4 = <S0[1], S0[2], S0[3], S0[4]> (192 elements); triality permutes 0-based nodes (1 -> 2 -> 4 -> 1)
    # Check edges of D4: node 3 connects to 1, 2, 4!
    assert C[3, 1] == -1 and C[3, 2] == -1 and C[3, 4] == -1
    d4_gens = [S0[1], S0[2], S0[3], S0[4]]
    d4_elts = [I8.copy()]
    d4_seen = {I8.tobytes()}
    idx = 0
    while idx < len(d4_elts):
        M = d4_elts[idx]
        idx += 1
        for g in d4_gens:
            N = g @ M
            k = N.tobytes()
            if k not in d4_seen:
                d4_seen.add(k)
                d4_elts.append(N)
    assert len(d4_elts) == 192

    # Triality permutation matrix on E8? Wait: on simple roots {1, 2, 4}, rho maps s1 -> s2 -> s4 -> s1 and fixes s3.
    # An element g in W(D4) is triality-invariant (commutes with the outer automorphism rho of D4) iff replacing s1->s2->s4->s1 preserves g!
    # We can check triality-invariant conjugacy classes in W(D4) or elements whose action commutes with permutation of (1,2,4) on span(D4)!
    # Construct permutation rho_basis on span(D4): let R_rho be linear map sending e1->e2, e2->e4, e4->e1, e3->e3, others fixed.
    # Actually on D4 simple roots: rho(S0[1])=S0[2], rho(S0[2])=S0[4], rho(S0[4])=S0[1], rho(S0[3])=S0[3].
    # Check which order-4 elements of W(D4) exist, and which lie in the triality-fixed subgroup (or have m_neg1=0: D4(a1)!).
    d4_ord4 = [M for M in d4_elts if mord(M) == 4]
    d4_by_sig = {}
    for M in d4_ord4:
        ev = np.linalg.eigvals(M.astype(float))
        sig = (int(round(np.sum(np.abs(ev - 1) < 1e-6))), int(round(np.sum(np.abs(ev + 1) < 1e-6))), int(round(np.sum(np.abs(ev - 1j) < 1e-6))))
        d4_by_sig.setdefault(sig, []).append(M)
    # D4(a1) is the unique class with (m1=4, m_neg1=0, mi=2)! Wait: check explicit D4(a1) = s1 s2 s4 s_{a1+a2+2a3+a4}? Or check!
    # Also check A3 inside D4: (S0[1] @ S0[3] @ S0[2]) has (5, 1, 1)!
    # Also check how many in each D4 class commute with rho_D4 on D4:
    # For vector in span(e1,e2,e3,e4), rho_D4 sends indices 1->2->4->1, 3->3.
    P_rho = np.eye(8, dtype=np.int64)
    P_rho[[1, 2, 4]] = P_rho[[2, 4, 1]]  # e1 -> e2? wait P_rho @ e1 = column 1
    P_rho = np.eye(8, dtype=np.int64)
    P_rho[:, 1] = I8[:, 2]
    P_rho[:, 2] = I8[:, 4]
    P_rho[:, 4] = I8[:, 1]
    triality_inv_ord4 = [M for M in d4_ord4 if np.array_equal(P_rho @ M[:5, :][:, :5] if False else (P_rho @ M @ inv_int(P_rho)), M)]
    # Wait: P_rho only acts on D4 subspace, check P_rho M P_rho^-1 == M on D4 vectors!
    d4_basis = np.column_stack([I8[1], I8[2], I8[3], I8[4]])
    d4_tri_inv = []
    for M in d4_ord4:
        ok = True
        for k in (1, 2, 3, 4):
            lhs = P_rho @ (M @ I8[k])
            rhs = M @ (P_rho @ I8[k])
            if not np.array_equal(lhs, rhs):
                ok = False
                break
        if ok:
            d4_tri_inv.append(M)

    # 4. 4-cycle of copies C4 in S4 = <s6, s7, s_theta>
    # Check A3 edges on nodes 6, 7, theta:
    C4 = S0[6] @ S0[7] @ S_TH
    assert mord(C4) == 4

    rows = [
        eval_turn("E7: W7_8^3", g_e7),
        eval_turn("E6: c6^3", g_e6),
    ]
    for sig in sorted(d4_by_sig.keys()):
        rows.append(eval_turn(f"D4 class {sig}", d4_by_sig[sig][0]))
    rows.append(eval_turn("Copies 4-cycle C4 = s6 s7 s_theta", C4))

    res = {
        "W6_8_order": mord(W6_8),
        "W_D4_size": len(d4_elts),
        "W_D4_order4_count": len(d4_ord4),
        "W_D4_order4_classes": {str(k): len(v) for k, v in sorted(d4_by_sig.items())},
        "W_D4_triality_invariant_order4_count": len(d4_tri_inv),
        "comparison_table": rows,
    }
    with open(HERE / "results.json", "w") as f:
        json.dump(res, f, indent=2)
    with open(HERE / "out.txt", "w") as f:
        f.write(f"W6_8 order: {res['W6_8_order']}\n")
        f.write(f"W(D4) size: {res['W_D4_size']}, order-4 count: {res['W_D4_order4_count']}, classes: {res['W_D4_order4_classes']}, triality-inv order-4: {res['W_D4_triality_invariant_order4_count']}\n\n")
        for r in rows:
            f.write(f"{r}\n")
    print("N3 ok: tri_inv_ord4 =", len(d4_tri_inv), "D4 classes =", res["W_D4_order4_classes"])


if __name__ == "__main__":
    main()
