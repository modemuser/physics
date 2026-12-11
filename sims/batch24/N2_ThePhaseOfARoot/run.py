#!/usr/bin/env python3
"""N2: Complex structures of E8 and the 16 W-commuting structures J_W (Machine side)."""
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
Cf = C.astype(float)
ROOTS = np.array(F6.gen_roots(), dtype=np.int64)
NR = len(ROOTS)
ROOT_SET = {tuple(r.tolist()) for r in ROOTS}
I8 = np.eye(8, dtype=np.int64)
refl_col = lambda r: I8 - np.outer(r, C @ r)
THETA = np.array([2, 3, 4, 6, 5, 4, 3, 2], dtype=np.int64)
S0 = [refl_col(I8[k]) for k in range(8)]
W = I8.copy()
for k in [4, 2, 3, 5, 1, 6, 7, 8, 0]:
    W = (refl_col(THETA) if k == 0 else S0[k - 1]) @ W


def count_I_class(I_m):
    """Count exact conjugacy class size in W(E8) via BFS (cap if huge, else exact!)."""
    # Wait: if class size is ~15,120 (|G31|=46080 -> 696729600/46080 = 15120!),
    # BFS under conjugation by 8 simple reflections finishes in < 1 second!
    Ii = I_m.astype(np.int8)
    Si = [g.astype(np.int8) for g in S0]
    seen = {Ii.tobytes()}
    fr = [Ii]
    while fr:
        nf = []
        for A in fr:
            for g in Si:
                B = g @ A @ g
                kb = B.tobytes()
                if kb not in seen:
                    seen.add(kb)
                    nf.append(B)
        fr = nf
        if len(seen) > 100000:
            return len(seen), True
    return len(seen), False


def main():
    f6_res = json.loads((HERE.parent / "F6_QuaternionTurnsOfE8" / "results.json").read_text())
    I_m = np.array(f6_res["I"], dtype=np.int64)
    J_m = np.array(f6_res["J"], dtype=np.int64)
    K_m = np.array(f6_res["K"], dtype=np.int64)

    class_size, capped = count_I_class(I_m)
    assert not capped, f"Class size capped at {class_size}"
    cent_size = 696729600 // class_size
    assert 696729600 % class_size == 0

    # Also check if J_m, K_m are in the same class, and whether ANY W-conjugate commutes with W:
    # W commutes with A iff W @ A @ W^-1 == A, i.e., if class has BFS edges W? Wait: check all in class!
    # Actually re-run quick check during BFS or rebuild: let's just check all elements in class!
    Ii = I_m.astype(np.int8)
    Si = [g.astype(np.int8) for g in S0]
    seen = {Ii.tobytes()}
    mats = [Ii]
    idx = 0
    while idx < len(mats):
        A = mats[idx]
        idx += 1
        for g in Si:
            B = g @ A @ g
            kb = B.tobytes()
            if kb not in seen:
                seen.add(kb)
                mats.append(B)
    w_comm_count = 0
    for A in mats:
        A64 = A.astype(np.int64)
        if np.array_equal(W @ A64, A64 @ W):
            w_comm_count += 1
    J_in_class = J_m.astype(np.int8).tobytes() in seen
    K_in_class = K_m.astype(np.int8).tobytes() in seen

    # Check other W(E8) elements of order 4 with I^2 = -1 via sampling
    rng = random.Random(2402)
    other_sq_neg1_classes = set()
    for _ in range(3000):
        M = I8.copy()
        for _ in range(40):
            M = S0[rng.randrange(8)] @ M
        # Check M^15 or M^(order//4) if order div by 4
        # Find order up to 30
        X = M.copy()
        for d in range(1, 31):
            if np.array_equal(X, I8):
                if d % 4 == 0:
                    cand = np.linalg.matrix_power(M, d // 4)
                    if np.array_equal(cand @ cand, -I8):
                        other_sq_neg1_classes.add((int(np.trace(cand)), cand.astype(np.int8).tobytes() in seen))
                break
            X = M @ X

    # 2. Check spectrum of 9-reflection W vs 8-reflection E8 Coxeter c8!
    # First: W (9 reflections) has eigenvalues +1 (mult 1), -1 (mult 1), m=6,10,12 -> odd mult real eigenspaces -> 0 real commuting J!
    evals_W = np.linalg.eigvals(W.astype(float))
    w_mult_1 = int(np.sum(np.abs(evals_W - 1.0) < 1e-6))
    w_mult_neg1 = int(np.sum(np.abs(evals_W + 1.0) < 1e-6))
    assert w_mult_1 == 1 and w_mult_neg1 == 1

    # Next: 8-reflection E8 Coxeter element c8 = [4, 2, 3, 5, 1, 6, 7, 8] (no S_theta)
    c8 = I8.copy()
    for k in [4, 2, 3, 5, 1, 6, 7, 8]:
        c8 = S0[k - 1] @ c8
    assert np.array_equal(np.linalg.matrix_power(c8, 15), -I8)
    assert np.array_equal(np.linalg.matrix_power(c8, 30), I8)

    ms = [1, 7, 11, 13]
    W_pows = [np.eye(8, dtype=float)]
    for _ in range(29):
        W_pows.append(W_pows[-1] @ c8.astype(float))

    J_planes = []
    P_planes = []
    for m in ms:
        Pm = sum(np.cos(2 * np.pi * m * k / 30) * W_pows[k] for k in range(30)) / 15.0
        assert np.allclose(Pm @ Pm, Pm, atol=1e-10)
        assert abs(np.trace(Pm) - 2.0) < 1e-10
        Jm = sum(np.sin(2 * np.pi * m * k / 30) * W_pows[k] for k in range(30)) / 15.0
        assert np.allclose(Jm @ Jm, -Pm, atol=1e-10)
        assert np.allclose(Jm @ c8, c8 @ Jm, atol=1e-10)
        P_planes.append(Pm)
        J_planes.append(Jm)

    jw_table = []
    for signs in itertools.product((1, -1), repeat=4):
        J_W = sum(s * Jm for s, Jm in zip(signs, J_planes))
        assert np.allclose(J_W @ J_W, -np.eye(8), atol=1e-10)
        assert np.allclose(J_W.T @ Cf @ J_W, Cf, atol=1e-10)
        assert np.allclose(J_W @ c8, c8 @ J_W, atol=1e-10)
        max_frac_err = float(np.max(np.abs(J_W - np.rint(J_W))))
        roots_mapped_exact = 0
        for r in ROOTS:
            im = J_W @ r.astype(float)
            ir = np.rint(im).astype(np.int64)
            if np.allclose(im, ir, atol=1e-9) and tuple(ir.tolist()) in ROOT_SET:
                roots_mapped_exact += 1
        # Nearest integer matrix check
        J_round = np.rint(J_W).astype(np.int64)
        round_preserves_C = bool(np.array_equal(J_round.T @ C @ J_round, C))
        round_sq_neg1 = bool(np.array_equal(J_round @ J_round, -I8))
        round_roots_preserved = sum(1 for r in ROOTS if tuple((J_round @ r).tolist()) in ROOT_SET)
        # Also Frobenius error to nearest root per root
        min_root_dists = []
        for r in ROOTS:
            im = J_W @ r.astype(float)
            diffs = ROOTS.astype(float) - im[None, :]
            # Cartan norm squared of diff:
            d2 = np.einsum("ni,ij,nj->n", diffs, Cf, diffs)
            min_root_dists.append(float(np.min(d2)))
        jw_table.append({
            "signs": list(signs),
            "max_integrality_err": round(max_frac_err, 6),
            "exact_roots_to_roots": roots_mapped_exact,
            "round_preserves_C": round_preserves_C,
            "round_sq_neg1": round_sq_neg1,
            "round_roots_to_roots": round_roots_preserved,
            "mean_min_cartan_dist_sq_to_root": round(float(np.mean(min_root_dists)), 6),
            "max_min_cartan_dist_sq_to_root": round(float(np.max(min_root_dists)), 6),
        })

    # Check if there exists ANY Eisenstein complex structure (omega^2 + omega + 1 = 0, fixed-point-free order 3)
    # Note W^10 has order 3, trace -4 -> fixed subspace dim 0! Wait: check W^10^2 + W^10 + 1 == 0!
    W10 = np.linalg.matrix_power(W, 10)
    w10_eisenstein = bool(np.array_equal(W10 @ W10 + W10 + I8, np.zeros((8, 8), dtype=np.int64)))

    res = {
        "F6_I_conjugacy_class_size": class_size,
        "F6_I_centralizer_size": cent_size,
        "F6_J_K_in_same_class": [J_in_class, K_in_class],
        "W_commutes_with_any_in_I_class": w_comm_count,
        "W_real_1_neg1_multiplicities": [w_mult_1, w_mult_neg1],
        "W_commuting_real_complex_structures": 0,
        "sampled_I2_eq_neg1_trace_and_in_class": sorted(list(other_sq_neg1_classes)),
        "W10_satisfies_eisenstein_poly": w10_eisenstein,
        "c8_eigenplane_angles_m": ms,
        "num_c8_commuting_complex_structures": len(jw_table),
        "any_J_W_preserves_lattice": any(row["max_integrality_err"] < 1e-6 for row in jw_table),
        "any_J_W_maps_any_root_to_root": any(row["exact_roots_to_roots"] > 0 for row in jw_table),
        "J_W_table": jw_table,
    }
    with open(HERE / "results.json", "w") as f:
        json.dump(res, f, indent=2)
    with open(HERE / "out.txt", "w") as f:
        for k, v in res.items():
            if k != "J_W_table":
                f.write(f"{k}: {v}\n")
        f.write("\nJ_W table (16 sign choices):\n")
        for row in jw_table:
            f.write(f"  {row}\n")
    print("N2 ok: class =", class_size, "cent =", cent_size, "w_comm =", w_comm_count, "W10_eisenstein =", w10_eisenstein, "any_JW_root =", res["any_J_W_maps_any_root_to_root"])


if __name__ == "__main__":
    main()
