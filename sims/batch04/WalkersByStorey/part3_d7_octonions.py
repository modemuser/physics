"""Part 3 (Exploration / Lead): d = 7 (E16, 16 links, octonions)."""
import json
from itertools import permutations
from collections import defaultdict
import numpy as np
import sympy as sp


# Standard Cayley-Dickson Fano lines: (a, b, c) means e_a * e_b = +e_c cyclically
FANO_LINES = [
    (1, 2, 3),
    (1, 4, 5),
    (1, 7, 6),
    (2, 4, 6),
    (2, 5, 7),
    (3, 4, 7),
    (3, 6, 5),
]


def build_octonion_LR():
    """Build 8x8 real matrices L_1..L_7 and R_1..R_7 in basis {1, e_1..e_7}."""
    # Multiplication table mult[i, j] = (sign, idx) for e_i * e_j
    mult = [[(0, 0) for _ in range(8)] for _ in range(8)]
    for i in range(8):
        mult[0][i] = (1, i)
        mult[i][0] = (1, i)
    for i in range(1, 8):
        mult[i][i] = (-1, 0)
    for a, b, c in FANO_LINES:
        mult[a][b] = (1, c)
        mult[b][c] = (1, a)
        mult[c][a] = (1, b)
        mult[b][a] = (-1, c)
        mult[c][b] = (-1, a)
        mult[a][c] = (-1, b)

    L = []
    R = []
    for a in range(1, 8):
        La = np.zeros((8, 8), dtype=float)
        Ra = np.zeros((8, 8), dtype=float)
        for j in range(8):
            sgn, idx = mult[a][j]
            La[idx, j] = sgn
            sgnR, idxR = mult[j][a]
            Ra[idxR, j] = sgnR
        L.append(La)
        R.append(Ra)

    # Verify Clifford relations L_a^2 = -I, L_a L_b = -L_b L_a (and same for R)
    I8 = np.eye(8)
    for a in range(7):
        assert np.allclose(L[a] @ L[a], -I8)
        assert np.allclose(L[a].T, -L[a])
        assert np.allclose(R[a] @ R[a], -I8)
        assert np.allclose(R[a].T, -R[a])
        for b in range(a + 1, 7):
            assert np.allclose(L[a] @ L[b], -L[b] @ L[a])
            assert np.allclose(R[a] @ R[b], -R[b] @ R[a])

    # Verify non-associativity: [L_a, R_b] != 0 for non-collinear triples
    noncomm_LR = 0
    for a in range(7):
        for b in range(7):
            if np.linalg.norm(L[a] @ R[b] - R[b] @ L[a]) > 1e-9:
                noncomm_LR += 1
    assert noncomm_LR > 0
    return L, R, mult, noncomm_LR


def make_F_mats(L, k):
    c = np.cos(k / 2.0)
    s = np.sin(k / 2.0)
    I8 = np.eye(8)
    return [c[a] * I8 - s[a] * L[a] for a in range(7)], c, s


def eval_A(F_list, order):
    M = np.eye(8)
    for idx in order:
        M = F_list[idx] @ M
    return M


def build_V(A, B, S16, Rev):
    M = np.zeros((16, 16))
    M[:8, :8] = A
    M[8:, 8:] = B
    return Rev @ M @ S16


def main():
    L, R, mult, noncomm_LR = build_octonion_LR()
    S16 = (1.0 / 8.0) * np.ones((16, 16)) - np.eye(16)
    Rev = np.zeros((16, 16))
    Rev[:8, 8:] = np.eye(8)
    Rev[8:, :8] = np.eye(8)

    # Check volume element omega_7 = L_1 ... L_7
    vol = np.eye(8)
    for La in L:
        vol = vol @ La
    vol_is_scalar = np.allclose(vol, np.eye(8)) or np.allclose(vol, -np.eye(8))
    vol_sign = int(round(vol[0, 0])) if vol_is_scalar else None

    # 1. Reversal law search for fixed forward order (0,1,2,3,4,5,6)
    rng = np.random.default_rng(123)
    k_test = rng.uniform(-np.pi, np.pi, 7)
    F_L_p, _, _ = make_F_mats(L, k_test)
    F_L_m, _, _ = make_F_mats(L, -k_test)
    F_R_p, _, _ = make_F_mats(R, k_test)
    F_R_m, _, _ = make_F_mats(R, -k_test)
    F_negL_p, _, _ = make_F_mats([-x for x in L], k_test)
    F_negL_m, _, _ = make_F_mats([-x for x in L], -k_test)

    fwd_order = (0, 1, 2, 3, 4, 5, 6)
    rev_order = (6, 5, 4, 3, 2, 1, 0)
    A_p = eval_A(F_L_p, fwd_order)
    A_m = eval_A(F_L_m, fwd_order)

    reversal_tests = {}
    b_candidates = {
        "B=A(-k)^T (L, rev order, +k)": (eval_A(F_L_p, rev_order), eval_A(F_L_m, rev_order)),
        "B=A(-k) (L, fwd order, -k)": (A_m, A_p),
        "B=A(k)^T (L, rev order, -k)": (eval_A(F_L_m, rev_order), eval_A(F_L_p, rev_order)),
        "B=A(k) (L, fwd order, +k)": (A_p, A_m),
        "B=B_negL_rev_p (-L, rev order, +k)": (eval_A(F_negL_p, rev_order), eval_A(F_negL_m, rev_order)),
        "B=B_R_rev_p (R, rev order, +k)": (eval_A(F_R_p, rev_order), eval_A(F_R_m, rev_order)),
        "B=B_R_fwd_m (R, fwd order, -k)": (eval_A(F_R_m, fwd_order), eval_A(F_R_p, fwd_order)),
    }
    for bname, (Bp, Bm) in b_candidates.items():
        Vp = build_V(A_p, Bp, S16, Rev)
        Vm = build_V(A_m, Bm, S16, Rev)
        unitary_err = float(np.max(np.abs(Vp @ Vp.T - np.eye(16))))
        t2_err = float(np.max(np.abs(S16 @ Vm @ S16 - Vp.T)))
        t1_err = float(np.max(np.abs(S16 @ Vp @ S16 - Vp.T)))
        inv_err = float(np.max(np.abs(Rev @ Vm @ Rev - Vp)))
        reversal_tests[bname] = {
            "unitary_err": unitary_err,
            "T2_S16_Vm_S16_eq_Vinv": t2_err < 1e-12,
            "T2_err": t2_err,
            "T1_S16_Vp_S16_eq_Vinv": t1_err < 1e-12,
            "INV_Rev_Vm_Rev_eq_V": inv_err < 1e-12,
        }

    # Check if D_2(R_a, R_a) (both A and B use R_a, B = A(-k)^T) works
    AR_p = eval_A(F_R_p, fwd_order)
    AR_m = eval_A(F_R_m, fwd_order)
    BR_p = eval_A(F_R_p, rev_order)
    BR_m = eval_A(F_R_m, rev_order)
    VR_p = build_V(AR_p, BR_p, S16, Rev)
    VR_m = build_V(AR_m, BR_m, S16, Rev)
    reversal_tests["BOTH_R_rev_T2"] = {
        "unitary_err": float(np.max(np.abs(VR_p @ VR_p.T - np.eye(16)))),
        "T2_S16_Vm_S16_eq_Vinv": float(np.max(np.abs(S16 @ VR_m @ S16 - VR_p.T))) < 1e-12,
        "same_spectrum_as_L": bool(np.allclose(
            np.sort(np.angle(np.linalg.eigvals(VR_p))),
            np.sort(np.angle(np.linalg.eigvals(build_V(A_p, eval_A(F_L_p, rev_order), S16, Rev)))),
            atol=1e-11,
        )),
    }

    # Also test: among all 2^7 = 128 sign choices on L_a in B (B_a = +-L_a) with rev_order and +k,
    # does ANY other sign choice satisfy T2? (We already proved B = A(-k)^T is unique, verify numerically)
    t2_sign_hits = 0
    for mask in range(128):
        L_signed = [(-L[a] if (mask >> a) & 1 else L[a]) for a in range(7)]
        F_sp, _, _ = make_F_mats(L_signed, k_test)
        F_sm, _, _ = make_F_mats(L_signed, -k_test)
        Vp = build_V(A_p, eval_A(F_sp, rev_order), S16, Rev)
        Vm = build_V(A_m, eval_A(F_sm, rev_order), S16, Rev)
        if np.max(np.abs(S16 @ Vm @ S16 - Vp.T)) < 1e-10:
            t2_sign_hits += 1
    assert t2_sign_hits == 1  # only mask=0 (all +L_a)

    # 2. Systematic scan over ALL 7! = 5040 factor orders pi in S_7 with B = A(-k)^T
    k1 = np.array([0.37, -0.51, 0.73, -0.29, 0.61, -0.43, 0.83])
    k2 = np.array([0.19, 0.41, -0.67, 0.53, -0.31, 0.71, -0.23])
    F1, c1, _ = make_F_mats(L, k1)
    F2, c2, _ = make_F_mats(L, k2)

    classes = defaultdict(list)
    for perm in permutations(range(7)):
        Ap = eval_A(F1, perm)
        Bp = eval_A(F1, perm[::-1])
        V = build_V(Ap, Bp, S16, Rev)
        angs = np.sort(np.angle(np.linalg.eigvals(V)))
        # Quantize to 1e-7 for grouping
        key = tuple(np.round(angs, 7))
        classes[key].append(perm)

    # Sort classes by count descending
    sorted_classes = sorted(classes.values(), key=len, reverse=True)
    class_summaries = []

    # Check scalar pair cos(omega) = prod cos(k_a/2)
    omega_pair_1 = float(np.arccos(np.prod(c1)))
    omega_pair_2 = float(np.arccos(np.prod(c2)))

    # Small-k directions for probing isotropy, speeds, and O(k^2), O(k^3)
    dirs = {
        "axis_1": np.array([1.0, 0, 0, 0, 0, 0, 0]),
        "diag_12_fano": np.array([1.0, 1.0, 1.0, 0, 0, 0, 0]) / np.sqrt(3),
        "diag_124_nonfano": np.array([1.0, 1.0, 0, 1.0, 0, 0, 0]) / np.sqrt(3),
        "diag_all7": np.ones(7) / np.sqrt(7),
        "generic": np.array([1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0]) / np.sqrt(140.0),
    }

    for cid, perms in enumerate(sorted_classes):
        rep = perms[0]
        # Verify at k2 all perms in class agree (or check if class splits at k2!)
        angs_k2_set = set()
        for p in perms[:min(len(perms), 40)]:  # sample up to 40, or all if small
            V2 = build_V(eval_A(F2, p), eval_A(F2, p[::-1]), S16, Rev)
            angs_k2_set.add(tuple(np.round(np.sort(np.angle(np.linalg.eigvals(V2))), 6)))

        V1 = build_V(eval_A(F1, rep), eval_A(F1, rep[::-1]), S16, Rev)
        angs1 = np.sort(np.angle(np.linalg.eigvals(V1)))
        # Check flat bands +-1
        n_flat_p1 = int(np.sum(np.abs(angs1) < 1e-10))
        n_flat_m1 = int(np.sum(np.abs(np.abs(angs1) - np.pi) < 1e-10))
        has_scalar_pair_1 = bool(np.min(np.abs(angs1 - omega_pair_1)) < 1e-9)

        # Evenness in each k_a separately
        even_each_ka = True
        for a in range(7):
            kf = k1.copy()
            kf[a] = -kf[a]
            Ff, _, _ = make_F_mats(L, kf)
            Vf = build_V(eval_A(Ff, rep), eval_A(Ff, rep[::-1]), S16, Rev)
            angsf = np.sort(np.angle(np.linalg.eigvals(Vf)))
            if not np.allclose(angs1, angsf, atol=1e-10):
                even_each_ka = False
                break

        # Evenness under k -> -k
        Fm, _, _ = make_F_mats(L, -k1)
        Vm = build_V(eval_A(Fm, rep), eval_A(Fm, rep[::-1]), S16, Rev)
        even_global = bool(np.allclose(angs1, np.sort(np.angle(np.linalg.eigvals(Vm))), atol=1e-10))

        # Small-k speeds at eps = 1e-4
        eps = 1e-4
        speed_info = {}
        for dname, u in dirs.items():
            Fe, _, _ = make_F_mats(L, eps * u)
            Ve = build_V(eval_A(Fe, rep), eval_A(Fe, rep[::-1]), S16, Rev)
            angse = np.sort(np.abs(np.angle(np.linalg.eigvals(Ve))))
            near_0 = [round(float(a / eps), 7) for a in angse if a < 1.0]
            near_pi = [round(float((np.pi - a) / eps), 7) for a in angse if a > np.pi - 1.0]
            speed_info[dname] = {"near_0_speeds": near_0, "near_pi_speeds": near_pi}

        class_summaries.append({
            "class_id": cid,
            "count": len(perms),
            "rep_order": list(rep),
            "subsplits_at_k2_sample": len(angs_k2_set),
            "n_flat_plus1": n_flat_p1,
            "n_flat_minus1": n_flat_m1,
            "has_scalar_pair": has_scalar_pair_1,
            "even_each_ka": even_each_ka,
            "even_k_to_minus_k": even_global,
            "sample_angles_k1": [round(float(x), 8) for x in angs1],
            "small_k_speeds": speed_info,
        })

    # Verify exact splitting across ALL 5040 permutations at k2 too (check total classes on (k1, k2))
    joint_classes = defaultdict(list)
    for perm in permutations(range(7)):
        V1 = build_V(eval_A(F1, perm), eval_A(F1, perm[::-1]), S16, Rev)
        V2 = build_V(eval_A(F2, perm), eval_A(F2, perm[::-1]), S16, Rev)
        k_joint = (
            tuple(np.round(np.sort(np.angle(np.linalg.eigvals(V1))), 6)),
            tuple(np.round(np.sort(np.angle(np.linalg.eigvals(V2))), 6)),
        )
        joint_classes[k_joint].append(perm)
    joint_counts = sorted([len(v) for v in joint_classes.values()], reverse=True)

    # 3. First-order k=0 generator G_a and O(k^2), O(k^3) expansion for representative order
    # Note: V(k) = V0 (I + i sum k_a G_a + ...) -> actually V(k) is real, so V0^T V(k) = I + sum k_a H_a + ...
    # Hermitian generator is G_a = -i (d/dk_a) (V0^T V(k))|_{k=0}
    V0 = Rev @ S16
    evals0, evecs0 = np.linalg.eigh(V0)
    idx_p1 = np.where(evals0 > 0)[0]
    idx_m1 = np.where(evals0 < 0)[0]
    P_p1 = evecs0[:, idx_p1]  # 16 x 9
    P_m1 = evecs0[:, idx_m1]  # 16 x 7

    # Exact derivative at k=0 (independent of order!): d/dk_a F_a = -1/2 L_a
    # Wait: in V(k) = Rev diag(A(k), A(-k)^T) S16, at k=0:
    # dA/dk_a = -1/2 L_a, dB/dk_a = -1/2 L_a^T = +1/2 L_a!
    G_mats = []
    G_p1_list = []
    G_m1_list = []
    for a in range(7):
        dM = np.zeros((16, 16))
        dM[:8, :8] = -0.5 * L[a]
        dM[8:, 8:] = -0.5 * L[a]  # B(k) = A(-k)^T = F_1(+k)...F_7(+k), so dB/dk_a = -1/2 L_a!
        dV = Rev @ dM @ S16
        # Hermitian generator in V0 eigenbasis: -i V0^T dV
        Ga = -1j * (V0.T @ dV)
        assert np.allclose(Ga, Ga.conj().T)
        G_mats.append(Ga)
        G_p1_list.append(P_p1.T @ Ga @ P_p1)
        G_m1_list.append(P_m1.T @ Ga @ P_m1)

    # Check [G_a, G_b] on +1 (9D) and -1 (7D) clusters and sum G_a^2
    sum_G2_p1 = sum(G @ G for G in G_p1_list)
    sum_G2_m1 = sum(G @ G for G in G_m1_list)
    casimir_eigs_p1 = sorted(np.round(np.linalg.eigvalsh(sum_G2_p1).real, 8))
    casimir_eigs_m1 = sorted(np.round(np.linalg.eigvalsh(sum_G2_m1).real, 8))

    # Directional generator n . G along unit vector u
    u_gen = dirs["generic"]
    nG_p1 = sum(u_gen[a] * G_p1_list[a] for a in range(7))
    nG_m1 = sum(u_gen[a] * G_m1_list[a] for a in range(7))
    nG_eigs_p1 = sorted(np.round(np.linalg.eigvalsh(nG_p1).real, 8))
    nG_eigs_m1 = sorted(np.round(np.linalg.eigvalsh(nG_m1).real, 8))

    # Check Lie algebra dimension of G_p1 and G_m1 (over R: i G_a are real antisymmetric!)
    def lie_alg_dim(mats):
        # Generate span of real antisymmetric matrices X_a = i * mats[a] under [., .]
        basis = []
        def add_mat(M):
            v = M.ravel()
            for b in basis:
                v = v - np.vdot(b, v) * b
            nrm = np.linalg.norm(v)
            if nrm > 1e-9:
                basis.append(v / nrm)
                return True
            return False
        queue = [1j * M for M in mats]
        for qm in queue:
            assert np.max(np.abs(qm.imag)) < 1e-10
            add_mat(qm.real)
        idx = 0
        while idx < len(basis):
            cur = basis[idx].reshape(mats[0].shape)
            for j in range(len(basis)):
                other = basis[j].reshape(mats[0].shape)
                comm = cur @ other - other @ cur
                add_mat(comm)
            idx += 1
        return len(basis)

    lie_dim_p1 = lie_alg_dim(G_p1_list)
    lie_dim_m1 = lie_alg_dim(G_m1_list)

    # Check O(k^2) and O(k^3) Taylor terms of A_pi(k) for two different spectral classes
    # A_pi(k) = prod_{i in rev(pi)} (c_i - s_i L_i)
    # Using cos(k_a/2) = 1 - k_a^2/8, sin(k_a/2) = k_a/2 - k_a^3/48
    # Wait: compare Taylor expansion of V_pi*(k) on a 3-axis plane (k_1, k_2, k_3) vs (k_1, k_2, k_4)
    # Specifically, for two orders pi_0 and pi_1 in different spectral classes:
    # check ||V_0(eps*u) - V_1(eps*u)|| and ||spec(V_0(eps*u)) - spec(V_1(eps*u))|| as eps varies!
    if len(sorted_classes) >= 2:
        rep0 = sorted_classes[0][0]
        rep1 = sorted_classes[1][0]
        order_diff_scaling = []
        u_d = dirs["generic"]
        for eps in [0.2, 0.1, 0.05, 0.025]:
            Fe, _, _ = make_F_mats(L, eps * u_d)
            V_c0 = build_V(eval_A(Fe, rep0), eval_A(Fe, rep0[::-1]), S16, Rev)
            V_c1 = build_V(eval_A(Fe, rep1), eval_A(Fe, rep1[::-1]), S16, Rev)
            mat_diff = float(np.linalg.norm(V_c0 - V_c1))
            s0 = np.sort(np.angle(np.linalg.eigvals(V_c0)))
            s1 = np.sort(np.angle(np.linalg.eigvals(V_c1)))
            spec_diff = float(np.max(np.abs(s0 - s1)))
            order_diff_scaling.append({
                "eps": eps,
                "matrix_diff": mat_diff,
                "spectrum_diff": spec_diff,
            })
    else:
        order_diff_scaling = []

    out = {
        "volume_element_L1_to_L7_is_scalar": bool(vol_is_scalar),
        "volume_element_sign": vol_sign,
        "noncommuting_L_R_pairs_of_49": noncomm_LR,
        "t2_sign_hits_of_128": t2_sign_hits,
        "reversal_tests": reversal_tests,
        "total_orders_S7": 5040,
        "num_spectral_classes_k1": len(sorted_classes),
        "num_spectral_classes_joint_k1_k2": len(joint_classes),
        "joint_class_sizes": joint_counts,
        "classes": class_summaries,
        "first_order_k0": {
            "dim_plus1": int(len(idx_p1)),
            "dim_minus1": int(len(idx_m1)),
            "casimir_sum_G2_plus1_eigs": [float(x) for x in casimir_eigs_p1],
            "casimir_sum_G2_minus1_eigs": [float(x) for x in casimir_eigs_m1],
            "n_dot_G_plus1_eigs": [float(x) for x in nG_eigs_p1],
            "n_dot_G_minus1_eigs": [float(x) for x in nG_eigs_m1],
            "lie_algebra_dim_plus1": lie_dim_p1,
            "lie_algebra_dim_minus1": lie_dim_m1,
        },
        "order_diff_scaling_class0_vs_class1": order_diff_scaling,
    }

    with open("sims/batch4/WalkersByStorey/d7_results.json", "w") as f:
        json.dump(out, f, indent=2)
    print("Part 3 OK: d7_results.json written.")
    print("Spectral classes at k1:", len(sorted_classes), "joint (k1, k2):", len(joint_classes))
    print("Joint class sizes:", joint_counts)
    print("First-order k=0:", json.dumps(out["first_order_k0"], indent=2))
    print("Order diff scaling:", json.dumps(order_diff_scaling, indent=2))


if __name__ == "__main__":
    main()
