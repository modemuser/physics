"""D2 TickAndShifts: lift c and C_12 to automorphisms of C_eps[E8+L], test invariant walks."""
import json
import os
import random
import sys
import numpy as np
import scipy.linalg as sl

sys.path.insert(0, "<local-path>")
sys.path.insert(0, "<local-path>")
import lib_batch9 as ln9
import lib1659 as l60

HERE = os.path.dirname(os.path.abspath(__file__))
C12 = ln9.C12
I12 = ln9.I12


# ------------------------------------------------------------------
# 1. Exact Weyl lift eta_w: Z^12 -> {+1, -1} on C_eps[E8 + L]
# ------------------------------------------------------------------
def solve_linear_lift(M_int, b_fn):
    """For an isometry M_int in O(E12), eps(M u, M v) / eps(u, v) = (-1)^{Q(u, v)}
    where Q(u, v) = B(M u, M v) - B(u, v) (mod 2) is symmetric with Q(u, u) = 0 mod 2!
    Any symmetric alternating Z_2-bilinear form Q(u, v) = 0 (diag) satisfies Q(u, v) = L(u+v) - L(u) - L(v)
    where L(u) = sum_{r < s} Q(e_r, e_s) u_r u_s (mod 2)!
    Wait: check! For any u, v:
      L(u + v) - L(u) - L(v) = sum_{r < s} Q(e_r, e_s) (u_r v_s + u_s v_r)
      = sum_{r < s} Q(e_r, e_s) u_r v_s + sum_{s < r} Q(e_s, e_r) u_r v_s
      = sum_{r != s} Q(e_r, e_s) u_r v_s = Q(u, v) (mod 2) since Q(e_r, e_r) = 0!
    THAT'S AN EXACT CLOSED-FORM QUADRATIC LIFT! Let's compute Q_mat and verify 10,000/10,000!
    """
    Q_mat = np.zeros((12, 12), dtype=np.int64)
    for r in range(12):
        er = I12[r]
        Mer = M_int @ er
        for s in range(12):
            es = I12[s]
            Mes = M_int @ es
            Q_mat[r, s] = (b_fn(Mer, Mes) - b_fn(er, es)) & 1
    # Verify Q_mat is symmetric and zero diagonal mod 2:
    assert all(Q_mat[r, r] == 0 for r in range(12))
    assert all(Q_mat[r, s] == Q_mat[s, r] for r in range(12) for s in range(12))
    # Upper triangular part U_Q:
    U_Q = np.triu(Q_mat, k=1)

    def eta(u):
        u = np.asarray(u, dtype=np.int64)
        return -1 if (int(u @ U_Q @ u) & 1) else 1

    return eta


def verify_lift(M_int, b_fn, eps_fn, n_tests=10000):
    eta = solve_linear_lift(M_int, b_fn)
    rng = random.Random(101)
    ok = 0
    for _ in range(n_tests):
        u = np.array([rng.randint(-4, 4) for _ in range(12)], dtype=np.int64)
        v = np.array([rng.randint(-4, 4) for _ in range(12)], dtype=np.int64)
        lhs = eta(u) * eta(v) * eps_fn(M_int @ u, M_int @ v)
        rhs = eps_fn(u, v) * eta(u + v)
        if lhs == rhs:
            ok += 1
    assert ok == n_tests
    return eta, ok


def run_d2():
    c_mat = ln9.T_MAT12
    C12_mat = ln9.C12_TURN
    K_mat = ln9.word12([10, 11, 12])  # pure link 4-cycle K = s12 s11 s10
    assert (K_mat @ c_mat == C12_mat).all()

    eta_c_simp, ok_cs = verify_lift(c_mat, ln9.b_simple_mod2, ln9.eps_simple)
    eta_C12_simp, ok_Cs = verify_lift(C12_mat, ln9.b_simple_mod2, ln9.eps_simple)
    eta_K_simp, ok_Ks = verify_lift(K_mat, ln9.b_simple_mod2, ln9.eps_simple)

    # Also in split gauge:
    def b_split_mod2(x, y):
        return 0 if ln9.eps_split(x, y) == 1 else 1
    eta_c_split, ok_csp = verify_lift(c_mat, b_split_mod2, ln9.eps_split)

    # Action of c^k on links n_1..n_4 (k = 1..30)
    links = ln9.LINKS_INT
    # In simple-root Z^12, c e^{n_j} c^{-1} = eta_c(n_j) e^{c n_j}
    c_n_1 = [
        {"j": j + 1, "eta_simple": eta_c_simp(links[j]), "eta_split": eta_c_split(links[j]),
         "c_nj_split_coords": (links[j] @ c_mat.T @ ln9.BASIS_INV12).tolist()}
        for j in range(4)
    ]
    # Check what E8 root X_e8 = tau_3 - tau_4 is in Reading A and Reading B:
    X_12 = c_mat @ links[1] - links[1]  # c n_2 - n_2 = tau_3 - tau_4 + n_1
    X_e8 = tuple(int(x) for x in (X_12 - links[0])[:8])
    X_idx = ln9.ROOT_INDEX[X_e8]
    X_label_A = ln9.RA["labels"][X_idx]
    X_label_B = ln9.RB["labels"][X_idx]

    # Track c^k(n_2) in split coords (e8, link) for k = 0..30:
    orbit_n2 = []
    v = links[1].copy()
    for k in range(31):
        sc = (v @ ln9.BASIS_INV12).tolist()
        orbit_n2.append({"k": k, "link_coords": sc[8:], "e8_norm2": ln9.ip8(sc[:8], sc[:8])})
        v = c_mat @ v

    # c-invariant subalgebra of shifts: ker(c - I) on L + invariant difference space:
    # Check basis {n_1, n_2 - n_3, n_3 - n_4}
    inv_vecs = [links[0], links[1] - links[2], links[2] - links[3]]
    inv_fixed = [bool((c_mat @ iv == iv).all()) for iv in inv_vecs]
    inv_gram = [[ln9.ip12(a, b) for b in inv_vecs] for a in inv_vecs]
    # Test a unitary 1+2D walk built strictly from the c-invariant integer A_2 shifts:
    # d_1 = n_2 - n_3, d_2 = n_3 - n_4 (c(d_a) = d_a, <d_1, d_1> = <d_2, d_2> = 2, <d_1, d_2> = -1).
    # Verify eta_c parity on c-invariant basis [n_1, d_1, d_2, 2*d_1] (note 2*d_1 always commutes with hat_c).
    inv_eta_simple = [eta_c_simp(iv) for iv in inv_vecs + [2 * inv_vecs[1]]]
    inv_eta_split = [eta_c_split(iv) for iv in inv_vecs + [2 * inv_vecs[1]]]
    # Symmetric Strang split-step walk on Z d_1 + Z d_2 with Bloch phases (k_1, k_2) = (k.d_1, k.d_2):
    # U0_2d(k_1, k_2) = exp(-i k_1 sigma_x) exp(-i k_2 sigma_y) exp(-i k_1 sigma_x),
    # W_2d(k_1, k_2; m) = exp(-i m sigma_z) U0_2d(k_1, k_2).
    # Spatial shifts appearing in U0_2d are strictly integer vectors in {0, +-2 d_1, +-d_2, +-(2 d_1 +- d_2)}
    # subset span_Z(d_1, d_2) subset ker(c - I) (zero component along E8 or non-invariant link directions).
    sx = np.array([[0, 1], [1, 0]], dtype=complex)
    sy = np.array([[0, -1j], [1j, 0]], dtype=complex)
    sz = np.array([[1, 0], [0, -1]], dtype=complex)
    max_2d_shell_err = 0.0
    max_2d_unitarity_err = 0.0
    for k1, k2 in [(0.3, 0.5), (-0.7, 0.2), (1.1, -0.8)]:
        U0_2d = sl.expm(-1j * k1 * sx) @ sl.expm(-1j * k2 * sy) @ sl.expm(-1j * k1 * sx)
        W_2d = sl.expm(-1j * 0.25 * sz) @ U0_2d
        max_2d_unitarity_err = max(max_2d_unitarity_err, float(np.max(np.abs(W_2d.conj().T @ W_2d - np.eye(2)))))
        cos_w = np.sort(np.cos(np.angle(np.linalg.eigvals(W_2d))))
        cos_p = np.sort(np.cos(0.25) * np.cos(np.angle(np.linalg.eigvals(U0_2d))))
        cos_formula = np.sort(np.cos(0.25) * np.cos(2.0 * k1) * np.cos(k2) * np.array([1.0, 1.0]))
        max_2d_shell_err = max(
            max_2d_shell_err,
            float(np.max(np.abs(cos_w - cos_p))),
            float(np.max(np.abs(cos_w - cos_formula))),
        )

    # Action of C_12 on links:
    C12_n_1 = [
        {"j": j + 1, "eta_simple": eta_C12_simp(links[j]),
         "C12_nj_split_coords": (links[j] @ C12_mat.T @ ln9.BASIS_INV12).tolist()}
        for j in range(4)
    ]
    # Test invariance of V*(k) under (i) C_12 link block D, (ii) pure link cycle K = s12 s11 s10
    # In split link coordinates (a_1..a_4), K acts as cyclic permutation: n_1->n_4->n_3->n_2->n_1 (since s12 s11 s10 on links!).
    D_block = np.zeros((4, 4), dtype=int)
    K_block = np.zeros((4, 4), dtype=int)
    for j in range(4):
        D_block[:, j] = (links[j] @ C12_mat.T @ ln9.BASIS_INV12)[8:]
        K_block[:, j] = (links[j] @ K_mat.T @ ln9.BASIS_INV12)[8:]

    # Map link vectors to 3D BCC spatial directions: v_1..v_4 = (+1,+1,+1), (+1,-1,-1), (-1,+1,-1), (-1,-1,+1) (up to /2)
    # Wait: check K_block on v_1..v_4! Cyclic permutation of (v_1..v_4) induces an orthogonal SO(3)/O(3) rotation R_K on k = (kx, ky, kz)!
    bcc = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]], dtype=float) / 2.0
    # Wait: sum_{j=1}^4 a_j v_j gives x in R^3. Under K: v_j -> sum_i K_{ij} v_i, so k -> R_K k.
    R_K = (bcc.T @ K_block.T @ bcc) * (4.0 / 3.0)  #Wait: bcc^T bcc = I_3! Let's check bcc.T @ bcc!
    # bcc.T @ bcc = [[1,0,0],[0,1,0],[0,0,1]] * 4 * (1/4) = I_3!!
    R_K = bcc.T @ K_block.T @ bcc
    assert np.allclose(R_K @ R_K.T, np.eye(3))
    k0 = np.array([0.3, 0.5, 0.7])
    # Compare eigenvalues & matrices of V*(k0) vs V*(R_K k0) and A(k0) vs A(R_K k0)
    VL_k = l60.VL(k0)
    VL_Rk = l60.VL(R_K @ k0)
    # Also check conjugation by the signed 8x8 permutation corresponding to K on {v_1..v_4}
    eig_diff_K = float(np.max(np.abs(np.sort_complex(np.linalg.eigvals(VL_k)) - np.sort_complex(np.linalg.eigvals(VL_Rk)))))
    # Check if V*(k) = P_K V*(R_K k) P_K^T for ANY signed permutation P_K of the 8 wires (check best over 4! x 2^4? No: check matrix Frobenius norm of A(k0) vs A(R_K k0) up to quaternion rotation!)
    # Even simpler: check eigenvalues of V*(k0) vs V*(D_C12^T k0) (where D_block acts on links, note D_block is NOT orthogonal!).
    # Under C_12, D_block has det = -1, eigenvalues include lambda_12 = 1.26123! Projecting onto 3D k gives non-orthogonal R_D:
    R_D = bcc.T @ D_block.T @ bcc
    VL_Dk = l60.VL(R_D @ k0)
    eig_diff_C12 = float(np.max(np.abs(np.sort_complex(np.linalg.eigvals(VL_k)) - np.sort_complex(np.linalg.eigvals(VL_Dk)))))

    res = {
        "lift_verification_10000_triples": {"c_simple": ok_cs, "C12_simple": ok_Cs, "K_simple": ok_Ks, "c_split": ok_csp},
        "c_on_links": c_n_1,
        "mixed_root_X_e8": list(X_e8),
        "mixed_root_label_A": {"kind": X_label_A["kind"], "Y": str(X_label_A["Y"]), "Q": str(X_label_A["Q"]), "tl": str(X_label_A["tl"])},
        "mixed_root_label_B": {"cls": X_label_B["cls"], "Y": str(X_label_B["Y"]), "Q": str(X_label_B["Q"])},
        "c_orbit_of_n2_k0_1_2_5_10_30": [x for x in orbit_n2 if x["k"] in (0, 1, 2, 5, 10, 30)],
        "c_invariant_subalgebra": {
            "basis_fixed_by_c": inv_fixed,
            "eta_c_simple_n1_d1_d2_2d1": inv_eta_simple,
            "eta_c_split_n1_d1_d2_2d1": inv_eta_split,
            "gram_matrix": inv_gram,
            "spatial_dim_of_invariant_walk": 2,
            "1plus2D_invariant_walk_unitarity_err": max_2d_unitarity_err,
            "1plus2D_invariant_walk_mass_shell_err": max_2d_shell_err,
        },
        "C12_on_links": C12_n_1,
        "D_block_C12": D_block.tolist(),
        "K_block_cycle": K_block.tolist(),
        "R_K_on_3D_k": np.round(R_K, 6).tolist(),
        "R_D_on_3D_k": np.round(R_D, 6).tolist(),
        "Vstar_spectrum_diff_under_pure_link_cycle_K": eig_diff_K,
        "Vstar_spectrum_diff_under_C12_tetranacci_D": eig_diff_C12,
    }
    return res


if __name__ == "__main__":
    res = run_d2()
    with open(os.path.join(HERE, "results.json"), "w") as f:
        json.dump(res, f, indent=2, default=str)
    txt = json.dumps(res, indent=2, default=str)
    with open(os.path.join(HERE, "output.txt"), "w") as f:
        f.write(txt + "\n")
    print(txt)
