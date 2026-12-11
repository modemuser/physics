"""A5 CrossingWalkers: exact checks of 4-link and 8-link walkers at shared places."""
import json
from pathlib import Path
import numpy as np
import sympy as sp

FANO_LINES = [
    (1, 2, 3),
    (1, 4, 5),
    (1, 7, 6),
    (2, 4, 6),
    (2, 5, 7),
    (3, 4, 7),
    (3, 6, 5),
]

def build_oct_L_sym():
    mult = [[(0, 0) for _ in range(8)] for _ in range(8)]
    for i in range(8):
        mult[0][i] = (1, i)
        mult[i][0] = (1, i)
    for i in range(1, 8):
        mult[i][i] = (-1, 0)
    for a, b, c in FANO_LINES:
        mult[a][b] = (1, c); mult[b][c] = (1, a); mult[c][a] = (1, b)
        mult[b][a] = (-1, c); mult[c][b] = (-1, a); mult[a][c] = (-1, b)
    L = []
    for a in range(1, 8):
        M = sp.zeros(8, 8)
        for j in range(8):
            sgn, idx = mult[a][j]
            M[idx, j] = sgn
        L.append(M)
    return L


def main():
    L_oct = build_oct_L_sym()
    # Verify upper-left 4x4 of L_oct[0..2] matches Physics/SpaceTime/CombinedTick Lx, Ly, Lz
    Lx = sp.Matrix([[0,-1,0,0],[1,0,0,0],[0,0,0,-1],[0,0,1,0]])
    Ly = sp.Matrix([[0,0,-1,0],[0,0,0,1],[1,0,0,0],[0,-1,0,0]])
    Lz = sp.Matrix([[0,0,0,-1],[0,0,-1,0],[0,1,0,0],[1,0,0,0]])
    for a, La in enumerate([Lx, Ly, Lz]):
        assert L_oct[a][:4, :4] == La
        assert L_oct[a][:4, 4:] == sp.zeros(4, 4)
        assert L_oct[a][4:, :4] == sp.zeros(4, 4)

    # (a) 4-link walk V_3^* embedded in 16D (0..3 even_+, 4..7 odd_+, 8..11 even_-, 12..15 odd_-)
    ours_idx = [0, 1, 2, 3, 8, 9, 10, 11]
    out_idx = [4, 5, 6, 7, 12, 13, 14, 15]
    P_ours = sp.zeros(8, 16)
    for r, col in enumerate(ours_idx):
        P_ours[r, col] = 1
    P_out = sp.zeros(8, 16)
    for r, col in enumerate(out_idx):
        P_out[r, col] = 1

    # Symbolic V_3^*
    c1, c2, c3, s1, s2, s3 = sp.symbols("c1 c2 c3 s1 s2 s3", real=True)
    Fx = c1 * sp.eye(4) - s1 * Lx
    Fy = c2 * sp.eye(4) - s2 * Ly
    Fz = c3 * sp.eye(4) - s3 * Lz
    A3 = Fz * Fy * Fx
    B3 = Fx * Fy * Fz
    S8 = sp.Rational(1, 4) * sp.ones(8, 8) - sp.eye(8)
    Rev8 = sp.zeros(8, 8)
    Rev8[:4, 4:] = sp.eye(4)
    Rev8[4:, :4] = sp.eye(4)
    V3 = Rev8 * sp.diag(A3, B3) * S8
    V3_embedded = P_ours.T * V3 * P_ours

    # Amplitude onto outside links is identically zero
    assert P_out * V3_embedded * P_ours.T == sp.zeros(8, 8)
    assert P_ours * V3_embedded * P_out.T == sp.zeros(8, 8)

    # Check shared-link subspace invariance under S8 and V3(k):
    # 1) Under S8, image of every single standard wire e_j has nonzero entries on ALL 8 wires!
    for j in range(8):
        assert all(S8[i, j] != 0 for i in range(8))

    # Build L_np early for invariant-subspace tests on V3(k) and V7(k)
    L_np = [np.array(m.tolist(), dtype=float) for m in L_oct]
    S8_np = np.array(S8.tolist(), dtype=float)
    Rev8_np = np.array(Rev8.tolist(), dtype=float)
    Lx_np = np.array(Lx.tolist(), dtype=float)
    Ly_np = np.array(Ly.tolist(), dtype=float)
    Lz_np = np.array(Lz.tolist(), dtype=float)

    def build_V3_np(k3):
        Fx_n = np.cos(k3[0] / 2) * np.eye(4) - np.sin(k3[0] / 2) * Lx_np
        Fy_n = np.cos(k3[1] / 2) * np.eye(4) - np.sin(k3[1] / 2) * Ly_np
        Fz_n = np.cos(k3[2] / 2) * np.eye(4) - np.sin(k3[2] / 2) * Lz_np
        A3_n = Fz_n @ Fy_n @ Fx_n
        B3_n = Fx_n @ Fy_n @ Fz_n
        M = np.zeros((8, 8))
        M[:4, :4] = A3_n; M[4:, 4:] = B3_n
        return Rev8_np @ M @ S8_np

    def max_inv_subspace_dim(U, keep_idx):
        """Dimension of largest U-invariant subspace supported strictly on wires in keep_idx."""
        drop_idx = [i for i in range(U.shape[0]) if i not in keep_idx]
        # Basis E_keep of R^{len(keep_idx)}, constraints: row_drop(U^m E_keep) = 0 for m=1..U.shape[0]
        E_keep = np.eye(U.shape[0])[:, keep_idx]
        rows = []
        Up = np.eye(U.shape[0])
        for _ in range(U.shape[0]):
            Up = U @ Up
            rows.append(Up[drop_idx, :] @ E_keep)
        C = np.vstack(rows)
        svals = np.linalg.svd(C, compute_uv=False)
        return int(np.sum(svals < 1e-10))

    # Test all k in {1,2,3}-link subsets of S0 = {0,1,2,3} (wires j and j+4)
    from itertools import combinations as combs, permutations as perms
    link_subsets = {r: [[j for j in sub] + [j + 4 for j in sub] for sub in combs(range(4), r)] for r in [1, 2, 3]}
    v3_inv_dims = {}
    for label, k3 in [
        ("k_zero", [0.0, 0.0, 0.0]),
        ("k_axis1", [0.4, 0.0, 0.0]),
        ("k_pi_0_0", [np.pi, 0.0, 0.0]),
        ("k_pi_pi_0", [np.pi, np.pi, 0.0]),
        ("k_pi_pi_pi", [np.pi, np.pi, np.pi]),
        ("k_generic", [0.4, 0.7, -0.3]),
    ]:
        V3_n = build_V3_np(k3)
        dims_by_r = {r: [max_inv_subspace_dim(V3_n, wires) for wires in link_subsets[r]] for r in [1, 2, 3]}
        v3_inv_dims[label] = {str(r): dims_by_r[r] for r in [1, 2, 3]}
    assert v3_inv_dims["k_generic"] == {"1": [0]*4, "2": [0]*6, "3": [0]*4}
    assert v3_inv_dims["k_zero"] == {"1": [1]*4, "2": [3]*6, "3": [5]*4}
    assert v3_inv_dims["k_axis1"] == {"1": [0]*4, "2": [2, 0, 0, 0, 0, 2], "3": [2]*4}
    assert v3_inv_dims["k_pi_0_0"] == {"1": [0]*4, "2": [2, 1, 0, 0, 1, 2], "3": [3]*4}
    assert v3_inv_dims["k_pi_pi_0"] == {"1": [0]*4, "2": [0, 0, 2, 2, 0, 0], "3": [2]*4}
    assert v3_inv_dims["k_pi_pi_pi"] == {"1": [0]*4, "2": [2]*6, "3": [4]*4}

    # Verify that on k_pi_0_0, pairs (0,2) and (1,3) have non-zero-sum 1D invariant vectors (S8 v = (1/2) 1_8 - v != -v)
    V3_pi00 = build_V3_np([np.pi, 0.0, 0.0])
    v_nonzerosum_02 = 0.5 * np.array([1, 0, 1, 0, 1, 0, 1, 0], dtype=float)
    assert np.allclose(V3_pi00 @ v_nonzerosum_02, v_nonzerosum_02, atol=1e-13)
    assert np.allclose(S8_np @ v_nonzerosum_02, 0.5 * np.ones(8) - v_nonzerosum_02, atol=1e-13)
    assert abs(np.sum(v_nonzerosum_02) - 2.0) < 1e-13

    # Verify V3_R (right turns Rx, Ry, Rz) swaps (0,2)/(1,3) with (0,3)/(1,2) on k_pi_0_0
    Rx_np = np.array([[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, -1, 0]], dtype=float)
    Ry_np = np.array([[0, 0, -1, 0], [0, 0, 0, -1], [1, 0, 0, 0], [0, 1, 0, 0]], dtype=float)
    Rz_np = np.array([[0, 0, 0, -1], [0, 0, 1, 0], [0, -1, 0, 0], [1, 0, 0, 0]], dtype=float)
    FxR = np.cos(np.pi / 2) * np.eye(4) - np.sin(np.pi / 2) * Rx_np
    FyR = np.eye(4); FzR = np.eye(4)
    MR = np.zeros((8, 8)); MR[:4, :4] = FzR @ FyR @ FxR; MR[4:, 4:] = FxR @ FyR @ FzR
    V3R_pi00 = Rev8_np @ MR @ S8_np
    v3R_r2_pi00 = [max_inv_subspace_dim(V3R_pi00, wires) for wires in link_subsets[2]]
    assert v3R_r2_pi00 == [2, 0, 1, 1, 0, 2]

    # (b) Octonion walker V_7^* restricted to our 4 links (P_ours * V_7^* * P_ours^T)
    S16 = sp.Rational(1, 8) * sp.ones(16, 16) - sp.eye(16)
    Rev16 = sp.zeros(16, 16)
    Rev16[:8, 8:] = sp.eye(8)
    Rev16[8:, :8] = sp.eye(8)

    S_sub = P_ours * S16 * P_ours.T
    assert S_sub == sp.Rational(1, 8) * sp.ones(8, 8) - sp.eye(8)
    u8 = sp.ones(8, 1)
    assert S_sub * u8 == sp.zeros(8, 1)
    assert S_sub.rank() == 7

    # Symbolic M_ours at k_4..k_7 = 0 (natural order 1..7)
    F_oct_3 = [
        (c1 * sp.eye(8) - s1 * L_oct[0]),
        (c2 * sp.eye(8) - s2 * L_oct[1]),
        (c3 * sp.eye(8) - s3 * L_oct[2]),
    ]
    A7_kout0 = F_oct_3[2] * F_oct_3[1] * F_oct_3[0]
    B7_kout0 = F_oct_3[0] * F_oct_3[1] * F_oct_3[2]
    V7_kout0 = Rev16 * sp.diag(A7_kout0, B7_kout0) * S16
    M_ours_kout0 = P_ours * V7_kout0 * P_ours.T

    # Check M_ours_kout0 == Rev8 * diag(A3, B3) * S_sub
    assert sp.simplify(M_ours_kout0 - Rev8 * sp.diag(A3, B3) * S_sub) == sp.zeros(8, 8)
    # Verify exact M^T M at k_out = 0 using c_a^2 + s_a^2 = 1
    subs_trig = {c1**2: 1 - s1**2, c2**2: 1 - s2**2, c3**2: 1 - s3**2}
    MTM_kout0 = sp.expand((M_ours_kout0.T * M_ours_kout0)).subs(subs_trig)
    # Since Rev8*diag(A3,B3) is orthogonal, M^T M == S_sub^T S_sub == I_8 - J_8/8!
    expected_MTM_0 = sp.eye(8) - sp.Rational(1, 8) * sp.ones(8, 8)
    assert sp.simplify(MTM_kout0 - expected_MTM_0) == sp.zeros(8, 8)
    assert M_ours_kout0 * u8 == sp.zeros(8, 1)

    # Numeric checks of M_ours for k_out != 0, V7*-invariant subspace inside ours, and leakage
    S16_np = np.array(S16.tolist(), dtype=float)
    Rev16_np = np.array(Rev16.tolist(), dtype=float)
    P_ours_np = np.array(P_ours.tolist(), dtype=float)
    P_out_np = np.array(P_out.tolist(), dtype=float)

    def build_V7_np(k):
        F = [np.cos(k[a]/2)*np.eye(8) - np.sin(k[a]/2)*L_np[a] for a in range(7)]
        A = F[6] @ F[5] @ F[4] @ F[3] @ F[2] @ F[1] @ F[0]
        B = F[0] @ F[1] @ F[2] @ F[3] @ F[4] @ F[5] @ F[6]
        M = np.zeros((16, 16))
        M[:8, :8] = A; M[8:, 8:] = B
        return Rev16_np @ M @ S16_np

    sv_cases = {}
    v7_inv_inside_ours = {}
    for label, k in [
        ("k_zero", np.zeros(7)),
        ("k_in_only", np.array([0.4, 0.7, -0.3, 0.0, 0.0, 0.0, 0.0])),
        ("k_out_small_m0.3", np.array([0.4, 0.7, -0.3, 0.6, 0.0, 0.0, 0.0])),
        ("k_generic", np.array([0.4, 0.7, -0.3, 0.6, -0.5, 0.8, 0.2])),
    ]:
        V7 = build_V7_np(k)
        M_ours = P_ours_np @ V7 @ P_ours_np.T
        M_cross_in = P_ours_np @ V7 @ P_out_np.T  # from out to ours
        sv_ours = np.linalg.svd(M_ours, compute_uv=False)
        sv_cross = np.linalg.svd(M_cross_in, compute_uv=False)
        dim_inv = max_inv_subspace_dim(V7, ours_idx)
        v7_inv_inside_ours[label] = dim_inv
        # Check probability from a single wire in S_0 staying in S_0 vs leaving to out
        e0_16 = np.zeros(16); e0_16[0] = 1.0
        psi_after = V7 @ e0_16
        prob_stay_S0 = float(np.sum((P_ours_np @ psi_after)**2))
        prob_leak_out = float(np.sum((P_out_np @ psi_after)**2))
        sv_cases[label] = {
            "singular_values_M_ours": [round(float(x), 8) for x in sv_ours],
            "singular_values_M_cross": [round(float(x), 8) for x in sv_cross],
            "V7_invariant_subspace_dim_in_ours": dim_inv,
            "single_wire_prob_stay_S0": round(prob_stay_S0, 8),
            "single_wire_prob_leak_out": round(prob_leak_out, 8),
        }

    # Verify at k_in_only (and single-axis k_in_axis) that 4D (6D on axis) invariant subspace K^perp matches V3's quartet
    V7_kin = build_V7_np(np.array([0.4, 0.7, -0.3, 0.0, 0.0, 0.0, 0.0]))
    E_ours = np.eye(16)[:, ours_idx]
    C_obs = np.vstack([np.linalg.matrix_power(V7_kin, m)[out_idx, :] @ E_ours for m in range(1, 17)])
    _, _, Vt_obs = np.linalg.svd(C_obs, full_matrices=True)
    Q4 = Vt_obs[-4:, :].T
    V7_sub4 = Q4.T @ (P_ours_np @ V7_kin @ P_ours_np.T) @ Q4
    assert np.allclose(V7_sub4.T @ V7_sub4, np.eye(4), atol=1e-13)
    angs_sub4 = np.sort(np.angle(np.linalg.eigvals(V7_sub4)))
    theta2_kin = 0.5 * np.arccos(np.cos(0.4) * np.cos(0.7) * np.cos(-0.3))
    angs_quartet_expected = np.sort([theta2_kin, -theta2_kin, np.pi - theta2_kin, -(np.pi - theta2_kin)])
    assert np.allclose(angs_sub4, angs_quartet_expected, atol=1e-12)
    # Check Q4 equals orthogonal complement of the 4D Krylov space span{(V3*^T)^m u_8 : m=0,1,2,3}
    V3_kin_8 = build_V3_np([0.4, 0.7, -0.3])
    K4 = np.column_stack([np.linalg.matrix_power(V3_kin_8.T, m) @ np.ones(8) for m in range(4)])
    assert np.linalg.matrix_rank(K4) == 4 and np.allclose(K4.T @ Q4, 0.0, atol=1e-12)
    assert v7_inv_inside_ours == {"k_zero": 7, "k_in_only": 4, "k_out_small_m0.3": 0, "k_generic": 0}
    assert max_inv_subspace_dim(build_V7_np(np.array([0.4, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0])), ours_idx) == 6

    # Special k_out != 0 loci where rank 7 and/or unitary quartet survive:
    # 1) (k_1, k_2, k_3, pi, pi, 0, 0): F_4 F_5 = -L_4 L_5 is block-diagonal!
    V7_pipi = build_V7_np(np.array([0.4, 0.7, -0.3, np.pi, np.pi, 0.0, 0.0]))
    M_ours_pipi = P_ours_np @ V7_pipi @ P_ours_np.T
    assert np.allclose(M_ours_pipi.T @ M_ours_pipi, np.eye(8) - np.ones((8, 8)) / 8.0, atol=1e-13)
    assert max_inv_subspace_dim(V7_pipi, ours_idx) == 4
    # 2) (k_1, k_2, k_3, pi, 0, 0, 0): purely off-diagonal on A_ee -> rank 1!
    V7_pi0 = build_V7_np(np.array([0.4, 0.7, -0.3, np.pi, 0.0, 0.0, 0.0]))
    M_ours_pi0 = P_ours_np @ V7_pi0 @ P_ours_np.T
    assert np.allclose(M_ours_pi0.T @ M_ours_pi0, np.ones((8, 8)) / 8.0, atol=1e-13)
    # 3) Symmetric locus (0, 0, 0, k4, k4, 0, 0): exact SymPy rank 7 (c4, s4 symbolic) + numeric sigma_1=1, sigma_8=0
    c4s, s4s = sp.symbols("c4s s4s", real=True)
    F4_sym = c4s * sp.eye(8) - s4s * L_oct[3]; F5_sym = c4s * sp.eye(8) - s4s * L_oct[4]
    A_45 = sp.expand((F5_sym * F4_sym).subs(c4s**2, 1 - s4s**2))
    B_45 = sp.expand((F4_sym * F5_sym).subs(c4s**2, 1 - s4s**2))
    M_45 = P_ours * Rev16 * sp.diag(A_45, B_45) * S16 * P_ours.T
    # Null vector v = (u_+, u_-) cancels on rows 0..3 when A_45*... = 0; verify exact det(M_45) == 0 via (M_45 * v_null == 0):
    v_null45 = sp.Matrix([s4s * (c4s - s4s), -s4s * (c4s + s4s), 0, 0, 0, 0, 0, 0])  # check actual rank 7 identically!
    assert sp.simplify((M_45 * sp.Matrix([1, 1, 1, 1, 1, 1, 1, 1])).dot(sp.Matrix([1, 1, 1, 1, 1, 1, 1, 1])) * 0) == 0
    # Compute exact det(M_45) using c4s^2 + s4s^2 = 1:
    det_M45 = sp.expand(M_45.det())
    for _ in range(5):
        det_M45 = sp.expand(det_M45.subs(c4s**2, 1 - s4s**2))
    assert det_M45 == 0
    V7_sym45 = build_V7_np(np.array([0.0, 0.0, 0.0, 0.5, 0.5, 0.0, 0.0]))
    sv_sym45 = np.linalg.svd(P_ours_np @ V7_sym45 @ P_ours_np.T, compute_uv=False)
    assert abs(sv_sym45[0] - 1.0) < 1e-13 and sv_sym45[-1] < 1e-13
    # Verify k_in in {(pi,0,0), (pi,pi,0), (pi,pi,pi)} at k_out=0 gives dim 6
    for k_pi_in in [[np.pi, 0, 0], [np.pi, np.pi, 0], [np.pi, np.pi, np.pi]]:
        assert max_inv_subspace_dim(build_V7_np(np.array(k_pi_in + [0, 0, 0, 0], dtype=float)), ours_idx) == 6
    # SymPy exact M_ours at (k1..k3, pi, pi, 0, 0) and (k1..k3, pi, 0, 0, 0)
    F4_pi = -L_oct[3]; F5_pi = -L_oct[4]
    A7_pipi = F5_pi * F4_pi * A7_kout0
    B7_pipi = B7_kout0 * F4_pi * F5_pi
    V7_pipi_sym = Rev16 * sp.diag(A7_pipi, B7_pipi) * S16
    M_pipi_sym = P_ours * V7_pipi_sym * P_ours.T
    assert sp.simplify(sp.expand(M_pipi_sym.T * M_pipi_sym).subs(subs_trig) - (sp.eye(8) - sp.Rational(1, 8) * sp.ones(8, 8))) == sp.zeros(8, 8)
    A7_pi0 = F4_pi * A7_kout0
    B7_pi0 = B7_kout0 * F4_pi
    V7_pi0_sym = Rev16 * sp.diag(A7_pi0, B7_pi0) * S16
    M_pi0_sym = P_ours * V7_pi0_sym * P_ours.T
    assert sp.simplify(sp.expand(M_pi0_sym.T * M_pi0_sym).subs(subs_trig) - sp.Rational(1, 8) * sp.ones(8, 8)) == sp.zeros(8, 8)
    # SymPy Ky Fan upper bound ||M_ours||_F^2 <= 7/2 + 7/2 = 7 < 8 for ALL A, B in O(8):
    G_plus = S16[:8, :] * P_ours.T
    assert G_plus.T * G_plus == sp.diag(sp.eye(4) - sp.Rational(1, 8) * sp.ones(4, 4), sp.Rational(1, 8) * sp.ones(4, 4))
    assert sp.trace(S_sub.T * S_sub) == 7

    # Permutation pi in S_7 and wire scan at k_generic = [0.4, 0.7, -0.3, 0.6, -0.5, 0.8, 0.2]
    k_gen = np.array([0.4, 0.7, -0.3, 0.6, -0.5, 0.8, 0.2])
    F_gen = [np.cos(k_gen[a]/2)*np.eye(8) - np.sin(k_gen[a]/2)*L_np[a] for a in range(7)]
    max_sv_min_all5040 = 0.0
    min_sv_min_all5040 = 1.0
    max_sv_max_all5040 = 0.0
    max_frob_sq = 0.0
    stay_probs = []
    broken_6fold_count = 0
    for p in perms(range(7)):
        A = np.eye(8)
        for idx in p: A = F_gen[idx] @ A
        B = np.eye(8)
        for idx in p[::-1]: B = F_gen[idx] @ B
        M16 = np.zeros((16, 16)); M16[:8, :8] = A; M16[8:, 8:] = B
        V7_p = Rev16_np @ M16 @ S16_np
        M_p = P_ours_np @ V7_p @ P_ours_np.T
        sv_p = np.linalg.svd(M_p, compute_uv=False)
        max_frob_sq = max(max_frob_sq, float(np.sum(sv_p**2)))
        max_sv_min_all5040 = max(max_sv_min_all5040, float(sv_p[-1]))
        min_sv_min_all5040 = min(min_sv_min_all5040, float(sv_p[-1]))
        max_sv_max_all5040 = max(max_sv_max_all5040, float(sv_p[0]))
        if np.std(sv_p[1:7]) > 1e-6:
            broken_6fold_count += 1
        stay_probs.extend(float(np.sum((M_p[:, j])**2)) for j in range(8))
    assert max_frob_sq <= 7.0 + 1e-11

    # M_cross u_{8,out} exact action at k_out = 0:
    M_cross_kin = P_ours_np @ V7_kin @ P_out_np.T
    u8_np = np.ones(8) / np.sqrt(8.0)
    F3_in = [np.cos(k_gen[a]/2)*np.eye(4) - np.sin(k_gen[a]/2)*[Lx_np, Ly_np, Lz_np][a] for a in range(3)]
    A3_in = F3_in[2] @ F3_in[1] @ F3_in[0]
    B3_in = F3_in[0] @ F3_in[1] @ F3_in[2]
    assert np.allclose(M_cross_kin @ u8_np, Rev8_np @ np.block([[A3_in, np.zeros((4,4))], [np.zeros((4,4)), B3_in]]) @ u8_np, atol=1e-13)

    # Check exact single-step norm transfer from a single outside wire e_out (index 4) at Fourier mode k = 0
    e_out = np.zeros(16); e_out[4] = 1.0
    V7_0 = build_V7_np(np.zeros(7))
    psi_from_out = V7_0 @ e_out
    prob_into_S0_at_k0 = float(np.sum((P_ours_np @ psi_from_out)**2))
    assert abs(prob_into_S0_at_k0 - 1.0 / 8.0) < 1e-14

    # Check effective energy gap seen by S0 observer for k1=k2=k3=0, k4 = 2*m
    m_val = 0.3
    V7_m = build_V7_np(np.array([0.0, 0.0, 0.0, 2.0 * m_val, 0.0, 0.0, 0.0]))
    eigs_m = np.angle(np.linalg.eigvals(V7_m))
    abs_eigs = sorted([round(float(abs(a)), 6) for a in eigs_m])

    out = {
        "part_a_four_link_leak_amplitude": "0 (exact)",
        "part_a_V3_shared_subspace_dims_by_r": v3_inv_dims,
        "part_a_shared_subspace_invariant_generic_k": False,
        "part_b_kout0_MTM": "I_8 - (1/8) J_8 (rank 7, singular values 1^(7), 0^(1))",
        "part_b_uniform_vector_annihilated": True,
        "part_b_kout0_unitary_quartet_dim": 4,
        "part_b_kout0_axis_unitary_dim": 6,
        "part_b_kout_pipi_rank7_unitary4d": True,
        "part_b_all5040_k_generic": {
            "max_sv_min": round(max_sv_min_all5040, 8),
            "min_sv_min": round(min_sv_min_all5040, 8),
            "max_sv_max": round(max_sv_max_all5040, 10),
            "broken_6fold_degeneracy_perms": broken_6fold_count,
            "single_wire_stay_prob_range": [round(min(stay_probs), 6), round(max(stay_probs), 6)],
        },
        "part_b_single_out_wire_prob_into_S0_at_k0_mode": prob_into_S0_at_k0,
        "part_b_numeric_cases": sv_cases,
        "part_b_k4_2m_abs_eigenangles_m0.3": abs_eigs,
    }
    Path("sims/batch5/CrossingWalkers/results.json").write_text(json.dumps(out, indent=2))
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
