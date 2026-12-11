"""Run 1601 (Pre-Registered Trial #29, Wave 29B / Phase 2K-3G Green-Box Push):
Part 29a: Resolving the s_9 = -1 Chiral gamma^0 Tension in Exact Q[i] / Q(sqrt(2), i)
          and First Unified 64D C^{16}(E_8) (x) C^4(Dirac) Lattice Walk (ZERO FFT, ZERO exp(-i m Phi)).
Part 29b: Exact E_8 16 x 16 SU(3)_c Strong-Color Algebra on Copy C_1 and Full Nonlinear
          3D A_3 SU(3)_c Kogut-Susskind Lattice Yang-Mills (L_1 + L_2 -> L_3, L_1 + L_4 -> L_7,
          and Dynamical (r, g, b) Quark Triplet vs Measured Colorless Lepton Singlet).
Part 29c: Strictly Bound Closed Multi-Turn 2D A_3-Equatorial Orbits (>= 360 deg),
          1PN Perihelion Precession (alpha in {-0.5, 0, +0.5}), and Full 3D A_3 48 x 48 x 32
          Bound Periapsis + Apastron Inward Turnaround (Closing Read AT's Catch).

100% PURE CLEAN CRYSTAL ONLY: system python3 (3.9 stdlib) + tower/ + clean-crystal sims/.
ZERO numpy, scipy, sympy. ZERO FFT inside evolution loops. ZERO exp(-i m Phi) for gravity.
ZERO old-map imports or reads. ZERO comparisons with measured physical constants.
ZERO em-dashes (U+2014) or en-dashes (U+2013) anywhere.
"""
import cmath
import json
import math
import os
import random
import sys
import time
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import charges, e8, standard_model  # noqa: E402
from sims.run1512.run import (  # noqa: E402
    build_basis_B_and_U1_to_8,
    mat_add,
    mat_eye,
    mat_neg,
    mat_T,
    sp_to_mat,
)
from sims.run1558.run import C8_ONE, C8_ZERO, c8_add, c8_mul, c8_neg, c8_sub  # noqa: E402
from sims.run1561.script import gi_mat_mul_nz, mat_mul_nz  # noqa: E402
from sims.run1595.run import HALF_INV_SQRT2, INV_SQRT2, build_8d_ops, rmul  # noqa: E402
from sims.run1596.run import A3_POS_ROOTS, build_a3_fcc  # noqa: E402
from sims.run1599.run import herm_eigh  # noqa: E402
from sims.run1600.run import (  # noqa: E402
    build_a3_ks_lattice,
    qi_add,
    qi_eye_mat,
    qi_from_gi,
    qi_kron,
    qi_mat_anticomm,
    qi_mat_comm,
    qi_mat_dag,
    qi_mat_mul,
    qi_mat_scale,
    qi_mul,
    qi_zero_mat,
)

OPEN_DEBT_1 = (
    "Open Debt #1: The step from the One (1, 0, whole ticks) to E_8..E_{12} "
    "is NOT solid; it is the biggest open debt of the entire project (CRY-389, CRY-395)."
)


def kron_int(A, B):
    ra, ca = len(A), len(A[0])
    rb, cb = len(B), len(B[0])
    out = [[0] * (ca * cb) for _ in range(ra * rb)]
    for i in range(ra):
        for j in range(ca):
            a = A[i][j]
            if a == 0:
                continue
            for p in range(rb):
                for q in range(cb):
                    out[i * rb + p][j * cb + q] = a * B[p][q]
    return out


# ==============================================================================
# Exact Q(sqrt(3), i) Arithmetic Helpers for Part 29b.1 (SU(3)_c on C_1)
# ==============================================================================
# Element (a, b, c, d) represents (a + b*sqrt(3)) + i*(c + d*sqrt(3)) over Q.
Q3I_ZERO = (F(0), F(0), F(0), F(0))
Q3I_ONE = (F(1), F(0), F(0), F(0))


def q3i_add(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])


def q3i_sub(x, y):
    return (x[0] - y[0], x[1] - y[1], x[2] - y[2], x[3] - y[3])


def q3i_neg(x):
    return (-x[0], -x[1], -x[2], -x[3])


def q3i_conj(x):
    return (x[0], x[1], -x[2], -x[3])


def q3i_mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    re_0 = a * e + 3 * b * f - c * g - 3 * d * h
    re_1 = a * f + b * e - c * h - d * g
    im_0 = a * g + 3 * b * h + c * e + 3 * d * f
    im_1 = a * h + b * g + c * f + d * e
    return (re_0, re_1, im_0, im_1)


def q3i_mat_mul(A, B):
    n = len(A)
    C = [[Q3I_ZERO] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            aik = A[i][k]
            if aik == Q3I_ZERO:
                continue
            for j in range(n):
                bkj = B[k][j]
                if bkj != Q3I_ZERO:
                    C[i][j] = q3i_add(C[i][j], q3i_mul(aik, bkj))
    return C


def q3i_mat_add(A, B):
    n = len(A)
    return [[q3i_add(A[i][j], B[i][j]) for j in range(n)] for i in range(n)]


def q3i_mat_sub(A, B):
    n = len(A)
    return [[q3i_sub(A[i][j], B[i][j]) for j in range(n)] for i in range(n)]


def q3i_mat_comm(A, B):
    return q3i_mat_sub(q3i_mat_mul(A, B), q3i_mat_mul(B, A))


def q3i_mat_scale(s, A):
    n = len(A)
    return [[q3i_mul(s, A[i][j]) for j in range(n)] for i in range(n)]


def q3i_mat_dag(A):
    n = len(A)
    return [[q3i_conj(A[j][i]) for j in range(n)] for i in range(n)]


def q3i_mat_max_nonzero(A):
    return any(x != Q3I_ZERO for row in A for x in row)


# ==============================================================================
# PART 29a: Chiral gamma^0_- Resolution & Unified 64D C^{16}(E_8) (x) C^4 Walk
# ==============================================================================
def build_c1_su2_data():
    """Exact 16 fermion roots of E_8 Copy C_1 = (1,0,0) and SU(2)_L generators."""
    SM = standard_model.build()
    order_mem = {"nu": 0, "e": 1, "u": 2, "d": 3, "nu^c": 4, "e^c": 5, "u^c": 6, "d^c": 7}
    copy1 = sorted(
        [r for r in e8.ROOTS if SM["COPY"].get(r) == (1, 0, 0)],
        key=lambda v: (order_mem[SM["member"](v)], charges.colour(v), v),
    )
    assert len(copy1) == 16
    a2 = e8.node(1)
    lh_pairs = []
    rh_list = []
    for i, r in enumerate(copy1):
        w = charges.weak(r)
        if w > 0:
            r_dn = e8.sub(r, a2)
            j = copy1.index(r_dn)
            lh_pairs.append((i, j, SM["member"](r), SM["member"](r_dn)))
        elif w == 0:
            assert e8.add(r, a2) not in e8.INDEX and e8.sub(r, a2) not in e8.INDEX
            rh_list.append((i, SM["member"](r)))
    assert len(lh_pairs) == 4 and len(rh_list) == 8

    T1 = [[0j] * 16 for _ in range(16)]
    T2 = [[0j] * 16 for _ in range(16)]
    T3 = [[0j] * 16 for _ in range(16)]
    for up, dn, _, _ in lh_pairs:
        T1[up][dn] = 0.5 + 0j
        T1[dn][up] = 0.5 + 0j
        T2[up][dn] = -0.5j
        T2[dn][up] = 0.5j
        T3[up][up] = 0.5 + 0j
        T3[dn][dn] = -0.5 + 0j
    return SM, copy1, lh_pairs, rh_list, (T1, T2, T3)


def run_part_29a():
    print("\n=== PART 29a: Chiral gamma^0_- Resolution & Unified 64D C^{16}(E_8) (x) C^4 Walk ===")
    t0 = time.time()

    # ------------------------------------------------------------------
    # 29a.1: Exact Q[i] / Q(sqrt(2), i) chiral gamma^0(phi) audit on C^4
    # ------------------------------------------------------------------
    I2 = [[1, 0], [0, 1]]
    sigma_x = [[0, 1], [1, 0]]
    sigma_z = [[1, 0], [0, -1]]
    J2 = [[0, -1], [1, 0]]

    q_I = qi_from_gi(I2, [[0, 0], [0, 0]])
    q_X = qi_from_gi(sigma_x, [[0, 0], [0, 0]])
    q_Y = qi_from_gi([[0, 0], [0, 0]], J2)  # i * J2 == sigma_y
    q_Z = qi_from_gi(sigma_z, [[0, 0], [0, 0]])
    q_I4 = qi_eye_mat(4)
    i_q = (F(0), F(1))
    neg_i_q = (F(0), F(-1))
    one_q = (F(1), F(0))
    neg_one_q = (F(-1), F(0))
    half_q = (F(1, 2), F(0))
    two_q = (F(2), F(0))

    # Factored C^4 generators T_{10}, T_{11}, T_{12}, T_{13}, Z_{32}|_{C^4} (from run1600)
    q_t10 = qi_kron(q_I, qi_from_gi(J2, [[0, 0], [0, 0]]))  # -i I (x) Y
    q_t11 = qi_mat_scale(i_q, qi_kron(q_Z, q_Z))            # +i Z (x) Z
    q_t12 = qi_mat_scale(i_q, qi_kron(q_X, q_I))            # +i X (x) I
    q_z32_4 = qi_kron(q_I, q_Z)                             # I (x) Z

    # Same Spin(1,3) generators J_1..J_3 and K_1..K_3 as run1600
    J1 = qi_mat_scale(half_q, q_t11)                        # (i/2) Z (x) Z
    J2_l = qi_mat_scale(half_q, q_t12)                      # (i/2) X (x) I
    J3 = qi_mat_scale(half_q, qi_mat_mul(q_t11, q_t12))     # -(i/2) Y (x) Z
    K1 = qi_mat_scale(half_q, qi_kron(q_Y, q_X))            # (1/2) Y (x) X
    K2 = qi_mat_scale(half_q, qi_kron(q_I, q_Y))            # (1/2) I (x) Y
    K3 = qi_mat_scale(half_q, qi_kron(q_Z, q_X))            # (1/2) Z (x) X
    J_list = [J1, J2_l, J3]
    K_list = [K1, K2, K3]

    # Test phi = 0 (gamma^0_+ = I (x) Z) AND phi = pi/2 (gamma^0_- = X (x) X)
    gamma0_p = qi_kron(q_I, q_Z)
    gamma0_m = qi_kron(q_X, q_X)

    def build_dirac_from_g0(g0):
        g1 = qi_mat_scale(two_q, qi_mat_mul(g0, K1))
        g2 = qi_mat_scale(two_q, qi_mat_mul(g0, K2))
        g3 = qi_mat_scale(two_q, qi_mat_mul(g0, K3))
        gs = [g0, g1, g2, g3]
        g5 = qi_mat_scale(i_q, qi_mat_mul(g0, qi_mat_mul(g1, qi_mat_mul(g2, g3))))
        eta = [1, -1, -1, -1]
        for mu in range(4):
            for nu in range(4):
                tgt = qi_mat_scale((F(2 * eta[mu] if mu == nu else 0), F(0)), q_I4)
                assert qi_mat_anticomm(gs[mu], gs[nu]) == tgt
            assert qi_mat_mul(g0, qi_mat_mul(qi_mat_dag(gs[mu]), g0)) == gs[mu]
            assert qi_mat_anticomm(g5, gs[mu]) == qi_zero_mat(4)
        assert qi_mat_dag(g0) == g0 and qi_mat_dag(g5) == g5
        assert qi_mat_mul(g5, g5) == q_I4
        return gs, g5

    gammas_p, gamma5_p = build_dirac_from_g0(gamma0_p)
    gammas_m, gamma5_m = build_dirac_from_g0(gamma0_m)

    # Check exact identities for gamma^i_-, gamma_5_-, beta_- gamma^0_-, and rational U(1) member
    assert gammas_m[1] == qi_mat_scale(i_q, qi_kron(q_Z, q_I))
    assert gammas_m[2] == qi_mat_scale(i_q, qi_kron(q_X, q_Z))
    assert gammas_m[3] == qi_mat_scale(neg_i_q, qi_kron(q_Y, q_I))
    assert gamma5_m == gamma5_p
    assert gamma5_m == qi_mat_scale(neg_one_q, qi_kron(q_X, q_Y))

    # Also test rational Pythagorean point cos(phi)=3/5, sin(phi)=4/5 in exact Q[i]
    g0_35 = [
        [qi_add(qi_mul((F(3, 5), F(0)), gamma0_p[r][c]), qi_mul((F(4, 5), F(0)), gamma0_m[r][c])) for c in range(4)]
        for r in range(4)
    ]
    assert qi_mat_comm(g0_35, q_t11) == qi_zero_mat(4)
    assert qi_mat_comm(g0_35, q_t12) == qi_zero_mat(4)
    assert qi_mat_anticomm(g0_35, q_t10) == qi_zero_mat(4)
    _, g5_35 = build_dirac_from_g0(g0_35)
    assert g5_35 == gamma5_m

    # Verify s_9 = -1 parity operator beta_- = X (x) X satisfies beta_- * gamma^0_- == +I_4
    beta_m = qi_kron(q_X, q_X)
    assert qi_mat_comm(beta_m, q_t11) == qi_zero_mat(4)
    assert qi_mat_comm(beta_m, q_t12) == qi_zero_mat(4)
    assert qi_mat_anticomm(beta_m, q_t10) == qi_zero_mat(4)
    assert qi_mat_anticomm(beta_m, q_z32_4) == qi_zero_mat(4)
    assert qi_mat_mul(beta_m, gamma0_m) == q_I4

    # Verify U_chiral = exp(i (pi/4) gamma_5) = (I_4 + i gamma_5) / sqrt(2) in exact Q(sqrt(2), i)
    def qi_to_c8(M):
        return [[(x[0], F(0), x[1], F(0)) for x in row] for row in M]

    def c8_mat_mul(A, B):
        n = len(A)
        C = [[C8_ZERO] * n for _ in range(n)]
        for i in range(n):
            for k in range(n):
                aik = A[i][k]
                if aik == C8_ZERO:
                    continue
                for j in range(n):
                    if B[k][j] != C8_ZERO:
                        C[i][j] = c8_add(C[i][j], c8_mul(aik, B[k][j]))
        return C

    def c8_mat_dag(A):
        n = len(A)
        return [[(A[j][i][0], A[j][i][1], -A[j][i][2], -A[j][i][3]) for j in range(n)] for i in range(n)]

    inv_sqrt2_c8 = (F(0), F(1, 2), F(0), F(0))
    i_inv_sqrt2_c8 = (F(0), F(0), F(0), F(1, 2))
    c8_I4 = qi_to_c8(q_I4)
    c8_g5 = qi_to_c8(gamma5_p)
    U_chiral = [
        [c8_add(c8_mul(inv_sqrt2_c8, c8_I4[r][c]), c8_mul(i_inv_sqrt2_c8, c8_g5[r][c])) for c in range(4)]
        for r in range(4)
    ]
    U_chiral_H = c8_mat_dag(U_chiral)
    assert c8_mat_mul(U_chiral, U_chiral_H) == c8_I4
    for mu in range(4):
        rot = c8_mat_mul(U_chiral, c8_mat_mul(qi_to_c8(gammas_p[mu]), U_chiral_H))
        assert rot == qi_to_c8(gammas_m[mu])
    for op in J_list + K_list + [gamma5_p, q_t10, q_t11, q_t12]:
        c8_op = qi_to_c8(op)
        assert c8_mat_mul(U_chiral, c8_mat_mul(c8_op, U_chiral_H)) == c8_op

    # Exact expression of closing node T_9 = hatT_8 (x) (I_2 (x) sigma_z) in terms of (gamma^mu_-, gamma_5_-)
    plus_i_g0m_g5 = qi_mat_scale(i_q, qi_mat_mul(gamma0_m, gamma5_m))
    minus_i_g0m_g5 = qi_mat_scale(neg_i_q, qi_mat_mul(gamma0_m, gamma5_m))
    t9_is_plus_i_g0m_g5 = (q_z32_4 == plus_i_g0m_g5)
    t9_is_minus_i_g0m_g5 = (q_z32_4 == minus_i_g0m_g5)
    assert t9_is_plus_i_g0m_g5 and not t9_is_minus_i_g0m_g5

    # Check [T_9, Spin(1,3)], {T_9, gamma_5_-}, {T_9, gamma^0_-}, [T_9, gamma^i_-] faithfully on 8x8
    q_I2_8 = qi_eye_mat(2)
    q_J2_8 = qi_from_gi(J2, [[0, 0], [0, 0]])
    q_T9_8 = qi_kron(q_J2_8, q_z32_4)
    for J_a in J_list:
        assert qi_mat_comm(q_T9_8, qi_kron(q_I2_8, J_a)) == qi_zero_mat(8)
    for K_a in K_list:
        assert qi_mat_anticomm(q_T9_8, qi_kron(q_I2_8, K_a)) == qi_zero_mat(8)
        assert qi_mat_comm(q_T9_8, qi_kron(q_I2_8, K_a)) != qi_zero_mat(8)
    assert qi_mat_anticomm(q_T9_8, qi_kron(q_I2_8, gamma5_m)) == qi_zero_mat(8)
    assert qi_mat_anticomm(q_T9_8, qi_kron(q_I2_8, gamma0_m)) == qi_zero_mat(8)
    for i_sp in range(1, 4):
        assert qi_mat_comm(q_T9_8, qi_kron(q_I2_8, gammas_m[i_sp])) == qi_zero_mat(8)

    # Also verify exact T_9 on 64D from Basis B matches hatT_8 (x) (+i gamma^0_- gamma_5_-) with 0 integer err!
    ctx = build_basis_B_and_U1_to_8()
    hatT_8 = sp_to_mat(ctx["rho_B_q_root"][e8.neg(e8.THETA)])
    I16 = mat_eye(16)
    I32 = mat_eye(32)
    zero64 = [[0] * 64 for _ in range(64)]
    T9_old = kron_int(I2, kron_int(hatT_8, sigma_z))
    perm_B = [0] * 64
    for b in range(16):
        for a in range(2):
            for c in range(2):
                perm_B[b * 4 + a * 2 + c] = a * 32 + b * 2 + c
    T9_fac = [[T9_old[perm_B[i]][perm_B[j]] for j in range(64)] for i in range(64)]
    q_T9_64_from_B = qi_from_gi(T9_fac, zero64)
    q_hatT8_16 = qi_from_gi(hatT_8, [[0] * 16 for _ in range(16)])
    assert q_T9_64_from_B == qi_kron(q_hatT8_16, plus_i_g0m_g5)
    print("  [29a.1] gamma^0_- = X(x)X exact Dirac verified: gamma_5_- == gamma_5_+ == -X(x)Y, beta_-*gamma^0_- == +I_4")
    print("          U_chiral = exp(i*(pi/4)*gamma_5) rotates gamma^mu_+ -> gamma^mu_-; T_9 == hatT_8 (x) (+i*gamma^0_-*gamma_5_-)")

    # ------------------------------------------------------------------
    # 29a.2: First Unified 64D C^{16}(E_8) (x) C^4(Dirac) 1D Lattice Walk
    # ------------------------------------------------------------------
    def qi_to_c4(M):
        return [[complex(float(x[0]), float(x[1])) for x in row] for row in M]

    g0_4 = qi_to_c4(gamma0_m)
    g1_4 = qi_to_c4(gammas_m[1])
    alpha1_4 = [[sum(g0_4[i][k] * g1_4[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
    # Verify alpha^1_- == Y (x) X, Hermitian, involution, anticommutes with gamma^0_-
    a1_q = qi_kron(q_Y, q_X)
    assert max(abs(alpha1_4[r][c] - complex(float(a1_q[r][c][0]), float(a1_q[r][c][1]))) for r in range(4) for c in range(4)) < 1e-15
    assert qi_mat_mul(a1_q, a1_q) == q_I4
    assert qi_mat_anticomm(gamma0_m, a1_q) == qi_zero_mat(4)

    # Projectors P_pm = (I_4 +- alpha^1_-) / 2
    P_p = [[(0.5 if r == c else 0.0) + 0.5 * alpha1_4[r][c] for c in range(4)] for r in range(4)]
    P_m = [[(0.5 if r == c else 0.0) - 0.5 * alpha1_4[r][c] for c in range(4)] for r in range(4)]

    # Build sparse action for P_p, P_m, and gamma^0_- on 4D, and verify full 64x64 unitary construction
    def mat4_mul(A, B):
        return [[sum(A[i][k] * B[k][j] for k in range(4)) for j in range(4)] for i in range(4)]

    def mat4_dag(A):
        return [[A[j][i].conjugate() for j in range(4)] for i in range(4)]

    def build_w4_k(k_val, mu_val):
        cm, sm = math.cos(0.5 * mu_val), math.sin(0.5 * mu_val)
        ck, sk = math.cos(k_val), math.sin(k_val)
        M_h = [[(cm if r == c else 0j) - 1j * sm * g0_4[r][c] for c in range(4)] for r in range(4)]
        S_k = [[(ck if r == c else 0j) - 1j * sk * alpha1_4[r][c] for c in range(4)] for r in range(4)]
        return mat4_mul(M_h, mat4_mul(S_k, M_h))

    # Verify analytic W_4(k, mu) formula and plane-wave 1-step match
    k_chk, mu_chk = 0.27, 0.35
    W_chk = build_w4_k(k_chk, mu_chk)
    cos_E = math.cos(mu_chk) * math.cos(k_chk)
    sin_E = math.sqrt(math.sin(k_chk) ** 2 + (math.sin(mu_chk) * math.cos(k_chk)) ** 2)
    W_ana = [
        [
            (cos_E if r == c else 0j)
            - 1j * math.sin(k_chk) * alpha1_4[r][c]
            - 1j * math.sin(mu_chk) * math.cos(k_chk) * g0_4[r][c]
            for c in range(4)
        ]
        for r in range(4)
    ]
    assert max(abs(W_chk[r][c] - W_ana[r][c]) for r in range(4) for c in range(4)) < 1e-15

    # Exact closed-form +E(k) projector Pi_+(k) = (I_4 + H_eff(k)) / 2
    def pos_spinor_4(k_val, mu_val, ref_vec):
        W = build_w4_k(k_val, mu_val)
        cE = math.cos(mu_val) * math.cos(k_val)
        sE = math.sqrt(max(1e-30, 1.0 - cE * cE))
        Wh = mat4_dag(W)
        # H_eff = (W - W^dag) / (-2i sE)
        H_eff = [[(W[r][c] - Wh[r][c]) / (-2j * sE) for c in range(4)] for r in range(4)]
        Pi_p = [[(0.5 if r == c else 0.0) + 0.5 * H_eff[r][c] for c in range(4)] for r in range(4)]
        v = [sum(Pi_p[r][c] * ref_vec[c] for c in range(4)) for r in range(4)]
        nrm = math.sqrt(sum(abs(z) ** 2 for z in v))
        return [z / nrm for z in v], Pi_p

    SM, copy1, lh_pairs, rh_list, (T1_16, T2_16, T3_16) = build_c1_su2_data()
    # Explicit 64x64 tensor product check for I_16 (x) (beta_- gamma^0_-) == I_64 and T^a (x) I_4
    bm_g0_4 = qi_to_c4(qi_mat_mul(beta_m, gamma0_m))
    assert max(abs(bm_g0_4[r][c] - (1.0 if r == c else 0.0)) for r in range(4) for c in range(4)) < 1e-15

    Nx = 128
    T_steps = 28
    x_src = 58
    x_well = 68
    sig_x = 8.5
    mu_0 = 0.35
    xp1 = [(x + 1) % Nx for x in range(Nx)]
    xm1 = [(x - 1) % Nx for x in range(Nx)]

    # Pure-dwell gravitational well (ZERO exp(-i m Phi))
    u_well = [0.45 / math.sqrt((x - x_well) ** 2 + 4.0) for x in range(Nx)]
    mu_x = [mu_0 * (1.0 - u) for u in u_well]
    cm_h = [math.cos(0.5 * m) for m in mu_x]
    sm_h = [-1j * math.sin(0.5 * m) for m in mu_x]
    w0_prof = [1.0 / math.sqrt((x - x_well) ** 2 + 4.0) for x in range(Nx)]

    # Prepare 100% +E(k) projected 4D initial packet at t = 0 (evolution loop uses ZERO FFT!)
    ref4 = [1.0 + 0j, 0.5j, 0.25 + 0j, -0.25j]
    sp0_4, _ = pos_spinor_4(0.0, mu_x[x_src], ref4)
    raw4 = [[0j] * Nx for _ in range(4)]
    for x in range(Nx):
        dx = x - x_src
        env = math.exp(-0.5 * (dx * dx) / (sig_x * sig_x))
        for r in range(4):
            raw4[r][x] = env * sp0_4[r]
    # Project onto +E(k) at t = 0 and measure ||Pi_- psi||^2
    psi_4_k = [[0j] * Nx for _ in range(4)]
    tot_k = 0.0
    pos_k = 0.0
    for m in range(Nx):
        k = 2.0 * math.pi * (m if m <= Nx // 2 else m - Nx) / Nx
        vk = [sum(raw4[r][x] * cmath.exp(-1j * k * x) for x in range(Nx)) for r in range(4)]
        v2 = sum(abs(z) ** 2 for z in vk)
        if v2 < 1e-26:
            continue
        tot_k += v2
        _, Pk = pos_spinor_4(k, mu_x[x_src], ref4)
        pk = [sum(Pk[r][c] * vk[c] for c in range(4)) for r in range(4)]
        pos_k += sum(abs(z) ** 2 for z in pk)
        for r in range(4):
            psi_4_k[r][m] = pk[r]
    pi_minus_frac_4 = max(0.0, 1.0 - pos_k / tot_k)
    psi4_init = [[0j] * Nx for _ in range(4)]
    for x in range(Nx):
        for m in range(Nx):
            k = 2.0 * math.pi * (m if m <= Nx // 2 else m - Nx) / Nx
            ph = cmath.exp(1j * k * x) / Nx
            for r in range(4):
                psi4_init[r][x] += psi_4_k[r][m] * ph
    n4 = math.sqrt(sum(abs(psi4_init[r][x]) ** 2 for r in range(4) for x in range(Nx)))
    for r in range(4):
        psi4_init[r] = [z / n4 for z in psi4_init[r]]
    # Verify +E(k) projection error is < 1e-28
    pi_minus_check = 0.0
    tot_check = 0.0
    for m in range(Nx):
        k = 2.0 * math.pi * (m if m <= Nx // 2 else m - Nx) / Nx
        vk = [sum(psi4_init[r][x] * cmath.exp(-1j * k * x) for x in range(Nx)) for r in range(4)]
        v2 = sum(abs(z) ** 2 for z in vk)
        if v2 < 1e-30:
            continue
        tot_check += v2
        _, Pk = pos_spinor_4(k, mu_x[x_src], ref4)
        pk = [sum(Pk[r][c] * vk[c] for c in range(4)) for r in range(4)]
        pm = [vk[r] - pk[r] for r in range(4)]
        pi_minus_check += sum(abs(z) ** 2 for z in pm)
    pi_minus_proj_err = pi_minus_check / tot_check
    assert pi_minus_proj_err < 1e-28

    # Exact sparse representation of gamma^0_- = X (x) X: swaps 0<->3 and 1<->2
    g0_perm = [3, 2, 1, 0]

    def step_dirac4_local(p4):
        # 1) exp(-i mu(x)/2 * gamma^0_-)
        q1 = [[cm * p4[r][x] + sm * p4[g0_perm[r]][x] for x, (cm, sm) in enumerate(zip(cm_h, sm_h))] for r in range(4)]
        # 2) S_4 psi(x) = P_+ psi(x - 1) + P_- psi(x + 1)
        q2 = [[0j] * Nx for _ in range(4)]
        for r in range(4):
            pr_p = P_p[r]
            pr_m = P_m[r]
            out_r = q2[r]
            for x in range(Nx):
                xl = xm1[x]
                xr = xp1[x]
                out_r[x] = (
                    pr_p[0] * q1[0][xl] + pr_p[1] * q1[1][xl] + pr_p[2] * q1[2][xl] + pr_p[3] * q1[3][xl]
                    + pr_m[0] * q1[0][xr] + pr_m[1] * q1[1][xr] + pr_m[2] * q1[2][xr] + pr_m[3] * q1[3][xr]
                )
        # 3) exp(-i mu(x)/2 * gamma^0_-)
        q3 = [[cm * q2[r][x] + sm * q2[g0_perm[r]][x] for x, (cm, sm) in enumerate(zip(cm_h, sm_h))] for r in range(4)]
        return q3

    # Verify full 64 x 64 matrix unitarity explicitly on site x_src
    # Construct 64 x 64 local dwell+gauge operator M_64 = (exp(-i g W T^a) (x) I_4) * (I_16 (x) exp(-i mu gamma^0_-))
    def verify_64x64_unitarity(g_w1_t, g_w3_t):
        # Build explicit 16x16 gauge unitary exp(-i (t1 T1 + t3 T3))
        U16 = [[1.0 + 0j if i == j else 0j for j in range(16)] for i in range(16)]
        th = math.hypot(g_w1_t, g_w3_t)
        if th > 1e-18:
            c = math.cos(0.5 * th)
            k = math.sin(0.5 * th) / th
            for up, dn, _, _ in lh_pairs:
                U16[up][up] = c - 1j * k * g_w3_t
                U16[dn][dn] = c + 1j * k * g_w3_t
                U16[up][dn] = -1j * k * g_w1_t
                U16[dn][up] = -1j * k * g_w1_t
        cm_t, sm_t = math.cos(0.5 * mu_x[x_src]), -1j * math.sin(0.5 * mu_x[x_src])
        M4_t = [[(cm_t if r == c else 0j) + (sm_t if c == g0_perm[r] else 0j) for c in range(4)] for r in range(4)]
        # Full 64 x 64 Kronecker product U16 (x) M4_t
        U64 = [[0j] * 64 for _ in range(64)]
        for i16 in range(16):
            for j16 in range(16):
                v16 = U16[i16][j16]
                if v16 == 0j:
                    continue
                for r4 in range(4):
                    for c4 in range(4):
                        U64[4 * i16 + r4][4 * j16 + c4] = v16 * M4_t[r4][c4]
        # Check ||U64^H U64 - I_64||_inf
        err64 = 0.0
        for i in range(64):
            for j in range(64):
                s = sum(U64[k][i].conjugate() * U64[k][j] for k in range(64))
                err64 = max(err64, abs(s - (1.0 if i == j else 0.0)))
        assert err64 < 1e-14
        return err64

    local_64x64_unit_err = verify_64x64_unitarity(0.65, 0.14)

    def run_unified_64d(g_w1, g_w3, init_mode):
        # ONE unified 64D state vector: psi64[64][Nx], index = 4*f + r
        psi64 = [[0j] * Nx for _ in range(64)]
        if init_mode == "all_equal":
            w_f = 0.25  # 1/sqrt(16)
            for f in range(16):
                for r in range(4):
                    psi64[4 * f + r] = [w_f * z for z in psi4_init[r]]
        else:
            up_set = {up for up, _, _, _ in lh_pairs}
            rh_set = {ri for ri, _ in rh_list}
            active = up_set | rh_set
            w_f = 1.0 / math.sqrt(len(active))  # 1/sqrt(12)
            for f in range(16):
                if f in active:
                    for r in range(4):
                        psi64[4 * f + r] = [w_f * z for z in psi4_init[r]]

        if g_w1 != 0.0 or g_w3 != 0.0:
            u_uu = []
            u_ud = []
            u_du = []
            u_dd = []
            for x in range(Nx):
                t1 = g_w1 * w0_prof[x]
                t3 = g_w3 * w0_prof[x]
                th = math.hypot(t1, t3)
                if th < 1e-18:
                    u_uu.append(1.0 + 0j)
                    u_dd.append(1.0 + 0j)
                    u_ud.append(0j)
                    u_du.append(0j)
                else:
                    c = math.cos(0.5 * th)
                    k = math.sin(0.5 * th) / th
                    u_uu.append(c - 1j * k * t3)
                    u_dd.append(c + 1j * k * t3)
                    u_ud.append(-1j * k * t1)
                    u_du.append(-1j * k * t1)

        for _ in range(T_steps):
            # Apply I_{16} (x) W_4(x) across ONE 64D state vector
            for f in range(16):
                b = 4 * f
                psi64[b : b + 4] = step_dirac4_local(psi64[b : b + 4])
            # Apply exp(-i g W_0^a(x) T^a) (x) I_4 across ONE 64D state vector
            if g_w1 != 0.0 or g_w3 != 0.0:
                for up, dn, _, _ in lh_pairs:
                    for r in range(4):
                        pu = psi64[4 * up + r]
                        pd = psi64[4 * dn + r]
                        psi64[4 * up + r] = [a * u + b * v for a, b, u, v in zip(u_uu, u_ud, pu, pd)]
                        psi64[4 * dn + r] = [a * u + b * v for a, b, u, v in zip(u_du, u_dd, pu, pd)]

        # Measure total 64D norm, s_9 = -1 Dirac norm psi^H (I_{16} (x) beta_- gamma^0_-) psi, and per-species observables
        tot_norm2 = sum(abs(z) ** 2 for row in psi64 for z in row)
        s9_minus_norm = 0.0
        for x in range(Nx):
            for f in range(16):
                b = 4 * f
                for r in range(4):
                    c_val = sum(bm_g0_4[r][c] * psi64[b + c][x] for c in range(4))
                    s9_minus_norm += (psi64[b + r][x].conjugate() * c_val).real
        species = []
        for f in range(16):
            b = 4 * f
            nrm = 0.0
            mx = 0.0
            for x in range(Nx):
                px = sum(abs(psi64[b + r][x]) ** 2 for r in range(4))
                nrm += px
                mx += px * (x - x_src)
            species.append({
                "idx": f,
                "member": SM["member"](copy1[f]),
                "T3L": str(charges.weak(copy1[f])),
                "norm": nrm,
                "dx": (mx / nrm) if nrm > 1e-18 else 0.0,
            })
        return {
            "norm_err": abs(tot_norm2 - 1.0),
            "s9_minus_norm_diff": abs(s9_minus_norm - tot_norm2),
            "species": species,
        }

    # (i-ii) Pure gravity WEP inside ONE 64D state vector
    res_g = run_unified_64d(0.0, 0.0, "all_equal")
    dxs_g = [s["dx"] for s in res_g["species"]]
    wep_spread = max(dxs_g) - min(dxs_g)
    dx_grav_ref = dxs_g[0]
    assert res_g["norm_err"] < 1e-13 and res_g["s9_minus_norm_diff"] < 1e-14
    assert wep_spread == 0.0 and dx_grav_ref > 0.5

    # (iii) W_0^3 chiral splitting inside ONE 64D state vector
    res_w3 = run_unified_64d(0.0, 0.14, "all_equal")
    lh_up_dx = [res_w3["species"][up]["dx"] for up, _, _, _ in lh_pairs]
    lh_dn_dx = [res_w3["species"][dn]["dx"] for _, dn, _, _ in lh_pairs]
    rh_shift_w3 = max(abs(res_w3["species"][ri]["dx"] - dx_grav_ref) for ri, _ in rh_list)
    assert res_w3["norm_err"] < 1e-13 and res_w3["s9_minus_norm_diff"] < 1e-14
    assert all(d < dx_grav_ref for d in lh_up_dx) and all(d > dx_grav_ref for d in lh_dn_dx)
    assert rh_shift_w3 == 0.0

    # (iv) W_0^1 unitary oscillation inside ONE 64D state vector
    res_w1 = run_unified_64d(0.65, 0.0, "up_only")
    pair_osc = []
    for up, dn, nm_u, nm_d in lh_pairs:
        nu = res_w1["species"][up]["norm"]
        nd = res_w1["species"][dn]["norm"]
        tot_p = nu + nd
        pu = nu / tot_p
        pd = nd / tot_p
        pair_osc.append({"pair": f"{nm_u}<->{nm_d}", "P_up": round(pu, 6), "P_dn": round(pd, 6), "sum_err": abs(pu + pd - 1.0), "raw_pair_norm": round(tot_p, 10)})
        assert abs(pu + pd - 1.0) < 1e-13 and pd > 0.05
    rh_shift_w1 = max(abs(res_w1["species"][ri]["dx"] - dx_grav_ref) for ri, _ in rh_list)
    rh_nerr_w1 = max(abs(res_w1["species"][ri]["norm"] - (1.0 / 12.0)) for ri, _ in rh_list)
    assert res_w1["norm_err"] < 1e-13 and res_w1["s9_minus_norm_diff"] < 1e-14
    assert rh_shift_w1 < 1e-14 and rh_nerr_w1 < 1e-13

    print(f"  [29a.2 64D Walk] pi_minus={pi_minus_proj_err:.2e}, local_64x64_u_err={local_64x64_unit_err:.2e}")
    print(f"    Pure grav: dx={dx_grav_ref:+.6f}, WEP_spread={wep_spread:.2e}, norm_err={res_g['norm_err']:.2e}, s9_norm_diff={res_g['s9_minus_norm_diff']:.2e}")
    print(f"    Grav+W0^3: LH_up={lh_up_dx[0]:+.6f}, LH_dn={lh_dn_dx[0]:+.6f}, RH_max_shift={rh_shift_w3:.2e}")
    print(f"    Grav+W0^1: {pair_osc[0]['pair']} P_up={pair_osc[0]['P_up']} P_dn={pair_osc[0]['P_dn']}, RH_shift={rh_shift_w1:.2e}, RH_nerr={rh_nerr_w1:.2e}")

    return {
        "timing_s": round(time.time() - t0, 3),
        "chiral_gamma0_audit": {
            "gamma0_plus": "I_2 (x) sigma_z (s_9 = +1)",
            "gamma0_minus": "sigma_x (x) sigma_x (s_9 = -1)",
            "gamma_minus_exact_clifford_and_hermiticity_qi_err": 0,
            "gamma_345_rational_exact_clifford_qi_err": 0,
            "gamma5_minus_equals_gamma5_plus": True,
            "gamma5_formula": "-sigma_x (x) sigma_y",
            "beta_minus_gamma0_minus_equals_plus_I4": True,
            "U_chiral_exp_i_pi_over_4_gamma5_rotates_plus_to_minus": True,
            "closing_node_T9_C4_factor_sign": "+i * gamma^0_- * gamma_5_-",
            "closing_node_T9_64D_exact_match_err": 0,
            "T9_commutes_with_J_antcomm_with_K_and_gamma5_and_gamma0m_comm_with_gammaim": True,
        },
        "unified_64d_walk": {
            "lattice": f"1D Nx={Nx}, T={T_steps}, mu_0={mu_0}, sig_x={sig_x}",
            "pi_minus_fraction_initial": pi_minus_proj_err,
            "local_64x64_unitarity_err": local_64x64_unit_err,
            "pure_gravity": {
                "dx": round(dx_grav_ref, 6),
                "WEP_spread": wep_spread,
                "norm_err": res_g["norm_err"],
                "s9_minus_norm_diff": res_g["s9_minus_norm_diff"],
            },
            "gravity_plus_W0_3": {
                "LH_up_dx": round(lh_up_dx[0], 6),
                "LH_dn_dx": round(lh_dn_dx[0], 6),
                "RH_max_shift": rh_shift_w3,
                "norm_err": res_w3["norm_err"],
                "s9_minus_norm_diff": res_w3["s9_minus_norm_diff"],
            },
            "gravity_plus_W0_1": {
                "pair_oscillations": pair_osc,
                "RH_max_shift": rh_shift_w1,
                "RH_norm_err": rh_nerr_w1,
                "norm_err": res_w1["norm_err"],
                "s9_minus_norm_diff": res_w1["s9_minus_norm_diff"],
            },
        },
    }


# ==============================================================================
# PART 29b: Exact E_8 16x16 SU(3)_c Algebra & Nonlinear 3D A_3 SU(3)_c KS YM
# ==============================================================================
def build_e8_su3_algebra():
    """Verify A_2 color roots on E_8 Copy C_1 and build exact 16x16 Gell-Mann L^1..L^8."""
    SM, copy1, lh_pairs, rh_list, (T1_16, T2_16, T3_16) = build_c1_su2_data()
    a1, a3, a2 = e8.node(0), e8.node(2), e8.node(1)
    a13 = e8.add(a1, a3)
    assert e8.is_root(a13)
    cartan_a2 = [[e8.pair(a1, a1), e8.pair(a1, a3)], [e8.pair(a3, a1), e8.pair(a3, a3)]]
    assert cartan_a2 == [[2, -1], [-1, 2]]
    color_roots = [a1, a3, a13, e8.neg(a1), e8.neg(a3), e8.neg(a13)]
    for cr in color_roots:
        assert e8.pair(cr, a2) == 0 and charges.hyper_A(cr) == 0

    # Identify 3 triplets, 3bar anti-triplets, and 4 singlets inside Copy C_1
    W3 = [(1, 0), (-1, 1), (0, -1)]
    W3b = [(-1, 0), (1, -1), (0, 1)]
    triplets_3 = []
    triplets_3bar = []
    singlets_1 = []
    for mem in ("u", "d"):
        idxs = [copy1.index(next(r for r in copy1 if SM["member"](r) == mem and charges.colour(r) == w)) for w in W3]
        # Verify E_8 color root ladder transitions
        assert e8.add(copy1[idxs[1]], a1) == copy1[idxs[0]]  # g + alpha_1 = r
        assert e8.add(copy1[idxs[2]], a3) == copy1[idxs[1]]  # b + alpha_3 = g
        assert e8.add(copy1[idxs[2]], a13) == copy1[idxs[0]]  # b + (alpha_1+alpha_3) = r
        triplets_3.append((mem, idxs))
    for mem in ("u^c", "d^c"):
        idxs = [copy1.index(next(r for r in copy1 if SM["member"](r) == mem and charges.colour(r) == w)) for w in W3b]
        assert e8.add(copy1[idxs[0]], a1) == copy1[idxs[1]]  # rbar + alpha_1 = gbar
        assert e8.add(copy1[idxs[1]], a3) == copy1[idxs[2]]  # gbar + alpha_3 = bbar
        assert e8.add(copy1[idxs[0]], a13) == copy1[idxs[2]]  # rbar + (alpha_1+alpha_3) = bbar
        triplets_3bar.append((mem, idxs))
    for mem in ("nu", "e", "nu^c", "e^c"):
        idx = next(i for i, r in enumerate(copy1) if SM["member"](r) == mem)
        assert charges.colour(copy1[idx]) == (0, 0)
        singlets_1.append((mem, idx))

    # Build exact Q(sqrt(3), i) 3x3 Gell-Mann matrices L^a = lambda^a / 2 and anti-fund -(L^a)^T
    z = Q3I_ZERO
    h_re = (F(1, 2), F(0), F(0), F(0))
    mh_re = (F(-1, 2), F(0), F(0), F(0))
    h_im = (F(0), F(0), F(1, 2), F(0))
    mh_im = (F(0), F(0), F(-1, 2), F(0))
    s3_6 = (F(0), F(1, 6), F(0), F(0))     # 1 / (2 sqrt(3)) = sqrt(3)/6
    ms3_3 = (F(0), F(-1, 3), F(0), F(0))   # -1 / sqrt(3) = -sqrt(3)/3

    L3_exact = [
        [[z, h_re, z], [h_re, z, z], [z, z, z]],         # L1
        [[z, mh_im, z], [h_im, z, z], [z, z, z]],        # L2
        [[h_re, z, z], [z, mh_re, z], [z, z, z]],        # L3
        [[z, z, h_re], [z, z, z], [h_re, z, z]],         # L4
        [[z, z, mh_im], [z, z, z], [h_im, z, z]],        # L5
        [[z, z, z], [z, z, h_re], [z, h_re, z]],         # L6
        [[z, z, z], [z, z, mh_im], [z, h_im, z]],        # L7
        [[s3_6, z, z], [z, s3_6, z], [z, z, ms3_3]],     # L8
    ]
    L3b_exact = [[[q3i_neg(L[j][i]) for j in range(3)] for i in range(3)] for L in L3_exact]

    # Embed into exact Q(sqrt(3), i) 16x16 matrices
    L16_exact = [[[z] * 16 for _ in range(16)] for _ in range(8)]
    for a in range(8):
        for _, idxs in triplets_3:
            for r in range(3):
                for c in range(3):
                    L16_exact[a][idxs[r]][idxs[c]] = L3_exact[a][r][c]
        for _, idxs in triplets_3bar:
            for r in range(3):
                for c in range(3):
                    L16_exact[a][idxs[r]][idxs[c]] = L3b_exact[a][r][c]

    # Exact SU(3) structure constants f^{abc} in Q(sqrt(3), i)
    f_exact = {}
    def set_f(a, b, c, val):
        # 1-based a,b,c -> 0-based
        a0, b0, c0 = a - 1, b - 1, c - 1
        for (x, y, w), sg in [
            ((a0, b0, c0), 1), ((b0, c0, a0), 1), ((c0, a0, b0), 1),
            ((b0, a0, c0), -1), ((a0, c0, b0), -1), ((c0, b0, a0), -1),
        ]:
            f_exact[(x, y, w)] = (val[0] * sg, val[1] * sg, F(0), F(0))

    set_f(1, 2, 3, (F(1), F(0)))
    set_f(1, 4, 7, (F(1, 2), F(0)))
    set_f(1, 5, 6, (F(-1, 2), F(0)))
    set_f(2, 4, 6, (F(1, 2), F(0)))
    set_f(2, 5, 7, (F(1, 2), F(0)))
    set_f(3, 4, 5, (F(1, 2), F(0)))
    set_f(3, 6, 7, (F(-1, 2), F(0)))
    set_f(4, 5, 8, (F(0), F(1, 2)))  # sqrt(3)/2
    set_f(6, 7, 8, (F(0), F(1, 2)))  # sqrt(3)/2

    # Verify all exact 16x16 properties in Q(sqrt(3), i):
    # 1. Hermiticity, tracelessness, Tr_{fund}(L^a L^b) = (1/2) delta^{ab}
    for a in range(8):
        assert q3i_mat_dag(L16_exact[a]) == L16_exact[a]
        tr_a = z
        for i in range(16):
            tr_a = q3i_add(tr_a, L16_exact[a][i][i])
        assert tr_a == z
        for b in range(8):
            tgt = h_re if a == b else z
            for _, idxs in triplets_3 + triplets_3bar:
                tr_sub = z
                for i in idxs:
                    for k in idxs:
                        tr_sub = q3i_add(tr_sub, q3i_mul(L16_exact[a][i][k], L16_exact[b][k][i]))
                assert tr_sub == tgt

    # 2. All 64 commutators [L^a, L^b] == i sum_c f^{abc} L^c in exact Q(sqrt(3), i)
    i_q3i = (F(0), F(0), F(1), F(0))
    for a in range(8):
        for b in range(8):
            comm = q3i_mat_comm(L16_exact[a], L16_exact[b])
            rhs = [[z] * 16 for _ in range(16)]
            for c in range(8):
                fc = f_exact.get((a, b, c), z)
                if fc != z:
                    rhs = q3i_mat_add(rhs, q3i_mat_scale(q3i_mul(i_q3i, fc), L16_exact[c]))
            assert comm == rhs

    # 3. [L^a, T^b_{SU(2)_L}] == 0 for all 24 pairs and [L^a, Y] == 0 for all 8
    T_q3i = []
    for Tm in (T1_16, T2_16, T3_16):
        Tq = [[z] * 16 for _ in range(16)]
        for i in range(16):
            for j in range(16):
                v = Tm[i][j]
                if v != 0j:
                    Tq[i][j] = (F(round(2 * v.real), 2), F(0), F(round(2 * v.imag), 2), F(0))
        T_q3i.append(Tq)
    Y_q3i = [[z] * 16 for _ in range(16)]
    for i, r in enumerate(copy1):
        Y_q3i[i][i] = (charges.hyper_A(r), F(0), F(0), F(0))
    for a in range(8):
        assert not q3i_mat_max_nonzero(q3i_mat_comm(L16_exact[a], Y_q3i))
        for Tb in T_q3i:
            assert not q3i_mat_max_nonzero(q3i_mat_comm(L16_exact[a], Tb))

    # 4. Quadratic Casimir sum_a (L^a)^2 == 4/3 on 12 quarks, 0 on 4 leptons
    C2_mat = [[z] * 16 for _ in range(16)]
    for a in range(8):
        C2_mat = q3i_mat_add(C2_mat, q3i_mat_mul(L16_exact[a], L16_exact[a]))
    quark_idxs = {i for _, idxs in triplets_3 + triplets_3bar for i in idxs}
    lepton_idxs = {i for _, i in singlets_1}
    assert len(quark_idxs) == 12 and len(lepton_idxs) == 4
    for i in range(16):
        for j in range(16):
            if i != j:
                assert C2_mat[i][j] == z
            elif i in quark_idxs:
                assert C2_mat[i][i] == (F(4, 3), F(0), F(0), F(0))
            else:
                assert C2_mat[i][i] == z

    # Also floating-point verification (< 1e-15)
    s3 = math.sqrt(3.0)
    def q3i_to_c(x):
        return complex(float(x[0]) + s3 * float(x[1]), float(x[2]) + s3 * float(x[3]))

    L16_f = [[[q3i_to_c(x) for x in row] for row in L] for L in L16_exact]
    max_alg_err_f = 0.0
    for a in range(8):
        for b in range(8):
            for i in range(16):
                for j in range(16):
                    c_ab = sum(L16_f[a][i][k] * L16_f[b][k][j] - L16_f[b][i][k] * L16_f[a][k][j] for k in range(16))
                    r_ab = sum(1j * q3i_to_c(f_exact.get((a, b, c), z)) * L16_f[c][i][j] for c in range(8))
                    max_alg_err_f = max(max_alg_err_f, abs(c_ab - r_ab))
    assert max_alg_err_f < 1e-15

    return {
        "a2_cartan": cartan_a2,
        "a2_roots_count": len(color_roots),
        "exact_q3i_64_commutator_err": 0,
        "exact_q3i_24_su2_comm_err": 0,
        "exact_q3i_8_hyper_comm_err": 0,
        "float_64_commutator_max_err": max_alg_err_f,
        "casimir_quarks_12": "4/3",
        "casimir_leptons_4": "0",
    }


# Fast 3x3 SU(3) flat-9 tuple operations: (u00, u01, u02, u10, u11, u12, u20, u21, u22)
INV_SQRT3 = 1.0 / math.sqrt(3.0)
HALF_INV_SQRT3 = 0.5 * INV_SQRT3
SU3_I = (1.0 + 0j, 0j, 0j, 0j, 1.0 + 0j, 0j, 0j, 0j, 1.0 + 0j)


def su3_mul(A, B):
    a0, a1, a2, a3, a4, a5, a6, a7, a8 = A
    b0, b1, b2, b3, b4, b5, b6, b7, b8 = B
    return (
        a0 * b0 + a1 * b3 + a2 * b6,
        a0 * b1 + a1 * b4 + a2 * b7,
        a0 * b2 + a1 * b5 + a2 * b8,
        a3 * b0 + a4 * b3 + a5 * b6,
        a3 * b1 + a4 * b4 + a5 * b7,
        a3 * b2 + a4 * b5 + a5 * b8,
        a6 * b0 + a7 * b3 + a8 * b6,
        a6 * b1 + a7 * b4 + a8 * b7,
        a6 * b2 + a7 * b5 + a8 * b8,
    )


def su3_dag(A):
    return (
        A[0].conjugate(), A[3].conjugate(), A[6].conjugate(),
        A[1].conjugate(), A[4].conjugate(), A[7].conjugate(),
        A[2].conjugate(), A[5].conjugate(), A[8].conjugate(),
    )


def su3_det(A):
    return (
        A[0] * (A[4] * A[8] - A[5] * A[7])
        - A[1] * (A[3] * A[8] - A[5] * A[6])
        + A[2] * (A[3] * A[7] - A[4] * A[6])
    )


def su3_unit_err(A):
    P = su3_mul(su3_dag(A), A)
    return max(
        abs(P[0] - 1.0), abs(P[4] - 1.0), abs(P[8] - 1.0),
        abs(P[1]), abs(P[2]), abs(P[3]), abs(P[5]), abs(P[6]), abs(P[7]),
    )


def su3_exp_iH(c):
    """Exact 3x3 exp(i sum_{a=1}^8 c_a L^a) via scaling-and-squaring + Taylor-16."""
    c1, c2, c3, c4, c5, c6, c7, c8 = c
    n2 = c1 * c1 + c2 * c2 + c3 * c3 + c4 * c4 + c5 * c5 + c6 * c6 + c7 * c7 + c8 * c8
    if n2 < 1e-36:
        return SU3_I
    nrm = math.sqrt(0.5 * n2)
    k_sq = 0
    scale = 1.0
    while nrm * scale > 0.25:
        scale *= 0.5
        k_sq += 1
    c1 *= scale
    c2 *= scale
    c3 *= scale
    c4 *= scale
    c5 *= scale
    c6 *= scale
    c7 *= scale
    c8 *= scale
    # Build X = i * sum_a c_a L^a
    x0 = complex(0.0, 0.5 * c3 + HALF_INV_SQRT3 * c8)
    x4 = complex(0.0, -0.5 * c3 + HALF_INV_SQRT3 * c8)
    x8 = complex(0.0, -INV_SQRT3 * c8)
    x1 = complex(0.5 * c2, 0.5 * c1)
    x3 = complex(-0.5 * c2, 0.5 * c1)
    x2 = complex(0.5 * c5, 0.5 * c4)
    x6 = complex(-0.5 * c5, 0.5 * c4)
    x5 = complex(0.5 * c7, 0.5 * c6)
    x7 = complex(-0.5 * c7, 0.5 * c6)
    X = (x0, x1, x2, x3, x4, x5, x6, x7, x8)
    # Taylor-16: sum_{k=0}^{16} X^k / k!
    acc = [1.0 + 0j, 0j, 0j, 0j, 1.0 + 0j, 0j, 0j, 0j, 1.0 + 0j]
    term = SU3_I
    for k in range(1, 17):
        inv_k = 1.0 / k
        tk = su3_mul(term, X)
        term = tuple(v * inv_k for v in tk)
        for m in range(9):
            acc[m] += term[m]
    U = tuple(acc)
    for _ in range(k_sq):
        U = su3_mul(U, U)
    return U


def su3_adj_apply(U, E):
    """Return 8-tuple coeffs of U * (sum_a E_a L^a) * U^dag."""
    c1, c2, c3, c4, c5, c6, c7, c8 = E
    h0 = complex(0.5 * c3 + HALF_INV_SQRT3 * c8, 0.0)
    h4 = complex(-0.5 * c3 + HALF_INV_SQRT3 * c8, 0.0)
    h8 = complex(-INV_SQRT3 * c8, 0.0)
    h1 = complex(0.5 * c1, -0.5 * c2)
    h3 = complex(0.5 * c1, 0.5 * c2)
    h2 = complex(0.5 * c4, -0.5 * c5)
    h6 = complex(0.5 * c4, 0.5 * c5)
    h5 = complex(0.5 * c6, -0.5 * c7)
    h7 = complex(0.5 * c6, 0.5 * c7)
    M = su3_mul(U, su3_mul((h0, h1, h2, h3, h4, h5, h6, h7, h8), su3_dag(U)))
    d0, d1, d2 = M[0].real, M[4].real, M[8].real
    return (
        2.0 * M[1].real,
        -2.0 * M[1].imag,
        d0 - d1,
        2.0 * M[2].real,
        -2.0 * M[2].imag,
        2.0 * M[5].real,
        -2.0 * M[5].imag,
        (d0 + d1 - 2.0 * d2) * INV_SQRT3,
    )


def su3_im_tr_La_M(M):
    """Exact 8-tuple of Im Tr(L^a M) = Tr(L^a (M - M^H)/(2i)) for 3x3 M."""
    h0 = M[0].imag
    h1 = M[4].imag
    h2 = M[8].imag
    tr3 = (h0 + h1 + h2) / 3.0
    d0 = h0 - tr3
    d1 = h1 - tr3
    d2 = h2 - tr3
    return (
        0.5 * (M[1].imag + M[3].imag),
        0.5 * (M[1].real - M[3].real),
        0.5 * (d0 - d1),
        0.5 * (M[2].imag + M[6].imag),
        0.5 * (M[2].real - M[6].real),
        0.5 * (M[5].imag + M[7].imag),
        0.5 * (M[5].real - M[7].real),
        0.5 * (d0 + d1 - 2.0 * d2) * INV_SQRT3,
    )


def run_part_29b():
    print("\n=== PART 29b: E_8 16x16 SU(3)_c Algebra & Nonlinear 3D A_3 SU(3)_c KS YM ===")
    t0 = time.time()

    # 1. Exact 16x16 SU(3)_c algebra on E_8 Copy C_1
    su3_alg = build_e8_su3_algebra()
    print(f"  [29b.1 E_8 SU(3)_c] A_2={su3_alg['a2_cartan']}, 64-comm Q(sqrt(3),i) err={su3_alg['exact_q3i_64_commutator_err']}, float={su3_alg['float_64_commutator_max_err']:.1e}")

    # Verify su3_exp_iH, su3_adj_apply, and su3_im_tr_La_M against explicit 3x3 Gell-Mann matrices
    rng_chk = random.Random(2901)
    c_chk = tuple(rng_chk.uniform(-0.7, 0.7) for _ in range(8))
    U_chk = su3_exp_iH(c_chk)
    assert su3_unit_err(U_chk) < 1e-14 and abs(su3_det(U_chk) - 1.0) < 1e-14
    E_chk = tuple(rng_chk.uniform(-1.0, 1.0) for _ in range(8))
    E_adj = su3_adj_apply(U_chk, E_chk)
    assert abs(sum(v * v for v in E_adj) - sum(v * v for v in E_chk)) < 1e-13
    # Verify su3_im_tr_La_M on U_chk near I:
    U_sm = su3_exp_iH(tuple(1e-5 * v for v in E_chk))
    im_tr = su3_im_tr_La_M(U_sm)
    for a in range(8):
        assert abs(2.0 * im_tr[a] - 1e-5 * E_chk[a]) < 1e-14

    def gauss_all_su3(U, E, lat_obj):
        n_s = lat_obj["N"]
        de = lat_obj["dir_edge"]
        out = [None] * n_s
        for x in range(n_s):
            g0 = g1 = g2 = g3 = g4 = g5 = g6 = g7 = 0.0
            for e in range(12):
                eid, sgn = de[x][e]
                ev = E[eid]
                if sgn == 1:
                    g0 += ev[0]; g1 += ev[1]; g2 += ev[2]; g3 += ev[3]
                    g4 += ev[4]; g5 += ev[5]; g6 += ev[6]; g7 += ev[7]
                else:
                    et = su3_adj_apply(su3_dag(U[eid]), ev)
                    g0 -= et[0]; g1 -= et[1]; g2 -= et[2]; g3 -= et[3]
                    g4 -= et[4]; g5 -= et[5]; g6 -= et[6]; g7 -= et[7]
            out[x] = (g0, g1, g2, g3, g4, g5, g6, g7)
        return out

    def ym_energy_su3(U, E, g_val, lat_obj):
        # Canonical KS SU(3) Hamiltonian matching step_U_su3(dt * g^2) & step_E_su3(dt / g^2)
        # under Tr(L^a L^b) = (1/2) delta^{ab}: H_YM = (g^2/2) sum |E|^2 + (2/g^2) sum (3 - Re Tr U_P).
        g2_half = 0.5 * g_val * g_val
        two_inv_g2 = 2.0 / (g_val * g_val)
        e_e = g2_half * sum(v[0]*v[0] + v[1]*v[1] + v[2]*v[2] + v[3]*v[3] + v[4]*v[4] + v[5]*v[5] + v[6]*v[6] + v[7]*v[7] for v in E)
        e_b = 0.0
        for e1, s1, e2, s2, e3, s3 in lat_obj["plaquettes"]:
            u1 = U[e1] if s1 == 1 else su3_dag(U[e1])
            u2 = U[e2] if s2 == 1 else su3_dag(U[e2])
            u3 = U[e3] if s3 == 1 else su3_dag(U[e3])
            up = su3_mul(u1, su3_mul(u2, u3))
            e_b += 3.0 - (up[0].real + up[4].real + up[8].real)
        e_b *= two_inv_g2
        return e_e + e_b, e_e, e_b

    def step_U_su3(U, E, dt_g2, m_edges):
        for eid in range(m_edges):
            ev = E[eid]
            dU = su3_exp_iH((dt_g2*ev[0], dt_g2*ev[1], dt_g2*ev[2], dt_g2*ev[3], dt_g2*ev[4], dt_g2*ev[5], dt_g2*ev[6], dt_g2*ev[7]))
            U[eid] = su3_mul(dU, U[eid])

    def step_E_su3(U, E, dt_over_g2, lat_obj):
        two_dt_g2 = 2.0 * dt_over_g2
        st = lat_obj["edge_staples"]
        for eid in range(lat_obj["M"]):
            s_acc = [0j] * 9
            for e2, s2, e3, s3 in st[eid]:
                u2 = U[e2] if s2 == 1 else su3_dag(U[e2])
                u3 = U[e3] if s3 == 1 else su3_dag(U[e3])
                sp = su3_mul(u2, u3)
                for m in range(9):
                    s_acc[m] += sp[m]
            up_sum = su3_mul(U[eid], tuple(s_acc))
            im_t = su3_im_tr_La_M(up_sum)
            ev = E[eid]
            E[eid] = (
                ev[0] - two_dt_g2 * im_t[0], ev[1] - two_dt_g2 * im_t[1],
                ev[2] - two_dt_g2 * im_t[2], ev[3] - two_dt_g2 * im_t[3],
                ev[4] - two_dt_g2 * im_t[4], ev[5] - two_dt_g2 * im_t[5],
                ev[6] - two_dt_g2 * im_t[6], ev[7] - two_dt_g2 * im_t[7],
            )

    # 2. Test 1: Symplectic conservation on 6^3 FCC (random SU(3) init, g = 0.6)
    lat6 = build_a3_ks_lattice(6)
    N6, M6 = lat6["N"], lat6["M"]

    def run_su3_symp_test(dt_val, n_steps):
        rng = random.Random(160129)
        U = [su3_exp_iH(tuple(rng.uniform(-0.6, 0.6) for _ in range(8))) for _ in range(M6)]
        E = [tuple(rng.uniform(-0.5, 0.5) for _ in range(8)) for _ in range(M6)]
        g_t = 0.6
        G0 = gauss_all_su3(U, E, lat6)
        H0, _, _ = ym_energy_su3(U, E, g_t, lat6)
        max_h_err = 0.0
        for _ in range(n_steps):
            step_E_su3(U, E, 0.5 * dt_val / (g_t * g_t), lat6)
            step_U_su3(U, E, dt_val * g_t * g_t, M6)
            step_E_su3(U, E, 0.5 * dt_val / (g_t * g_t), lat6)
            Hc, _, _ = ym_energy_su3(U, E, g_t, lat6)
            max_h_err = max(max_h_err, abs(Hc - H0) / H0)
        G_end = gauss_all_su3(U, E, lat6)
        max_g_err = max(abs(G_end[x][a] - G0[x][a]) for x in range(N6) for a in range(8))
        max_u_err = max(su3_unit_err(u) for u in U)
        max_d_err = max(abs(su3_det(u) - 1.0) for u in U)
        return max_g_err, max_h_err, max_u_err, max_d_err

    ge1, he1, ue1, de1 = run_su3_symp_test(0.04, 50)
    ge2, he2, ue2, de2 = run_su3_symp_test(0.02, 100)
    dt2_ratio = he2 / he1
    assert ge1 < 1e-13 and ue1 < 1e-13 and de1 < 1e-13
    print(f"  [29b.2 Test 1 6^3 Symplectic] dt=0.04: gauss={ge1:.2e}, dH/H={he1:.2e}, unit={ue1:.2e}, det={de1:.2e} | dt=0.02 ratio={dt2_ratio:.5f}")

    # 3. Test 2: 3-Gluon Nonlinear Collisions on 10^3 FCC (ZERO FFT)
    # Collision A: L_1 + L_2 -> L_3 (f_{123} = 1)
    # Collision B: L_1 + L_4 -> L_7 (f_{147} = 1/2)
    lat10 = build_a3_ks_lattice(10)
    N10, M10 = lat10["N"], lat10["M"]
    sites10 = lat10["sites"]
    edges10 = lat10["edges"]
    plaq10 = lat10["plaquettes"]

    def srel10(c):
        return c - 10 if c > 5 else c

    rel10 = [(srel10(x), srel10(y), srel10(z)) for x, y, z in sites10]

    def build_collision_profiles_10():
        A_a = [0.0] * M10
        A_b = [0.0] * M10
        E_a = [0.0] * M10
        E_b = [0.0] * M10
        kz = 1.2
        sig_xy2 = 2.0 * 1.3 * 1.3
        sig_z2 = 2.0 * 0.80 * 0.80
        for eid, (u, v, _, _) in enumerate(edges10):
            ru, rv = rel10[u], rel10[v]
            if max(abs(ru[k] - rv[k]) for k in range(3)) > 2:
                continue
            mx = 0.5 * (ru[0] + rv[0])
            my = 0.5 * (ru[1] + rv[1])
            mz = 0.5 * (ru[2] + rv[2])
            dx_e = rv[0] - ru[0]
            rxy2 = mx * mx + my * my
            dzA = mz + 2.5
            dzB = mz - 2.5
            if abs(dzA) <= 1.8 and rxy2 <= 7.0:
                A_a[eid] = dx_e * math.exp(-rxy2 / sig_xy2 - dzA * dzA / sig_z2) * math.cos(kz * dzA)
            if abs(dzB) <= 1.8 and rxy2 <= 7.0:
                A_b[eid] = dx_e * math.exp(-rxy2 / sig_xy2 - dzB * dzB / sig_z2) * math.cos(kz * dzB)

        for e_ab, s_ab, e_bc, s_bc, e_ca, s_ca in plaq10:
            u_a, v_a, _, _ = edges10[e_ab]
            u_b, v_b, _, _ = edges10[e_bc]
            verts = list({u_a, v_a, u_b, v_b})
            if len(verts) != 3:
                continue
            r0, r1, r2 = rel10[verts[0]], rel10[verts[1]], rel10[verts[2]]
            if max(abs(r0[k] - r1[k]) for k in range(3)) > 2 or max(abs(r0[k] - r2[k]) for k in range(3)) > 2:
                continue
            cx = (r0[0] + r1[0] + r2[0]) / 3.0
            cy = (r0[1] + r1[1] + r2[1]) / 3.0
            cz = (r0[2] + r1[2] + r2[2]) / 3.0
            va = edges10[e_ab][0] if s_ab == 1 else edges10[e_ab][1]
            vb = edges10[e_ab][1] if s_ab == 1 else edges10[e_ab][0]
            vc = edges10[e_bc][1] if s_bc == 1 else edges10[e_bc][0]
            pa, pb, pc = rel10[va], rel10[vb], rel10[vc]
            d1 = (pb[0] - pa[0], pb[1] - pa[1], pb[2] - pa[2])
            d2 = (pc[0] - pb[0], pc[1] - pb[1], pc[2] - pb[2])
            area_y = d1[2] * d2[0] - d1[0] * d2[2]
            if area_y == 0:
                continue
            rxy2 = cx * cx + cy * cy
            dzA = cz + 2.5
            dzB = cz - 2.5
            if abs(dzA) <= 1.8 and rxy2 <= 7.0:
                wA = 0.35 * area_y * math.exp(-rxy2 / sig_xy2 - dzA * dzA / sig_z2) * math.sin(kz * dzA)
                E_a[e_ab] += s_ab * wA
                E_a[e_bc] += s_bc * wA
                E_a[e_ca] += s_ca * wA
            if abs(dzB) <= 1.8 and rxy2 <= 7.0:
                wB = -0.35 * area_y * math.exp(-rxy2 / sig_xy2 - dzB * dzB / sig_z2) * math.sin(kz * dzB)
                E_b[e_ab] += s_ab * wB
                E_b[e_bc] += s_bc * wB
                E_b[e_ca] += s_ca * wB
        return A_a, A_b, E_a, E_b

    A_prof, B_prof, EA_prof, EB_prof = build_collision_profiles_10()

    def run_su3_collision(idx_a, idx_b, idx_out, g_val, A1_val, A2_val, abelian=False, n_steps=30, dt_val=0.08, check_H_all=False):
        if abelian:
            A_ab = [A1_val * A_prof[i] for i in range(M10)]
            B_ab = [A2_val * B_prof[i] for i in range(M10)]
            EA_ab = [A1_val * EA_prof[i] for i in range(M10)]
            EB_ab = [A2_val * EB_prof[i] for i in range(M10)]
            EO_ab = [0.0] * M10
            O_ab = [0.0] * M10
            max_eo = 0.0
            for _ in range(n_steps):
                for eid in range(M10):
                    sA = sB = sO = 0.0
                    for e2, s2, e3, s3 in lat10["edge_staples"][eid]:
                        sA += A_ab[eid] + s2 * A_ab[e2] + s3 * A_ab[e3]
                        sB += B_ab[eid] + s2 * B_ab[e2] + s3 * B_ab[e3]
                        sO += O_ab[eid] + s2 * O_ab[e2] + s3 * O_ab[e3]
                    EA_ab[eid] -= 0.5 * dt_val * sA
                    EB_ab[eid] -= 0.5 * dt_val * sB
                    EO_ab[eid] -= 0.5 * dt_val * sO
                for eid in range(M10):
                    A_ab[eid] += dt_val * EA_ab[eid]
                    B_ab[eid] += dt_val * EB_ab[eid]
                    O_ab[eid] += dt_val * EO_ab[eid]
                for eid in range(M10):
                    sA = sB = sO = 0.0
                    for e2, s2, e3, s3 in lat10["edge_staples"][eid]:
                        sA += A_ab[eid] + s2 * A_ab[e2] + s3 * A_ab[e3]
                        sB += B_ab[eid] + s2 * B_ab[e2] + s3 * B_ab[e3]
                        sO += O_ab[eid] + s2 * O_ab[e2] + s3 * O_ab[e3]
                    EA_ab[eid] -= 0.5 * dt_val * sA
                    EB_ab[eid] -= 0.5 * dt_val * sB
                    EO_ab[eid] -= 0.5 * dt_val * sO
                max_eo = max(max_eo, sum(v * v for v in EO_ab))
            return {"abelian_max_E_out": max_eo}

        U = []
        E = []
        for i in range(M10):
            ca = [0.0] * 8
            ce = [0.0] * 8
            ca[idx_a] = g_val * A1_val * A_prof[i]
            ca[idx_b] = g_val * A2_val * B_prof[i]
            ce[idx_a] = (A1_val * EA_prof[i]) / g_val
            ce[idx_b] = (A2_val * EB_prof[i]) / g_val
            U.append(su3_exp_iH(tuple(ca)))
            E.append(tuple(ce))

        G0 = gauss_all_su3(U, E, lat10)
        max_g0 = max(abs(G0[x][a]) for x in range(N10) for a in range(8))
        H0, _, _ = ym_energy_su3(U, E, g_val, lat10)
        max_h_err = 0.0
        e_out_hist = []
        for st_i in range(n_steps):
            step_E_su3(U, E, 0.5 * dt_val / (g_val * g_val), lat10)
            step_U_su3(U, E, dt_val * g_val * g_val, M10)
            step_E_su3(U, E, 0.5 * dt_val / (g_val * g_val), lat10)
            e_out = sum((g_val * E[eid][idx_out]) ** 2 for eid in range(M10))
            e_out_hist.append(e_out)
            if (check_H_all and (st_i % 5 == 0 or st_i == n_steps - 1)) or st_i == n_steps - 1:
                Hc, _, _ = ym_energy_su3(U, E, g_val, lat10)
                max_h_err = max(max_h_err, abs(Hc - H0) / H0)
        G_end = gauss_all_su3(U, E, lat10)
        max_g_drift = max(abs(G_end[x][a] - G0[x][a]) for x in range(N10) for a in range(8))
        return {
            "max_g0": max_g0,
            "max_g_drift": max_g_drift,
            "max_h_err": max_h_err,
            "max_E_out": max(e_out_hist),
            "step15_E_out": e_out_hist[14],
            "e_out_hist": e_out_hist,
        }

    # Collision A: L_1 + L_2 -> L_3 (0-based indices 0, 1 -> 2)
    ctrl_A = run_su3_collision(0, 1, 2, 0.0, 0.25, 0.25, abelian=True, n_steps=16)
    assert ctrl_A["abelian_max_E_out"] < 1e-28
    cA_base = run_su3_collision(0, 1, 2, 0.2, 0.25, 0.25, n_steps=30, check_H_all=True)
    cA_2g = run_su3_collision(0, 1, 2, 0.4, 0.25, 0.25, n_steps=15)
    cA_2A1 = run_su3_collision(0, 1, 2, 0.2, 0.50, 0.25, n_steps=15)
    cA_2A = run_su3_collision(0, 1, 2, 0.2, 0.50, 0.50, n_steps=15)

    # Collision B: L_1 + L_4 -> L_7 (0-based indices 0, 3 -> 6)
    ctrl_B = run_su3_collision(0, 3, 6, 0.0, 0.25, 0.25, abelian=True, n_steps=16)
    assert ctrl_B["abelian_max_E_out"] < 1e-28
    cB_base = run_su3_collision(0, 3, 6, 0.2, 0.25, 0.25, n_steps=30, check_H_all=True)
    cB_2g = run_su3_collision(0, 3, 6, 0.4, 0.25, 0.25, n_steps=15)
    cB_2A1 = run_su3_collision(0, 3, 6, 0.2, 0.50, 0.25, n_steps=15)
    cB_2A = run_su3_collision(0, 3, 6, 0.2, 0.50, 0.50, n_steps=15)

    ratio_E7_E3_step15 = cB_base["step15_E_out"] / cA_base["step15_E_out"]
    ratio_E7_E3_max = cB_base["max_E_out"] / cA_base["max_E_out"]
    rms_E7_E3_step15 = math.sqrt(ratio_E7_E3_step15)

    cA_ratios = (
        cA_2g["step15_E_out"] / cA_base["step15_E_out"],
        cA_2A1["step15_E_out"] / cA_base["step15_E_out"],
        cA_2A["step15_E_out"] / cA_base["step15_E_out"],
    )
    cB_ratios = (
        cB_2g["step15_E_out"] / cB_base["step15_E_out"],
        cB_2A1["step15_E_out"] / cB_base["step15_E_out"],
        cB_2A["step15_E_out"] / cB_base["step15_E_out"],
    )
    print(f"  [29b.2 Coll A L1+L2->L3] Abelian={ctrl_A['abelian_max_E_out']:.1e}, g0={cA_base['max_g0']:.2e}, drift={cA_base['max_g_drift']:.2e}, max_E3={cA_base['max_E_out']:.4e}, step15={cA_base['step15_E_out']:.4e}, scale={tuple(round(x, 5) for x in cA_ratios)}")
    print(f"  [29b.2 Coll B L1+L4->L7] Abelian={ctrl_B['abelian_max_E_out']:.1e}, g0={cB_base['max_g0']:.2e}, drift={cB_base['max_g_drift']:.2e}, max_E7={cB_base['max_E_out']:.4e}, step15={cB_base['step15_E_out']:.4e}, scale={tuple(round(x, 5) for x in cB_ratios)}")
    print(f"                          E7/E3 ratio step15={ratio_E7_E3_step15:.5f} (th=0.25), max={ratio_E7_E3_max:.5f}, rms={rms_E7_E3_step15:.5f} (th=0.50)")

    # 4. Test 3: Dynamical (r, g, b) Quark Triplet vs Separate Measured Colorless Lepton Singlet on 6^3 FCC
    sites6 = lat6["sites"]
    edges6 = lat6["edges"]
    matchings6 = lat6["matchings"]

    def srel6(c):
        return c - 6 if c > 3 else c

    rel6 = [(srel6(x), srel6(y), srel6(z)) for x, y, z in sites6]

    def quark_rho_site(q):
        q0, q1, q2 = q
        n0 = abs(q0) ** 2
        n1 = abs(q1) ** 2
        n2 = abs(q2) ** 2
        q01 = q0.conjugate() * q1
        q02 = q0.conjugate() * q2
        q12 = q1.conjugate() * q2
        return (
            q01.real,
            q01.imag,
            0.5 * (n0 - n1),
            q02.real,
            q02.imag,
            q12.real,
            q12.imag,
            (n0 + n1 - 2.0 * n2) * HALF_INV_SQRT3,
        )

    def quark_hamiltonian(U, psi_q, kappa):
        h_q = 0.0
        for eid, (u, v, _, _) in enumerate(edges6):
            U_e = U[eid]
            qu0, qu1, qu2 = psi_q[u]
            qv0, qv1, qv2 = psi_q[v]
            Uv0 = U_e[0] * qv0 + U_e[1] * qv1 + U_e[2] * qv2
            Uv1 = U_e[3] * qv0 + U_e[4] * qv1 + U_e[5] * qv2
            Uv2 = U_e[6] * qv0 + U_e[7] * qv1 + U_e[8] * qv2
            dot = qu0.conjugate() * Uv0 + qu1.conjugate() * Uv1 + qu2.conjugate() * Uv2
            h_q += 2.0 * kappa * dot.imag
        return h_q

    def step_quark_and_E_matching(U, E, psi_q, eid_list, kappa_dt):
        c = math.cos(kappa_dt)
        s = math.sin(kappa_dt)
        for eid in eid_list:
            u, v, _, _ = edges6[eid]
            U_e = U[eid]
            qu0, qu1, qu2 = psi_q[u]
            qv0, qv1, qv2 = psi_q[v]
            # rho_u before
            ro = quark_rho_site((qu0, qu1, qu2))
            # U * q_v
            Uv0 = U_e[0] * qv0 + U_e[1] * qv1 + U_e[2] * qv2
            Uv1 = U_e[3] * qv0 + U_e[4] * qv1 + U_e[5] * qv2
            Uv2 = U_e[6] * qv0 + U_e[7] * qv1 + U_e[8] * qv2
            # U^H * q_u
            Ud0 = U_e[0].conjugate() * qu0 + U_e[3].conjugate() * qu1 + U_e[6].conjugate() * qu2
            Ud1 = U_e[1].conjugate() * qu0 + U_e[4].conjugate() * qu1 + U_e[7].conjugate() * qu2
            Ud2 = U_e[2].conjugate() * qu0 + U_e[5].conjugate() * qu1 + U_e[8].conjugate() * qu2
            nu0, nu1, nu2 = c * qu0 - s * Uv0, c * qu1 - s * Uv1, c * qu2 - s * Uv2
            nv0, nv1, nv2 = s * Ud0 + c * qv0, s * Ud1 + c * qv1, s * Ud2 + c * qv2
            psi_q[u] = (nu0, nu1, nu2)
            psi_q[v] = (nv0, nv1, nv2)
            rn = quark_rho_site((nu0, nu1, nu2))
            ev = E[eid]
            E[eid] = (
                ev[0] + (rn[0] - ro[0]), ev[1] + (rn[1] - ro[1]),
                ev[2] + (rn[2] - ro[2]), ev[3] + (rn[3] - ro[3]),
                ev[4] + (rn[4] - ro[4]), ev[5] + (rn[5] - ro[5]),
                ev[6] + (rn[6] - ro[6]), ev[7] + (rn[7] - ro[7]),
            )

    def run_quark_coupled(mode, g_val=0.6, kappa=0.8, dt_val=0.04, n_steps=40):
        U = [SU3_I] * M6
        E = [(0.0,) * 8] * M6
        psi_q = [(0j, 0j, 0j)] * N6
        if mode == "l1_plus_l4_conversion":
            for eid, (u, v, _, _) in enumerate(edges6):
                ru, rv = rel6[u], rel6[v]
                if max(abs(ru[k] - rv[k]) for k in range(3)) > 2:
                    continue
                mx = 0.5 * (ru[0] + rv[0])
                my = 0.5 * (ru[1] + rv[1])
                mz = 0.5 * (ru[2] + rv[2])
                dx_e = rv[0] - ru[0]
                if abs(mz) <= 2.0 and mx * mx + my * my <= 5.0:
                    U[eid] = su3_exp_iH((0.7 * dx_e, 0.0, 0.0, 0.7 * dx_e, 0.0, 0.0, 0.0, 0.0))
                    E[eid] = (0.3 * dx_e, 0.0, 0.0, 0.3 * dx_e, 0.0, 0.0, 0.0, 0.0)
            for x, (rx, ry, rz) in enumerate(rel6):
                env = math.exp(-(rx * rx + ry * ry + rz * rz) / (2.0 * 1.1 * 1.1))
                psi_q[x] = (complex(env, 0.0), 0j, 0j)
        else:
            for x, (rx, ry, rz) in enumerate(rel6):
                env = math.exp(-(rx * rx + ry * ry + rz * rz) / (2.0 * 1.0 * 1.0))
                psi_q[x] = (complex(env * math.cos(0.7 * rx), env * math.sin(0.7 * rx)), 0j, 0j)

        nrm = math.sqrt(sum(abs(q[0])**2 + abs(q[1])**2 + abs(q[2])**2 for q in psi_q))
        psi_q = [(q[0] / nrm, q[1] / nrm, q[2] / nrm) for q in psi_q]

        G0 = gauss_all_su3(U, E, lat6)
        rho0 = [quark_rho_site(psi_q[x]) for x in range(N6)]
        diff0 = [G0[x][a] - rho0[x][a] for x in range(N6) for a in range(8)]
        H0 = ym_energy_su3(U, E, g_val, lat6)[0] + quark_hamiltonian(U, psi_q, kappa)

        max_cg_err = 0.0
        max_nrm_err = 0.0
        max_h_err = 0.0
        max_pgb = 0.0
        for _ in range(n_steps):
            step_E_su3(U, E, 0.5 * dt_val / (g_val * g_val), lat6)
            for m_list in matchings6:
                step_quark_and_E_matching(U, E, psi_q, m_list, 0.5 * kappa * dt_val)
            step_U_su3(U, E, dt_val * g_val * g_val, M6)
            for m_list in reversed(matchings6):
                step_quark_and_E_matching(U, E, psi_q, m_list, 0.5 * kappa * dt_val)
            step_E_su3(U, E, 0.5 * dt_val / (g_val * g_val), lat6)

            Gc = gauss_all_su3(U, E, lat6)
            rhoc = [quark_rho_site(psi_q[x]) for x in range(N6)]
            idx_d = 0
            for x in range(N6):
                for a in range(8):
                    max_cg_err = max(max_cg_err, abs((Gc[x][a] - rhoc[x][a]) - diff0[idx_d]))
                    idx_d += 1
            pr = sum(abs(q[0])**2 for q in psi_q)
            pg = sum(abs(q[1])**2 for q in psi_q)
            pb = sum(abs(q[2])**2 for q in psi_q)
            max_nrm_err = max(max_nrm_err, abs((pr + pg + pb) - 1.0))
            max_pgb = max(max_pgb, pg + pb)
            Hc = ym_energy_su3(U, E, g_val, lat6)[0] + quark_hamiltonian(U, psi_q, kappa)
            if abs(H0) > 1e-12:
                max_h_err = max(max_h_err, abs(Hc - H0) / abs(H0))
        _, ee_end, eb_end = ym_energy_su3(U, E, g_val, lat6)
        pr_end = sum(abs(q[0])**2 for q in psi_q)
        pg_end = sum(abs(q[1])**2 for q in psi_q)
        pb_end = sum(abs(q[2])**2 for q in psi_q)
        return {
            "max_cov_gauss_err": max_cg_err,
            "max_norm_err": max_nrm_err,
            "max_H_total_rel_err": max_h_err,
            "max_P_g_plus_b": max_pgb,
            "final_P_r_g_b": [round(pr_end, 6), round(pg_end, 6), round(pb_end, 6)],
            "final_ym_electric_E": ee_end,
            "final_ym_magnetic_E": eb_end,
        }

    def run_separate_singlet(g_val=0.6, kappa=0.8, dt_val=0.04, n_steps=40):
        """Explicit separate colorless lepton singlet ell_x in C run (U=I, E=0, zero rho, measured directly)."""
        U = [SU3_I] * M6
        E = [(0.0,) * 8] * M6
        psi_s = [0j] * N6
        for x, (rx, ry, rz) in enumerate(rel6):
            env = math.exp(-(rx * rx + ry * ry + rz * rz) / (2.0 * 1.0 * 1.0))
            psi_s[x] = complex(env * math.cos(0.7 * rx), env * math.sin(0.7 * rx))
        nrm = math.sqrt(sum(abs(z) ** 2 for z in psi_s))
        psi_s = [z / nrm for z in psi_s]

        def step_singlet_matching(eid_list, kappa_dt):
            c = math.cos(kappa_dt)
            s = math.sin(kappa_dt)
            for eid in eid_list:
                u, v, _, _ = edges6[eid]
                su, sv = psi_s[u], psi_s[v]
                psi_s[u] = c * su - s * sv
                psi_s[v] = s * su + c * sv

        max_nrm_err = 0.0
        for _ in range(n_steps):
            step_E_su3(U, E, 0.5 * dt_val / (g_val * g_val), lat6)
            for m_list in matchings6:
                step_singlet_matching(m_list, 0.5 * kappa * dt_val)
            step_U_su3(U, E, dt_val * g_val * g_val, M6)
            for m_list in reversed(matchings6):
                step_singlet_matching(m_list, 0.5 * kappa * dt_val)
            step_E_su3(U, E, 0.5 * dt_val / (g_val * g_val), lat6)
            max_nrm_err = max(max_nrm_err, abs(sum(abs(z) ** 2 for z in psi_s) - 1.0))
        _, ee_end, eb_end = ym_energy_su3(U, E, g_val, lat6)
        return {
            "max_norm_err": max_nrm_err,
            "measured_ym_electric_E": ee_end,
            "measured_ym_magnetic_E": eb_end,
        }

    q_conv_dt04 = run_quark_coupled("l1_plus_l4_conversion", dt_val=0.04, n_steps=40)
    q_conv_dt02 = run_quark_coupled("l1_plus_l4_conversion", dt_val=0.02, n_steps=80)
    q_htot_ratio = q_conv_dt02["max_H_total_rel_err"] / q_conv_dt04["max_H_total_rel_err"]
    q_rad = run_quark_coupled("vacuum_quark_radiation", dt_val=0.04, n_steps=40)
    lep_singlet = run_separate_singlet(dt_val=0.04, n_steps=40)

    assert q_conv_dt04["max_cov_gauss_err"] < 1e-13 and q_conv_dt04["max_norm_err"] < 1e-13
    assert q_rad["max_cov_gauss_err"] < 1e-13 and q_rad["max_norm_err"] < 1e-13
    assert lep_singlet["measured_ym_electric_E"] == 0.0 and lep_singlet["measured_ym_magnetic_E"] == 0.0

    print(f"  [29b.3 Quark vs Singlet] L1+L4 conv: P_rgb={q_conv_dt04['final_P_r_g_b']}, cov_gauss={q_conv_dt04['max_cov_gauss_err']:.2e}, H_tot_ratio={q_htot_ratio:.5f}")
    print(f"                           Vac quark rad: E_e={q_rad['final_ym_electric_E']:.4e}, E_b={q_rad['final_ym_magnetic_E']:.4e} | Measured lepton E_e={lep_singlet['measured_ym_electric_E']:.1e}")

    return {
        "timing_s": round(time.time() - t0, 3),
        "e8_c1_su3_algebra": su3_alg,
        "symplectic_6cubed_su3": {
            "dt_004_gauss_err": ge1,
            "dt_004_energy_rel_err": he1,
            "dt_004_unitarity_err": ue1,
            "dt_004_det_err": de1,
            "dt_002_gauss_err": ge2,
            "dt_002_energy_rel_err": he2,
            "dt2_convergence_ratio": round(dt2_ratio, 5),
        },
        "collision_A_L1_L2_to_L3": {
            "abelian_max_E3": ctrl_A["abelian_max_E_out"],
            "su3_g02_gauss0_err": cA_base["max_g0"],
            "su3_g02_gauss_drift_err": cA_base["max_g_drift"],
            "su3_g02_energy_rel_err": cA_base["max_h_err"],
            "su3_g02_max_E3": cA_base["max_E_out"],
            "su3_g02_step15_E3": cA_base["step15_E_out"],
            "scaling_step15_2g_2A1_2A": [round(x, 5) for x in cA_ratios],
        },
        "collision_B_L1_L4_to_L7": {
            "abelian_max_E7": ctrl_B["abelian_max_E_out"],
            "su3_g02_gauss0_err": cB_base["max_g0"],
            "su3_g02_gauss_drift_err": cB_base["max_g_drift"],
            "su3_g02_energy_rel_err": cB_base["max_h_err"],
            "su3_g02_max_E7": cB_base["max_E_out"],
            "su3_g02_step15_E7": cB_base["step15_E_out"],
            "scaling_step15_2g_2A1_2A": [round(x, 5) for x in cB_ratios],
            "E7_over_E3_step15_energy_ratio": round(ratio_E7_E3_step15, 5),
            "E7_over_E3_max_energy_ratio": round(ratio_E7_E3_max, 5),
            "rms_E7_over_rms_E3_step15": round(rms_E7_E3_step15, 5),
        },
        "quark_vs_measured_singlet_6cubed": {
            "l1_plus_l4_conversion_dt04": q_conv_dt04,
            "l1_plus_l4_conversion_dt02_H_tot_rel_err": q_conv_dt02["max_H_total_rel_err"],
            "H_total_dt2_ratio": round(q_htot_ratio, 5),
            "vacuum_quark_radiation": q_rad,
            "measured_colorless_lepton_singlet": lep_singlet,
        },
    }


# ==============================================================================
# PART 29c: Bound Multi-Turn Orbits (2D A_3 & 3D A_3 48x48x32) + 1PN Precession
# ==============================================================================
def run_part_29c():
    print("\n=== PART 29c: Bound Closed Multi-Turn Orbits (2D A_3 & 3D A_3 48x48x32) & 1PN Precession ===")
    t0 = time.time()

    ops = build_8d_ops()
    G0, G1, M8 = ops["G0"], ops["G1"], ops["M8"]
    G_unit = ops["G_unit_sp"]
    pM, sMr = ops["pM"], ops["sMr"]
    pGd, sGdi = ops["pGd"], ops["sGdi"]

    # ------------------------------------------------------------------
    # Test 1: 2D A_3-Equatorial Slice (72 x 72, C_4-symmetrized, ZERO exp(-i m Phi))
    # ------------------------------------------------------------------
    # Equatorial slice z = 0 of A_3: u along (1, 1, 0), v along (1, -1, 0)
    Ga0 = [[INV_SQRT2 * (G0[i][j] + G1[i][j]) for j in range(8)] for i in range(8)]
    Ga1 = [[INV_SQRT2 * (G0[i][j] - G1[i][j]) for j in range(8)] for i in range(8)]
    # Wait: verify Ga0^2 = Ga1^2 = I_8, {Ga0, Ga1} = 0, {Ga_a, M8} = 0
    I8 = [[1.0 + 0j if i == j else 0j for j in range(8)] for i in range(8)]
    for A, B, tgt in [(Ga0, Ga0, 2.0), (Ga1, Ga1, 2.0), (Ga0, Ga1, 0.0), (Ga0, M8, 0.0), (Ga1, M8, 0.0)]:
        AB = rmul(A, B)
        BA = rmul(B, A)
        assert max(abs(AB[r][c] + BA[r][c] - (tgt if r == c else 0.0)) for r in range(8) for c in range(8)) < 1e-14

    def to_sp2(M):
        return [[(c, M[r][c].real, M[r][c].imag) for c in range(8) if abs(M[r][c]) > 1e-12] for r in range(8)]

    Ga_sp = [to_sp2(Ga0), to_sp2(Ga1)]

    L2 = 68
    N2 = L2 * L2
    h2 = L2 // 2
    u_rel = [ix - h2 for ix in range(L2) for _ in range(L2)]
    v_rel = [iy - h2 for _ in range(L2) for iy in range(L2)]
    r_2d = [math.hypot(u, v) for u, v in zip(u_rel, v_rel)]
    up1 = [((ix + 1) % L2) * L2 + iy for ix in range(L2) for iy in range(L2)]
    um1 = [((ix - 1) % L2) * L2 + iy for ix in range(L2) for iy in range(L2)]
    vp1 = [ix * L2 + ((iy + 1) % L2) for ix in range(L2) for iy in range(L2)]
    vm1 = [ix * L2 + ((iy - 1) % L2) for ix in range(L2) for iy in range(L2)]
    edge_mask_2d = [1 if (abs(u) >= h2 - 1 or abs(v) >= h2 - 1) else 0 for u, v in zip(u_rel, v_rel)]

    mu0_2d = 0.74
    eps0_2d = 6.60
    rc_2d = 7.00
    R0_2d = 14.5
    sig_2d = 5.0

    # Exact circular momentum from relativistic lattice dispersion E(ku, kv, mu) = arccos(cos(2 mu) cos(ku) cos(kv))
    uN_R0 = eps0_2d / math.hypot(R0_2d, rc_2d)
    mu_at_R0 = mu0_2d * (1.0 - uN_R0)
    dmu_dr_R0 = mu0_2d * eps0_2d * R0_2d / ((R0_2d ** 2 + rc_2d ** 2) ** 1.5)
    k_circ_2d = 0.5
    for it in range(1, 350):
        kt = it * 0.004
        cE = math.cos(2.0 * mu_at_R0) * math.cos(kt)
        sE = math.sqrt(max(1e-12, 1.0 - cE * cE))
        dE_dk = math.cos(2.0 * mu_at_R0) * math.sin(kt) / sE
        dE_dmu = 2.0 * math.sin(2.0 * mu_at_R0) * math.cos(kt) / sE
        if kt * dE_dk / R0_2d >= dE_dmu * dmu_dr_R0:
            k_circ_2d = kt
            break
    k_esc_2d = math.acos(min(1.0, math.cos(2.0 * mu0_2d) / math.cos(2.0 * mu_at_R0)))
    print(f"  [2D Analytic Design] L2={L2}, R0={R0_2d}, mu0={mu0_2d}, mu(R0)={mu_at_R0:.4f}, u_N(0)={eps0_2d/rc_2d:.3f}<1, k_circ={k_circ_2d:.4f}, k_esc_exact={k_esc_2d:.4f}")

    def w2d_k(ku, kv, mu_v):
        cu, su = math.cos(ku), math.sin(ku)
        cv, sv = math.cos(kv), math.sin(kv)
        cm, sm = math.cos(mu_v), math.sin(mu_v)
        # W_u = cm*cu I - i su Ga0 - i sm*cu M8, W_v = cm*cv I - i sv Ga1 - i sm*cv M8
        Wu = [[(cm * cu if r == c else 0j) - 1j * su * Ga0[r][c] - 1j * sm * cu * M8[r][c] for c in range(8)] for r in range(8)]
        Wv = [[(cm * cv if r == c else 0j) - 1j * sv * Ga1[r][c] - 1j * sm * cv * M8[r][c] for c in range(8)] for r in range(8)]
        return rmul(Wv, Wu)

    def pos_proj_2d(ku, kv, mu_v):
        W = w2d_k(ku, kv, mu_v)
        cE = math.cos(2.0 * mu_v) * math.cos(ku) * math.cos(kv)
        sE = math.sqrt(max(1e-30, 1.0 - cE * cE))
        H_eff = [[(W[r][c] - W[c][r].conjugate()) / (-2j * sE) for c in range(8)] for r in range(8)]
        Pi_p = [[(0.5 if r == c else 0.0) + 0.5 * H_eff[r][c] for c in range(8)] for r in range(8)]
        return W, math.acos(cE), Pi_p

    # Verify exact dispersion theorem ((W + W^H)/2 == cos(2 mu) cos(ku) cos(kv) I_8) and Pi_+ eigenproperty
    W_t, E_t, Pp_t = pos_proj_2d(0.23, 0.41, mu_at_R0)
    lam_t = cmath.exp(-1j * E_t)
    WPp = rmul(W_t, Pp_t)
    assert max(abs(WPp[r][c] - lam_t * Pp_t[r][c]) for r in range(8) for c in range(8)) < 1e-14

    def make_packet_2d(kv0, mu_ref):
        _, _, P0 = pos_proj_2d(0.0, kv0, mu_ref)
        vref = [P0[r][0] for r in range(8)]
        nv = math.sqrt(sum(abs(z) ** 2 for z in vref))
        vref = [z / nv for z in vref]
        # Separable sum over modes within 4.5 * sig_k of (0, kv0)
        dk = 2.0 * math.pi / L2
        sig_k = 1.0 / sig_2d
        m_half = int(math.ceil(4.5 * sig_k / dk))
        ku_list = [nu * dk for nu in range(-m_half, m_half + 1)]
        kv_list = [kv0 + nv_i * dk for nv_i in range(-m_half, m_half + 1)]
        exp_u = [[cmath.exp(1j * ku * (ix - h2 - R0_2d)) for ix in range(L2)] for ku in ku_list]
        exp_v = [[cmath.exp(1j * kv * (iy - h2)) for iy in range(L2)] for kv in kv_list]

        # Build ku x iy slice first
        tmp = [[[0j] * 8 for _ in range(L2)] for _ in range(len(ku_list))]
        pi_minus_n2 = 0.0
        pi_tot_n2 = 0.0
        for iku, ku in enumerate(ku_list):
            for ikv, kv in enumerate(kv_list):
                d2 = (ku * ku + (kv - kv0) ** 2) / (sig_k * sig_k)
                if d2 > 20.25:
                    continue
                w = math.exp(-0.5 * d2)
                _, _, Pk = pos_proj_2d(ku, kv, mu_ref)
                vk = [w * sum(Pk[r][c] * vref[c] for c in range(8)) for r in range(8)]
                pm = [vk[r] - sum(Pk[r][c] * vk[c] for c in range(8)) for r in range(8)]
                pi_minus_n2 += sum(abs(z) ** 2 for z in pm)
                pi_tot_n2 += sum(abs(z) ** 2 for z in vk)
                ev = exp_v[ikv]
                tu = tmp[iku]
                for iy in range(L2):
                    eph = ev[iy]
                    tuy = tu[iy]
                    for q in range(8):
                        tuy[q] += eph * vk[q]
        pr0 = [[0.0] * N2 for _ in range(8)]
        pi0 = [[0.0] * N2 for _ in range(8)]
        for ix in range(L2):
            for iy in range(L2):
                x = ix * L2 + iy
                acc = [0j] * 8
                for iku in range(len(ku_list)):
                    eph = exp_u[iku][ix]
                    tuy = tmp[iku][iy]
                    for q in range(8):
                        acc[q] += eph * tuy[q]
                for q in range(8):
                    pr0[q][x] = acc[q].real
                    pi0[q][x] = acc[q].imag
        nrm = math.sqrt(sum(pr0[q][x] ** 2 + pi0[q][x] ** 2 for q in range(8) for x in range(N2)))
        for q in range(8):
            pr0[q] = [v / nrm for v in pr0[q]]
            pi0[q] = [v / nrm for v in pi0[q]]
        return pr0, pi0, pi_minus_n2 / pi_tot_n2

    def apply_G_2d(sr, si, dr, di, Ga_idx):
        Gr = Ga_sp[Ga_idx]
        tr, ti = [None] * 8, [None] * 8
        for r in range(8):
            nz = Gr[r]
            srr, sir = sr[r], si[r]
            if len(nz) == 2:
                (c1, g1r, g1i), (c2, g2r, g2i) = nz
                tr[r] = [s0 + g1r * a1 - g1i * b1 + g2r * a2 - g2i * b2 for s0, a1, b1, a2, b2 in zip(srr, dr[c1], di[c1], dr[c2], di[c2])]
                ti[r] = [s0 + g1r * b1 + g1i * a1 + g2r * b2 + g2i * a2 for s0, a1, b1, a2, b2 in zip(sir, dr[c1], di[c1], dr[c2], di[c2])]
            else:
                (c1, g1r, g1i) = nz[0]
                tr[r] = [s0 + g1r * a1 - g1i * b1 for s0, a1, b1 in zip(srr, dr[c1], di[c1])]
                ti[r] = [s0 + g1r * b1 + g1i * a1 for s0, a1, b1 in zip(sir, dr[c1], di[c1])]
        return tr, ti

    def step_S_u_2d(pr, pi):
        sr, si, dr, di = [None] * 8, [None] * 8, [None] * 8, [None] * 8
        for c in range(8):
            pcr, pci = pr[c], pi[c]
            prp, prm = pcr[L2:] + pcr[:L2], pcr[-L2:] + pcr[:-L2]
            pip, pim = pci[L2:] + pci[:L2], pci[-L2:] + pci[:-L2]
            sr[c] = [0.5 * (u + v) for u, v in zip(prm, prp)]
            si[c] = [0.5 * (u + v) for u, v in zip(pim, pip)]
            dr[c] = [0.5 * (u - v) for u, v in zip(prm, prp)]
            di[c] = [0.5 * (u - v) for u, v in zip(pim, pip)]
        return apply_G_2d(sr, si, dr, di, 0)

    def step_S_v_2d(pr, pi):
        sr, si, dr, di = [None] * 8, [None] * 8, [None] * 8, [None] * 8
        for c in range(8):
            pcr, pci = pr[c], pi[c]
            prp, prm = [pcr[j] for j in vp1], [pcr[j] for j in vm1]
            pip, pim = [pci[j] for j in vp1], [pci[j] for j in vm1]
            sr[c] = [0.5 * (u + v) for u, v in zip(prm, prp)]
            si[c] = [0.5 * (u + v) for u, v in zip(pim, pip)]
            dr[c] = [0.5 * (u - v) for u, v in zip(prm, prp)]
            di[c] = [0.5 * (u - v) for u, v in zip(pim, pip)]
        return apply_G_2d(sr, si, dr, di, 1)

    def app_M_2d(pr, pi, cmx, smx):
        outr, outi = [None] * 8, [None] * 8
        for r in range(8):
            c = pM[r]
            sr_val = sMr[r]
            qrr, qir, qrc, qic = pr[r], pi[r], pr[c], pi[c]
            if sr_val > 0:
                outr[r] = [cm_v * u + sm_v * w for cm_v, sm_v, u, w in zip(cmx, smx, qrr, qic)]
                outi[r] = [cm_v * u - sm_v * w for cm_v, sm_v, u, w in zip(cmx, smx, qir, qrc)]
            else:
                outr[r] = [cm_v * u - sm_v * w for cm_v, sm_v, u, w in zip(cmx, smx, qrr, qic)]
                outi[r] = [cm_v * u + sm_v * w for cm_v, sm_v, u, w in zip(cmx, smx, qir, qrc)]
        return outr, outi

    def run_2d_orbit(pr0, pi0, g_flag, alpha_1pn, T_ticks, label):
        t_start = time.time()
        pr = [list(r) for r in pr0]
        pi = [list(r) for r in pi0]
        if g_flag == 0.0:
            mux = [mu0_2d] * N2
        else:
            mux = []
            for r_val in r_2d:
                u_n = eps0_2d / math.hypot(r_val, rc_2d)
                u_1pn = u_n - (2.0 / 3.0) * alpha_1pn * (u_n * u_n)
                mux.append(max(0.02, mu0_2d * (1.0 - u_1pn)))
        cmhx = [math.cos(0.5 * m) for m in mux]
        smhx = [math.sin(0.5 * m) for m in mux]
        cmfx = [math.cos(m) for m in mux]
        smfx = [math.sin(m) for m in mux]

        phi_prev = [None]
        phi_accum = [0.0]

        def measure(t_cur):
            mu_c = mv_c = tot = leak = r_mean = 0.0
            pk_p = -1.0
            pk_x = 0
            for x in range(N2):
                p = (
                    pr[0][x]*pr[0][x] + pi[0][x]*pi[0][x]
                    + pr[1][x]*pr[1][x] + pi[1][x]*pi[1][x]
                    + pr[2][x]*pr[2][x] + pi[2][x]*pi[2][x]
                    + pr[3][x]*pr[3][x] + pi[3][x]*pi[3][x]
                    + pr[4][x]*pr[4][x] + pi[4][x]*pi[4][x]
                    + pr[5][x]*pr[5][x] + pi[5][x]*pi[5][x]
                    + pr[6][x]*pr[6][x] + pi[6][x]*pi[6][x]
                    + pr[7][x]*pr[7][x] + pi[7][x]*pi[7][x]
                )
                tot += p
                mu_c += p * u_rel[x]
                mv_c += p * v_rel[x]
                r_mean += p * r_2d[x]
                if edge_mask_2d[x]:
                    leak += p
                if p > pk_p:
                    pk_p = p
                    pk_x = x
            ang = math.atan2(mv_c, mu_c)
            if phi_prev[0] is not None:
                da = ang - phi_prev[0]
                if da > math.pi:
                    da -= 2.0 * math.pi
                elif da < -math.pi:
                    da += 2.0 * math.pi
                phi_accum[0] += da
            else:
                phi_accum[0] = ang
            phi_prev[0] = ang
            return {
                "t": t_cur,
                "u": round(mu_c, 5),
                "v": round(mv_c, 5),
                "R": round(math.hypot(mu_c, mv_c), 6),
                "r_mean": round(r_mean, 5),
                "R_pk": round(r_2d[pk_x], 5),
                "phi_deg": round(math.degrees(phi_accum[0]), 4),
                "norm_err": abs(tot - 1.0),
                "edge_leak": leak,
            }

        traj = [measure(0)]
        # Fixed C_4-symmetric W_v * W_u every tick, with half-dwell outer sandwiches merged between unmeasured steps
        pr, pi = app_M_2d(pr, pi, cmhx, smhx)
        for t in range(1, T_ticks + 1):
            pr, pi = step_S_u_2d(pr, pi)
            pr, pi = app_M_2d(pr, pi, cmfx, smfx)
            pr, pi = step_S_v_2d(pr, pi)
            if t % 4 == 0 or t == T_ticks:
                pr, pi = app_M_2d(pr, pi, cmhx, smhx)
                traj.append(measure(t))
                if t < T_ticks:
                    pr, pi = app_M_2d(pr, pi, cmhx, smhx)
            else:
                pr, pi = app_M_2d(pr, pi, cmfx, smfx)

        # Detect periapsis minima and interpolate exact (t_p, phi_p)
        periapses = []
        apastrons = []
        for idx in range(2, len(traj) - 1):
            rm1, r0, rp1 = traj[idx - 1]["R"], traj[idx]["R"], traj[idx + 1]["R"]
            if r0 < rm1 and r0 <= rp1 and r0 < 0.90 * traj[0]["R"]:
                denom = rm1 - 2.0 * r0 + rp1
                dt_sub = 0.5 * (rm1 - rp1) / denom if abs(denom) > 1e-12 else 0.0
                dt_sub = max(-0.5, min(0.5, dt_sub))
                if dt_sub >= 0.0:
                    phi_i = traj[idx]["phi_deg"] + dt_sub * (traj[idx + 1]["phi_deg"] - traj[idx]["phi_deg"])
                else:
                    phi_i = traj[idx]["phi_deg"] + dt_sub * (traj[idx]["phi_deg"] - traj[idx - 1]["phi_deg"])
                r_i = r0 - 0.125 * ((rp1 - rm1) ** 2) / denom if abs(denom) > 1e-12 else r0
                dt_step = traj[idx + 1]["t"] - traj[idx]["t"]
                periapses.append({"t_interp": round(traj[idx]["t"] + dt_step * dt_sub, 4), "R_min": round(r_i, 5), "phi_deg": round(phi_i, 4)})
            if r0 > rm1 and r0 >= rp1:
                apastrons.append({"t": traj[idx]["t"], "R_max": r0, "phi_deg": traj[idx]["phi_deg"]})

        dt_s = round(time.time() - t_start, 2)
        Rs = [row["R"] for row in traj]
        rms = [row["r_mean"] for row in traj]
        rpks = [row["R_pk"] for row in traj]
        max_lk = max(row["edge_leak"] for row in traj)
        max_nerr = max(row["norm_err"] for row in traj)
        max_rmean = max(rms)
        max_rpk = max(rpks)
        prec_deg = (periapses[1]["phi_deg"] - periapses[0]["phi_deg"] - 360.0) if len(periapses) >= 2 else None
        print(
            f"  [2D {label:16s}] ({dt_s:4.1f}s) R:[{min(Rs):.2f}..{max(Rs):.2f}], rm:[{min(rms):.2f}..{max_rmean:.2f}], "
            f"pk:[{min(rpks):.2f}..{max_rpk:.2f}], phi_end={traj[-1]['phi_deg']:+.1f} deg, "
            f"max_lk={max_lk:.2e}, peri={len(periapses)}, apa={len(apastrons)}, prec={prec_deg}"
        )
        return {
            "label": label,
            "elapsed_s": dt_s,
            "R_min": min(Rs),
            "R_max": max(Rs),
            "phi_end_deg": traj[-1]["phi_deg"],
            "min_r_mean": min(rms),
            "max_r_mean": max_rmean,
            "min_R_pk": min(rpks),
            "max_R_pk": max_rpk,
            "max_norm_err": max_nerr,
            "max_edge_leak": max_lk,
            "periapses": periapses,
            "apastrons": apastrons,
            "precession_deg": round(prec_deg, 4) if prec_deg is not None else None,
            "trajectory_every_4": traj,
        }

    T_2d = 248
    # Regimes: elliptical (0.71 * k_circ), circular (0.96 * k_circ), unbound (2.00 * k_circ), free (g=0 on elliptical)
    pr_ell, pi_ell, pim_ell = make_packet_2d(0.71 * k_circ_2d, mu_at_R0)
    pr_circ, pi_circ, pim_circ = make_packet_2d(0.96 * k_circ_2d, mu_at_R0)
    pr_esc, pi_esc, pim_esc = make_packet_2d(2.00 * k_circ_2d, mu_at_R0)
    assert pim_ell < 1e-28 and pim_circ < 1e-28 and pim_esc < 1e-28

    r2d_free = run_2d_orbit(pr_ell, pi_ell, 0.0, 0.0, 48, "free_elliptical")
    r2d_circ = run_2d_orbit(pr_circ, pi_circ, 1.0, 0.0, 160, "circular")
    r2d_ell_a0 = run_2d_orbit(pr_ell, pi_ell, 1.0, 0.0, T_2d, "elliptical_a0")
    r2d_esc = run_2d_orbit(pr_esc, pi_esc, 1.0, 0.0, 48, "unbound_flyby")

    # 1PN perihelion precession test on identical bound elliptical initial packet
    r2d_ell_am05 = run_2d_orbit(pr_ell, pi_ell, 1.0, -0.5, T_2d, "1PN_alpha_m0.5")
    r2d_ell_ap05 = run_2d_orbit(pr_ell, pi_ell, 1.0, +0.5, T_2d, "1PN_alpha_p0.5")

    prec_a0 = r2d_ell_a0["precession_deg"]
    prec_am05 = r2d_ell_am05["precession_deg"]
    prec_ap05 = r2d_ell_ap05["precession_deg"]
    dprec_m05 = (prec_am05 - prec_a0) if (prec_am05 is not None and prec_a0 is not None) else None
    dprec_p05 = (prec_ap05 - prec_a0) if (prec_ap05 is not None and prec_a0 is not None) else None
    phi_m05_diff = r2d_ell_am05["phi_end_deg"] - r2d_ell_a0["phi_end_deg"]
    phi_p05_diff = r2d_ell_ap05["phi_end_deg"] - r2d_ell_a0["phi_end_deg"]
    print(f"  [2D 1PN Precession] alpha=0: {prec_a0}, alpha=-0.5: {prec_am05} (diff={dprec_m05}), alpha=+0.5: {prec_ap05} | phi_end ordering: {r2d_ell_am05['phi_end_deg']:.1f} > {r2d_ell_a0['phi_end_deg']:.1f} > {r2d_ell_ap05['phi_end_deg']:.1f}")

    # ------------------------------------------------------------------
    # Test 2: Full 3D A_3 Unwrapped 48 x 48 x 32 Bound Orbit (ZERO exp(-i m Phi))
    # ------------------------------------------------------------------
    def mat8_step_k(kx, ky, kz, a):
        r0, r1, r2 = A3_POS_ROOTS[a]
        phi = kx * r0 + ky * r1 + kz * r2
        c, s = math.cos(phi), math.sin(phi)
        f = -1j * HALF_INV_SQRT2 * 2.0 * s
        M = [[0j] * 8 for _ in range(8)]
        for r in range(8):
            M[r][r] += c
            for col, gr, gi in G_unit[a][r]:
                M[r][col] += complex(gr, gi) * f
        return M

    def U_fixA(kx, ky, kz, seq, c0, mu):
        cm, sm = math.cos(0.5 * mu), math.sin(0.5 * mu)
        st = math.sqrt(1.0 - c0 * c0)
        Um = [[(cm if r == c else 0j) - 1j * sm * M8[r][c] for c in range(8)] for r in range(8)]
        Dp = [[0j] * 8 for _ in range(8)]
        Dm = [[0j] * 8 for _ in range(8)]
        for r in range(8):
            Dp[r][r] += c0
            Dm[r][r] += c0
            Dp[r][pGd[r]] += 1j * st * sGdi[r]
            Dm[r][pGd[r]] += -1j * st * sGdi[r]
        U = [[1.0 + 0j if r == c else 0j for c in range(8)] for r in range(8)]
        for a in seq:
            Sa = mat8_step_k(kx, ky, kz, a)
            for B in (Um, Sa, Um, Dp, Um, Sa, Um, Dm):
                U = rmul(B, U)
        return U

    def pos_proj_8(U):
        Uh = [[U[c][r].conjugate() for c in range(8)] for r in range(8)]
        Hs = [[0.5j * (U[r][c] - Uh[r][c]) for c in range(8)] for r in range(8)]
        Hc = [[0.5 * (U[r][c] + Uh[r][c]) for c in range(8)] for r in range(8)]
        Hmix = [[Hs[r][c] + 0.137291 * Hc[r][c] for c in range(8)] for r in range(8)]
        _, vecs = herm_eigh(Hmix)
        Pi_plus = [[0j] * 8 for _ in range(8)]
        for j in range(8):
            v = [vecs[r][j] for r in range(8)]
            Uv = [sum(U[r][c] * v[c] for c in range(8)) for r in range(8)]
            lam = sum(v[r].conjugate() * Uv[r] for r in range(8))
            if -math.atan2(lam.imag, lam.real) > 0.0:
                for r in range(8):
                    for c in range(8):
                        Pi_plus[r][c] += v[r] * v[c].conjugate()
        return Pi_plus

    o0 = [0, 1, 2, 3, 4, 5, 5, 4, 3, 2, 1, 0]
    s3_o0 = [o0[3 * k : 3 * k + 3] for k in range(4)]

    Lx3, Ly3, Lz3 = 48, 48, 32
    N3, roots3, _, sites3, _, nbrs3 = build_a3_fcc(Lx3, Ly3, Lz3)
    pos_idx3 = [roots3.index(r) for r in A3_POS_ROOTS]
    neg_idx3 = [roots3.index((-r[0], -r[1], -r[2])) for r in A3_POS_ROOTS]
    hx3, hy3, hz3 = Lx3 // 2, Ly3 // 2, Lz3 // 2
    xr3 = [ix - hx3 for ix, _, _ in sites3]
    yr3 = [iy - hy3 for _, iy, _ in sites3]
    zr3 = [iz - hz3 for _, _, iz in sites3]
    rxy3 = [math.hypot(x, y) for x, y in zip(xr3, yr3)]
    r3_arr = [math.sqrt(x * x + y * y + z * z) for x, y, z in zip(xr3, yr3, zr3)]
    edge_mask_3d = [1 if (abs(x) >= hx3 - 1 or abs(y) >= hy3 - 1 or abs(z) >= hz3 - 1) else 0 for x, y, z in zip(xr3, yr3, zr3)]
    pos3 = [[nbrs3[x][pos_idx3[a]] for x in range(N3)] for a in range(6)]
    neg3 = [[nbrs3[x][neg_idx3[a]] for x in range(N3)] for a in range(6)]

    c0_3d = 0.28
    st0_3d = math.sqrt(1.0 - c0_3d * c0_3d)
    mu0_3d = 0.42
    eps0_3d = 2.50
    rc_3d = 2.70
    R0_3d = 5.8
    kx0_3d = -0.10
    ky0_3d = 0.30
    sig_k_3d = 0.18
    sig_kz_3d = 0.24

    u_R0_3d = eps0_3d / math.hypot(R0_3d, rc_3d)
    mu_R0_3d = mu0_3d * (1.0 - u_R0_3d)
    E0_3d_inf = 24.0 * math.asin(c0_3d * math.sin(mu0_3d))
    E0_3d_R0 = 24.0 * math.asin(c0_3d * math.sin(mu_R0_3d))
    k_circ_3d = (3.0 / math.sqrt(2.0)) * mu0_3d * R0_3d * math.sqrt(eps0_3d) / ((R0_3d ** 2 + rc_3d ** 2) ** 0.75)
    print(f"  [3D A_3 48x48x32 Design] c0={c0_3d}, mu0={mu0_3d}, E0(R0)={E0_3d_R0:.3f} < E0(inf)={E0_3d_inf:.3f} < pi, u_N(0)={eps0_3d/rc_3d:.3f}<1, kx0={kx0_3d}, ky0={ky0_3d}")

    # Prepare 3D +E(k) initial packet matching pure-o0 stepper (t = 0 only; evolution loop uses ZERO FFT!)
    P0_3d = pos_proj_8(U_fixA(kx0_3d, ky0_3d, 0.0, o0, c0_3d, mu_R0_3d))
    vref3 = [P0_3d[r][0] for r in range(8)]
    nv3 = math.sqrt(sum(abs(z) ** 2 for z in vref3))
    vref3 = [z / nv3 for z in vref3]
    dkxy3 = 2.0 * math.pi / Lx3
    dkz3 = 2.0 * math.pi / Lz3
    kx_l3 = [kx0_3d + nkx * dkxy3 for nkx in range(-5, 6)]
    ky_l3 = [ky0_3d + nky * dkxy3 for nky in range(-5, 6)]
    kz_l3 = [nkz * dkz3 for nkz in range(-4, 5)]
    expx3 = [[cmath.exp(1j * kx * (ix - hx3 - R0_3d)) for ix in range(Lx3)] for kx in kx_l3]
    expy3 = [[cmath.exp(1j * ky * (iy - hy3)) for iy in range(Ly3)] for ky in ky_l3]
    expz3 = [[cmath.exp(1j * kz * (iz - hz3)) for iz in range(Lz3)] for kz in kz_l3]

    coeff_xyz = [[[[0j] * 8 for _ in range(Lz3)] for _ in range(len(ky_l3))] for _ in range(len(kx_l3))]
    pi_m_3d = 0.0
    pi_t_3d = 0.0
    for ikx, kx in enumerate(kx_l3):
        for iky, ky in enumerate(ky_l3):
            for ikz, kz in enumerate(kz_l3):
                d2 = ((kx - kx0_3d) ** 2 + (ky - ky0_3d) ** 2) / (sig_k_3d * sig_k_3d) + (kz * kz) / (sig_kz_3d * sig_kz_3d)
                if d2 > 14.0:
                    continue
                w = math.exp(-0.5 * d2)
                Pk = pos_proj_8(U_fixA(kx, ky, kz, o0, c0_3d, mu_R0_3d))
                vk = [w * sum(Pk[r][c] * vref3[c] for c in range(8)) for r in range(8)]
                pm = [vk[r] - sum(Pk[r][c] * vk[c] for c in range(8)) for r in range(8)]
                pi_m_3d += sum(abs(z) ** 2 for z in pm)
                pi_t_3d += sum(abs(z) ** 2 for z in vk)
                ez = expz3[ikz]
                cz = coeff_xyz[ikx][iky]
                for iz in range(Lz3):
                    eph = ez[iz]
                    czq = cz[iz]
                    for q in range(8):
                        czq[q] += eph * vk[q]
    tmp3 = [[[[0j] * 8 for _ in range(Lz3)] for _ in range(Ly3)] for _ in range(len(kx_l3))]
    for ikx in range(len(kx_l3)):
        for iky in range(len(ky_l3)):
            ey = expy3[iky]
            cz = coeff_xyz[ikx][iky]
            t_x = tmp3[ikx]
            for iy in range(Ly3):
                eph = ey[iy]
                t_xy = t_x[iy]
                for iz in range(Lz3):
                    czq = cz[iz]
                    tq = t_xy[iz]
                    for q in range(8):
                        tq[q] += eph * czq[q]
    pr3_0 = [[0.0] * N3 for _ in range(8)]
    pi3_0 = [[0.0] * N3 for _ in range(8)]
    for x, (ix, iy, iz) in enumerate(sites3):
        acc = [0j] * 8
        for ikx in range(len(kx_l3)):
            eph = expx3[ikx][ix]
            tq = tmp3[ikx][iy][iz]
            for q in range(8):
                acc[q] += eph * tq[q]
        for q in range(8):
            pr3_0[q][x], pi3_0[q][x] = acc[q].real, acc[q].imag
    nrm3 = math.sqrt(sum(pr3_0[q][x] ** 2 + pi3_0[q][x] ** 2 for q in range(8) for x in range(N3)))
    for q in range(8):
        pr3_0[q] = [v / nrm3 for v in pr3_0[q]]
        pi3_0[q] = [v / nrm3 for v in pi3_0[q]]
    pi_minus_frac_3d = pi_m_3d / pi_t_3d
    assert pi_minus_frac_3d < 1e-28

    def app_M3(pr, pi, cmx, smx):
        outr, outi = [None] * 8, [None] * 8
        for r in range(8):
            c = pM[r]
            sr_val = sMr[r]
            qrr, qir, qrc, qic = pr[r], pi[r], pr[c], pi[c]
            if sr_val > 0:
                outr[r] = [cm_v * u + sm_v * w for cm_v, sm_v, u, w in zip(cmx, smx, qrr, qic)]
                outi[r] = [cm_v * u - sm_v * w for cm_v, sm_v, u, w in zip(cmx, smx, qir, qrc)]
            else:
                outr[r] = [cm_v * u - sm_v * w for cm_v, sm_v, u, w in zip(cmx, smx, qrr, qic)]
                outi[r] = [cm_v * u + sm_v * w for cm_v, sm_v, u, w in zip(cmx, smx, qir, qrc)]
        return outr, outi

    def app_D3_const(pr, pi, sgn):
        outr, outi = [None] * 8, [None] * 8
        for r in range(8):
            ki = sgn * st0_3d * sGdi[r]
            qrr, qir = pr[r], pi[r]
            outr[r] = [c0_3d * a - ki * b for a, b in zip(qrr, qir)]
            outi[r] = [c0_3d * b + ki * a for a, b in zip(qrr, qir)]
        return outr, outi

    def app_L3(pr, pi, cmf_x, smf_x, sgn):
        outr, outi = [None] * 8, [None] * 8
        st_c = sgn * st0_3d
        for r in range(8):
            c = pM[r]
            diag_i = st_c * sGdi[r]
            s_m = sMr[r]
            qrr, qir, qrc, qic = pr[r], pi[r], pr[c], pi[c]
            if s_m > 0:
                outr[r] = [c0_3d * (cm * a + sm * d) - diag_i * b for cm, sm, a, b, d in zip(cmf_x, smf_x, qrr, qir, qic)]
                outi[r] = [c0_3d * (cm * b - sm * c2) + diag_i * a for cm, sm, a, b, c2 in zip(cmf_x, smf_x, qrr, qir, qrc)]
            else:
                outr[r] = [c0_3d * (cm * a - sm * d) - diag_i * b for cm, sm, a, b, d in zip(cmf_x, smf_x, qrr, qir, qic)]
                outi[r] = [c0_3d * (cm * b + sm * c2) + diag_i * a for cm, sm, a, b, c2 in zip(cmf_x, smf_x, qrr, qir, qrc)]
        return outr, outi

    def step_sr3(pr, pi, a):
        jpl, jml = pos3[a], neg3[a]
        sr, si, dr, di = [None] * 8, [None] * 8, [None] * 8, [None] * 8
        for c in range(8):
            pcr, pci = pr[c], pi[c]
            prp, prm = [pcr[j] for j in jpl], [pcr[j] for j in jml]
            pip, pim = [pci[j] for j in jpl], [pci[j] for j in jml]
            sr[c] = [0.5 * (u + v) for u, v in zip(prm, prp)]
            si[c] = [0.5 * (u + v) for u, v in zip(pim, pip)]
            dr[c] = [HALF_INV_SQRT2 * (u - v) for u, v in zip(prm, prp)]
            di[c] = [HALF_INV_SQRT2 * (u - v) for u, v in zip(pim, pip)]
        Gr = G_unit[a]
        tr, ti = [None] * 8, [None] * 8
        for r in range(8):
            nz = Gr[r]
            srr, sir = sr[r], si[r]
            if len(nz) == 2:
                (c1, g1r, g1i), (c2, g2r, g2i) = nz
                tr[r] = [s0 + g1r * a1 - g1i * b1 + g2r * a2 - g2i * b2 for s0, a1, b1, a2, b2 in zip(srr, dr[c1], di[c1], dr[c2], di[c2])]
                ti[r] = [s0 + g1r * b1 + g1i * a1 + g2r * b2 + g2i * a2 for s0, a1, b1, a2, b2 in zip(sir, dr[c1], di[c1], dr[c2], di[c2])]
            else:
                (c1, g1r, g1i) = nz[0]
                tr[r] = [s0 + g1r * a1 - g1i * b1 for s0, a1, b1 in zip(srr, dr[c1], di[c1])]
                ti[r] = [s0 + g1r * b1 + g1i * a1 for s0, a1, b1 in zip(sir, dr[c1], di[c1])]
        return tr, ti

    def run_3d_orbit(T_3d=40):
        t1 = time.time()
        pr = [list(r) for r in pr3_0]
        pi = [list(r) for r in pi3_0]
        mux = [max(0.02, mu0_3d * (1.0 - eps0_3d / math.hypot(r_val, rc_3d))) for r_val in r3_arr]
        cmhx = [math.cos(0.5 * m) for m in mux]
        smhx = [math.sin(0.5 * m) for m in mux]
        cmfx = [math.cos(m) for m in mux]
        smfx = [math.sin(m) for m in mux]

        phi_prev3 = [None]
        phi_acc3 = [0.0]

        def measure3(tick_num):
            mx = my = mz = tot = leak = rxy_mean = 0.0
            pk_p = -1.0
            pk_x = 0
            for x in range(N3):
                p = (
                    pr[0][x]*pr[0][x] + pi[0][x]*pi[0][x]
                    + pr[1][x]*pr[1][x] + pi[1][x]*pi[1][x]
                    + pr[2][x]*pr[2][x] + pi[2][x]*pi[2][x]
                    + pr[3][x]*pr[3][x] + pi[3][x]*pi[3][x]
                    + pr[4][x]*pr[4][x] + pi[4][x]*pi[4][x]
                    + pr[5][x]*pr[5][x] + pi[5][x]*pi[5][x]
                    + pr[6][x]*pr[6][x] + pi[6][x]*pi[6][x]
                    + pr[7][x]*pr[7][x] + pi[7][x]*pi[7][x]
                )
                tot += p
                mx += p * xr3[x]
                my += p * yr3[x]
                mz += p * zr3[x]
                rxy_mean += p * rxy3[x]
                if edge_mask_3d[x]:
                    leak += p
                if p > pk_p:
                    pk_p = p
                    pk_x = x
            ang = math.atan2(my, mx)
            if phi_prev3[0] is not None:
                da = ang - phi_prev3[0]
                if da > math.pi:
                    da -= 2.0 * math.pi
                elif da < -math.pi:
                    da += 2.0 * math.pi
                phi_acc3[0] += da
            else:
                phi_acc3[0] = ang
            phi_prev3[0] = ang
            return {
                "t": tick_num,
                "x": round(mx, 5),
                "y": round(my, 5),
                "z": round(mz, 5),
                "R": round(math.hypot(mx, my), 5),
                "r_xy_mean": round(rxy_mean, 5),
                "R_pk": round(rxy3[pk_x], 5),
                "pk_xyz": [xr3[pk_x], yr3[pk_x], zr3[pk_x]],
                "phi_deg": round(math.degrees(phi_acc3[0]), 4),
                "norm_err": abs(tot - 1.0),
                "edge_leak": leak,
            }

        traj = [measure3(0)]
        pr, pi = app_M3(pr, pi, cmhx, smhx)
        for tick in range(1, T_3d + 1):
            seq = s3_o0[(tick - 1) % 4]
            is_log = (tick % 4 == 0)
            for idx, a in enumerate(seq):
                pr, pi = step_sr3(pr, pi, a)
                pr, pi = app_L3(pr, pi, cmfx, smfx, +1)
                pr, pi = step_sr3(pr, pi, a)
                if idx + 1 < len(seq) or (not is_log and tick < T_3d):
                    pr, pi = app_L3(pr, pi, cmfx, smfx, -1)
                else:
                    pr, pi = app_M3(pr, pi, cmhx, smhx)
                    pr, pi = app_D3_const(pr, pi, -1)
            if is_log:
                traj.append(measure3(tick))
                if tick < T_3d:
                    pr, pi = app_M3(pr, pi, cmhx, smhx)
        dt_3d = round(time.time() - t1, 2)
        print(
            f"  [3D 48x48x32 Bound] ({dt_3d:.1f}s) "
            + " | ".join(f"t{r['t']}:R={r['R']:.2f}/rm={r['r_xy_mean']:.2f}/pk={r['R_pk']:.2f}/z={r['z']:+.3f}/phi={r['phi_deg']:+.0f}" for r in traj)
        )
        return traj, dt_3d

    traj_3d, dt_3d = run_3d_orbit(T_3d=40)

    return {
        "timing_s": round(time.time() - t0, 3),
        "2d_a3_equatorial_orbits": {
            "lattice": f"{L2}x{L2} ({N2} sites)",
            "params": {"mu0": mu0_2d, "eps0": eps0_2d, "rc": rc_2d, "R0": R0_2d, "sig_x": sig_2d, "k_circ": round(k_circ_2d, 5), "k_esc_exact": round(k_esc_2d, 5)},
            "pi_minus_frac_ell": pim_ell,
            "pi_minus_frac_circ": pim_circ,
            "pi_minus_frac_esc": pim_esc,
            "free_elliptical": r2d_free,
            "circular": r2d_circ,
            "elliptical_alpha_0": r2d_ell_a0,
            "unbound_flyby": r2d_esc,
            "1pn_alpha_minus_0.5": r2d_ell_am05,
            "1pn_alpha_plus_0.5": r2d_ell_ap05,
            "1pn_summary": {
                "prec_alpha_0_deg": prec_a0,
                "prec_alpha_m05_deg": prec_am05,
                "prec_alpha_p05_deg": prec_ap05,
                "shift_m05_minus_0_deg": round(dprec_m05, 4) if dprec_m05 is not None else None,
                "shift_p05_minus_0_deg": round(dprec_p05, 4) if dprec_p05 is not None else None,
                "phi_end_m05_minus_0_deg": round(phi_m05_diff, 4),
                "phi_end_p05_minus_0_deg": round(phi_p05_diff, 4),
            },
        },
        "3d_a3_48x48x32_bound_orbit": {
            "lattice": f"{Lx3}x{Ly3}x{Lz3} ({N3} sites)",
            "params": {"c0": c0_3d, "mu0": mu0_3d, "eps0": eps0_3d, "rc": rc_3d, "R0": R0_3d, "k_circ": round(k_circ_3d, 5), "kx0": kx0_3d, "ky0": ky0_3d, "sig_k": sig_k_3d, "sig_kz": sig_kz_3d, "E0_R0": round(E0_3d_R0, 5), "E0_inf": round(E0_3d_inf, 5)},
            "pi_minus_frac": pi_minus_frac_3d,
            "elapsed_s": dt_3d,
            "max_norm_err": max(r["norm_err"] for r in traj_3d),
            "max_edge_leak": max(r["edge_leak"] for r in traj_3d),
            "max_abs_z": max(abs(r["z"]) for r in traj_3d),
            "trajectory": traj_3d,
        },
    }


def main():
    t_start = time.time()
    print("=== Run 1601: Trial #29 (Wave 29B / Phase 2K-3G Green-Box Push) ===")
    print(OPEN_DEBT_1)

    res_29a = run_part_29a()
    res_29b = run_part_29b()
    res_29c = run_part_29c()

    total_s = round(time.time() - t_start, 3)
    out = {
        "trial": 29,
        "wave": "29B",
        "phase": "2K-3G Green-Box Push",
        "open_debt_1": OPEN_DEBT_1,
        "shape_not_a_result_warning": (
            "All physics labels (Dirac, Spin(1,3), SU(3)_c, gluon, quark, lepton, Yang-Mills, "
            "gravity, orbit, periapsis, apastron, 1PN, perihelion precession, WEP) denote structural shapes, "
            "not derived physics results. ZERO comparisons with measured physical constants."
        ),
        "total_runtime_s": total_s,
        "part_29a_chiral_gamma0_and_64d_walk": res_29a,
        "part_29b_e8_su3_and_3d_ym": res_29b,
        "part_29c_bound_orbits_and_1pn_precession": res_29c,
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\n[DONE] Saved {out_path} in {total_s:.3f}s")


if __name__ == "__main__":
    main()
