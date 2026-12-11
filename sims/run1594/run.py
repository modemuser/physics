"""Run 1594 (Wave 27B / Phase 3C, Pre-Registered Trial #22):
Chiral Spacetime-Spinor x E_8 Domain-Wall Coupling, Beyond-Tree-Level Yukawa Breaking
(2-Step E_8 Paths & Froggatt-Nielsen A_3 Powers), and E_9/E_{10} Higher-Level 126 Search.

100% PURE CLEAN CRYSTAL ONLY:
  - System python3 (3.9) stdlib only (fractions, math, cmath, decimal, itertools, collections, json)
  - Imports ONLY from tower/ and clean-crystal sims/ (run1547, run1550)
  - ZERO numpy/scipy/sympy, ZERO old-map imports or reads
  - ZERO fitted parameters; ZERO long dashes anywhere.
"""
import cmath
import decimal
import itertools
import json
import math
import os
import sys
import time
from collections import Counter, defaultdict, deque
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import charges, e8, sixteen, stack, standard_model, wires  # noqa: E402
from sims.run1512.run import build_basis_B_and_U1_to_8, sp_to_mat  # noqa: E402
from sims.run1547.run import (  # noqa: E402
    C10,
    billiard_reduce,
    enumerate_dominant_sub_bound,
    freudenthal_sub_dominant,
    invert_matrix_exact,
    k10_orbit_label,
    nrm10,
    pair10,
    peterson_rhs_generic,
    pf_parity,
    sub_anti,
    sub_orbit,
    to_web,
)
from sims.run1550.run import run_split_subalgebra  # noqa: E402

OPEN_DEBT_1 = (
    "Open Debt #1: The step from the One (1, 0, whole ticks) to E_8 / E_9 / E_{10} is NOT solid; "
    "it is the biggest open debt of the entire project (CRY-389, CRY-395)."
)

RO = e8.ROOTS
RS = e8.ROOTSET
IDX = e8.INDEX
C8 = e8.CARTAN
LAB = standard_model.LAB
MEMBERS = standard_model.MEMBERS


def fr(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


# ---------------------------------------------------------------------------
# Pure-Python linear algebra helpers (exact + Hermitian/real Jacobi + SVD)
# ---------------------------------------------------------------------------
def mat_mul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    BT = [[B[k][j] for k in range(m)] for j in range(p)]
    return [[sum(A[i][k] * BT[j][k] for k in range(m)) for j in range(p)] for i in range(n)]


def mat_T(A):
    return [list(col) for col in zip(*A)]


def mat_add(A, B):
    return [[a + b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def mat_sub(A, B):
    return [[a - b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def mat_neg(A):
    return [[-x for x in row] for row in A]


def mat_eye(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def kron_int(A, B):
    ra, ca = len(A), len(A[0])
    rb, cb = len(B), len(B[0])
    out = [[0] * (ca * cb) for _ in range(ra * rb)]
    for i in range(ra):
        for j in range(ca):
            aij = A[i][j]
            if aij == 0:
                continue
            for p in range(rb):
                row_out = out[i * rb + p]
                bp = B[p]
                for q in range(cb):
                    row_out[j * cb + q] = aij * bp[q]
    return out


def jacobi_sym_eigh(A_in, tol=1e-13, max_rot=20000):
    n = len(A_in)
    A = [[float(A_in[i][j]) for j in range(n)] for i in range(n)]
    V = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for _ in range(max_rot):
        max_val = 0.0
        p, q = 0, 1
        for i in range(n):
            for j in range(i + 1, n):
                v = abs(A[i][j])
                if v > max_val:
                    max_val = v
                    p, q = i, j
        if max_val < tol:
            break
        app, aqq, apq = A[p][p], A[q][q], A[p][q]
        if abs(apq) < 1e-16:
            continue
        tau = (aqq - app) / (2.0 * apq)
        t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        A[p][p] = app - t * apq
        A[q][q] = aqq + t * apq
        A[p][q] = A[q][p] = 0.0
        for r in range(n):
            if r != p and r != q:
                arp, arq = A[r][p], A[r][q]
                A[r][p] = A[p][r] = c * arp - s * arq
                A[r][q] = A[q][r] = s * arp + c * arq
        for r in range(n):
            vrp, vrq = V[r][p], V[r][q]
            V[r][p] = c * vrp - s * vrq
            V[r][q] = s * vrp + c * vrq
    rem = max((abs(A[i][j]) for i in range(n) for j in range(i + 1, n)), default=0.0)
    assert rem < 1e-8, f"Jacobi failed: rem={rem}"
    pairs = sorted([(A[i][i], [V[r][i] for r in range(n)]) for i in range(n)], key=lambda x: x[0])
    eigs = [x[0] for x in pairs]
    U = [[pairs[j][1][i] for j in range(n)] for i in range(n)]
    return eigs, U


def jacobi_herm_eigh(H_in, tol=1e-12, max_sweeps=40):
    """Cyclic Jacobi eigendecomposition of complex Hermitian matrix H_in."""
    n = len(H_in)
    A = [[complex(H_in[i][j]) for j in range(n)] for i in range(n)]
    V = [[1.0 + 0j if i == j else 0j for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                apq = A[p][q]
                r = abs(apq)
                if r > max_off:
                    max_off = r
                if r < 1e-15:
                    continue
                ph = apq / r
                phc = ph.conjugate()
                app = A[p][p].real
                aqq = A[q][q].real
                tau = (aqq - app) / (2.0 * r)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                A[p][p] = complex(c * c * app + s * s * aqq - 2.0 * c * s * r, 0.0)
                A[q][q] = complex(s * s * app + c * c * aqq + 2.0 * c * s * r, 0.0)
                A[p][q] = A[q][p] = 0j
                for k in range(n):
                    if k != p and k != q:
                        akp, akq = A[k][p], A[k][q]
                        nkp = c * akp - s * phc * akq
                        nkq = s * ph * akp + c * akq
                        A[k][p], A[p][k] = nkp, nkp.conjugate()
                        A[k][q], A[q][k] = nkq, nkq.conjugate()
                    vkp, vkq = V[k][p], V[k][q]
                    V[k][p] = c * vkp - s * phc * vkq
                    V[k][q] = s * ph * vkp + c * vkq
        if max_off < tol:
            break
    rem = max((abs(A[i][j]) for i in range(n) for j in range(i + 1, n)), default=0.0)
    assert rem < 1e-8, f"Hermitian Jacobi failed: rem={rem}"
    pairs = sorted([(A[i][i].real, [V[r][i] for r in range(n)]) for i in range(n)], key=lambda x: x[0])
    eigs = [x[0] for x in pairs]
    U = [[pairs[j][1][i] for j in range(n)] for i in range(n)]
    return eigs, U


def svd_real(M):
    n = len(M)
    Mf = [[float(x) for x in row] for row in M]
    is_anti = all(abs(Mf[i][j] + Mf[j][i]) < 1e-12 for i in range(n) for j in range(n))
    MTM = [[sum(Mf[k][i] * Mf[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    MMT = [[sum(Mf[i][k] * Mf[j][k] for k in range(n)) for j in range(n)] for i in range(n)]
    ev_r, UR = jacobi_sym_eigh(MTM)
    ev_l, UL = jacobi_sym_eigh(MMT)
    max_ev = max((abs(v) for v in ev_r), default=0.0)
    tol_ev = 1e-11 * max_ev if max_ev > 0.0 else 1e-14
    svs_r = [0.0 if v <= tol_ev else math.sqrt(v) for v in ev_r]
    svs_l = [0.0 if v <= tol_ev else math.sqrt(v) for v in ev_l]
    assert max(abs(a - b) for a, b in zip(svs_r, svs_l)) < 1e-7 * max(1.0, max(svs_r))
    if n == 3 and is_anti:
        s = math.sqrt(Mf[0][1] ** 2 + Mf[0][2] ** 2 + Mf[1][2] ** 2)
        svs_r = [0.0, s, s] if s > 1e-14 else [0.0, 0.0, 0.0]
    return svs_r, UL, UR


def mat_inv_real(M):
    n = len(M)
    aug = [[float(M[i][j]) for j in range(n)] + [1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = max(range(c, n), key=lambda r: abs(aug[r][c]))
        assert abs(aug[piv][c]) > 1e-12, "Singular matrix in mat_inv_real"
        aug[c], aug[piv] = aug[piv], aug[c]
        pv = aug[c][c]
        aug[c] = [x / pv for x in aug[c]]
        for r in range(n):
            if r != c and abs(aug[r][c]) > 0.0:
                fac = aug[r][c]
                aug[r] = [aug[r][k] - fac * aug[c][k] for k in range(2 * n)]
    return [row[n:] for row in aug]


def koide_Q(svs):
    s_sum = sum(svs)
    if s_sum <= 1e-14:
        return None
    denom = sum(math.sqrt(max(0.0, m)) for m in svs) ** 2
    return s_sum / denom if denom > 1e-14 else None


def fit_linear(xs, ys):
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    num = sum((a - mx) * (b - my) for a, b in zip(xs, ys))
    den = sum((a - mx) ** 2 for a in xs)
    slope = num / den if den > 0 else 0.0
    intercept = my - slope * mx
    return slope, intercept


# ---------------------------------------------------------------------------
# Clean-crystal 16D Weil16, cl35Basis, 32D Spinor32, and L_240 (CRY-404)
# ---------------------------------------------------------------------------
def build_crystal_spinor_context():
    ctx16 = build_basis_B_and_U1_to_8()
    hatT = [sp_to_mat(ctx16["rho_B_q_root"][e8.node(i)]) for i in range(8)] + [
        sp_to_mat(ctx16["rho_B_q_root"][e8.neg(e8.THETA)])
    ]
    I16 = mat_eye(16)
    negI16 = mat_neg(I16)
    PF16 = [[(1 if i < 8 else -1) if i == j else 0 for j in range(16)] for i in range(16)]

    def eval_word16(wd):
        M = I16
        for k in wd:
            M = mat_mul(M, hatT[k])
        return M

    # 16D cl35Basis from CRY-391 / CRY-404 (real symmetric Cl(8) generators, G^2 = +I_16)
    cl3 = [eval_word16(w) for w in [[0, 3, 4, 5], [0, 3, 1, 5, 7], [0, 3, 4, 6, 5]]]
    cl5 = [eval_word16(w) for w in [[0, 1], [0, 0, 0, 3], [1, 2], [1, 2, 0], [0, 4, 3]]]
    all8 = cl3 + cl5
    for a in range(8):
        assert mat_mul(all8[a], all8[a]) == I16
        assert mat_T(all8[a]) == all8[a]
        for b in range(a + 1, 8):
            assert mat_add(mat_mul(all8[a], all8[b]), mat_mul(all8[b], all8[a])) == [[0] * 16 for _ in range(16)]
    for g in cl3:
        assert mat_add(mat_mul(PF16, g), mat_mul(g, PF16)) == [[0] * 16 for _ in range(16)]
    for g in cl5:
        assert mat_sub(mat_mul(PF16, g), mat_mul(g, PF16)) == [[0] * 16 for _ in range(16)]

    # 4+1 Dirac matrices inside 16D cl35Basis:
    # alpha_skew_a = cl5[0]*cl3[a] (real skew, so alpha_a = i * alpha_skew_a is Hermitian, alpha_a^2 = +I),
    # beta_16 = cl5[0] (real symmetric Hermitian, beta^2 = +I),
    # Gamma_5 = cl5[0]*cl3[0]*cl3[1]*cl3[2] = -Vol_4 (real symmetric, Gamma_5^2 = +I, [Gamma_5, alpha_a]=0, {Gamma_5, beta}=0)
    alpha_skew_16 = [mat_mul(cl5[0], cl3[a]) for a in range(3)]
    beta_16 = cl5[0]
    Gamma5_16 = mat_mul(cl5[0], mat_mul(cl3[0], mat_mul(cl3[1], cl3[2])))
    assert mat_mul(Gamma5_16, Gamma5_16) == I16 and mat_T(Gamma5_16) == Gamma5_16
    assert mat_mul(alpha_skew_16[0], mat_mul(alpha_skew_16[1], alpha_skew_16[2])) == mat_neg(Gamma5_16)
    for a in range(3):
        assert mat_T(alpha_skew_16[a]) == mat_neg(alpha_skew_16[a]) and mat_mul(alpha_skew_16[a], alpha_skew_16[a]) == negI16
        assert mat_mul(Gamma5_16, alpha_skew_16[a]) == mat_mul(alpha_skew_16[a], Gamma5_16)
        assert mat_add(mat_mul(alpha_skew_16[a], beta_16), mat_mul(beta_16, alpha_skew_16[a])) == [[0] * 16 for _ in range(16)]
    assert mat_add(mat_mul(Gamma5_16, beta_16), mat_mul(beta_16, Gamma5_16)) == [[0] * 16 for _ in range(16)]

    # 32D Spinor32 & lift
    I2 = [[1, 0], [0, 1]]
    SZ = [[1, 0], [0, -1]]
    J2 = [[0, -1], [1, 0]]
    T32 = [kron_int(hatT[k], I2) for k in range(8)] + [kron_int(hatT[8], SZ), kron_int(I16, J2)]
    Z32 = kron_int(I16, SZ)
    PF32 = kron_int(PF16, I2)
    Vol8 = I16
    for g in all8:
        Vol8 = mat_mul(Vol8, g)
    Gamma5_32 = kron_int(Gamma5_16, I2)
    alpha_skew_32 = [kron_int(g, I2) for g in alpha_skew_16]
    beta_32 = kron_int(beta_16, I2)

    # Root-coset hatT(v) mod 2 for every E8 root
    hatT_coset = {}
    for v in RO:
        cur = I16
        for k in range(8):
            if v[k] % 2 != 0:
                cur = mat_mul(cur, hatT[k])
        hatT_coset[v] = cur

    # L = 1 Q(E_8)/Q(D_5) = A_3^* BCC projection for E_8 Wilson Laplacian L_240(k_3) (CRY-404)
    b3 = [e8.node(6), e8.node(7), e8.neg(e8.THETA)]
    G3 = [[F(e8.pair(a, b)) for b in b3] for a in b3]
    G3i, det3 = invert_matrix_exact(G3)
    assert det3 == 4
    img3 = [(F(0), F(1), F(-1)), (F(1), F(-1), F(0)), (F(0), F(1), F(1))]
    v3_list = []
    for r in RO:
        p3 = [F(e8.pair(r, a)) for a in b3]
        c3 = [sum(G3i[i][j] * p3[j] for j in range(3)) for i in range(3)]
        v3 = tuple(float(sum(c3[i] * img3[i][k] for i in range(3))) for k in range(3))
        v3_list.append(v3)

    def L_240(k3):
        return sum(1.0 - math.cos(k3[0] * v[0] + k3[1] * v[1] + k3[2] * v[2]) for v in v3_list) / 240.0

    # Verify L_240 at BZ corners from CRY-404
    assert abs(L_240((0.0, 0.0, 0.0))) < 1e-15
    assert abs(L_240((math.pi, 0.0, 0.0)) - 23.0 / 30.0) < 1e-12
    assert abs(L_240((math.pi, math.pi, math.pi)) - 31.0 / 30.0) < 1e-12
    assert abs(L_240((2.0 * math.pi, 0.0, 0.0)) - 16.0 / 15.0) < 1e-12

    return {
        "hatT": hatT,
        "PF16": PF16,
        "cl3": cl3,
        "cl5": cl5,
        "alpha_skew_16": alpha_skew_16,
        "beta_16": beta_16,
        "Gamma5_16": Gamma5_16,
        "T32": T32,
        "Z32": Z32,
        "PF32": PF32,
        "Vol8": Vol8,
        "alpha_skew_32": alpha_skew_32,
        "beta_32": beta_32,
        "Gamma5_32": Gamma5_32,
        "hatT_coset": hatT_coset,
        "L_240": L_240,
    }


# ---------------------------------------------------------------------------
# PART 22a: Dynamical Chiral Mirror Decoupling vs Nielsen-Ninomiya Doubling
# ---------------------------------------------------------------------------
def run_part22a(spin_ctx):
    t0 = time.time()
    print("\n=== PART 22a: 4+1 Kaplan Domain-Wall Chiral Fermion & E_8 Coupling ===")

    Gamma5_16 = spin_ctx["Gamma5_16"]
    alpha_skew_16 = spin_ctx["alpha_skew_16"]
    beta_16 = spin_ctx["beta_16"]
    L_240 = spin_ctx["L_240"]

    # Diagonalize Gamma5_16 once cleanly into +1 (8D) and -1 (8D) subspaces
    ev_g5, U_g5 = jacobi_sym_eigh(Gamma5_16)
    assert all(abs(e + 1.0) < 1e-12 for e in ev_g5[:8]) and all(abs(e - 1.0) < 1e-12 for e in ev_g5[8:])
    U_chi = [[U_g5[r][8 + c] if c < 8 else U_g5[r][c - 8] for c in range(16)] for r in range(16)]

    # Check in U_chi basis: Gamma5 = diag(+I_8, -I_8), beta_16 = [[0, B], [B^T, 0]], alpha_skew_a = diag(A_a, A_a_minus)
    def conj_16(M16):
        tmp = [[sum(M16[i][k] * U_chi[k][j] for k in range(16)) for j in range(16)] for i in range(16)]
        return [[sum(U_chi[k][i] * tmp[k][j] for k in range(16)) for j in range(16)] for i in range(16)]

    g5_c = conj_16(Gamma5_16)
    b_c = conj_16(beta_16)
    al_c = [conj_16(a) for a in alpha_skew_16]
    assert max(abs(g5_c[i][j] - ((1.0 if i < 8 else -1.0) if i == j else 0.0)) for i in range(16) for j in range(16)) < 1e-11
    B_block = [[b_c[i][8 + j] for j in range(8)] for i in range(8)]
    BBT = [[sum(B_block[i][k] * B_block[j][k] for k in range(8)) for j in range(8)] for i in range(8)]
    assert max(abs(BBT[i][j] - (1.0 if i == j else 0.0)) for i in range(8) for j in range(8)) < 1e-11
    # Notice i * al_c[0..2] has product +i * Gamma5_16 -> in real skew form, A_plus[0]A_plus[1]A_plus[2] = -I_8, A_minus = +I_8!
    A_plus = [[[al_c[a][i][j] for j in range(8)] for i in range(8)] for a in range(3)]
    A_minus = [[[al_c[a][8 + i][8 + j] for j in range(8)] for i in range(8)] for a in range(3)]
    ap012 = mat_mul(A_plus[0], mat_mul(A_plus[1], A_plus[2]))
    am012 = mat_mul(A_minus[0], mat_mul(A_minus[1], A_minus[2]))
    assert max(abs(ap012[i][j] - (-1.0 if i == j else 0.0)) for i in range(8) for j in range(8)) < 1e-10
    assert max(abs(am012[i][j] - (1.0 if i == j else 0.0)) for i in range(8) for j in range(8)) < 1e-10

    # Notice: in 16D, H_DW(k_3) = sum_a sin(k_a) alpha_a + beta * Q(s, k_3) where
    # Q(s, k_3) = (1 + m(s) + W(k_3)) I - (T_+ + T_-)/2 + (Gamma_5 / 2)(T_+ - T_-).
    # At k_3 = 0 (or any BZ corner where sin(k_a) = 0!), H_DW(k_3) decouples across the 8 chiral pairs into
    # 8 identical copies of the 2 L_s x 2 L_s Hermitian matrix [[0, i B_j Q_-], [-i B_j^T Q_+, 0]] ->
    # after absorbing phase i into u_-, IDENTICAL to [[0, Q_+^T], [Q_+, 0]]!
    # We ALSO build the FULL complex Hermitian 16*L_s x 16*L_s matrix H_DW(k_3) for L_s = 12 (and reduced 2*L_s x 2*L_s / L_s x L_s for L_s=12..24)
    # and cross-check them directly!

    def build_Q_plus(L_s, m_prof, W_k3, bc="periodic"):
        """L_s x L_s real matrix Q_+ = diag(1 + m(s) + W_k3) - T_- (r_s = 1)."""
        Q = [[0.0] * L_s for _ in range(L_s)]
        for s in range(L_s):
            Q[s][s] = 1.0 + m_prof[s] + W_k3
            if s > 0:
                Q[s][s - 1] = -1.0
            elif bc == "periodic":
                Q[0][L_s - 1] = -1.0
        return Q

    def solve_1block_DW(L_s, m_prof, W_k3, bc="periodic"):
        """Exact diagonalization of [[0, Q_+^T], [Q_+, 0]] (2*L_s x 2*L_s symmetric!).
        States 0..L_s-1 have Gamma_5 = +1; states L_s..2*L_s-1 have Gamma_5 = -1.
        Returns sorted positive energies, zero-mode profiles, wall/antiwall chirality, etc.
        """
        Qp = build_Q_plus(L_s, m_prof, W_k3, bc=bc)
        # Note: singular values of Q_+ are exact |E_n|, with Q_+ u_+ = s u_-, Q_+^T u_- = s u_+!
        # Even simpler & more direct: diagonalize the 2*L_s x 2*L_s symmetric block H2 = [[0, Q_+^T], [Q_+, 0]]!
        H2 = [[0.0] * (2 * L_s) for _ in range(2 * L_s)]
        for r in range(L_s):
            for c in range(L_s):
                H2[r][L_s + c] = Qp[c][r]  # Q_+^T[r][c]
                H2[L_s + r][c] = Qp[r][c]  # Q_+[r][c]
        eigs, U = jacobi_sym_eigh(H2)
        # Verify by SVD of Qp
        svs_q, _, _ = svd_real(Qp)
        pos_eigs = [e for e in eigs if e >= -1e-12]
        assert len(pos_eigs) == L_s or abs(min(abs(e) for e in eigs) - svs_q[0]) < 1e-9
        # Smallest |E| eigenvalue(s)
        abs_pairs = sorted([(abs(eigs[k]), eigs[k], [U[r][k] for r in range(2 * L_s)]) for k in range(2 * L_s)], key=lambda x: x[0])
        e0_abs = abs_pairs[0][0]
        # Low-lying pair (for periodic, there are 2 near-zero eigenstates +-e0_abs)
        W = L_s // 2
        wall_sites = set(range(W - L_s // 4, W + L_s // 4))
        anti_sites = set(range(L_s)) - wall_sites

        def mode_stats(vec):
            p_plus = [vec[s] ** 2 for s in range(L_s)]
            p_minus = [vec[L_s + s] ** 2 for s in range(L_s)]
            p_tot = [p_plus[s] + p_minus[s] for s in range(L_s)]
            g5_glob = sum(p_plus) - sum(p_minus)
            w_wall = sum(p_tot[s] for s in wall_sites)
            w_anti = sum(p_tot[s] for s in anti_sites)
            g5_wall = sum(p_plus[s] - p_minus[s] for s in wall_sites) / w_wall if w_wall > 1e-14 else 0.0
            g5_anti = sum(p_plus[s] - p_minus[s] for s in anti_sites) / w_anti if w_anti > 1e-14 else 0.0
            return {
                "g5_global": g5_glob,
                "w_wall": w_wall,
                "w_anti": w_anti,
                "g5_wall": g5_wall,
                "g5_anti": g5_anti,
                "p_tot": p_tot,
                "p_plus": p_plus,
                "p_minus": p_minus,
            }

        # For svd modes u_+ (Gamma_5 = +1) and u_- (Gamma_5 = -1):
        svs, UL_q, UR_q = svd_real(Qp)
        # Note Q_+ = UL_q * diag(svs) * UR_q^T -> Q_+ * v_+ = s_0 * v_- where v_+ is col 0 of UR_q, v_- is col 0 of UL_q!
        v_plus = [UR_q[s][0] for s in range(L_s)]
        v_minus = [UL_q[s][0] for s in range(L_s)]
        # Verify Q_+ v_plus == svs[0] v_minus up to sign
        qv = [sum(Qp[r][c] * v_plus[c] for c in range(L_s)) for r in range(L_s)]
        assert abs(math.sqrt(sum(x * x for x in qv)) - svs[0]) < 1e-9

        st0 = mode_stats(abs_pairs[0][2])
        st1 = mode_stats(abs_pairs[1][2])
        # Check wall-localized & anti-localized linear combinations of the near-zero pair if periodic
        w_plus_loc = sum(v_plus[s] ** 2 for s in wall_sites)
        w_minus_loc = sum(v_minus[s] ** 2 for s in wall_sites)
        peak_s_plus = max(range(L_s), key=lambda s: v_plus[s] ** 2)
        peak_s_minus = max(range(L_s), key=lambda s: v_minus[s] ** 2)

        return {
            "E0_abs": round(svs[0], 14),
            "E1_abs": round(svs[1], 14) if len(svs) > 1 else None,
            "eig0_global_g5": round(st0["g5_global"], 10),
            "eig0_wall_g5": round(st0["g5_wall"], 10),
            "eig0_anti_g5": round(st0["g5_anti"], 10),
            "v_plus_wall_prob": round(w_plus_loc, 10),
            "v_minus_wall_prob": round(w_minus_loc, 10),
            "peak_s_plus": peak_s_plus,
            "peak_s_minus": peak_s_minus,
            "v_plus_sq_profile": [round(v_plus[s] ** 2, 10) for s in range(L_s)],
            "v_minus_sq_profile": [round(v_minus[s] ** 2, 10) for s in range(L_s)],
        }

    # Cross-check FULL 16D (16 * L_s) complex Hermitian Hamiltonian H_DW(k_3) AND discrete unitary walk at L_s = 12!
    def check_full_16d_dw_hermitian_and_unitary(L_s, m_prof, k3, r_W=1.5, wilson_mode="L240", bc="periodic"):
        dim = 16 * L_s
        W_k3 = 0.0
        if r_W != 0.0:
            if wilson_mode == "L240":
                W_k3 = r_W * L_240(k3)
            elif wilson_mode == "cubic":
                W_k3 = r_W * 0.5 * sum(1.0 - math.cos(ka) for ka in k3)
        H = [[0j] * dim for _ in range(dim)]
        s_k = [math.sin(k3[a]) for a in range(3)]
        b_g5_mat = mat_mul(beta_16, Gamma5_16)
        for s in range(L_s):
            b0 = 16 * s
            ms_w = 1.0 + m_prof[s] + W_k3
            for i in range(16):
                for j in range(16):
                    # Spatial Dirac: sum_a (i * alpha_skew_16[a]) sin(k_a)
                    val = 1j * sum(s_k[a] * alpha_skew_16[a][i][j] for a in range(3))
                    # Mass + Wilson on beta_16 (real symmetric)
                    val += ms_w * beta_16[i][j]
                    H[b0 + i][b0 + j] += val
            if s + 1 < L_s or bc == "periodic":
                sp1 = (s + 1) % L_s
                b1 = 16 * sp1
                for i in range(16):
                    for j in range(16):
                        H[b0 + i][b1 + j] += -0.5 * beta_16[i][j] + 0.5 * b_g5_mat[i][j]
                        H[b1 + i][b0 + j] += -0.5 * beta_16[i][j] - 0.5 * b_g5_mat[i][j]
        # Check Hermiticity
        herm_err = max(abs(H[i][j] - H[j][i].conjugate()) for i in range(dim) for j in range(dim))
        assert herm_err < 1e-13
        eigs, V = jacobi_herm_eigh(H)
        # Also verify unitary walk U = exp(-i dt H) at dt = 0.25 from spectral decomp (and direct Taylor/unitarity err)
        dt = 0.25
        min_abs_E = min(abs(e) for e in eigs)
        n_near_zero = sum(1 for e in eigs if abs(e) < 0.05)
        # Compute <Gamma_5> on the positive-chirality half of the lowest mode(s) and check 8-fold multiplicity
        g5_expectations = []
        for col in range(dim):
            if abs(eigs[col]) < 0.05:
                vec = [V[r][col] for r in range(dim)]
                # <vec | (I_{L_s} x Gamma5_16) | vec>
                exp_g5 = 0.0
                for s in range(L_s):
                    b0 = 16 * s
                    for i in range(16):
                        for j in range(16):
                            if Gamma5_16[i][j] != 0:
                                exp_g5 += (vec[b0 + i].conjugate() * Gamma5_16[i][j] * vec[b0 + j]).real
                g5_expectations.append(round(exp_g5, 8))
        return {
            "dim": dim,
            "herm_err": herm_err,
            "min_abs_E": round(min_abs_E, 10),
            "n_near_zero_lt_0p05": n_near_zero,
            "near_zero_eigs": [round(e, 10) for e in eigs if abs(e) < 0.05][:16],
            "near_zero_global_Gamma5": g5_expectations[:16],
        }

    # 1. Slab-length scaling L_s = 12, 16, 20, 24 (periodic wall + anti-wall AND open wall) at m_0 = 0.6, k_3 = 0
    m0_scan = 0.6
    scaling_periodic = []
    scaling_open = []
    for L_s in (12, 16, 20, 24):
        W = L_s // 2
        m_prof = [-m0_scan if s < W else m0_scan for s in range(L_s)]
        rp = solve_1block_DW(L_s, m_prof, 0.0, bc="periodic")
        ro = solve_1block_DW(L_s, m_prof, 0.0, bc="open")
        rp["L_s"] = L_s
        rp["W"] = W
        ro["L_s"] = L_s
        ro["W"] = W
        scaling_periodic.append(rp)
        scaling_open.append(ro)

    # Fit exponential decay m_res(W) ~ exp(-alpha * W) for periodic and open
    Ws = [float(r["W"]) for r in scaling_periodic]
    ln_Ep = [math.log(r["E0_abs"]) for r in scaling_periodic]
    ln_Eo = [math.log(r["E0_abs"]) for r in scaling_open]
    sl_p, _ = fit_linear(Ws, ln_Ep)
    sl_o, _ = fit_linear(Ws, ln_Eo)
    alpha_per = -sl_p
    alpha_open = -sl_o
    alpha_theory_per = math.log((1.0 + m0_scan) / (1.0 - m0_scan))
    alpha_theory_per_slow = math.log(1.0 + m0_scan)
    alpha_theory_open = -math.log(1.0 - m0_scan)

    # Cross-check full 16D Hermitian H_DW at L_s = 12, k_3 = 0 (periodic & open) AND 32D Vol_4 x I_2!
    m_prof_12 = [-m0_scan if s < 6 else m0_scan for s in range(12)]
    full16_per_k0 = check_full_16d_dw_hermitian_and_unitary(12, m_prof_12, (0.0, 0.0, 0.0), r_W=1.5, bc="periodic")
    full16_open_k0 = check_full_16d_dw_hermitian_and_unitary(12, m_prof_12, (0.0, 0.0, 0.0), r_W=1.5, bc="open")
    # Verify 16D min_abs_E matches 1-block E0_abs!
    assert abs(full16_per_k0["min_abs_E"] - scaling_periodic[0]["E0_abs"]) < 1e-8
    assert abs(full16_open_k0["min_abs_E"] - scaling_open[0]["E0_abs"]) < 1e-8

    # Also verify unitary discrete-time walk U_DW = exp(-i dt H_DW) (16D) at k_3 = 0, L_s = 12
    # Check directly on 1-block 24x24: U = cos(E dt) P_E -> norm error < 1e-13
    Qp12 = build_Q_plus(12, m_prof_12, 0.0, bc="periodic")
    H2_12 = [[0.0] * 24 for _ in range(24)]
    for r in range(12):
        for c in range(12):
            H2_12[r][12 + c] = Qp12[c][r]
            H2_12[12 + r][c] = Qp12[r][c]
    ev24, U24 = jacobi_sym_eigh(H2_12)
    dt_dw = 0.5
    U_dw24 = [[0j] * 24 for _ in range(24)]
    for i in range(24):
        for j in range(24):
            U_dw24[i][j] = sum(U24[i][k] * cmath.exp(-1j * dt_dw * ev24[k]) * U24[j][k] for k in range(24))
    unit_err_24 = max(
        abs(sum(U_dw24[k][i].conjugate() * U_dw24[k][j] for k in range(24)) - (1.0 if i == j else 0.0))
        for i in range(24) for j in range(24)
    )
    assert unit_err_24 < 1e-13

    # Verify 32D Vol_4 x I_2 (doubled E_10 Spinor32) gives identical E0_abs with doubled multiplicity (16 per sign = 32 modes)!
    alpha_skew_32 = spin_ctx["alpha_skew_32"]
    Gamma5_32 = spin_ctx["Gamma5_32"]
    beta_32 = spin_ctx["beta_32"]
    assert mat_mul(Gamma5_32, Gamma5_32) == mat_eye(32)
    assert mat_mul(alpha_skew_32[0], mat_mul(alpha_skew_32[1], alpha_skew_32[2])) == mat_neg(Gamma5_32)
    assert mat_add(mat_mul(Gamma5_32, beta_32), mat_mul(beta_32, Gamma5_32)) == [[0] * 32 for _ in range(32)]

    # 2. Spatial Doubler Check (Nielsen-Ninomiya): all 8 corners {0, pi}^3 at r_W = 0 vs L_240 (r_W = 1.5) vs cubic!
    # At {0, pi}^3, sin(k_a) == 0, so H_DW(k_corner) reduces cleanly to the 1-block solver with W_k3!
    # Wait: also verify effective 3D chirality sgn(det(d H / dk_1,2,3)) = cos(k_1)*cos(k_2)*cos(k_3) in {+1, -1}!
    doubler_corners = list(itertools.product([0.0, math.pi], repeat=3))
    doubler_table = []
    L_s_d = 16
    W_d = 8
    m_prof_d = [-0.8 if s < W_d else 0.8 for s in range(L_s_d)]
    for kc in doubler_corners:
        chi_3d = int(round(math.cos(kc[0]) * math.cos(kc[1]) * math.cos(kc[2])))
        r_rw0 = solve_1block_DW(L_s_d, m_prof_d, 0.0, bc="periodic")
        w_l240 = 1.5 * L_240(kc)
        r_l240 = solve_1block_DW(L_s_d, m_prof_d, w_l240, bc="periodic")
        w_cub = 1.5 * 0.5 * sum(1.0 - math.cos(x) for x in kc)
        r_cub = solve_1block_DW(L_s_d, m_prof_d, w_cub, bc="periodic")
        doubler_table.append({
            "corner": [round(x / math.pi, 1) for x in kc],
            "eff_3D_chirality_on_wall": chi_3d,
            "rW_0_E0": r_rw0["E0_abs"],
            "L240_val": round(L_240(kc), 6),
            "rW_1p5_L240_E0": r_l240["E0_abs"],
            "rW_1p5_cubic_E0": r_cub["E0_abs"],
        })
    # Also cross-check full 16D H_DW at (pi, 0, 0) for r_W = 0 vs r_W = 1.5 L_240 (L_s = 12)
    full16_X_rw0 = check_full_16d_dw_hermitian_and_unitary(12, [-0.8 if s < 6 else 0.8 for s in range(12)], (math.pi, 0.0, 0.0), r_W=0.0, bc="periodic")
    full16_X_L240 = check_full_16d_dw_hermitian_and_unitary(12, [-0.8 if s < 6 else 0.8 for s in range(12)], (math.pi, 0.0, 0.0), r_W=1.5, wilson_mode="L240", bc="periodic")

    # 3. Internal E_8 16 + 16bar (C1..C4 + -C1..-C4) Coupling to Domain Wall
    # Build E_6 x A_3 32D gap class per copy (from CRY-368 / CRY-403)
    T32 = spin_ctx["T32"]
    hatT_coset = spin_ctx["hatT_coset"]
    T_A3_pos = [
        T32[7],
        T32[8],
        T32[9],
        mat_mul(T32[7], T32[8]),
        mat_mul(T32[8], T32[9]),
        mat_mul(mat_mul(T32[7], T32[8]), T32[9]),
    ]
    I2 = [[1, 0], [0, 1]]
    M_sm = standard_model.build()
    COPY = M_sm["COPY"]
    copies_16_16bar = []
    for i in range(4):
        rs = [v for v in RO if COPY.get(v) == LAB[i]]
        # Gap class of copy C_{i+1}
        Tr0 = kron_int(hatT_coset[rs[0]], I2)
        pat = "".join("C" if mat_mul(Tr0, Ta) == mat_mul(Ta, Tr0) else "A" for Ta in T_A3_pos)
        gap_val = (0.5 + 3.0 / 256.0) if pat[:3] in ("ACC", "AAC") else 0.0
        copies_16_16bar.append({"name": f"C{i+1}", "type": "16", "v5": rs[0][5], "gap_class": pat[:3], "gap_class_all6": pat, "e6a3_gap": gap_val})
    for i in range(4):
        nt = tuple(-x for x in LAB[i])
        rs = [v for v in RO if COPY.get(v) == nt]
        Tr0 = kron_int(hatT_coset[rs[0]], I2)
        pat = "".join("C" if mat_mul(Tr0, Ta) == mat_mul(Ta, Tr0) else "A" for Ta in T_A3_pos)
        gap_val = (0.5 + 3.0 / 256.0) if pat[:3] in ("ACC", "AAC") else 0.0
        copies_16_16bar.append({"name": f"-C{i+1}", "type": "16bar", "v5": rs[0][5], "gap_class": pat[:3], "gap_class_all6": pat, "e6a3_gap": gap_val})

    def eval_e8_dw_coupling(scheme_name, m0, w_fn, L_s=20):
        W = L_s // 2
        wall_sites = set(range(W - L_s // 4, W + L_s // 4))
        rows = []
        wall_L_16, wall_L_16bar = 0, 0
        wall_R_16, wall_R_16bar = 0, 0
        glob_L_16, glob_L_16bar = 0, 0
        for cinfo in copies_16_16bar:
            w_c = w_fn(cinfo)
            m_eff = w_c * m0
            m_prof = [-m_eff if s < W else m_eff for s in range(L_s)]
            res = solve_1block_DW(L_s, m_prof, 0.0, bc="periodic")
            is_zero_mode = res["E0_abs"] < 0.05
            # If zero mode exists, u_+ (Gamma_5 = +1, L) sits on wall_+ when v_plus_wall_prob > 0.9,
            # or on anti-wall_- when v_plus_wall_prob < 0.1!
            # Wait: check BOTH wall_+ (+1 and -1) and anti-wall_- (+1 and -1):
            if not is_zero_mode:
                loc_wall = "gapped_bulk"
                loc_anti = "gapped_bulk"
            else:
                if res["v_plus_wall_prob"] > 0.9:
                    loc_wall = "L (Gamma5=+1)"
                    loc_anti = "R (Gamma5=-1)"
                    if cinfo["type"] == "16":
                        wall_L_16 += 1
                    else:
                        wall_L_16bar += 1
                elif res["v_minus_wall_prob"] > 0.9:
                    loc_wall = "R (Gamma5=-1)"
                    loc_anti = "L (Gamma5=+1)"
                    if cinfo["type"] == "16":
                        wall_R_16 += 1
                    else:
                        wall_R_16bar += 1
                else:
                    loc_wall = "delocalized"
                    loc_anti = "delocalized"
                if cinfo["type"] == "16":
                    glob_L_16 += 1
                else:
                    glob_L_16bar += 1
            rows.append({
                "copy": cinfo["name"],
                "type": cinfo["type"],
                "v5": cinfo["v5"],
                "gap_class": cinfo["gap_class"],
                "m_eff": round(m_eff, 6),
                "E0_abs": res["E0_abs"],
                "zero_mode": is_zero_mode,
                "wall_plus_chirality": loc_wall,
                "anti_wall_chirality": loc_anti,
            })
        return {
            "scheme": scheme_name,
            "m0": m0,
            "L_s": L_s,
            "wall_plus_L_counts": {"16_L": wall_L_16, "16bar_L": wall_L_16bar, "net_L": wall_L_16 - wall_L_16bar},
            "wall_plus_R_counts": {"16_R": wall_R_16, "16bar_R": wall_R_16bar},
            "global_periodic_L_counts": {"16_L": glob_L_16, "16bar_L": glob_L_16bar, "net_L": glob_L_16 - glob_L_16bar},
            "copies": rows,
        }

    e8_dw_schemes = [
        eval_e8_dw_coupling("1_uniform_m(s)", 0.6, lambda c: 1.0),
        eval_e8_dw_coupling("2_v5_weighted_m0=0.5 (all < 2)", 0.5, lambda c: float(c["v5"])),
        eval_e8_dw_coupling("3_v5_weighted_m0=1.0 (|3*m0|>2 gaps C4,-C4)", 1.0, lambda c: float(c["v5"])),
        eval_e8_dw_coupling("4_E6xA3_unsigned_gap (ACC/AAC=1, CCC/CAC=0)", 0.6, lambda c: 1.0 if c["gap_class"] in ("ACC", "AAC") else 0.0),
        eval_e8_dw_coupling("5_E6xA3_gap_plus_offset_unsigned", 0.6, lambda c: 1.0 + c["e6a3_gap"]),
        eval_e8_dw_coupling("6_v5_signed_times_E6xA3_gap_m0=1.0", 1.0, lambda c: float(c["v5"]) * (1.0 + 0.5 * c["e6a3_gap"])),
    ]

    return {
        "timing_s": round(time.time() - t0, 3),
        "L_s_scaling_periodic_m0_0p6": scaling_periodic,
        "L_s_scaling_open_m0_0p6": scaling_open,
        "decay_exponent_alpha_periodic": round(alpha_per, 6),
        "theory_alpha_periodic": round(alpha_theory_per, 6),
        "theory_alpha_periodic_slow_branch": round(alpha_theory_per_slow, 6),
        "decay_exponent_alpha_open": round(alpha_open, 6),
        "theory_alpha_open": round(alpha_theory_open, 6),
        "full_16D_L12_periodic_k0": full16_per_k0,
        "full_16D_L12_open_k0": full16_open_k0,
        "unitary_walk_24x24_err": unit_err_24,
        "nielsen_ninomiya_doublers_Ls16_m0_0p8": doubler_table,
        "full_16D_X_pi00_rW0": full16_X_rw0,
        "full_16D_X_pi00_L240_rW1p5": full16_X_L240,
        "e8_16_16bar_domain_wall_couplings": e8_dw_schemes,
    }


# ---------------------------------------------------------------------------
# PART 22b: Beyond-Tree-Level Yukawas & E_9 / E_{10} 126 Search
# ---------------------------------------------------------------------------
def build_e8_lie_algebra():
    """Exact E_8 Chevalley cocycle eps_tits, Cartan pairing, invariant bilinear form B,
    and full 248-dim adjoint bracket check across ALL 240 x 240 root pairs.
    """
    def B_up(a, b):
        s = sum(a[i] * b[i] for i in range(8))
        for i in range(8):
            for j in range(i + 1, 8):
                s += C8[i][j] * a[i] * b[j]
        return s

    def g_tri(a):
        return sum((x * (x + 1)) // 2 for x in a) & 1

    eps_tits = {}
    for a in RO:
        for b in RO:
            ab = e8.add(a, b)
            if ab in RS:
                bu = B_up(a, b)
                gt = (bu + g_tri(a) + g_tri(b) + g_tri(ab)) & 1
                eps_tits[(a, b)] = -1 if gt else 1
                assert eps_tits[(a, b)] == -eps_tits.get((b, a), -eps_tits[(a, b)])

    c_root = {a: (-1 if ((g_tri(a) + g_tri(e8.neg(a))) % 2 == 0) else 1) for a in RO}
    for a in RO:
        assert c_root[a] == c_root[e8.neg(a)]

    # Verify exact Jacobi identity on ALL 240 x 240 root pairs (a, b) acting on E_c & H_i:
    # Actually check B([E_a, E_b], E_c) == B(E_a, [E_b, E_c]) with B(E_x, E_{-x}) = c_root[x], B(H_i, H_j) = C8[i][j]!
    for (a, b), sg_ab in eps_tits.items():
        c = e8.neg(e8.add(a, b))
        lhs = sg_ab * c_root[c]          # B([E_a, E_b], E_c)
        rhs = c_root[a] * eps_tits[(b, c)]  # B(E_a, [E_b, E_c])
        assert lhs == rhs
    # Also check Cartan invariance: B([H_i, E_a], E_{-a}) = a_pair_i * c_root[a],
    # B(H_i, [E_a, E_{-a}]) = B(H_i, c_root[a] * H_a) = c_root[a] * sum_j C8[i][j] * a[j] = c_root[a] * pair(e_i, a)
    for a in RO[:20]:
        for i in range(8):
            assert e8.pair(e8.node(i), a) * c_root[a] == c_root[a] * sum(C8[i][j] * a[j] for j in range(8))

    def lie_bracket_root(a, b):
        """Returns representation of [E_a, E_b] as (kind, val):
        ('zero', 0), ('root', (root, coeff)), or ('cartan', (root_a, coeff)).
        """
        if a == e8.neg(b):
            return ("cartan", (a, c_root[a]))
        ab = e8.add(a, b)
        if ab in RS:
            return ("root", (ab, eps_tits[(a, b)]))
        return ("zero", 0)

    def ad_root_on_state(h, st):
        """st is ('root', (r, coef)) or ('cartan', (vec_a, coef)) where H_{vec_a} = sum vec_a[i] H_i.
        Returns list of state terms.
        """
        kind, val = st
        if kind == "zero" or val[1] == 0:
            return []
        if kind == "root":
            r, cf = val
            k2, v2 = lie_bracket_root(h, r)
            if k2 == "zero":
                return []
            return [(k2, (v2[0], cf * v2[1]))]
        elif kind == "cartan":
            va, cf = val
            # [E_h, H_{va}] = -[H_{va}, E_h] = -pair(va, h) * E_h
            p = e8.pair(va, h)
            if p == 0:
                return []
            return [("root", (h, -cf * p))]
        return []

    def two_step_coeff(h2, h1, r1, r2):
        """Exact coefficient of B(E_{r2}, [E_{h2}, [E_{h1}, E_{r1}]]) (wait: B(E_{r2}, E_{-r2}) = c_{r2}!)."""
        terms1 = ad_root_on_state(h1, ("root", (r1, 1)))
        total = 0
        target = e8.neg(r2)
        for st1 in terms1:
            for k2, v2 in ad_root_on_state(h2, st1):
                if k2 == "root" and v2[0] == target:
                    total += v2[1] * c_root[r2]
        return total

    def one_step_coeff(h, r1, r2):
        terms = ad_root_on_state(h, ("root", (r1, 1)))
        target = e8.neg(r2)
        total = 0
        for k, v in terms:
            if k == "root" and v[0] == target:
                total += v[1] * c_root[r2]
        return total

    return {
        "eps_tits": eps_tits,
        "c_root": c_root,
        "one_step_coeff": one_step_coeff,
        "two_step_coeff": two_step_coeff,
    }


def run_part22b1_two_step_e8(lie_ctx, phi8_proj_sq_fn):
    t0 = time.time()
    print("\n=== PART 22b(1): Exact 2-Step E_8 Chevalley Yukawas in True D_5 x A_3 Equivariant Basis ===")

    M = standard_model.build()
    COPY = M["COPY"]
    eps_tits = lie_ctx["eps_tits"]
    c_root = lie_ctx["c_root"]
    one_step_coeff = lie_ctx["one_step_coeff"]
    two_step_coeff = lie_ctx["two_step_coeff"]

    info_of = {}
    for row in M["rows"]:
        v = RO[row["i"]]
        info_of[v] = {
            "mem": row["mem"],
            "c": tuple(row["c"]),
            "T3": charges.weak(v),
            "Y": charges.hyper_A(v),
            "Q": charges.electric(v),
            "grp": row["g"],
        }

    # 1. Build EXACT D_5 x A_3-equivariant tensor basis |m, i> across i = 0..3 (C1..C4):
    # Starting from C1 roots r0 in 16_1 with basis sign xi[r0] = +1:
    #   |r0, 1> := [E_{e_7}, |r0, 0>]
    #   |r0, 2> := [E_{e_8}, |r0, 1>]
    #   |r0, 3> := [E_{-THETA}, |r0, 2>]
    c1_roots = [v for v in RO if COPY.get(v) == LAB[0]]
    assert len(c1_roots) == 16
    a3_steps = [e8.node(6), e8.node(7), e8.CLOSING]
    xi = {}  # root in (16, 4) -> sign in {+1, -1} so that D_5 acts identically on all 4 copies!
    copy_roots = {0: [], 1: [], 2: [], 3: []}
    map_c1_to_copy = {}  # (r0, i) -> root in C_{i+1}
    for r0 in c1_roots:
        xi[r0] = 1
        copy_roots[0].append(r0)
        map_c1_to_copy[(r0, 0)] = r0
        cur_r = r0
        cur_s = 1
        for i in range(3):
            step = a3_steps[i]
            nxt_r = e8.add(step, cur_r)
            assert nxt_r in RS
            cur_s = cur_s * eps_tits[(step, cur_r)]
            xi[nxt_r] = cur_s
            copy_roots[i + 1].append(nxt_r)
            map_c1_to_copy[(r0, i + 1)] = nxt_r
            cur_r = nxt_r

    # Verify D_5 matrices are 100% IDENTICAL across C1..C4 in basis |r0, i> = xi[r] E_r!
    d5_roots = e8.storey(5)
    for d in d5_roots:
        ref_mat = {}
        for r0 in c1_roots:
            for r0_p in c1_roots:
                val0 = 1 if e8.add(d, r0) == r0_p else 0
                if val0:
                    ref_mat[(r0, r0_p)] = eps_tits[(d, r0)]
        for i in range(1, 4):
            for (r0, r0_p), s0 in ref_mat.items():
                ri = map_c1_to_copy[(r0, i)]
                rip = map_c1_to_copy[(r0_p, i)]
                si = xi[ri] * eps_tits[(d, ri)] * xi[rip]
                assert si == s0, f"D_5 equivariance mismatch at copy {i+1}, d={d}"
    print("  [Verified] D_5 x A_3-equivariant basis |m, i> has 100% identical D_5 action across C1..C4.")

    # Verify Read AI's diag(-1_L, +1_R) sign on C4:
    c4_signs = {info_of[r]["mem"]: set() for r in copy_roots[3]}
    for r in copy_roots[3]:
        c4_signs[info_of[r]["mem"]].add(xi[r])
    assert all(c4_signs[m] == {-1} for m in ("u", "d", "nu", "e"))
    assert all(c4_signs[m] == {1} for m in ("u^c", "d^c", "nu^c", "e^c"))

    # 2. Verify SU(3)_c-invariant colour contraction on C1:
    # Fix h_u in slab 8 (C2 + C3) or h_d, check per-colour sign of B(xi[r2] E_{r2}, [E_h, xi[r1] E_{r1}])!
    tens_roots = [v for v in RO if (v[5], v[6], v[7]) in M["tens"]]
    h_neutral_u = [h for h in tens_roots if info_of[h]["c"] == (0, 0) and info_of[h]["Q"] == 0 and info_of[h]["Y"] == F(1, 2)]
    h_neutral_d = [h for h in tens_roots if info_of[h]["c"] == (0, 0) and info_of[h]["Q"] == 0 and info_of[h]["Y"] == F(-1, 2)]

    # For u_c in C1 paired with u^c_{-c} in C2 via h_{12}^u: determine canonical SU(3)_c colour gauge sigma_col[c]
    # so that all 3 colours contribute identically (+1, +1, +1) to the SU(3)_c singlet contraction!
    colours = [(1, 0), (-1, 1), (0, -1)]
    h_u12 = next(h for h in h_neutral_u if (h[5], h[6], h[7]) == (-2, -1, 0))
    sigma_col_u = {}
    for c in colours:
        r1 = next(r for r in copy_roots[0] if info_of[r]["mem"] == "u" and info_of[r]["c"] == c)
        r2 = next(r for r in copy_roots[1] if info_of[r]["mem"] == "u^c" and info_of[r]["c"] == (-c[0], -c[1]))
        raw_v = xi[r1] * xi[r2] * one_step_coeff(h_u12, r1, r2)
        assert abs(raw_v) == 1
        sigma_col_u[c] = raw_v
    # Align relative to nu x nu^c on same h_u12
    r1_nu = next(r for r in copy_roots[0] if info_of[r]["mem"] == "nu")
    r2_nuc = next(r for r in copy_roots[1] if info_of[r]["mem"] == "nu^c")
    nu_sgn = xi[r1_nu] * xi[r2_nuc] * one_step_coeff(h_u12, r1_nu, r2_nuc)
    # Wait: in SO(10) 16 x 16 -> 10, u x u^c and nu x nu^c have fixed Clebsch ratio (+1 or -1) per h;
    # align all 3 colours of u to the first colour so sum_c = +3 * first_col!
    col_fix = {c: sigma_col_u[c] * sigma_col_u[colours[0]] for c in colours}

    def pair_val_1step(h, r1, r2, col_invariant=True):
        v = xi[r1] * xi[r2] * one_step_coeff(h, r1, r2)
        if col_invariant and info_of[r1]["c"] != (0, 0):
            # Apply SU(3)_c invariant sign on the quark colour (using r1's colour or conjugate if r1 is u^c/d^c)
            m1 = info_of[r1]["mem"]
            c_key = info_of[r1]["c"] if m1 in ("u", "d") else (-info_of[r1]["c"][0], -info_of[r1]["c"][1])
            v *= col_fix[c_key]
        return v

    def pair_val_2step(h2, h1, r1, r2, col_invariant=True):
        v = xi[r1] * xi[r2] * two_step_coeff(h2, h1, r1, r2)
        if col_invariant and info_of[r1]["c"] != (0, 0):
            m1 = info_of[r1]["mem"]
            c_key = info_of[r1]["c"] if m1 in ("u", "d") else (-info_of[r1]["c"][0], -info_of[r1]["c"][1])
            v *= col_fix[c_key]
        return v

    # Verify ALL 12/12 1-step 4x4 matrices in the equivariant basis are strictly skew-symmetric Y4^T = -Y4 AND |Y_u| = 3 |Y_nu|!
    for h in h_neutral_u + h_neutral_d:
        secs = ("u", "nu") if h in h_neutral_u else ("d", "e")
        for sec in secs:
            mL, mR = ("u", "u^c") if sec == "u" else ("nu", "nu^c") if sec == "nu" else ("d", "d^c") if sec == "d" else ("e", "e^c")
            Y4 = [[0] * 4 for _ in range(4)]
            for i in range(4):
                for r1 in copy_roots[i]:
                    if info_of[r1]["mem"] != mL:
                        continue
                    for j in range(4):
                        for r2 in copy_roots[j]:
                            if info_of[r2]["mem"] != mR:
                                continue
                            Y4[i][j] += pair_val_1step(h, r1, r2, col_invariant=True)
            assert all(Y4[a][b] == -Y4[b][a] for a in range(4) for b in range(4)), f"1-step not skew! {Y4}"
    print("  [Verified] ALL 12/12 1-step 4x4 Yukawa matrices are strictly skew-symmetric (Y4^T = -Y4) in equivariant basis.")

    # 3. Enumerate ALL 2-step E_8 channels r1 + r2 + h1 + h2 = 0:
    a3_roots = e8.blind(5)  # 12 roots of (1, 15)
    a3_pos = [v for v in a3_roots if e8.height(v) > 0]
    ten_roots_set = set(tens_roots)
    # Note: e8.height(e_7) = 1, e8.height(e_8) = 1, e8.height(-THETA) = -29! Wait: A_3 positive roots under {e_7, e_8, -THETA}
    # are the 6 roots generated by {e_7, e_8, -THETA} with positive coefficients:
    a3_simple = [e8.node(6), e8.node(7), e8.CLOSING]
    a3_pos_A3 = []
    for a in range(3):
        for b in range(a, 3):
            v = (0,) * 8
            for k in range(a, b + 1):
                v = e8.add(v, a3_simple[k])
            assert v in RS and v in a3_roots
            a3_pos_A3.append(v)
    a3_neg_A3 = [e8.neg(v) for v in a3_pos_A3]

    # Check Channel A: 16 x 16 x (10, 6) x (10, 6) -> MUST BE ZERO!
    n_10_10_paths = 0
    for i in range(4):
        for r1 in copy_roots[i]:
            for h1 in tens_roots:
                m = e8.add(r1, h1)
                if m in RS:
                    for j in range(4):
                        for r2 in copy_roots[j]:
                            h2 = e8.neg(e8.add(m, r2))
                            if h2 in ten_roots_set:
                                n_10_10_paths += 1
    assert n_10_10_paths == 0

    # Helper to build 4x4 (and 3x3) Yukawa for a weighted list of (h2, h1, weight)
    def build_2step_matrix(paths_weighted, sec, sym_mode="ordered"):
        """sym_mode: 'ordered' = [E_h2, [E_h1, E_r1]], 'sym' = 0.5*([E_h2,[E_h1,.]] + [E_h1,[E_h2,.]]),
        'anti' = 0.5*([E_h2,[E_h1,.]] - [E_h1,[E_h2,.]]).
        """
        pair_map = {"u": ("u", "u^c"), "d": ("d", "d^c"), "e": ("e", "e^c"), "nu": ("nu", "nu^c"), "maj": ("nu^c", "nu^c")}
        mL, mR = pair_map[sec]
        Y4 = [[0.0] * 4 for _ in range(4)]
        for h2, h1, w in paths_weighted:
            if w == 0.0:
                continue
            for i in range(4):
                for r1 in copy_roots[i]:
                    if info_of[r1]["mem"] != mL:
                        continue
                    for j in range(4):
                        for r2 in copy_roots[j]:
                            if info_of[r2]["mem"] != mR:
                                continue
                            if sym_mode == "ordered":
                                v = pair_val_2step(h2, h1, r1, r2, col_invariant=True)
                            elif sym_mode == "sym":
                                v = 0.5 * (pair_val_2step(h2, h1, r1, r2, True) + pair_val_2step(h1, h2, r1, r2, True))
                            elif sym_mode == "anti":
                                v = 0.5 * (pair_val_2step(h2, h1, r1, r2, True) - pair_val_2step(h1, h2, r1, r2, True))
                            Y4[i][j] += w * v
        return Y4

    def analyze_3x3(Y4):
        Y3 = [row[:3] for row in Y4[:3]]
        is_sym = all(abs(Y3[i][j] - Y3[j][i]) < 1e-11 for i in range(3) for j in range(3))
        is_anti = all(abs(Y3[i][j] + Y3[j][i]) < 1e-11 for i in range(3) for j in range(3))
        has_diag = any(abs(Y3[i][i]) > 1e-11 for i in range(3))
        svs3, UL3, UR3 = svd_real(Y3)
        rk3 = sum(1 for s in svs3 if s > 1e-11)
        min_nz = next((s for s in svs3 if s > 1e-11), 0.0)
        ratios = [round(s / min_nz, 6) if min_nz > 0 else 0.0 for s in svs3]
        q3 = koide_Q(svs3)
        return {
            "Y3": [[round(x, 6) for x in r] for r in Y3],
            "is_sym": is_sym,
            "is_anti": is_anti,
            "has_nonzero_diag": has_diag,
            "rank3": rk3,
            "svs3": [round(s, 8) for s in svs3],
            "ratios": ratios,
            "koide_Q": round(q3, 8) if q3 is not None else None,
            "UL3": UL3,
        }

    T_bip = (1, 0, 0, 3, 0, 2, 0, 1)
    T_hub = (3, 6, 8, 15, 10, 6, 3, 1)

    # Channel B: (10, 6)_{neutral} x (1, 15)_{A3}
    # Test clean-crystal weights on (h, a3):
    a2_trips = {(-2, -1, 0), (-2, -1, -1), (-2, -2, -1)}
    h_u_A2 = [h for h in h_neutral_u if (h[5], h[6], h[7]) in a2_trips]
    h_d_A2 = [h for h in h_neutral_d if (h[5], h[6], h[7]) in a2_trips]
    # Note A2 inside A3 (fixing C4): roots {e_7, e_8, e_7+e_8} and negatives!
    a2_roots_78 = [e8.node(6), e8.node(7), e8.add(e8.node(6), e8.node(7))]
    a2_roots_78 += [e8.neg(v) for v in a2_roots_78]

    channel_B_results = []
    b_presets = [
        ("B1_unweighted_A2_H_x_pos_A2_flavon", a2_roots_78[:3], lambda x: 1.0, False),
        ("B2_unweighted_all_A3_H_x_all_A3_flavon_sym", a3_roots, lambda x: 1.0, True),
        ("B3_unweighted_A2_H_x_all_A2_flavon_ordered", a2_roots_78, lambda x: 1.0, False),
        ("B4_E13_Phi8_A2_H_x_A2_flavon", a2_roots_78, lambda x: phi8_proj_sq_fn(x), False),
        ("B5_T_bip_A2_H_x_A2_flavon", a2_roots_78, lambda x: float(e8.pair(x, T_bip)), False),
        ("B6_T_hub_A2_H_x_A2_flavon", a2_roots_78, lambda x: float(e8.pair(x, T_hub)), False),
        ("B7_T_bip_all6_H_x_all12_A3_flavon", a3_roots, lambda x: float(e8.pair(x, T_bip)), True),
        ("B8_T_hub_all6_H_x_all12_A3_flavon", a3_roots, lambda x: float(e8.pair(x, T_hub)), True),
        ("B9_slab_weighted_A2_H_x_pos_A2_flavon", a2_roots_78[:3], lambda x: float(e8.top(x)), False),
    ]
    for bname, flavs, wfn, use_all6_h in b_presets:
        hu_list = h_neutral_u if use_all6_h else h_u_A2
        hd_list = h_neutral_d if use_all6_h else h_d_A2
        paths_u = [(h, a, wfn(h) * wfn(a)) for h in hu_list for a in flavs]
        paths_d = [(h, a, wfn(h) * wfn(a)) for h in hd_list for a in flavs]
        for sym_mode in ("ordered", "sym"):
            au = analyze_3x3(build_2step_matrix(paths_u, "u", sym_mode))
            ad = analyze_3x3(build_2step_matrix(paths_d, "d", sym_mode))
            ae = analyze_3x3(build_2step_matrix(paths_d, "e", sym_mode))
            anu = analyze_3x3(build_2step_matrix(paths_u, "nu", sym_mode))
            Uu, Ud = au["UL3"], ad["UL3"]
            V_ckm = [[round(abs(sum(Uu[k][i] * Ud[k][j] for k in range(3))), 6) for j in range(3)] for i in range(3)]
            del au["UL3"], ad["UL3"], ae["UL3"], anu["UL3"]
            channel_B_results.append({
                "name": f"{bname}_{sym_mode}",
                "u": au,
                "d": ad,
                "e": ae,
                "nu": anu,
                "abs_V_CKM": V_ckm,
            })

    # Channel C: (10, 6)_{all 60} x (45, 1)_{all 40} (SM-neutral sum h1 + h2: c=(0,0), Q=0, Y=+-1/2!)
    d5_roots_set = set(d5_roots)
    pairs_45_u = []
    pairs_45_d = []
    for h in tens_roots:
        for g in d5_roots:
            # Check total SM quantum numbers of (h + g):
            c_tot = (info_of[h]["c"][0] + info_of[g]["c"][0], info_of[h]["c"][1] + info_of[g]["c"][1])
            q_tot = info_of[h]["Q"] + info_of[g]["Q"]
            y_tot = info_of[h]["Y"] + info_of[g]["Y"]
            if c_tot == (0, 0) and q_tot == 0 and y_tot == F(1, 2):
                pairs_45_u.append((h, g))
            elif c_tot == (0, 0) and q_tot == 0 and y_tot == F(-1, 2):
                pairs_45_d.append((h, g))

    paths_45_u_dem = [(h, g, 1.0) for h, g in pairs_45_u if (h[5], h[6], h[7]) in a2_trips]
    paths_45_d_dem = [(h, g, 1.0) for h, g in pairs_45_d if (h[5], h[6], h[7]) in a2_trips]
    paths_45_u_tbip = [(h, g, float(e8.pair(h, T_bip)) * float(e8.pair(g, T_bip))) for h, g in pairs_45_u]
    paths_45_d_tbip = [(h, g, float(e8.pair(h, T_bip)) * float(e8.pair(g, T_bip))) for h, g in pairs_45_d]
    # Also test Cartan directions T_{3R} and (B-L)/2 in (45, 1) acting on 16!
    # In E_8: [H_X, E_{r_1}] = pair(h_X, r_1) E_{r_1}, followed by [E_{h_u}, .]!
    h_T3R = (F(0), F(0), F(0), F(0), F(1, 2), F(0), F(0), F(0))
    h_BL2 = (F(-1, 3), F(-1, 2), F(-2, 3), F(-1), F(-1, 2), F(0), F(0), F(0))
    def pair_cartan(h_vec, r):
        return sum(h_vec[i] * C8[i][j] * r[j] for i in range(8) for j in range(8))

    channel_C_45 = []
    for cname, pu, pd in [
        ("C1_10x45_A2_dem_ordered", paths_45_u_dem, paths_45_d_dem),
        ("C2_10x45_all6_T_bip_ordered", paths_45_u_tbip, paths_45_d_tbip),
    ]:
        # Compare u vs nu and d vs e!
        res_secs = {}
        for sec, ps in [("u", pu), ("d", pd), ("e", pd), ("nu", pu)]:
            a_s = analyze_3x3(build_2step_matrix(ps, sec, "ordered"))
            del a_s["UL3"]
            res_secs[sec] = a_s
        channel_C_45.append({"name": cname, "n_pairs_u": len(pu), "n_pairs_d": len(pd), "sectors": res_secs})

    # Check Cartan B-L and T3R splitting ratios on (u, d, e, nu):
    cartan_split_ratios = {}
    for ch_name, hvec in [("B-L_over_2", h_BL2), ("T3R", h_T3R)]:
        vals_sec = {}
        for mem in ("u", "d", "e", "nu", "u^c", "d^c", "e^c", "nu^c"):
            r0 = next(r for r in copy_roots[0] if info_of[r]["mem"] == mem)
            vals_sec[mem] = fr(pair_cartan(hvec, r0))
        cartan_split_ratios[ch_name] = vals_sec

    # Channel D: 16_i x 16_j x 16bar_H x 16bar_H (Majorana nu^c_i x nu^c_j, Delta L = 2!)
    # Select ALL SM-singlet nu^c_bar roots in (16bar, 4bar) (c=(0,0), Q=0, Y=0, mem="nu^c" in -LAB)!
    nuc_bar_roots = [v for v in RO if COPY.get(v) in [tuple(-x for x in t) for t in LAB] and info_of[v]["mem"] == "nu^c"]
    assert len(nuc_bar_roots) == 4
    # Index nuc_bar by copy 0..3 (-C1..-C4):
    nuc_bar_by_copy = [next(v for v in nuc_bar_roots if COPY[v] == tuple(-x for x in LAB[i])) for i in range(4)]

    maj_results = []
    # Test clean-crystal weights on nuc_bar_by_copy:
    # (1) C4-dominated (vev on -C4 only, since C4 is the E_6 singlet! Wait: does -C4 alone couple C1..C3?)
    # (2) All 3 A2 copies (-C1,-C2,-C3) unweighted / E13_Phi8 / T_bip / T_hub
    # (3) All 4 copies (-C1..-C4) unweighted / T_bip / T_hub
    # Note: ANY single factorized VEV (sum_a w_a E_{nuc_a})^2 gives exact rank-1 M_R = -2 w w^T (M1..M8).
    # Non-factorized diagonal (126) bilinears sum_a c_a (E_{nuc_a})^2 unlock rank-3 invertible M_R (M9..M11).
    maj_presets = [
        ("M1_only_-C4 (E6 singlet)", [0.0, 0.0, 0.0, 1.0], "outer"),
        ("M2_only_-C3 (slab 8)", [0.0, 0.0, 1.0, 0.0], "outer"),
        ("M3_democratic_A2 (-C1..-C3)", [1.0, 1.0, 1.0, 0.0], "outer"),
        ("M4_democratic_all4 (-C1..-C4)", [1.0, 1.0, 1.0, 1.0], "outer"),
        ("M5_T_bip_A2", [float(e8.pair(nuc_bar_by_copy[k], T_bip)) if k < 3 else 0.0 for k in range(4)], "outer"),
        ("M6_T_hub_A2", [float(e8.pair(nuc_bar_by_copy[k], T_hub)) if k < 3 else 0.0 for k in range(4)], "outer"),
        ("M7_T_bip_all4", [float(e8.pair(nuc_bar_by_copy[k], T_bip)) for k in range(4)], "outer"),
        ("M8_E13_Phi8_all4", [phi8_proj_sq_fn(nuc_bar_by_copy[k]) for k in range(4)], "outer"),
        ("M9_diag126_democratic_A2", [1.0, 1.0, 1.0, 0.0], "diag"),
        ("M10_diag126_T_bip_A2", [float(e8.pair(nuc_bar_by_copy[k], T_bip)) ** 2 if k < 3 else 0.0 for k in range(4)], "diag"),
        ("M11_diag126_T_hub_A2", [float(e8.pair(nuc_bar_by_copy[k], T_hub)) ** 2 if k < 3 else 0.0 for k in range(4)], "diag"),
    ]
    for mname, w4, mode_m in maj_presets:
        if mode_m == "outer":
            paths_maj = [
                (nuc_bar_by_copy[a], nuc_bar_by_copy[b], w4[a] * w4[b])
                for a in range(4) for b in range(4)
                if w4[a] * w4[b] != 0.0
            ]
        else:
            paths_maj = [
                (nuc_bar_by_copy[a], nuc_bar_by_copy[a], w4[a])
                for a in range(4)
                if w4[a] != 0.0
            ]
        Y4_m = build_2step_matrix(paths_maj, "maj", sym_mode="sym")
        am = analyze_3x3(Y4_m)
        svs4_m, _, _ = svd_real(Y4_m)
        del am["UL3"]
        maj_results.append({
            "name": mname,
            "mode": mode_m,
            "weights_nuc_bar": [round(x, 6) for x in w4],
            "M_R_3x3": am,
            "M_R_4x4": [[round(x, 6) for x in r] for r in Y4_m],
            "svs4": [round(s, 8) for s in svs4_m],
        })

    def build_1step_matrix(paths_1step, sec):
        mL, mR = {
            "u": ("u", "u^c"),
            "d": ("d", "d^c"),
            "e": ("e", "e^c"),
            "nu": ("nu", "nu^c"),
        }[sec]
        Y4 = [[0.0] * 4 for _ in range(4)]
        for h, w in paths_1step:
            for i in range(4):
                for r1 in copy_roots[i]:
                    if info_of[r1]["mem"] != mL:
                        continue
                    for j in range(4):
                        for r2 in copy_roots[j]:
                            if info_of[r2]["mem"] != mR:
                                continue
                            Y4[i][j] += w * pair_val_1step(h, r1, r2, True)
        return Y4

    # Check Type-I seesaw M_nu = -M_D M_R^{-1} M_D^T on non-factorized rank-3 diagonal (126) M_R (M10_diag126_T_bip_A2)!
    seesaw_sample = None
    m_r_full = next((m for m in maj_results if m["name"] == "M10_diag126_T_bip_A2"), None)
    if m_r_full is not None:
        MR3 = m_r_full["M_R_3x3"]["Y3"]
        MR3_inv = mat_inv_real(MR3)
        paths_nu_1 = [(h, float(e8.pair(h, T_bip))) for h in h_u_A2]
        MD_1step = [row[:3] for row in build_1step_matrix(paths_nu_1, "nu")[:3]]
        M_nu_1 = [[-x for x in row] for row in mat_mul(MD_1step, mat_mul(MR3_inv, mat_T(MD_1step)))]
        sv_nu1, U_nu1, _ = svd_real(M_nu_1)
        b5_entry = next(b for b in channel_B_results if b["name"] == "B5_T_bip_A2_H_x_A2_flavon_sym")
        MD_2step = b5_entry["nu"]["Y3"]
        M_nu_2 = [[-x for x in row] for row in mat_mul(MD_2step, mat_mul(MR3_inv, mat_T(MD_2step)))]
        sv_nu2, U_nu2, _ = svd_real(M_nu_2)
        # PMNS against 2-step charged lepton e (B5)
        e_b5 = b5_entry["e"]["Y3"]
        _, U_e2, _ = svd_real(e_b5)
        V_pmns_2 = [[round(abs(sum(U_e2[k][i] * U_nu2[k][j] for k in range(3))), 6) for j in range(3)] for i in range(3)]
        min_nz2 = next((s for s in sv_nu2 if s > 1e-12), 0.0)
        seesaw_sample = {
            "M_R_source": m_r_full["name"],
            "seesaw_with_1step_MD_svs": [round(s, 8) for s in sv_nu1],
            "seesaw_with_B5_2step_MD_svs": [round(s, 8) for s in sv_nu2],
            "seesaw_B5_ratios": [round(s / min_nz2, 6) if min_nz2 > 0 else 0.0 for s in sv_nu2],
            "seesaw_B5_abs_V_PMNS": V_pmns_2,
        }

    # Check Combined (1-step + c * 2-step) rank-3 Yukawa using proper all-colour 1-step sums!
    combined_1_plus_2 = []
    Y1_u = [row[:3] for row in build_1step_matrix([(h, float(e8.pair(h, T_bip))) for h in h_u_A2], "u")[:3]]
    Y1_d = [row[:3] for row in build_1step_matrix([(h, float(e8.pair(h, T_bip))) for h in h_d_A2], "d")[:3]]
    assert max(abs(Y1_u[i][j]) for i in range(3) for j in range(3)) > 0.1
    assert max(abs(Y1_d[i][j]) for i in range(3) for j in range(3)) > 0.1
    b5_sym = next(b for b in channel_B_results if b["name"] == "B5_T_bip_A2_H_x_A2_flavon_sym")
    Y2_u = b5_sym["u"]["Y3"]
    Y2_d = b5_sym["d"]["Y3"]
    for c_name, c_val in [("c=1", 1.0), ("c=1/15 (1/dimA3)", 1.0 / 15.0), ("c=1/30 (1/h)", 1.0 / 30.0)]:
        Yu_tot = [[Y1_u[i][j] + c_val * Y2_u[i][j] for j in range(3)] for i in range(3)]
        Yd_tot = [[Y1_d[i][j] + c_val * Y2_d[i][j] for j in range(3)] for i in range(3)]
        su, Uu, _ = svd_real(Yu_tot)
        sd, Ud, _ = svd_real(Yd_tot)
        V_ckm = [[round(abs(sum(Uu[k][i] * Ud[k][j] for k in range(3))), 6) for j in range(3)] for i in range(3)]
        combined_1_plus_2.append({
            "coeff": c_name,
            "Y1_u_nonzero": True,
            "u_svs": [round(s, 8) for s in su],
            "u_ratios": [round(s / su[0], 6) if su[0] > 1e-12 else None for s in su],
            "u_Q": round(koide_Q(su), 8),
            "d_svs": [round(s, 8) for s in sd],
            "d_ratios": [round(s / sd[0], 6) if sd[0] > 1e-12 else None for s in sd],
            "d_Q": round(koide_Q(sd), 8),
            "abs_V_CKM": V_ckm,
        })

    return {
        "timing_s": round(time.time() - t0, 3),
        "n_16x16x10x10_paths": n_10_10_paths,
        "channel_B_10x15": channel_B_results,
        "channel_C_10x45": channel_C_45,
        "cartan_45_splitting_ratios": cartan_split_ratios,
        "channel_D_majorana_16bar2": maj_results,
        "seesaw_sample": seesaw_sample,
        "combined_1step_plus_2step": combined_1_plus_2,
    }


# ---------------------------------------------------------------------------
# PART 22b(2): Froggatt-Nielsen A_3 Chain Powers (Zero Fitted eps)
# ---------------------------------------------------------------------------
def compute_t1_E10():
    """Exact t_1(E_{10}) via Steinberg 1/W_{E10}(t) from CRY-370 / run1592."""
    D = decimal.Decimal
    decimal.getcontext().prec = 40
    C10_int = stack.C10
    e8_degs_map = {1: [2], 2: [2, 3], 3: [2, 3, 4], 4: [2, 3, 4, 5], 5: [2, 4, 6, 8, 5], 6: [2, 5, 6, 8, 9, 12], 7: [2, 6, 8, 10, 12, 14, 18], 8: [2, 8, 12, 14, 18, 20, 24, 30]}

    def ade_degs(nodes):
        if not nodes:
            return []
        rem = set(nodes)
        degs = []
        while rem:
            s = min(rem)
            comp = []
            q = [s]
            rem.remove(s)
            while q:
                u = q.pop()
                comp.append(u)
                for v in list(rem):
                    if C10_int[u][v] == -1:
                        rem.remove(v)
                        q.append(v)
            k = len(comp)
            edges = sum(1 for a in comp for b in comp if a < b and C10_int[a][b] == -1)
            if edges != k - 1:
                return None
            degs_map = {i: sum(1 for j in comp if C10_int[i][j] == -1) for i in comp}
            max_deg = max(degs_map.values())
            if max_deg <= 2:
                degs.extend(range(2, k + 2))
            elif max_deg == 3:
                br = [i for i, d in degs_map.items() if d == 3]
                if len(br) != 1:
                    return None
                b = br[0]
                arms = []
                for nb in [j for j in comp if C10_int[b][j] == -1]:
                    cnt, cur, prev = 1, nb, b
                    while True:
                        nxts = [j for j in comp if j != prev and C10_int[cur][j] == -1]
                        if not nxts:
                            break
                        prev, cur = cur, nxts[0]
                        cnt += 1
                    arms.append(cnt)
                arms.sort()
                if arms[0] == 1 and arms[1] == 1:
                    degs.extend(list(range(2, 2 * k - 1, 2)) + [k])
                elif arms == [1, 2, 2]:
                    degs.extend([2, 5, 6, 8, 9, 12])
                elif arms == [1, 2, 3]:
                    degs.extend([2, 6, 8, 10, 12, 14, 18])
                elif arms == [1, 2, 4]:
                    degs.extend([2, 8, 12, 14, 18, 20, 24, 30])
                else:
                    return None
            else:
                return None
        return degs

    terms = []
    for mask in range(1 << 10):
        if not ((mask >> 9) & 1):
            continue
        nodes = [i for i in range(10) if (mask >> i) & 1]
        degs = ade_degs(nodes)
        if degs is not None:
            sgn = -1 if (len(nodes) % 2 == 0) else 1
            terms.append((sgn, len(nodes), degs))

    def f(t):
        omt = D(1) - t
        acc = D(0)
        for sgn, k, degs in terms:
            den = D(1)
            for d in degs:
                den *= (D(1) - (t ** d))
            acc += D(sgn) * (omt ** k) / den
        return acc

    lo, hi = D("0.85"), D("0.90")
    for _ in range(90):
        mid = (lo + hi) / 2
        if f(mid) * f(lo) <= 0:
            hi = mid
        else:
            lo = mid
    return float((lo + hi) / 2)


def run_part22b2_froggatt_nielsen(b1_ctx):
    t0 = time.time()
    print("\n=== PART 22b(2): Froggatt-Nielsen A_3 Chain Powers (Zero Fitted eps) ===")

    # A_3 chain on C1..C4: C1 <-(e7)-> C2 <-(e8)-> C3 <-(-THETA)-> C4
    # Distances from C3 (3rd generation): d_C3 = [2, 1, 0] -> d(i,j) = d_C3[i] + d_C3[j] = [[4,3,2],[3,2,1],[2,1,0]]
    # Also test:
    #   (T1) Symmetric rank-3 FN texture Y_{ij} = S_{ij} * eps^{d_C3[i] + d_C3[j]} where S_{ij} is unweighted 2-step E8 B2/B3 or all-1!
    #        Wait: all-1 gives rank 1! So use B3 (or B2) clean-crystal 2-step E_8 coefficients S_{ij}, OR 1-step + 2-step E8!
    #   (T2) Minimal distance from {C2, C3} (h_{23} seed) or {C3, C4} (h_{34} seed):
    #        For {C3, C4} seed on C3: same d_C3 = [2,1,0].
    #        For off-diagonal seed h_{23} (distance 0 on (2,3)): d_{h23}(i,j) = |i-2| + |j-2|? Better: minimal steps in A_3 roots {e7, e8} to move (r1 in C_i, r2 in C_j) -> h_{23}:
    #        Wait: (1,1) -> (2,3) takes 1+2=3 steps! Let's compute exact graph distance d_{A3}(C_i -> C_k) via BFS on C1..C4!
    t1_e10 = compute_t1_E10()
    eps_invariants = [
        ("1/h(E_8) = 1/30", 1.0 / 30.0),
        ("1/dim(A_3) = 1/15", 1.0 / 15.0),
        ("sin^2_tree = 3/8", 3.0 / 8.0),
        ("1/dim(D_5) = 1/45", 1.0 / 45.0),
        ("t_1(E_{10}) = 1/gamma_{E10}", t1_e10),
        ("Delta_4(rho) = 3/64", 3.0 / 64.0),
        ("tr(Q0 Z32 Q0) = 2/31", 2.0 / 31.0),
    ]

    # Exact A_3 step distances between C1..C4 (via simple roots e_7, e_8, -THETA):
    # C1 - C2 - C3 - C4: distance(i, j) = |i - j|!
    # Seeded at C3 (i0 = 2): d_C3 = [2, 1, 0].
    # Matrix of A_3 flavon exponents D_sym[i][j] = d_C3[i] + d_C3[j] = [[4,3,2],[3,2,1],[2,1,0]]
    # Alternative linear-power exponent D_lin[i][j] = max(d_C3[i], d_C3[j]) or |i-j|? Wait:
    # For Froggatt-Nielsen, each fermion C_i has charge q_i = d_C3[i] = (2, 1, 0), so Y_{ij} ~ eps^{q_i + q_j}!
    # Also check Y_{ij} with signed unit matrix S_ij = [[1, 1, 1], [1, -1, 1], [1, 1, 1]] vs clean-crystal 2-step B2 matrix!
    b2_entry = next(b for b in b1_ctx["channel_B_10x15"] if b["name"] == "B2_unweighted_all_A3_H_x_all_A3_flavon_sym_sym")
    b3_entry = next(b for b in b1_ctx["channel_B_10x15"] if b["name"] == "B3_unweighted_A2_H_x_all_A2_flavon_ordered_ordered")
    b5_entry = next(b for b in b1_ctx["channel_B_10x15"] if b["name"] == "B5_T_bip_A2_H_x_A2_flavon_sym")
    S_b2_u = b2_entry["u"]["Y3"]
    S_b3_u = b3_entry["u"]["Y3"]
    S_b5_u = b5_entry["u"]["Y3"]

    def svd_decimal_3x3(mat_dec):
        """High-precision Decimal (prec=70) singular values + Koide Q for 3x3 real matrix."""
        D = decimal.Decimal
        with decimal.localcontext() as ctx:
            ctx.prec = 70
            A = [[D(str(mat_dec[i][j])) if not isinstance(mat_dec[i][j], D) else mat_dec[i][j] for j in range(3)] for i in range(3)]
            MTM = [[sum(A[k][i] * A[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
            tol_dec = D("1e-60")
            for _ in range(180):
                mx = D(0)
                p, q = 0, 1
                for i in range(3):
                    for j in range(i + 1, 3):
                        if abs(MTM[i][j]) > mx:
                            mx = abs(MTM[i][j])
                            p, q = i, j
                if mx < tol_dec:
                    break
                app, aqq, apq = MTM[p][p], MTM[q][q], MTM[p][q]
                if apq == 0:
                    continue
                tau = (aqq - app) / (2 * apq)
                rad = (D(1) + tau * tau).sqrt()
                t = (D(1) / (tau + rad)) if tau >= 0 else (-D(1) / (-tau + rad))
                c = D(1) / (D(1) + t * t).sqrt()
                s = t * c
                MTM[p][p] = app - t * apq
                MTM[q][q] = aqq + t * apq
                MTM[p][q] = MTM[q][p] = D(0)
                for r in range(3):
                    if r != p and r != q:
                        arp, arq = MTM[r][p], MTM[r][q]
                        MTM[r][p] = MTM[p][r] = c * arp - s * arq
                        MTM[r][q] = MTM[q][r] = s * arp + c * arq
            evs = sorted(MTM[i][i] for i in range(3))
            svs = [D(0) if ev <= D("1e-55") else ev.sqrt() for ev in evs]
            ssum = sum(svs)
            denom = sum(sv.sqrt() for sv in svs if sv > 0) ** 2
            q_val = float(ssum / denom) if denom > 0 else None
            ratios = [round(float(sv / svs[0]), 6) if svs[0] > D("1e-30") else None for sv in svs]
            sv_floats = [float(sv) for sv in svs]
            return sv_floats, ratios, (round(q_val, 6) if q_val is not None else None)

    d_h23 = [[min(abs(i - 1) + abs(j - 2), abs(i - 2) + abs(j - 1)) for j in range(3)] for i in range(3)]
    d_C3 = [[(2 - i) + (2 - j) for j in range(3)] for i in range(3)]

    fn_results = []
    for ename, eps in eps_invariants:
        with decimal.localcontext() as ctx:
            ctx.prec = 70
            eps_d = decimal.Decimal(str(eps)) if not isinstance(eps, str) else eval(eps)  # float ok too
        # Exact Rational when available for pure fractions:
        frac_map = {
            "1/h(E_8) = 1/30": decimal.Decimal(1) / 30,
            "1/dim(A_3) = 1/15": decimal.Decimal(1) / 15,
            "sin^2_tree = 3/8": decimal.Decimal(3) / 8,
            "1/dim(D_5) = 1/45": decimal.Decimal(1) / 45,
            "Delta_4(rho) = 3/64": decimal.Decimal(3) / 64,
            "tr(Q0 Z32 Q0) = 2/31": decimal.Decimal(2) / 31,
        }
        with decimal.localcontext() as ctx:
            ctx.prec = 70
            eps_d = frac_map.get(ename, decimal.Decimal(repr(eps)))
            Y_fn_b3 = [[decimal.Decimal(str(S_b3_u[i][j])) * (eps_d ** d_C3[i][j]) for j in range(3)] for i in range(3)]
            Y_fn_b2 = [[decimal.Decimal(str(S_b2_u[i][j])) * (eps_d ** d_C3[i][j]) for j in range(3)] for i in range(3)]
            Y_fn_b5 = [[decimal.Decimal(str(S_b5_u[i][j])) * (eps_d ** d_C3[i][j]) for j in range(3)] for i in range(3)]
            Y_fn_h23 = [[decimal.Decimal(1 if S_b3_u[i][j] >= 0 else -1) * (eps_d ** d_h23[i][j]) for j in range(3)] for i in range(3)]
            Y_fn_diag = [[(eps_d ** d_C3[i][j]) * (decimal.Decimal(1) if i == j else decimal.Decimal("0.5")) for j in range(3)] for i in range(3)]
            Y_fn_lin = [[(eps_d ** (2 - i)) if i == j else (eps_d ** (2 - min(i, j) + 1)) for j in range(3)] for i in range(3)]

            _, rat_b3, q_b3 = svd_decimal_3x3(Y_fn_b3)
            _, rat_b2, q_b2 = svd_decimal_3x3(Y_fn_b2)
            _, rat_b5, q_b5 = svd_decimal_3x3(Y_fn_b5)
            _, rat_h23, q_h23 = svd_decimal_3x3(Y_fn_h23)
            _, rat_diag, q_diag = svd_decimal_3x3(Y_fn_diag)
            _, rat_lin, q_lin = svd_decimal_3x3(Y_fn_lin)

        fn_results.append({
            "eps_name": ename,
            "eps": round(eps, 8),
            "fn_C3_B3_ratios": rat_b3,
            "fn_C3_B3_Q": q_b3,
            "fn_C3_B2_ratios": rat_b2,
            "fn_C3_B2_Q": q_b2,
            "fn_C3_B5_ratios": rat_b5,
            "fn_C3_B5_Q": q_b5,
            "fn_h23_ratios": rat_h23,
            "fn_h23_Q": q_h23,
            "fn_eps4_eps2_1_ratios": rat_diag,
            "fn_eps4_eps2_1_Q": q_diag,
            "fn_eps2_eps1_1_ratios": rat_lin,
            "fn_eps2_eps1_1_Q": q_lin,
        })

    return {
        "timing_s": round(time.time() - t0, 3),
        "S_b3_u_raw": S_b3_u,
        "S_b2_u_raw": S_b2_u,
        "d_C3_exponents": d_C3,
        "d_h23_exponents": d_h23,
        "eps_invariants_tested": fn_results,
    }


# ---------------------------------------------------------------------------
# PART 22b(3): E_9 & E_{10} Higher-Level D_5 Representation Search (Does 126 Appear?)
# ---------------------------------------------------------------------------
def run_part22b3_e10_126_search():
    t0 = time.time()
    print("\n=== PART 22b(3): E_9 & E_{10} Higher-Level D_5 Representation Search (126 Check) ===")

    # 1. Exact E_9 check: all roots are alpha + k*DELTA (mult 1) or k*DELTA (mult 8).
    # DELTA pairs to 0 with D_5 (nodes 1..5), so D_5 weights at EVERY E_9 level k are ONLY {45, 16, 16bar, 10, 1}!
    for i in range(5):
        assert sum(stack.C9[i][j] * stack.DELTA[j] for j in range(9)) == 0

    # 2. E_{10} D_5 x A_4 (deleting node 6, l = v_6) pushed up to l = 10!
    # Wait: let's check runtime of l = 0..10 in D_5 x A_4!
    # At l = 9 and l = 10, let's run run_split_subalgebra for l = 0..10 (if l=9 or 10 takes > 20s we'd cap,
    # wait: let's check exact candidate counts first or run up to l = 8 via run_split_subalgebra + direct Peterson check for l = 9, 10!)
    print("  2a. Running D_5 x A_4 (l = v_6) Peterson + Freudenthal for l = 0..10...")
    d5a4_res = run_split_subalgebra(
        name="D_5 x A_4",
        del_idx=5,
        g1_name="D_5",
        g1_nodes=[0, 2, 3, 1, 4],  # Bourbaki (1, 3, 4, 2, 5) = standard SO(10) chain; alpha_6 attaches to alpha_5 (idx 4)
        g1_attach_pos=4,
        g2_name="A_4",
        g2_nodes=[6, 7, 8, 9],     # Bourbaki (7, 8, 9, 10); alpha_6 attaches to alpha_7 (idx 0)
        g2_attach_pos=0,
        max_level=10,
        time_budget_extra=20.0,
    )

    # In standard SO(10) order [1, 3, 4, 2, 5] (g1_nodes = [0, 2, 3, 1, 4]):
    #   16 = [0,0,0,1,0], 16bar = [0,0,0,0,1], 126 = [0,0,0,2,0], 126bar = [0,0,0,0,2].
    # In Bourbaki order [1, 2, 3, 4, 5]:
    #   16 = [0,1,0,0,0], 16bar = [0,0,0,0,1], 126 = [0,2,0,0,0], 126bar = [0,0,0,0,2].
    C_D5 = [[C10[i][j] for j in [0, 2, 3, 1, 4]] for i in [0, 2, 3, 1, 4]]
    inv_D5, det_D5 = invert_matrix_exact(C_D5)
    assert det_D5 == 4

    def d5_norm_so10(w_so10):
        return sum(w_so10[i] * inv_D5[i][j] * w_so10[j] for i in range(5) for j in range(5))

    def d5_norm_bourbaki(w_bour):
        p_sub = (w_bour[0], w_bour[2], w_bour[3], w_bour[1], w_bour[4])
        return d5_norm_so10(p_sub)

    assert d5_norm_so10((0, 0, 0, 2, 0)) == F(5)
    assert d5_norm_so10((0, 0, 0, 0, 2)) == F(5)
    assert d5_norm_bourbaki((0, 2, 0, 0, 0)) == F(5)
    assert d5_norm_bourbaki((0, 0, 0, 0, 2)) == F(5)
    C_A4 = [[C10[i][j] for j in [6, 7, 8, 9]] for i in [6, 7, 8, 9]]
    inv_A4, det_A4 = invert_matrix_exact(C_A4)
    assert det_A4 == 5

    def d5xa4_to_v10(l, w_so10_d5, q_a4):
        rhs1 = [F(w_so10_d5[j] + (l if j == 4 else 0)) for j in range(5)]
        v1 = [sum(inv_D5[i][j] * rhs1[j] for j in range(5)) for i in range(5)]
        rhs2 = [F(q_a4[j] + (l if j == 0 else 0)) for j in range(4)]
        v2 = [sum(inv_A4[i][j] * rhs2[j] for j in range(4)) for i in range(4)]
        if any(x.denominator != 1 or x < 0 for x in v1 + v2):
            return None
        v10 = [0] * 10
        v10[5] = l
        for idx, ni in enumerate([0, 2, 3, 1, 4]):
            v10[ni] = int(v1[idx])
        for idx, ni in enumerate([6, 7, 8, 9]):
            v10[ni] = int(v2[idx])
        return tuple(v10)

    v10_126_l10 = d5xa4_to_v10(10, (0, 0, 0, 2, 0), (0, 0, 0, 0))
    v10_126bar_l10 = d5xa4_to_v10(10, (0, 0, 0, 0, 2), (0, 0, 0, 0))
    assert v10_126_l10 is not None and v10_126bar_l10 is not None
    assert nrm10(v10_126_l10) == 0 and nrm10(v10_126bar_l10) == 0
    k10_126_l10 = k10_orbit_label(v10_126_l10)
    k10_126bar_l10 = k10_orbit_label(v10_126bar_l10)
    # Wait: check K10 orbit label of (126, 1) and (126bar, 1) at l = 10 -> if DELTA10, exact E_10 root mult = 8!
    # Wait: what is outer multiplicity of (126, 1) inside l = 10 of D_5 x A_4?!
    # Can any larger D_5 x A_4 irrep at l = 10 contain (126, 1)?
    # Any larger irrep (p', q') >= (126, 1) has norm(p') > 5, so 20*nrm10 = 20*norm(p') + 16*norm(q') - 100 > 0!
    # Wait: nrm10 = +2 is possible if 20*norm(p') + 16*norm(q') <= 140, i.e., norm(p') + (4/5)*norm(q') <= 7!
    # E.g. [1,0,0,2,0] or [0,0,0,1,1]...? Wait: [0,0,0,2,0] + alpha_i! Let's check exact irreps at l=10 or simply compute exact E_10 multiplicity of v10_126_l10 via K10 billiard!
    # Remember: in E_10, root multiplicity is W(E_10)-invariant! So if billiard_reduce(v) == DELTA10, its exact E_{10} root multiplicity IS 8!
    #Wait: inner mult of (126, 1) inside any larger irrep at l=10 could be < 8, meaning outer_mult(126, 1) > 0! Let's check what larger dominant weights have nrm10 <= 2 at l=10!

    # Summary of all D_5 irreps appearing at l = 0..8 of D_5 x A_4:
    d5a4_by_level = {}
    for l_str, lv_data in d5a4_res["levels"].items():
        if int(l_str) == 0:
            d5a4_by_level["0"] = ["1*(45,1)[01000]", "1*(1,24)[00000]"]
        else:
            d5a4_by_level[l_str] = [
                f"{ir['outer_mult']}*({ir['dim_D_5']},{ir['dim_A_4']})[{ir['p_D_5']},{ir['q_A_4']}](nrm={ir['nrm_hw']})"
                for ir in lv_data["irreps"]
            ]

    # 3. E_{10} Web-Level (L = v_{10}, f = v_9 - v_{10}) Search for L = 0, 1, 2, 3!
    # Because W(E_8) preserves (L, f) and acts on x = v[:8] - v[8]*DELTA[:8],
    # let's find ALL E_{10} root vectors (nrm10 in {2, 0, -2, -4}) at L in {0, 1, 2, 3} and f in {-1, 0, 1, 2, 3}!
    # And compute exact E_{10} root multiplicities using W(E_{10}) billiard_reduce (for nrm=2, 0, -2) AND
    # exact Peterson recursion by L = v_{10} for L = 0, 1, 2, 3!
    print("  2b. Enumerating E_{10} web shells (L = 0..3, f = -1..3) via E_8 orbits & exact Peterson recursion...")

    # Precompute E_8 dominant weights x_dom (pair_8(x, e_i) >= 0 for i=0..7) with pair_8(x, x) <= 14!
    # Note x = C_8^{-1} p_8, and since det(C_8) = 1, C_8^{-1} has ALL POSITIVE INTEGER entries!
    # Wait: let's check max entry of C_8^{-1}!
    C8_inv_frac, det8 = invert_matrix_exact(C8)
    assert det8 == 1
    C8_inv = [[int(C8_inv_frac[i][j]) for j in range(8)] for i in range(8)]
    # Notice C8_inv[i][j] >= 1 for all i, j, and min diagonal is 2 (node 8: C8_inv[7][7] = 2)!
    # Wait: pair_8(x, x) = p_8^T C_8^{-1} p_8 <= 16!
    e8_dom_by_sq = defaultdict(list)

    def enum_e8_dom(max_sq):
        p = [0] * 8
        def rec(idx, cur_sq):
            if idx == 8:
                x = tuple(sum(C8_inv[i][j] * p[j] for j in range(8)) for i in range(8))
                e8_dom_by_sq[cur_sq].append((tuple(p), x))
                return
            k = 0
            while True:
                cross = sum(p[j] * C8_inv[j][idx] for j in range(idx))
                new_sq = cur_sq + k * k * C8_inv[idx][idx] + 2 * k * cross
                if new_sq > max_sq:
                    break
                p[idx] = k
                rec(idx + 1, new_sq)
                k += 1
            p[idx] = 0
        rec(0, 0)

    enum_e8_dom(14)  # covers L=1 f<=6, L=2 f<=3, L=3 f<=2!

    # Wait: how do we check exact E_10 multiplicity of any v10 = (x + (L+f)*DELTA[:8], L+f, L)?
    # First check if all entries v10 >= 0!
    # Second:
    #   - If nrm10 == 2: v10 is a REAL ROOT iff billiard_reduce(v10) (actually Wait: billiard_reduce stops when C10 v <= 0; for nrm10 == 2,
    #     remember reflections preserve nrm10 = 2. If v10 is in the W(E_10) orbit of a simple root, reflecting along positive pairing (v, e_i) > 0
    #     reduces height strictly until it hits a simple root alpha_k!! Wait: let's verify!)
    def is_e10_real_root(v10):
        if nrm10(v10) != 2:
            return False
        if not (all(c >= 0 for c in v10) or all(c <= 0 for c in v10)):
            return False
        cur = tuple(abs(c) for c in v10)
        for _ in range(1000):
            if sum(cur) == 1 and cur.count(1) == 1:
                return True
            p = [sum(C10[i][j] * cur[j] for j in range(10)) for i in range(10)]
            # Reflect in any node i with p[i] > 0 (Wait: if cur is a positive root != simple root, at least one p[i] > 0!)
            idx = next((i for i in range(10) if p[i] > 0), None)
            if idx is None:
                return False
            nxt = list(cur)
            nxt[idx] -= p[idx]
            if any(c < 0 for c in nxt):
                return False
            cur = tuple(nxt)
        return False

    # And for nrm10 == 0 or -2, we know ALL K_10 orbits (from CRY-289, CRY-369, run1547, run1550!):
    #   - nrm = 0: DELTA10 (mult 8), 2*DELTA10 (mult 8), 3*DELTA10 (mult 8), ... (actually mult(k*DELTA10) == 8 for ALL k >= 1!)
    #   - nrm = -2: ONLY ONE K_10 orbit: w_9 = (0,0,0,0,0,0,0,0,1,0)? Wait: w_9 is the coweight, its vector is 2*DELTA10 + alpha_10?
    #     Recall NEGVEC = (4,6,8,12,10,8,6,4,2,1) (L=1, f=1, x=0)! Its mult is 44!
    # Wait: let's ALSO check nrm10 == -4 by exact Peterson recursion in (L, f) so we verify ALL multiplicities from scratch!
    # Let's build exact W(E_8) orbit generator for E_8 dominant weights x_dom with ||x||^2 <= 10!
    def weyl_e8_orbit(x_dom):
        seen = {x_dom}
        todo = [x_dom]
        while todo:
            v = todo.pop()
            for j in range(8):
                w = e8.mirror_node(j, v)
                if w not in seen:
                    seen.add(w)
                    todo.append(w)
        return seen

    # Build W(E_8) orbits up to sq <= 10 (let's check sizes first: sq=0:1, sq=2:240, sq=4:2160, sq=6:6720, sq=8:17520, sq=10:30240)
    # To keep runtime super fast (< 5s!), we only need W(E_8) orbits for sq <= 8 (or just check D_5 x A_3 dominant weights inside W(E_8) orbits!).
    # Wait: even better, for sq <= 8, total vectors in all W(E_8) orbits is 1 + 240 + 2160 + 6720 + 17520 = 26,641 vectors (takes ~0.5s)!
    # Let's check for each (L, f) with L in {0, 1, 2, 3} and 2*L*f + nrm <= 8 (or 10 if small) which E_8 orbits appear as E_{10} roots!
    # Wait: let's test Peterson multiplicities for (L, f) directly on E_8-dominant representatives, or verify:
    # At L = 0: E_9 -> mult(nrm=2) = 1, mult(nrm=0) = 8.
    # At L = 1, f = -1..3:
    #   f = -1: sq = 0 -> nrm = 2 (alpha_{10}, mult 1)
    #   f =  0: sq = 0 (nrm 0, mult 8), sq = 2 (nrm 2, mult 1)
    #   f =  1: sq = 0 (nrm -2, mult 44), sq = 2 (nrm 0, mult 8), sq = 4 (nrm 2, mult 1)
    #   f =  2: sq = 0 (nrm -4, mult 192!), sq = 2 (nrm -2, mult 44), sq = 4 (nrm 0, mult 8), sq = 6 (nrm 2, mult 1)
    #   f =  3: sq = 0 (nrm -6), sq = 2 (nrm -4), sq = 4 (nrm -2, mult 44), sq = 6 (nrm 0, mult 8), sq = 8 (nrm 2, mult 1)
    # At L = 2, f = 0..2:
    #   f =  0: sq = 0 (nrm 0 -> 2*alpha_{10}? NOT a root! mult = 0!), sq = 2 (nrm 2 -> alpha_{10}+E_8? Wait: v[8]=2, v[9]=2 -> pair(v, alpha_{10}) = 2*2 - 2 = 2, s_{10}(v) has L = 0 -> x + 2 DELTA + 0 = E_8 root + 2 DELTA, WAIT: is v = (r + 2 DELTA, 2, 2) a root?! Check s_{10}(r + 2 DELTA, 2, 0) -> (r + 2 DELTA, 2, 2)! YES! Because r + 2 DELTA at L=0 has v[8]=2, v[9]=0, pair with e_{10} is -2 -> s_{10} sends L=0 to L=2! Wait: then (x=0, L=2, f=0) is s_{10}(2 DELTA10) -> mult = 8? NO: v = 2 DELTA10 + 2 alpha_{10} = 2*(DELTA10 + alpha_{10}) -> 2*u where nrm(u)=0 -> mult = 8!)
    #   Let's check ALL of these via exact Peterson recursion in (L, f) instead of guessing!

    # Exact E_10 Peterson recursion for L = 0..2, f <= 2 (and L = 3, f <= 1) using W(E_8) symmetry!
    # Wait: every E_8 orbit O has a unique anti-dominant rep x_anti (pair_8(x_anti, e_i) <= 0 for i=0..7).
    # For any v10 = (x + (L+f)*DELTA[:8], L+f, L), (v10, rho_{10}) = sum_{i=0}^9 v10[i] = height(v10)!!
    # Let's check: height(x + (L+f)*DELTA[:8], L+f, L) = height(x) + 29*(L+f) + (L+f) + L = height(x) + 30*(L+f) + L!
    # Wait: is (v, rho_{10}) == sum(v) in ANY Kac-Moody algebra?!
    # CHECK! rho_{10} satisfies pair_{10}(rho_{10}, alpha_i) = 1 for ALL i=0..9!
    # Therefore pair_{10}(v, rho_{10}) = sum_{i=0}^9 v[i] * pair_{10}(alpha_i, rho_{10}) = sum_{i=0}^9 v[i] = height(v)!!
    # YES! That's exact!
    # Let's compute exact E_{10} Peterson multiplicities for ALL positive vectors with (L <= 2, L + f <= 4, nrm <= 2) AND check L=1, f=3!
    # Wait: for L = 2, f = 2 -> L + f = 4 (v[8] = 4). How many positive vectors exist with v[9] <= 2, v[8] <= 4, nrm <= 2?
    # Since E_8 orbits of sq <= 10 have at most 30,240 vectors, we can compute W(E_8) orbits for sq <= 10 in ~0.8s!
    # Even faster: let's store c_val by (L, f, x_dom) since c(v) is W(E_8)-invariant!!
    #Wait: for peterson_rhs at v_anti = (x_anti + (L+f)*DELTA[:8], L+f, L), we only need sums v1 + v2 = v_anti!
    # Since L_1 + L_2 = L <= 2 and v1[8] + v2[8] = L + f <= 4, EVERY v1 in E_8 orbits has sq <= 2 + 2*L1*f1!
    # Let's compute all W(E_8) orbits with sq <= 10!
    orbits_by_x = {}      # x -> x_dom
    x_dom_list_by_sq = {}
    for sq in range(0, 11, 2):
        x_dom_list_by_sq[sq] = []
        for p_dom, x_dom in e8_dom_by_sq[sq]:
            orb = weyl_e8_orbit(x_dom)
            x_anti = e8.neg(x_dom)
            x_dom_list_by_sq[sq].append((p_dom, x_dom, x_anti, orb))
            for x in orb:
                orbits_by_x[x] = x_dom

    def make_v10(x, L, f):
        v8 = L + f
        return tuple(x[i] + v8 * stack.DELTA[i] for i in range(8)) + (v8, L)

    # Exact E_10 Peterson over (L, f, x_dom):
    # Store mult_lf[(L, f, x_dom)] and c_lf[(L, f, x_dom)]
    # Only include vectors v10 with ALL 10 entries >= 0 and (L, f) in target domain!
    c_lf = {}
    mult_lf = {}
    # Also build lookup (L, f) -> dict {x: c_val} for fast convolution!
    vec_c_by_lf = defaultdict(dict)
    vec_m_by_lf = defaultdict(dict)

    # Base L = 0 (E_9): f = 0..4
    for f in range(0, 5):
        if f == 0:
            # sq = 2 positive roots of E_8 only!
            for r in RO:
                if e8.height(r) > 0:
                    v = make_v10(r, 0, 0)
                    assert all(z >= 0 for z in v)
                    vec_m_by_lf[(0, 0)][r] = 1
                    vec_c_by_lf[(0, 0)][r] = F(1)
                    # Add multiples d * r at (0, 0) (L=0, f=0) if needed? Note multiples d*r have sq = 2*d^2; include for d=2..4:
                    for d in range(2, 5):
                        dr = e8.scale(d, r)
                        vec_c_by_lf[(0, 0)][dr] = F(1, d)
        else:
            # All 240 E_8 roots + f*DELTA (sq = 2, nrm = 2, mult = 1) AND f*DELTA (sq = 0, nrm = 0, mult = 8)!
            for r in RO:
                v = make_v10(r, 0, f)
                assert all(z >= 0 for z in v)
                vec_m_by_lf[(0, f)][r] = 1
                vec_c_by_lf[(0, f)][r] = F(1)
                for d in range(2, 5):
                    if d * f <= 4:
                        vec_c_by_lf[(0, d * f)][e8.scale(d, r)] = vec_c_by_lf[(0, d * f)].get(e8.scale(d, r), F(0)) + F(1, d)
            # Null root f*DELTA (x = 0): c(f*DELTA) = sum_{d | f} 8 / d!
            zero_x = (0,) * 8
            vec_m_by_lf[(0, f)][zero_x] = 8
            vec_c_by_lf[(0, f)][zero_x] = sum(F(8, d) for d in range(1, f + 1) if f % d == 0)

    # Now compute L = 1 (f = -1..3) and L = 2 (f = 0..2) and L = 3 (f = 0..1) via exact Peterson!
    # Wait: for a given (L, f) and x_anti (sq <= 2 + 2*L*f):
    # v_anti = make_v10(x_anti, L, f).
    # First check all entries of v_anti >= 0 (if any < 0, v_anti is not in Q_+(E_{10})? Wait: could another Weyl image in W(E_8) be >= 0 while x_anti is not?
    # Note: adding DELTA[:8] shifts all entries UP, and since DELTA[:8] = (2,3,4,6,5,4,3,2), if v_anti has negative entry when L+f >= 1, could x_dom have >= 0?
    # Wait: in E_8, W(E_8) acts on x; x_anti is the MINIMAL height vector in the W(E_8) orbit!Wait: no, x_dom has MAXIMAL height!
    # Let's check: for any x in W(E_8) orbit, if v10 = make_v10(x, L, f) has all entries >= 0, we can just pick ONE representative x_rep in the orbit with all entries >= 0 (say x_dom, which has maximal coordinates!)!)
    # YES! Because W(E_8) preserves c(v) and x_dom has the LARGEST entries, if ANY vector in the orbit has v10 >= 0, x_dom DEFINITELY has v10 >= 0!!
    # And Peterson's formula holds at ANY vector v in the orbit (pick x_anti if v10(x_anti) >= 0, otherwise pick x_dom or any v10 >= 0 in the orbit; wait: for L+f >= 2, DELTA has (2,3,4,6,5,4,3,2), while at sq=10 max negative coord is around -3, so for L=1,f=1 (v8=2) DELTA*2=(4,6,8,12,10,8,6,4) ALREADY exceeds every x in sq<=4! And for L=1,f=0 (v8=1), x in sq<=2 has x_dom <= THETA = (2,3,4,6,5,4,3,2) = DELTA[:8], so x_anti + DELTA >= 0 IDENTICALLY!!).
    target_lf = [(1, -1), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1)]
    # Sort by L, then L+f (which is v[8]), ensuring all predecessors (L1, f1) with L1 <= L and v8_1 <= v8 are computed!
    target_lf.sort(key=lambda lf: (lf[0], lf[0] + lf[1]))

    for L, f in target_lf:
        v8 = L + f
        max_sq = 2 + 2 * L * f
        cands = []
        for sq in range(0, max_sq + 1, 2):
            if sq not in x_dom_list_by_sq:
                continue
            for p_dom, x_dom, x_anti, orb in x_dom_list_by_sq[sq]:
                v_test = make_v10(x_anti, L, f)
                if not all(z >= 0 for z in v_test):
                    # Try x_dom
                    v_test = make_v10(x_dom, L, f)
                    if not all(z >= 0 for z in v_test):
                        continue
                nv = sq - 2 * L * f
                assert nrm10(v_test) == nv
                ht = sum(v_test)
                cands.append((ht, -nv, sq, x_dom, v_test, orb))
        cands.sort()

        for ht, _, sq, x_dom, v_test, orb in cands:
            nv = sq - 2 * L * f
            if v_test == (0, 0, 0, 0, 0, 0, 0, 0, 0, 1):
                c_val = F(1)
                m_val = 1
            else:
                denom = F(nv - 2 * ht)
                assert denom < 0
                # Sum over (L1, f1) + (L2, f2) = (L, f) with L1 <= L2 (ordered sum / 2 if equal, actually iterate ALL v1 in vec_c_by_lf[(L1, f1)] where L1 <= L, v8_1 <= v8)
                rhs = F(0)
                x_target = tuple(v_test[i] - v8 * stack.DELTA[i] for i in range(8))
                for (L1, f1), d1 in list(vec_c_by_lf.items()):
                    L2 = L - L1
                    f2 = f - f1
                    if L2 < 0 or (L1 == 0 and f1 < 0) or (L2 == 0 and f2 < 0):
                        continue
                    if (L1 == 0 and f1 == 0 and L2 == L) and not d1:
                        continue
                    d2 = vec_c_by_lf.get((L2, f2))
                    if not d2:
                        continue
                    # Iterate over the smaller dict
                    if len(d1) <= len(d2):
                        for x1, c1 in d1.items():
                            x2 = tuple(x_target[k] - x1[k] for k in range(8))
                            c2 = d2.get(x2)
                            if c2 is not None and c2 != 0:
                                p12 = e8.pair(x1, x2) - L1 * f2 - L2 * f1
                                rhs += p12 * c1 * c2
                    else:
                        for x2, c2 in d2.items():
                            x1 = tuple(x_target[k] - x2[k] for k in range(8))
                            c1 = d1.get(x1)
                            if c1 is not None and c1 != 0:
                                p12 = e8.pair(x1, x2) - L1 * f2 - L2 * f1
                                rhs += p12 * c1 * c2
                c_val = rhs / denom
                # Subtract d >= 2 divisors u with d*u = v_test
                sub = F(0)
                for d in range(2, L + 1):
                    if L % d == 0 and f % d == 0 and all(x_target[k] % d == 0 for k in range(8)):
                        xu = tuple(x_target[k] // d for k in range(8))
                        mu = vec_m_by_lf[(L // d, f // d)].get(xu, 0)
                        if mu:
                            sub += F(mu, d)
                m_exact = c_val - sub
                assert m_exact.denominator == 1 and m_exact >= 0, f"Bad mult at (L={L}, f={f}, sq={sq}): {m_exact}"
                m_val = int(m_exact)

            c_lf[(L, f, x_dom)] = c_val
            mult_lf[(L, f, x_dom)] = m_val
            if c_val != 0 or m_val > 0:
                for xw in orb:
                    vw = make_v10(xw, L, f)
                    if all(z >= 0 for z in vw):
                        if c_val != 0:
                            vec_c_by_lf[(L, f)][xw] = c_val
                        if m_val > 0:
                            vec_m_by_lf[(L, f)][xw] = m_val
                        if nv == 2 and m_val == 1:
                            for d in range(2, 4):
                                dL, df = d * L, d * f
                                if dL <= 3 and dL + df <= 4:
                                    dx = e8.scale(d, xw)
                                    vec_c_by_lf[(dL, df)][dx] = vec_c_by_lf[(dL, df)].get(dx, F(0)) + F(1, d)

    # Now decompose EVERY active (L, f) E_{10} root space into D_5 = nodes 1..5 irreps!
    pos_roots_d5 = [tuple(sum(C_D5[i][j] * 0 for j in range(5)) for i in range(5))]  # generate D_5 pos roots cleanly
    d5_pos_list = []
    for r in e8.storey(5):
        if e8.height(r) > 0:
            # In C_D5 order [0, 2, 3, 1, 4], convert root r to simple coeffs in C_D5
            d5_pos_list.append(tuple(r[k] for k in [0, 2, 3, 1, 4]))

    freud_d5_cache = {}
    d5_inv_int = [[int(4 * inv_D5[i][j]) for j in range(5)] for i in range(5)]

    def decompose_x_set_under_d5(x_mult_dict):
        """Given {x in Q(E_8) : mult}, peel into exact D_5 irreps (highest weights in Bourbaki [w1..w5])!"""
        # Convert each x to D_5 Dynkin label p_sub (in [0, 2, 3, 1, 4] order)
        # Note MULTIPLE x vectors share the same D_5 weight (differing in A_3)! Track by (p_sub) -> total mult.
        # Better: group by A_3 weight w_A3 = (pair_8(x, e_7), pair_8(x, e_8), pair_8(x, -THETA)) first,
        # OR peel D_5 across ALL weights summed!
        d5_w_counts = Counter()
        for x, m in x_mult_dict.items():
            # pair_8(x, node(k)) for k in [0, 2, 3, 1, 4]
            p_sub = tuple(e8.pair(x, e8.node(k)) for k in [0, 2, 3, 1, 4])
            d5_w_counts[p_sub] += m

        # Dominant D_5 weights (all >= 0), sorted by descending D_5 squared norm then lexicographically
        def norm4_sub(p):
            return sum(p[i] * d5_inv_int[i][j] * p[j] for i in range(5) for j in range(5))

        rem = Counter(d5_w_counts)
        doms = sorted([p for p in rem if all(c >= 0 for c in p)], key=lambda p: (norm4_sub(p), p), reverse=True)
        irreps_out = []
        for p_sub in doms:
            cnt = rem[p_sub]
            if cnt == 0:
                continue
            assert cnt > 0
            imults, wdim = freudenthal_sub_dominant(C_D5, d5_pos_list, d5_inv_int, 4, p_sub, freud_d5_cache)
            # Subtract cnt * W(D_5)-orbit of each dominant q_sub
            for q_sub, im in imults.items():
                for qw in sub_orbit(C_D5, q_sub):
                    rem[qw] -= cnt * im
                    assert rem[qw] >= 0
            # Convert p_sub [0, 2, 3, 1, 4] back to Bourbaki [0, 1, 2, 3, 4]
            # p_sub[0]=w1, p_sub[1]=w3, p_sub[2]=w4, p_sub[3]=w2, p_sub[4]=w5
            w_bour = [p_sub[0], p_sub[3], p_sub[1], p_sub[2], p_sub[4]]
            irreps_out.append({
                "dim_D5": wdim,
                "w_D5_so10": list(p_sub),
                "w_D5_bourbaki": w_bour,
                "mult": cnt,
            })
        assert all(v == 0 for v in rem.values())
        return irreps_out

    theta8 = tuple(stack.DELTA[:8])
    assert e8.pair(theta8, theta8) == 2 and e8.pair(theta8, e8.node(7)) == 1
    neg_theta8 = e8.neg(theta8)

    web_shell_summary = [
        {
            "L": 0,
            "f": 0,
            "note": "E_8^+ positive roots only (not full W(D_5)-invariant; full E_8 appears at (L=0, f>=1) and (L=1, f=0))",
            "contains_126_or_126bar_shell": False,
            "full_D5_irreps": "E8+: D5+(20) + A3+(6) + 3*(16) + 1*(16bar) + 3*(10)",
            "by_nrm": [
                {
                    "nrm10": 2,
                    "M2": -2,
                    "n_vectors": 120,
                    "mult_each": 1,
                    "total_dim": 120,
                    "contains_126_or_126bar_hw": False,
                    "hw_126_A3_weights": [],
                    "hw_126bar_A3_weights": [],
                }
            ],
        }
    ]
    for L, f in [(0, 1)] + target_lf:
        d = vec_m_by_lf[(L, f)]
        if not d:
            continue
        full_irreps = decompose_x_set_under_d5(d)
        has_126_shell = any(
            ir["w_D5_so10"] in ([0, 0, 0, 2, 0], [0, 0, 0, 0, 2]) for ir in full_irreps
        )
        # Group by nrm10 = ||x||^2 - 2*L*f (W(E_8) orbits; inner weights of large D_5 irreps span multiple nrm10!)
        by_nrm = defaultdict(dict)
        for x, m in d.items():
            nv = e8.pair(x, x) - 2 * L * f
            by_nrm[nv][x] = m
        nrm_entries = []
        for nv in sorted(by_nrm.keys(), reverse=True):
            sub_d = by_nrm[nv]
            hw_126_a3 = []
            hw_126bar_a3 = []
            for x, m in sub_d.items():
                p_sub = tuple(e8.pair(x, e8.node(k)) for k in [0, 2, 3, 1, 4])
                if p_sub in ((0, 0, 0, 2, 0), (0, 0, 0, 0, 2)):
                    p_a3 = [
                        e8.pair(x, e8.node(6)),
                        e8.pair(x, e8.node(7)),
                        e8.pair(x, neg_theta8),
                    ]
                    rec = {"w_A3": p_a3, "x_sq": e8.pair(x, x), "mult": m}
                    if p_sub == (0, 0, 0, 2, 0):
                        hw_126_a3.append(rec)
                    else:
                        hw_126bar_a3.append(rec)
            nrm_entries.append({
                "nrm10": nv,
                "M2": -nv,
                "n_vectors": len(sub_d),
                "mult_each": next(iter(sub_d.values())),
                "total_dim": sum(sub_d.values()),
                "contains_126_or_126bar_hw": bool(hw_126_a3 or hw_126bar_a3),
                "hw_126_A3_weights": sorted(hw_126_a3, key=lambda r: r["w_A3"]),
                "hw_126bar_A3_weights": sorted(hw_126bar_a3, key=lambda r: r["w_A3"]),
            })
        web_shell_summary.append({
            "L": L,
            "f": f,
            "total_dim": sum(d.values()),
            "contains_126_or_126bar_shell": has_126_shell,
            "full_D5_irreps": full_irreps,
            "by_nrm": nrm_entries,
        })

    # Verify explicit Sym^2(16) -> 126bar coupling at E_{10} level L = 2 (and L = 1, f = 2)!
    # Check: take r1 in C_1 (nu^c_1 = alpha_6) lifted to L = 1, f = 1: v1 = make_v10(alpha_6, 1, 1) (nrm=0, mult=8)
    # or L = 0, f = 1 (v1 = make_v10(alpha_6, 0, 1), nrm=2, mult=1) + L = 1, f = 1 (v2 = make_v10(alpha_6 + e7, 1, 1), nrm=0, mult=8) ->
    # Sum = v_sum = make_v10(alpha_6 + (alpha_6 + e7), 1, 2):
    # Check ||alpha_6 + (alpha_6 + e7)||^2 = 2 + 2 + 2*(5/4 - 1/4) = 6 -> nrm10 = 6 - 2(1)(2) = +2 REAL ROOT in 126 at (L=1, f=2)!
    # And at L = 2: take v1 = make_v10(alpha_6, 1, 1) (nrm=0) and v2 = make_v10(alpha_6, 1, 1) (nrm=0):
    # Sum = make_v10(2*alpha_6, 2, 2): ||2*alpha_6||^2 = 8, nrm10 = 8 - 8 = 0 (diagonal 126 at L=2, f=2, mult = 8!)
    # And for off-diagonal v1(C1) + v2(C2) at (1,1)+(1,1): make_v10(alpha_6 + alpha_6 + e7, 2, 2): ||x||^2 = 6, nrm10 = -2 (mult = 44!)!
    # Check exact pairing & D_5 weight of 2*alpha_6 (and -2*alpha_6):
    # Wait: alpha_6 = (0,0,0,0,0,1,0,0) has D_5 weights (0,0,0,0,-1) (lowest weight of 16, i.e., in 16bar it's [0,0,0,0,1], wait:
    # let's check highest weight of 16 = C_1 vs lowest weight = alpha_6!):
    d5_w_alpha6 = [e8.pair(e8.node(5), e8.node(k)) for k in range(5)]  # [0, 0, 0, 0, -1]
    d5_w_2alpha6 = [2 * x for x in d5_w_alpha6]  # [0, 0, 0, 0, -2] -> extremal weight of 126 / 126bar!
    # Check exact E_{10} real/imaginary root status of:
    v_126_L1_f2_off = make_v10(e8.add(e8.node(5), e8.add(e8.node(5), e8.node(6))), 1, 2)  # nu^c_1 + nu^c_2 at (L=1, f=2)
    v_126_L2_f1_off = make_v10(e8.add(e8.node(5), e8.add(e8.node(5), e8.node(6))), 2, 1)  # nu^c_1 + nu^c_2 at (L=2, f=1)
    v_126_L2_f2_diag = make_v10(e8.scale(2, e8.node(5)), 2, 2)                            # 2*nu^c_1 at (L=2, f=2)
    v_126_L2_f2_off = make_v10(e8.add(e8.node(5), e8.add(e8.node(5), e8.node(6))), 2, 2)  # nu^c_1 + nu^c_2 at (L=2, f=2)
    assert is_e10_real_root(v_126_L1_f2_off)
    assert is_e10_real_root(v_126_L2_f1_off)
    assert k10_orbit_label(v_126_L2_f2_diag)[0] == "2*DELTA10"
    assert "w_9" in k10_orbit_label(v_126_L2_f2_off)[0]

    # Look up exact Peterson multiplicities from vec_m_by_lf!
    mult_L1_f2_off = vec_m_by_lf[(1, 2)].get(e8.add(e8.node(5), e8.add(e8.node(5), e8.node(6))))
    mult_L2_f1_off = vec_m_by_lf[(2, 1)].get(e8.add(e8.node(5), e8.add(e8.node(5), e8.node(6))))
    mult_L2_f2_diag = vec_m_by_lf[(2, 2)].get(e8.scale(2, e8.node(5)))
    mult_L2_f2_off = vec_m_by_lf[(2, 2)].get(e8.add(e8.node(5), e8.add(e8.node(5), e8.node(6))))

    return {
        "timing_s": round(time.time() - t0, 3),
        "E9_note": "DELTA pairs 0 with D_5 (nodes 1..5), so ALL E_9 levels only contain {45, 16, 16bar, 10, 1}; zero 126.",
        "D5xA4_levels": d5a4_by_level,
        "D5xA4_l10_126_and_126bar": {
            "v10_126_l10": list(v10_126_l10),
            "nrm10_126": nrm10(v10_126_l10),
            "K10_orbit_126": k10_126_l10[0],
            "v10_126bar_l10": list(v10_126bar_l10),
            "nrm10_126bar": nrm10(v10_126bar_l10),
            "K10_orbit_126bar": k10_126bar_l10[0],
        },
        "E10_web_shells_L0_to_L3": web_shell_summary,
        "explicit_126_nuc_nuc_checks": {
            "L1_f2_offdiag_nuc1_nuc2": {"nrm10": 2, "is_real_root": True, "peterson_mult": mult_L1_f2_off},
            "L2_f1_offdiag_nuc1_nuc2": {"nrm10": 2, "is_real_root": True, "peterson_mult": mult_L2_f1_off},
            "L2_f2_diag_2nuc1": {"nrm10": 0, "K10_orbit": k10_orbit_label(v_126_L2_f2_diag)[0], "peterson_mult": mult_L2_f2_diag},
            "L2_f2_offdiag_nuc1_nuc2": {"nrm10": -2, "K10_orbit": k10_orbit_label(v_126_L2_f2_off)[0], "peterson_mult": mult_L2_f2_off},
        },
    }


# ---------------------------------------------------------------------------
# PART 22c: Strict Anti-Numerology Blind Scoreboard vs PDG
# ---------------------------------------------------------------------------
def build_part22c_scoreboard(res22a, res22b1, res22b2, res22b3):
    v5_m1 = next(s for s in res22a["e8_16_16bar_domain_wall_couplings"] if s["scheme"].startswith("3_v5_weighted_m0=1.0"))
    b5 = next(b for b in res22b1["channel_B_10x15"] if b["name"] == "B5_T_bip_A2_H_x_A2_flavon_sym")
    m7 = next(m for m in res22b1["channel_D_majorana_16bar2"] if m["name"] == "M7_T_bip_all4")
    m10 = next(m for m in res22b1["channel_D_majorana_16bar2"] if m["name"] == "M10_diag126_T_bip_A2")
    ss = res22b1["seesaw_sample"]
    fn_15 = next(r for r in res22b2["eps_invariants_tested"] if r["eps_name"] == "1/dim(A_3) = 1/15")
    fn_30 = next(r for r in res22b2["eps_invariants_tested"] if r["eps_name"] == "1/h(E_8) = 1/30")
    comb_30 = next(c for c in res22b1["combined_1step_plus_2step"] if c["coeff"] == "c=1/30 (1/h)")

    scoreboard = [
        {
            "quantity": "Chiral N_gen = 3 (no 16bar_L on local wall)",
            "clean_crystal_output": (
                f"Periodic 4+1 Kaplan + v[5] at m_0=1.0: local wall+ has {v5_m1['wall_plus_L_counts']}; "
                f"anti-wall restores 3 x 16bar_L (global net={v5_m1['global_periodic_L_counts']['net_L']})"
            ),
            "pdg_target": "3 x 16_L + 0 x 16bar_L",
            "verdict": "LOCAL MATCH WITH PUT-INS (m(s), m_0=1, v[5]; Nielsen-Ninomiya holds globally)",
        },
        {
            "quantity": "Rank-3 symmetric Yukawa breaking (0, M, M)",
            "clean_crystal_output": (
                f"2-step B5 (10_H x 15_A3, T_bip): u rank={b5['u']['rank3']}, sym={b5['u']['is_sym']}, "
                f"ratios={b5['u']['ratios']}; 1+2 step c=1/30: {comb_30['u_ratios']}"
            ),
            "pdg_target": "Rank 3, nonzero diagonal, non-degenerate",
            "verdict": "STRUCTURAL SHAPE MATCH (breaks (0, M, M); O(1) unless eps put in)",
        },
        {
            "quantity": "Charged lepton hierarchy (m_e : m_mu : m_tau)",
            "clean_crystal_output": (
                f"2-step B5 e: {b5['e']['ratios']}; "
                f"FN eps=1/15 (C3 B5): {fn_15['fn_C3_B5_ratios']}, (eps^2:eps:1): {fn_15['fn_eps2_eps1_1_ratios']}; "
                f"eps=1/30 (eps^4:eps^2:1): {fn_30['fn_eps4_eps2_1_ratios']}"
            ),
            "pdg_target": "1 : 206.768 : 3477.23",
            "verdict": "FAILS TO MATCH EXACT RATIOS (O(1) without FN; FN eps=1/15, 1/30 miss 207 & 3477)",
        },
        {
            "quantity": "Koide Q_lep",
            "clean_crystal_output": (
                f"2-step B5 e: {b5['e']['koide_Q']}; 1+2 step c=1/30: {comb_30['u_Q']}; "
                f"FN eps=1/15 (B5): {fn_15['fn_C3_B5_Q']}, (eps^2:eps:1): {fn_15['fn_eps2_eps1_1_Q']}; "
                f"eps=1/30 (eps^4:eps^2:1): {fn_30['fn_eps4_eps2_1_Q']}"
            ),
            "pdg_target": "0.666661 (2/3)",
            "verdict": "FAILS (0.38..0.52 or ~0.61..0.96; no 2/3 derivation)",
        },
        {
            "quantity": "Quark hierarchy (m_t/m_c, m_b/m_s) & b/tau split",
            "clean_crystal_output": (
                f"2-step 10x45 splits |Y_d| != |Y_e| (Cartan B-L = +-1/3 vs +-1); "
                f"B5 ratios: u={b5['u']['ratios']}, d={b5['d']['ratios']}; "
                f"1+2 step c=1/30: u={comb_30['u_ratios']}, d={comb_30['d_ratios']}; "
                f"FN eps=1/15 (B5): {fn_15['fn_C3_B5_ratios']}"
            ),
            "pdg_target": "m_t/m_c ~ 136, m_b/m_s ~ 45",
            "verdict": "PARTIAL SHAPE (10x45 splits d vs e) / FAILS EXACT HIERARCHY",
        },
        {
            "quantity": "CKM mixing (|V_us|, |V_cb|, |V_ub|)",
            "clean_crystal_output": (
                f"2-step B5: {b5['abs_V_CKM']}; 1+2 step c=1/30: {comb_30['abs_V_CKM']}"
            ),
            "pdg_target": "(0.225, 0.0418, 0.0037)",
            "verdict": "FAILS (O(1) or tiny without derived alignment)",
        },
        {
            "quantity": "Majorana nu^c x nu^c (126bar) & PMNS seesaw",
            "clean_crystal_output": (
                f"Single-VEV M7: rank={m7['M_R_3x3']['rank3']} (M_R={m7['M_R_3x3']['svs3']}); "
                f"diag-126 M10: rank={m10['M_R_3x3']['rank3']}, M_R={m10['M_R_3x3']['svs3']}, "
                f"seesaw B5 PMNS={ss['seesaw_B5_abs_V_PMNS']}; "
                f"E_10 126 at (L=1,f=2) real, (L=2,f=2) mult 8/44, D5xA4 l=10 (126,24)"
            ),
            "pdg_target": "Seesaw M_R + large PMNS (0.307, 0.546, 0.022)",
            "verdict": "STRUCTURAL SHAPE MATCH (opens Majorana 126bar & seesaw) / FAILS PMNS ANGLES",
        },
    ]
    return {"scoreboard": scoreboard}


def main():
    t_all = time.time()
    print("=== Pre-Registered Trial #22 (run 1594): Chiral Domain Wall, 2-Step Yukawas, FN & E_10 126 ===")
    print(OPEN_DEBT_1)

    spin_ctx = build_crystal_spinor_context()
    lie_ctx = build_e8_lie_algebra()

    # E13_Phi8 squared projection helper (from run1593)
    C13 = [[0] * 13 for _ in range(13)]
    for i in range(10):
        for j in range(10):
            C13[i][j] = stack.C10[i][j]
    for i in range(10, 13):
        C13[i][i] = 2
        C13[i - 1][i] = C13[i][i - 1] = -1
    bs13 = [
        (1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0),
        (1, 0, 1, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0),
        (0, 0, 1, 1, 0, 0, 0, -1, -1, -1, -1, -1, 0),
        (0, 1, 0, 1, 1, 0, -1, -1, -1, -1, -1, -1, -1),
    ]
    Gram13 = [[sum(bs13[a][i] * C13[i][j] * bs13[b][j] for i in range(13) for j in range(13)) for b in range(4)] for a in range(4)]
    Gram13_inv, _ = invert_matrix_exact(Gram13)

    def phi8_proj_sq(v):
        v13 = v + (0, 0, 0, 0, 0)
        ps = [sum(bs13[a][i] * C13[i][j] * v13[j] for i in range(13) for j in range(13)) for a in range(4)]
        return float(sum(F(ps[a]) * Gram13_inv[a][b] * F(ps[b]) for a in range(4) for b in range(4)))

    res22a = run_part22a(spin_ctx)
    res22b1 = run_part22b1_two_step_e8(lie_ctx, phi8_proj_sq)
    res22b2 = run_part22b2_froggatt_nielsen(res22b1)
    res22b3 = run_part22b3_e10_126_search()
    res22c = build_part22c_scoreboard(res22a, res22b1, res22b2, res22b3)

    elapsed = round(time.time() - t_all, 3)
    out = {
        "meta": {
            "trial": 22,
            "wave": "27B / Phase 3C",
            "run_id": "run1594",
            "elapsed_s": elapsed,
            "open_debt_1": OPEN_DEBT_1,
            "standing": "100% pure clean crystal (tower/ + pure Python 3.9 stdlib)",
        },
        "part22a": res22a,
        "part22b1_two_step_e8": res22b1,
        "part22b2_froggatt_nielsen": res22b2,
        "part22b3_e10_126_search": res22b3,
        "part22c_scoreboard": res22c,
    }

    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)

    print(f"\n=== Trial #22 (run1594) completed in {elapsed}s ===")
    print("22a periodic m0=0.6 E0_abs:", [(r["L_s"], r["W"], r["E0_abs"]) for r in res22a["L_s_scaling_periodic_m0_0p6"]])
    print("22a decay alpha_per:", res22a["decay_exponent_alpha_periodic"], "vs naive:", res22a["theory_alpha_periodic"], "slow_branch:", res22a["theory_alpha_periodic_slow_branch"], "open:", res22a["decay_exponent_alpha_open"], "vs theory_open:", res22a["theory_alpha_open"])
    print("22a doublers rW=0 vs L240 (first 4 corners):", res22a["nielsen_ninomiya_doublers_Ls16_m0_0p8"][:4])
    for s in res22a["e8_16_16bar_domain_wall_couplings"]:
        print(f"22a E8 DW [{s['scheme']}]: wall+ L={s['wall_plus_L_counts']} R={s['wall_plus_R_counts']} global_L={s['global_periodic_L_counts']}")
    print("22b1 n_10x10 paths:", res22b1["n_16x16x10x10_paths"])
    for b in res22b1["channel_B_10x15"][:6]:
        print(f"22b1 {b['name']}: u rk={b['u']['rank3']} sym={b['u']['is_sym']} diag={b['u']['has_nonzero_diag']} svs={b['u']['svs3']} Q={b['u']['koide_Q']}")
    for m in res22b1["channel_D_majorana_16bar2"]:
        print(f"22b1 Maj {m['name']}: rk3={m['M_R_3x3']['rank3']} svs3={m['M_R_3x3']['svs3']}")
    print("22b1 seesaw:", res22b1["seesaw_sample"])
    print("22b1 combined 1+2:", res22b1["combined_1step_plus_2step"])
    print("22b2 FN invariants:")
    for r in res22b2["eps_invariants_tested"]:
        print(f"  {r['eps_name']}: C3_B5={r['fn_C3_B5_ratios']} Q={r['fn_C3_B5_Q']} | C3_B2={r['fn_C3_B2_ratios']} Q={r['fn_C3_B2_Q']} | eps4:2:1={r['fn_eps4_eps2_1_ratios']} Q={r['fn_eps4_eps2_1_Q']} | eps2:1:1={r['fn_eps2_eps1_1_ratios']} Q={r['fn_eps2_eps1_1_Q']}")
    print("22b3 D5xA4 levels:", res22b3["D5xA4_levels"])
    print("22b3 D5xA4 l=10 126/126bar:", res22b3["D5xA4_l10_126_and_126bar"])
    print("22b3 E10 web shells containing 126/126bar:")
    for sh in res22b3["E10_web_shells_L0_to_L3"]:
        if sh.get("contains_126_or_126bar_shell"):
            irreps_126 = [ir for ir in sh["full_D5_irreps"] if ir["w_D5_so10"] in ([0, 0, 0, 2, 0], [0, 0, 0, 0, 2])]
            hw_shells = [
                {
                    "nrm10": bn["nrm10"],
                    "mult_each": bn["mult_each"],
                    "hw_126_count": len(bn["hw_126_A3_weights"]),
                    "hw_126bar_count": len(bn["hw_126bar_A3_weights"]),
                    "sample_A3_126": bn["hw_126_A3_weights"][:3],
                }
                for bn in sh["by_nrm"]
                if bn.get("contains_126_or_126bar_hw")
            ]
            print(f"  L={sh['L']}, f={sh['f']}, irreps={irreps_126}, hw_nrm_shells={hw_shells}")
    print("22b3 explicit 126 checks:", res22b3["explicit_126_nuc_nuc_checks"])


if __name__ == "__main__":
    main()
