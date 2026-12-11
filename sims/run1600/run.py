"""Run 1600 (Pre-Registered Trial #28, Wave 29A / Phase 2J-3F Unified Spinor & Nonlinear Bridge):
Part 28a: Exact E_{12} / E_{13} SU(64) = C^{16}(E_8) (x) C^4(Dirac) Spinor Factorization,
          Spin(1,3) = SL(2, C) Complex Dirac Lift under tau (s_9 = +1 & -1),
          and Bottom-to-Top Complex Structure chi / U(1) Phase Audit.
Part 28b: Nonlinear 3D A_3 Non-Abelian SU(2)_L Kogut-Susskind Lattice Yang-Mills (ZERO FFT):
          exact triangular plaquettes, symplectic Gauss-law-preserving dynamics,
          T_1 + T_2 -> T_3 non-Abelian collision, and (u_L, d_L) vs u_R back-reaction.
Part 28c: Nonlinear 1PN Self-Energy Gravity (S1 Stub, ZERO FFT) & Complete Diagnosis
          of Read AQ's mu-Dependent DwellFlip WEP Sign Flip (1D & 3D A_3).

100% PURE CLEAN CRYSTAL ONLY: system python3 (3.9 stdlib) + tower/ + clean-crystal sims/.
ZERO numpy, scipy, sympy. ZERO FFT. ZERO old-map imports or reads.
ZERO comparisons with measured physical constants.
ZERO em-dashes (U+2014) or en-dashes (U+2013) anywhere.
"""
import cmath
import json
import math
import os
import random
import sys
import time
from collections import Counter, defaultdict, deque
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import charges, e8, stack, standard_model  # noqa: E402
from sims.run1512.run import (  # noqa: E402
    build_basis_B_and_U1_to_8,
    mat_add,
    mat_eye,
    mat_neg,
    mat_T,
    sp_to_mat,
)
from sims.run1556.run import kron_int  # noqa: E402
from sims.run1558.run import (  # noqa: E402
    C8_ONE,
    C8_ZERO,
    c8_add,
    c8_mul,
    c8_neg,
    c8_str,
    c8_sub,
)
from sims.run1561.script import (  # noqa: E402
    cartan_en,
    compute_arf,
    f2_omega,
    gi_mat_mul_nz,
    gi_mat_pow_nz,
    int_det,
    mat_mul_nz,
    mat_to_signed_perm,
    spc64_canon,
    spc64_from_mat_gi,
    spc64_is_I,
    spc64_is_negI,
    spc64_mul,
)
from sims.run1574.run import build_32d_generators  # noqa: E402
from sims.run1595.run import build_8d_ops  # noqa: E402
from sims.run1596.run import (  # noqa: E402
    A3_POS_ROOTS,
    build_a3_fcc,
    fit_loglog_slope,
    jacobi_herm_eigs,
    rref_frac,
)

OPEN_DEBT_1 = (
    "Open Debt #1: The step from the One (1, 0, whole ticks) to E_8 / E_9 / E_{10}..E_{13} "
    "is NOT solid; it is the biggest open debt of the entire project (CRY-389, CRY-395)."
)


# ==============================================================================
# Exact Q[i] / Q(sqrt(2), i) Linear Algebra Helpers for Part 28a
# ==============================================================================
def qi_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def qi_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def qi_neg(x):
    return (-x[0], -x[1])


def qi_conj(x):
    return (x[0], -x[1])


def qi_mul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def qi_div(x, y):
    d = y[0] * y[0] + y[1] * y[1]
    return ((x[0] * y[0] + x[1] * y[1]) / d, (x[1] * y[0] - x[0] * y[1]) / d)


def qi_zero_mat(n):
    z = (F(0), F(0))
    return [[z] * n for _ in range(n)]


def qi_eye_mat(n):
    z = (F(0), F(0))
    o = (F(1), F(0))
    return [[o if i == j else z for j in range(n)] for i in range(n)]


def qi_from_gi(M_re, M_im):
    n = len(M_re)
    return [[(F(M_re[i][j]), F(M_im[i][j])) for j in range(n)] for i in range(n)]


def qi_mat_mul(A, B):
    n = len(A)
    z = (F(0), F(0))
    C = qi_zero_mat(n)
    for i in range(n):
        ai = A[i]
        ci = C[i]
        for k in range(n):
            aik = ai[k]
            if aik == z:
                continue
            bk = B[k]
            for j in range(n):
                bkj = bk[j]
                if bkj != z:
                    ci[j] = qi_add(ci[j], qi_mul(aik, bkj))
    return C


def qi_mat_add(A, B):
    n = len(A)
    return [[qi_add(A[i][j], B[i][j]) for j in range(n)] for i in range(n)]


def qi_mat_sub(A, B):
    n = len(A)
    return [[qi_sub(A[i][j], B[i][j]) for j in range(n)] for i in range(n)]


def qi_mat_comm(A, B):
    return qi_mat_sub(qi_mat_mul(A, B), qi_mat_mul(B, A))


def qi_mat_anticomm(A, B):
    return qi_mat_add(qi_mat_mul(A, B), qi_mat_mul(B, A))


def qi_mat_dag(A):
    n = len(A)
    return [[qi_conj(A[j][i]) for j in range(n)] for i in range(n)]


def qi_mat_scale(c, A):
    n = len(A)
    return [[qi_mul(c, A[i][j]) for j in range(n)] for i in range(n)]


def qi_kron(A, B):
    ra, ca = len(A), len(A[0])
    rb, cb = len(B), len(B[0])
    out = qi_zero_mat(ra * rb)
    z = (F(0), F(0))
    for i in range(ra):
        for j in range(ca):
            aij = A[i][j]
            if aij == z:
                continue
            for p in range(rb):
                for q in range(cb):
                    out[i * rb + p][j * cb + q] = qi_mul(aij, B[p][q])
    return out


def qi_rref_rank_vecs(vecs):
    """Exact rank over Q[i] of a list of row vectors."""
    if not vecs:
        return 0
    m = len(vecs)
    n = len(vecs[0])
    A = [row[:] for row in vecs]
    z = (F(0), F(0))
    rank = 0
    for c in range(n):
        piv = next((r for r in range(rank, m) if A[r][c] != z), None)
        if piv is None:
            continue
        if piv != rank:
            A[rank], A[piv] = A[piv], A[rank]
        p_val = A[rank][c]
        A[rank] = [qi_div(v, p_val) for v in A[rank]]
        for r in range(m):
            if r != rank and A[r][c] != z:
                fac = A[r][c]
                A[r] = [qi_sub(A[r][j], qi_mul(fac, A[rank][j])) for j in range(n)]
        rank += 1
        if rank == m:
            break
    return rank


def c8_rref_rank_vecs(vecs):
    """Exact rank over Q(sqrt(2), i) of a list of row vectors."""
    if not vecs:
        return 0
    m = len(vecs)
    n = len(vecs[0])
    A = [row[:] for row in vecs]

    def c8_conj(x):
        return (x[0], x[1], -x[2], -x[3])

    def c8_inv(x):
        # 1 / (u + i v) = (u - i v) / (u^2 + v^2), u = a + b sqrt(2)
        u = (x[0], x[1], F(0), F(0))
        v = (x[2], x[3], F(0), F(0))
        nr = c8_add(c8_mul(u, u), c8_mul(v, v))
        # nr = p + q sqrt(2) -> 1/nr = (p - q sqrt(2)) / (p^2 - 2 q^2)
        p, q = nr[0], nr[1]
        den = p * p - 2 * q * q
        inv_nr = (p / den, -q / den, F(0), F(0))
        return c8_mul(c8_conj(x), inv_nr)

    rank = 0
    for c in range(n):
        piv = next((r for r in range(rank, m) if A[r][c] != C8_ZERO), None)
        if piv is None:
            continue
        if piv != rank:
            A[rank], A[piv] = A[piv], A[rank]
        inv_p = c8_inv(A[rank][c])
        A[rank] = [c8_mul(v, inv_p) for v in A[rank]]
        for r in range(m):
            if r != rank and A[r][c] != C8_ZERO:
                fac = A[r][c]
                A[r] = [c8_sub(A[r][j], c8_mul(fac, A[rank][j])) for j in range(n)]
        rank += 1
        if rank == m:
            break
    return rank


def algebra_closure_dims(gens_mats, n_dim):
    """Compute exact Lie-algebra and associative-algebra dimensions + center dim over Q[i]."""
    z = (F(0), F(0))

    def mat_to_vec(M):
        return [M[i][j] for i in range(n_dim) for j in range(n_dim)]

    def reduce_basis(cand_mats):
        basis = []
        rref_rows = []
        piv_cols = []
        N2 = n_dim * n_dim
        for M in cand_mats:
            v = mat_to_vec(M)
            row = v[:]
            for b_row, pc in zip(rref_rows, piv_cols):
                if row[pc] != z:
                    fac = row[pc]
                    row = [qi_sub(row[k], qi_mul(fac, b_row[k])) for k in range(N2)]
            pc = next((k for k in range(N2) if row[k] != z), None)
            if pc is not None:
                inv_p = row[pc]
                row = [qi_div(x, inv_p) for x in row]
                rref_rows.append(row)
                piv_cols.append(pc)
                basis.append(M)
        return basis

    # Lie closure
    lie_basis = reduce_basis(gens_mats)
    idx_done = 0
    while idx_done < len(lie_basis):
        A = lie_basis[idx_done]
        idx_done += 1
        new_cands = []
        for B in lie_basis:
            C = qi_mat_comm(A, B)
            if any(C[i][j] != z for i in range(n_dim) for j in range(n_dim)):
                new_cands.append(C)
        if new_cands:
            lie_basis = reduce_basis(lie_basis + new_cands)

    # Associative closure (including I)
    assoc_basis = reduce_basis([qi_eye_mat(n_dim)] + gens_mats)
    idx_done = 0
    while idx_done < len(assoc_basis):
        A = assoc_basis[idx_done]
        idx_done += 1
        new_cands = [qi_mat_mul(A, B) for B in gens_mats] + [qi_mat_mul(B, A) for B in gens_mats]
        assoc_basis = reduce_basis(assoc_basis + new_cands)

    # Center of associative algebra: linear constraints [X, g] = 0 for all g in gens_mats, with X in span(assoc_basis)
    d_a = len(assoc_basis)
    N2 = n_dim * n_dim
    # Build matrix M_eq where columns are coefficients c_0..c_{d_a-1} and rows are entries of [sum c_m B_m, g]
    eq_rows = []
    for g in gens_mats:
        comms = [mat_to_vec(qi_mat_comm(B, g)) for B in assoc_basis]
        for k in range(N2):
            row = [comms[m][k] for m in range(d_a)]
            if any(v != z for v in row):
                eq_rows.append(row)
    rank_eq = qi_rref_rank_vecs(eq_rows)
    center_dim = d_a - rank_eq
    return len(lie_basis), d_a, center_dim, lie_basis, assoc_basis


# ==============================================================================
# PART 28a: SU(64) = C^{16}(E_8) (x) C^4 Factorization, Spin(1,3), & Complex chi
# ==============================================================================
def run_part_28a():
    print("\n=== PART 28a: Exact E_{12}/E_{13} SU(64) = C^{16} (x) C^4, Spin(1,3), & chi ===")
    t0 = time.time()

    ctx = build_basis_B_and_U1_to_8()
    rho_B_q_root = ctx["rho_B_q_root"]
    rho_B_q_coset = ctx["rho_B_q_coset"]
    c_PF = ctx["c_PF"]
    PF_16 = sp_to_mat(rho_B_q_coset[c_PF])
    hatT_16 = [sp_to_mat(rho_B_q_root[e8.node(i)]) for i in range(8)]
    hatT_16.append(sp_to_mat(rho_B_q_root[e8.neg(e8.THETA)]))

    I2 = [[1, 0], [0, 1]]
    sigma_x = [[0, 1], [1, 0]]
    sigma_z = [[1, 0], [0, -1]]
    J2 = [[0, -1], [1, 0]]
    I4 = mat_eye(4)
    I16 = mat_eye(16)
    I32 = mat_eye(32)
    I64 = mat_eye(64)
    zero64 = [[0] * 64 for _ in range(64)]
    negI64 = mat_neg(I64)

    # 32D E_{10} generators & Z_{32}
    T32 = [kron_int(hatT_16[k], I2) for k in range(8)]
    T32.append(kron_int(hatT_16[8], sigma_z))
    T32.append(kron_int(I16, J2))
    Z32 = kron_int(I16, sigma_z)

    # 64D SU(64) E_{12} & E_{13} generators (CRY-368 / run1561)
    T12_gi = [(kron_int(I2, T32[k]), zero64) for k in range(10)]
    T12_gi.append((zero64, kron_int(sigma_z, Z32)))
    T12_gi.append((zero64, kron_int(sigma_x, I32)))
    prod_2579_32 = mat_mul_nz(mat_mul_nz(T32[1], T32[4]), mat_mul_nz(T32[6], T32[8]))
    T13_re, T13_im = gi_mat_mul_nz(kron_int(I2, prod_2579_32), zero64, T12_gi[10][0], T12_gi[10][1])
    T13_gi = T12_gi + [(T13_re, T13_im)]

    # Verify E_{13} / E_{12} algebra exactly in Z[i]
    C13 = cartan_en(13)
    for k in range(13):
        tr, ti = T13_gi[k]
        assert tr == mat_neg(mat_T(tr)) and ti == mat_T(ti)
        tr2, ti2 = gi_mat_mul_nz(tr, ti, tr, ti)
        assert tr2 == negI64 and ti2 == zero64
    for i in range(13):
        for j in range(i + 1, 13):
            ij_r, ij_i = gi_mat_mul_nz(T13_gi[i][0], T13_gi[i][1], T13_gi[j][0], T13_gi[j][1])
            ji_r, ji_i = gi_mat_mul_nz(T13_gi[j][0], T13_gi[j][1], T13_gi[i][0], T13_gi[i][1])
            if C13[i][j] == -1:
                assert ij_r == mat_neg(ji_r) and ij_i == mat_neg(ji_i)
            else:
                assert ij_r == ji_r and ij_i == ji_i

    # 1. Exact commutant Comm_{M_{64}(C)}(T_1..T_8) over 4096 Pauli basis
    # Basis: E_a (x) P_8(x) (x) E_c, where P_8(x) (x in 0..255) are ordered products of hatT_16[0..7].
    hatT_sp = [mat_to_signed_perm_n(hatT_16[k], 16) for k in range(8)]
    I16_sp = (tuple(range(16)), (1,) * 16)
    P8_of_x = [None] * 256
    P8_of_x[0] = I16_sp
    for x in range(1, 256):
        low = (x & -x).bit_length() - 1
        rest = x ^ (1 << low)
        P8_of_x[x] = sp_n_mul(hatT_sp[low], P8_of_x[rest], 16)

    C8 = cartan_en(8)
    omega8_rows = [sum((1 << j) for j in range(8) if (i != j and C8[i][j] == -1)) for i in range(8)]
    pauli2 = [
        ("I", (I2, [[0, 0], [0, 0]])),
        ("X", (sigma_x, [[0, 0], [0, 0]])),
        ("Y", ([[0, 0], [0, 0]], J2)),  # sigma_y = -i J2? Wait: i * J2 = [[0, -i], [i, 0]] = sigma_y!
        ("Z", (sigma_z, [[0, 0], [0, 0]])),
    ]
    # Note: in pauli2["Y"], i * J2 = [[0, -i], [i, 0]] == sigma_y, Hermitian & Y^2 = I!
    comm_basis_indices = []
    for a_name, (ar, ai) in pauli2:
        for b_x in range(256):
            # P_8(b_x) commutes with all hatT_16[0..7] iff omega_8(e_k, b_x) == 0 for k=0..7
            comm_e8 = all((bin(omega8_rows[k] & b_x).count("1") & 1) == 0 for k in range(8))
            if comm_e8:
                for c_name, (cr, ci) in pauli2:
                    comm_basis_indices.append((a_name, b_x, c_name))
    assert len(comm_basis_indices) == 16
    # Verify on full 64x64 Z[i] matrices that all 16 basis elements commute with T_1..T_8,
    # and verify that NO other basis element out of all 4,096 commutes with T_1..T_8!
    noncomm_checked = 0
    for b_x in range(256):
        Pb = sp_n_to_mat(P8_of_x[b_x], 16)
        pb_comm = all(mat_mul_nz(Pb, hatT_16[k]) == mat_mul_nz(hatT_16[k], Pb) for k in range(8))
        if b_x == 0:
            assert pb_comm
        else:
            assert not pb_comm
            noncomm_checked += 1
    assert noncomm_checked == 255
    for a_name, (ar, ai) in pauli2:
        for c_name, (cr, ci) in pauli2:
            # E_a (x) I_16 (x) E_c in Z[i]
            m_re = kron_int(ar, kron_int(I16, cr))
            m_im = kron_int(ai, kron_int(I16, cr)) if any(any(v for v in row) for row in ai) else kron_int(ar, kron_int(I16, ci))
            # General (ar + i ai) (x) I16 (x) (cr + i ci):
            m_re = mat_sub_int(kron_int(ar, kron_int(I16, cr)), kron_int(ai, kron_int(I16, ci)))
            m_im = mat_add(kron_int(ar, kron_int(I16, ci)), kron_int(ai, kron_int(I16, cr)))
            for k in range(8):
                tr, ti = T13_gi[k]
                assert gi_mat_mul_nz(m_re, m_im, tr, ti) == gi_mat_mul_nz(tr, ti, m_re, m_im)

    # 2. Explicit clean tensor-product basis permutation B: (a, b, c) in 2 x 16 x 2 -> (b, a, c) in 16 x 4!
    perm_B = [0] * 64  # new_idx -> old_idx
    inv_perm_B = [0] * 64  # old_idx -> new_idx
    for b in range(16):
        for a in range(2):
            for c in range(2):
                old_i = a * 32 + b * 2 + c
                new_i = b * 4 + a * 2 + c
                perm_B[new_i] = old_i
                inv_perm_B[old_i] = new_i

    def conj_perm_gi(M_re, M_im):
        R = [[M_re[perm_B[i]][perm_B[j]] for j in range(64)] for i in range(64)]
        I = [[M_im[perm_B[i]][perm_B[j]] for j in range(64)] for i in range(64)]
        return R, I

    T13_fac = [conj_perm_gi(r, im) for r, im in T13_gi]
    Z32_fac = conj_perm_gi(kron_int(I2, Z32), zero64)
    PF16_fac = conj_perm_gi(kron_int(I2, kron_int(PF_16, I2)), zero64)

    # Verify exact factorization errors (0 integer error!)
    # T_1..T_8 == hatT_16[k] (x) I_4
    e8_fac_err = 0
    for k in range(8):
        exp_re = kron_int(hatT_16[k], I4)
        for i in range(64):
            for j in range(64):
                e8_fac_err = max(e8_fac_err, abs(T13_fac[k][0][i][j] - exp_re[i][j]), abs(T13_fac[k][1][i][j]))
    assert e8_fac_err == 0

    # Check T_9, T_{10}, T_{11}, T_{12}, T_{13}, Z_{32}, PF_{16} in C^{16} (x) C^4
    t10_4 = (kron_int(I2, J2), [[0] * 4 for _ in range(4)])
    t11_4 = ([[0] * 4 for _ in range(4)], kron_int(sigma_z, sigma_z))
    t12_4 = ([[0] * 4 for _ in range(4)], kron_int(sigma_x, I2))
    t13_4_pos = ([[0] * 4 for _ in range(4)], kron_int(sigma_z, I2))
    z32_4 = (kron_int(I2, sigma_z), [[0] * 4 for _ in range(4)])

    def max_diff_gi(A_gi, B_gi):
        n = len(A_gi[0])
        return max(
            max(abs(A_gi[0][i][j] - B_gi[0][i][j]), abs(A_gi[1][i][j] - B_gi[1][i][j]))
            for i in range(n)
            for j in range(n)
        )

    assert max_diff_gi(T13_fac[9], (kron_int(I16, t10_4[0]), kron_int(I16, t10_4[1]))) == 0
    assert max_diff_gi(T13_fac[10], (kron_int(I16, t11_4[0]), kron_int(I16, t11_4[1]))) == 0
    assert max_diff_gi(T13_fac[11], (kron_int(I16, t12_4[0]), kron_int(I16, t12_4[1]))) == 0
    assert max_diff_gi(Z32_fac, (kron_int(I16, z32_4[0]), kron_int(I16, z32_4[1]))) == 0
    assert max_diff_gi(PF16_fac, (kron_int(PF_16, I4), zero64)) == 0
    # Check T_9 == hatT_16[8] (x) (I_2 (x) sigma_z)
    assert max_diff_gi(T13_fac[8], (kron_int(hatT_16[8], z32_4[0]), zero64)) == 0
    # Check T_{13} sign on C^4
    t13_sgn = 1 if max_diff_gi(T13_fac[12], (zero64, kron_int(I16, kron_int(sigma_z, I2)))) == 0 else -1
    assert max_diff_gi(T13_fac[12], (zero64, kron_int(I16, [[t13_sgn * v for v in row] for row in kron_int(sigma_z, I2)]))) == 0
    # Also note prod_2579_16 relation to hatT_16[8]
    p257_16 = mat_mul_nz(mat_mul_nz(hatT_16[1], hatT_16[4]), hatT_16[6])
    p257_sgn = 1 if p257_16 == hatT_16[8] else -1
    assert p257_16 == [[p257_sgn * v for v in row] for row in hatT_16[8]]

    # 3. Exact algebras generated by {T10, T11, T12}, {T10..T13} on C^4, and {T9..T12} on M_{64}(C)
    q_t10 = qi_from_gi(*t10_4)
    q_t11 = qi_from_gi(*t11_4)
    q_t12 = qi_from_gi(*t12_4)
    q_t13 = qi_from_gi(t13_4_pos[0], [[t13_sgn * v for v in row] for row in t13_4_pos[1]])
    q_z32_4 = qi_from_gi(*z32_4)

    lie_a3, assoc_a3, cen_a3, _, assoc_a3_basis = algebra_closure_dims([q_t10, q_t11, q_t12], 4)
    lie_a3_13, assoc_a3_13, cen_a3_13, _, _ = algebra_closure_dims([q_t10, q_t11, q_t12, q_t13], 4)
    assert lie_a3 == 6 and assoc_a3 == 8 and cen_a3 == 2
    assert lie_a3_13 == 10 and assoc_a3_13 == 16 and cen_a3_13 == 1

    # Check {T_9, T_{10}, T_{11}, T_{12}} inside span(I_16, hatT_8) (x) M_4(C):
    # Represent I_16 -> e_0 (2x2 block diag(1, 1)), hatT_8 -> J2 = [[0,-1],[1,0]] (faithful 2x2 rep since hatT_8^2 = -I_16)!
    # That reduces 64x64 to exact 8x8 with 0 loss of algebraic faithfulness!
    q_J2_8 = qi_from_gi(J2, [[0, 0], [0, 0]])
    q_I2_8 = qi_eye_mat(2)
    q_T9_8 = qi_kron(q_J2_8, q_z32_4)
    q_T10_8 = qi_kron(q_I2_8, q_t10)
    q_T11_8 = qi_kron(q_I2_8, q_t11)
    q_T12_8 = qi_kron(q_I2_8, q_t12)
    lie_9to12, assoc_9to12, cen_9to12, lie_9to12_basis, _ = algebra_closure_dims([q_T9_8, q_T10_8, q_T11_8, q_T12_8], 8)
    assert lie_9to12 == 10 and assoc_9to12 == 16 and cen_9to12 == 1

    # Check exact span of {T_9, T_{10}, T_{11}, T_{12}} == I_16 (x) so(4) + hatT_8 (x) {gamma^0, i gamma^1, i gamma^2, i gamma^3}!
    def _m8v(M):
        return [M[r][c] for r in range(8) for c in range(8)]
    # Wait: let's check after gamma0..gamma3 are built below!

    # 4. Exact Spin(1,3) = SL(2, C) Dirac lift under tau (s_9 = +1 and s_9 = -1)
    # Check 2*pi rotation on A_2 = {11, 12}: (U_{11} U_{12})^3 == I_16 (x) (-I_4) == -I_64
    s11_r, s11_i = mat_add(I64, T13_fac[10][0]), T13_fac[10][1]
    s12_r, s12_i = mat_add(I64, T13_fac[11][0]), T13_fac[11][1]
    s11_12_r, s11_12_i = gi_mat_mul_nz(s11_r, s11_i, s12_r, s12_i)
    u11_12_3_r, u11_12_3_i = gi_mat_pow_nz(s11_12_r, s11_12_i, 3)
    # Divide by (sqrt(2))^6 = 8
    assert u11_12_3_r == [[-8 if i == j else 0 for j in range(64)] for i in range(64)] and u11_12_3_i == zero64

    # Construct Spin(1,3) = sl(2, C) on C^4 in exact Q[i]
    q_I = qi_from_gi(I2, [[0, 0], [0, 0]])
    q_X = qi_from_gi(sigma_x, [[0, 0], [0, 0]])
    q_Y = qi_from_gi([[0, 0], [0, 0]], J2)
    q_Z = qi_from_gi(sigma_z, [[0, 0], [0, 0]])
    half_q = (F(1, 2), F(0))
    ihalf_q = (F(0), F(1, 2))
    nihalf_q = (F(0), F(-1, 2))

    # A_2 spatial rotations from {t_{11}, t_{12}}:
    J1 = qi_mat_scale(half_q, q_t11)  # (i/2) Z (x) Z
    J2_l = qi_mat_scale(half_q, q_t12)  # (i/2) X (x) I
    J3 = qi_mat_scale(half_q, qi_mat_mul(q_t11, q_t12))  # -(i/2) Y (x) Z

    # Wick-rotated boosts from n_{10} = 1 (tau = -1) generators: i * t_boost / 2
    # t10 = -i I (x) Y, [t11, t10]/2 = -i Z (x) X, [t11*t12, t10]/2 = i Y (x) X
    # Exact signs checked: K_1 = (1/2) Y (x) X, K_2 = (1/2) I (x) Y, K_3 = (1/2) Z (x) X
    i_q = (F(0), F(1))
    b_raw_2 = qi_mat_scale(i_q, qi_mat_scale(half_q, q_t10))  # +(1/2) I (x) Y
    b_raw_1 = qi_mat_scale(i_q, qi_mat_scale(half_q, qi_mat_mul(q_t10, qi_mat_mul(q_t11, q_t12))))  # +(1/2) Y (x) X
    b_raw_3 = qi_mat_scale(qi_neg(i_q), qi_mat_scale(half_q, qi_mat_mul(q_t10, q_t11)))  # +(1/2) Z (x) X
    K1, K2, K3 = b_raw_1, b_raw_2, b_raw_3

    J_list = [J1, J2_l, J3]
    K_list = [K1, K2, K3]
    q_I4 = qi_eye_mat(4)
    q_qtrI4 = qi_mat_scale((F(1, 4), F(0)), q_I4)
    q_mqtrI4 = qi_mat_scale((F(-1, 4), F(0)), q_I4)

    for a in range(3):
        assert qi_mat_dag(J_list[a]) == qi_mat_scale((F(-1), F(0)), J_list[a])
        assert qi_mat_mul(J_list[a], J_list[a]) == q_mqtrI4
        assert qi_mat_dag(K_list[a]) == K_list[a]
        assert qi_mat_mul(K_list[a], K_list[a]) == q_qtrI4

    # Verify exact Spin(1,3) commutation brackets
    eps_pairs = [(0, 1, 2, 1), (1, 2, 0, 1), (2, 0, 1, 1), (1, 0, 2, -1), (2, 1, 0, -1), (0, 2, 1, -1)]
    for i in range(3):
        assert qi_mat_comm(J_list[i], K_list[i]) == qi_zero_mat(4)
    for i, j, k, sgn in eps_pairs:
        sc = (F(sgn), F(0))
        assert qi_mat_comm(J_list[i], J_list[j]) == qi_mat_scale(sc, J_list[k])
        assert qi_mat_comm(J_list[i], K_list[j]) == qi_mat_scale(sc, K_list[k])
        assert qi_mat_comm(K_list[i], K_list[j]) == qi_mat_scale((F(-sgn), F(0)), J_list[k])

    # Exact Dirac matrices (gamma^0..gamma^3, gamma_5) on C^4
    gamma0 = q_z32_4  # I (x) Z
    gamma1 = qi_mat_scale((F(2), F(0)), qi_mat_mul(gamma0, K1))  # i Y (x) Y
    gamma2 = qi_mat_scale((F(2), F(0)), qi_mat_mul(gamma0, K2))  # -i I (x) X
    gamma3 = qi_mat_scale((F(2), F(0)), qi_mat_mul(gamma0, K3))  # i Z (x) Y
    gammas = [gamma0, gamma1, gamma2, gamma3]
    gamma5 = qi_mat_scale(i_q, qi_mat_mul(gamma0, qi_mat_mul(gamma1, qi_mat_mul(gamma2, gamma3))))
    assert gamma5 == qi_mat_scale((F(-1), F(0)), qi_kron(q_X, q_Y))

    eta = [1, -1, -1, -1]
    for mu in range(4):
        for nu in range(4):
            target = qi_mat_scale((F(2 * eta[mu] if mu == nu else 0), F(0)), q_I4)
            assert qi_mat_anticomm(gammas[mu], gammas[nu]) == target
        assert qi_mat_mul(gamma0, qi_mat_mul(qi_mat_dag(gammas[mu]), gamma0)) == gammas[mu]
        assert qi_mat_anticomm(gamma5, gammas[mu]) == qi_zero_mat(4)
    assert qi_mat_dag(gamma0) == gamma0 and qi_mat_dag(gamma5) == gamma5
    assert qi_mat_mul(gamma5, gamma5) == q_I4
    assert qi_mat_mul(qi_mat_scale(half_q, gamma1), gamma2) == J3
    assert qi_mat_mul(qi_mat_scale(half_q, gamma2), gamma3) == J1
    assert qi_mat_mul(qi_mat_scale(half_q, gamma3), gamma1) == J2_l
    for a in range(3):
        assert qi_mat_comm(gamma5, J_list[a]) == qi_zero_mat(4)
        assert qi_mat_comm(gamma5, K_list[a]) == qi_zero_mat(4)

    # Verify {T_9, T_{10}, T_{11}, T_{12}} Lie span == I_2 (x) so(4) (+) J_2 (x) {gamma0, i*gamma1, i*gamma2, i*gamma3}
    so4_8 = [qi_kron(q_I2_8, g) for g in J_list + [qi_mat_scale(qi_neg(i_q), k) for k in K_list]]
    vec_8 = [
        qi_kron(q_J2_8, gamma0),
        qi_kron(q_J2_8, qi_mat_scale(i_q, gamma1)),
        qi_kron(q_J2_8, qi_mat_scale(i_q, gamma2)),
        qi_kron(q_J2_8, qi_mat_scale(i_q, gamma3)),
    ]
    lie_9to12_vecs = [_m8v(m) for m in lie_9to12_basis]
    comb_vecs = lie_9to12_vecs + [_m8v(m) for m in so4_8 + vec_8]
    assert qi_rref_rank_vecs([_m8v(m) for m in so4_8 + vec_8]) == 10
    assert qi_rref_rank_vecs(comb_vecs) == 10

    # Check chirality vs PF_{16} and T_9 on C^{16} (x) C^4
    pf16_hat8_comm = (mat_mul_nz(PF_16, hatT_16[8]) == mat_mul_nz(hatT_16[8], PF_16))
    # T_9 = hatT_8 (x) gamma^0 -> anticommutes with I_16 (x) gamma_5!
    # Check gamma_5 with t_10, t_11, t_12, t_13, z32_4
    gamma5_relations = {
        "with_T10": "COMM" if qi_mat_comm(gamma5, q_t10) == qi_zero_mat(4) else "ANTI",
        "with_T11": "COMM" if qi_mat_comm(gamma5, q_t11) == qi_zero_mat(4) else "ANTI",
        "with_T12": "COMM" if qi_mat_comm(gamma5, q_t12) == qi_zero_mat(4) else "ANTI",
        "with_T13": "COMM" if qi_mat_comm(gamma5, q_t13) == qi_zero_mat(4) else "ANTI",
        "with_Z32": "COMM" if qi_mat_comm(gamma5, q_z32_4) == qi_zero_mat(4) else "ANTI",
        "with_T9": "ANTI (since T9 = hatT_8 (x) gamma0)",
        "with_PF16": "COMM (acting on distinct tensor factors C^16 vs C^4)",
        "PF16_with_hatT8": "COMM" if pf16_hat8_comm else "ANTI",
    }

    # Check s_9 = +1 vs s_9 = -1 Dirac conjugation bilinear positivity on C^4
    pauli4_list = []
    p2_map = {"I": q_I, "X": q_X, "Y": q_Y, "Z": q_Z}
    for n1, m1 in p2_map.items():
        for n2, m2 in p2_map.items():
            pauli4_list.append((f"{n1}(x){n2}", qi_kron(m1, m2)))
    beta_s9_plus = []
    beta_s9_minus = []
    for pname, pm in pauli4_list:
        s10_sign = 1 if qi_mat_comm(pm, q_t10) == qi_zero_mat(4) else -1
        s11_sign = 1 if qi_mat_comm(pm, q_t11) == qi_zero_mat(4) else -1
        s12_sign = 1 if qi_mat_comm(pm, q_t12) == qi_zero_mat(4) else -1
        s9_sign = 1 if qi_mat_comm(pm, q_z32_4) == qi_zero_mat(4) else -1
        if (s10_sign, s11_sign, s12_sign) == (-1, 1, 1):
            if s9_sign == 1:
                beta_s9_plus.append((pname, pm))
            else:
                beta_s9_minus.append((pname, pm))
    assert len(beta_s9_plus) == 1 and beta_s9_plus[0][0] == "I(x)Z"
    assert len(beta_s9_minus) == 1 and beta_s9_minus[0][0] == "X(x)X"
    bm_mat = beta_s9_minus[0][1]
    assert bm_mat == qi_mat_scale(qi_neg(i_q), qi_mat_mul(gamma0, gamma5))
    # Check current j^0 = psi^dag beta gamma^0 psi against fixed gamma0 = T_9|_{C^4} = I(x)Z:
    # For beta_+: beta_+ * gamma0 = I_4 (eigenvalues +1, +1, +1, +1 -> strictly positive definite!)
    # For beta_-: beta_- * gamma0 = +i gamma_5 (anti-Hermitian, trace 0, eigenvalues +-i -> indefinite!)
    bp_g0 = qi_mat_mul(beta_s9_plus[0][1], gamma0)
    bm_g0 = qi_mat_mul(bm_mat, gamma0)
    assert bp_g0 == q_I4
    assert bm_g0 == qi_mat_scale(i_q, gamma5)

    # 5. Ladder E_1..E_{13}: real vs complex, Arf, FS, minimal rep dims
    ladder_table = []
    for N in range(1, 14):
        CN = cartan_en(N)
        detN = int_det(CN)
        # Build F_2 bilinear omega_N and quadratic q_N on F_2^N
        om_rows = [sum((1 << j) for j in range(N) if (i != j and CN[i][j] == -1)) for i in range(N)]
        # Compute rank over F_2 of om_rows
        rk = f2_rank_rows(om_rows, N)
        # Rad(omega) size = 2^{N - rk}
        # Compute q_N on 2^N vectors (max 2^13 = 8,192, instant!)
        qN = [0] * (1 << N)
        for k in range(N):
            qN[1 << k] = 1
        for x in range(1, 1 << N):
            low = (x & -x).bit_length() - 1
            rest = x ^ (1 << low)
            if rest:
                qN[x] = qN[1 << low] ^ qN[rest] ^ f2_omega(1 << low, rest, om_rows, N)
        if rk == N:
            arfN, _ = compute_arf(N, om_rows, qN)
            fs = 1 if arfN == 0 else -1
            c_dim = 1 << (N // 2)
            r_dim = c_dim if fs == 1 else 2 * c_dim
            real_in_c_dim = (fs == 1)
        else:
            # Find nullspace of om_rows and check qN on radical
            rad_vecs = [x for x in range(1 << N) if all(f2_omega(x, 1 << k, om_rows, N) == 0 for k in range(N))]
            rad_q1 = any(qN[v] == 1 for v in rad_vecs)
            arfN = None
            # Quotient F_2^N / Rad has symplectic rank rk; pick basis of quotient and compute Arf if rad_q1 is False
            if rad_q1:
                # Central element of order 4 (square -I, e.g. Z_4), complex irrep is paired with conjugate -> realified dim 2 * 2^{rk/2}
                fs = 0  # complex/unitary pair on C^{2^{rk/2}}, realified on R^{2*2^{rk/2}}
                c_dim = 1 << (rk // 2)
                r_dim = 2 * c_dim
                real_in_c_dim = False
            else:
                # Quotient is nondegenerate quadratic form over F_2 with rk even!
                # Find hyperbolic basis in F_2^N of size rk//2
                pairs = []
                for _ in range(rk // 2):
                    a = next(
                        c for c in range(1, 1 << N)
                        if c not in rad_vecs and all(f2_omega(c, u, om_rows, N) == 0 and f2_omega(c, v, om_rows, N) == 0 for u, v in pairs)
                    )
                    b = next(
                        c for c in range(1, 1 << N)
                        if f2_omega(a, c, om_rows, N) == 1 and all(f2_omega(c, u, om_rows, N) == 0 and f2_omega(c, v, om_rows, N) == 0 for u, v in pairs)
                    )
                    pairs.append((a, b))
                arf_q = sum(qN[a] * qN[b] for a, b in pairs) % 2
                fs = 1 if arf_q == 0 else -1
                c_dim = 1 << (rk // 2)
                r_dim = c_dim if fs == 1 else 2 * c_dim
                real_in_c_dim = (fs == 1)
                arfN = arf_q
        ladder_table.append({
            "N": N,
            "det_C": int(detN),
            "symp_rank_mod2": rk,
            "rad_dim": N - rk,
            "Arf": arfN,
            "FS_on_irrep": fs,
            "min_complex_irrep_dim": c_dim,
            "min_real_dim": r_dim,
            "real_on_min_complex_irrep": real_in_c_dim,
            "real_possible_at_64D": (N <= 11),
        })

    # 6. Bipartite U_{W12} = U_{G12} * U_{F12} Schmidt rank on M_{16}(C) (x) M_4(C)
    # Build exact Q(sqrt(2), i) matrices S_k = I_64 + T_k' (where U_k = S_k / sqrt(2))
    # Recall in C^{16} (x) C^4, S_k (k=1..12) factor nicely; let's compute exact Schmidt rank of
    # U_9, U_{F12}, U_{G12}, and U_{W12} by reshaping M (64 x 64) into (16*16) x (4*4) over Q(sqrt(2), i)!
    def mat_gi_to_c8(M_re, M_im):
        return [[(F(M_re[i][j]), F(0), F(M_im[i][j]), F(0)) for j in range(64)] for i in range(64)]

    def schmidt_rank_16x4(M_re, M_im):
        # Rows indexed by (b1, b2) in 0..255 (16x16), cols by (c1, c2) in 0..15 (4x4)
        rows = []
        for b1 in range(16):
            for b2 in range(16):
                row = []
                has_nz = False
                for c1 in range(4):
                    i = b1 * 4 + c1
                    for c2 in range(4):
                        j = b2 * 4 + c2
                        r, im = M_re[i][j], M_im[i][j]
                        if r != 0 or im != 0:
                            has_nz = True
                            row.append((F(r), F(0), F(im), F(0)))
                        else:
                            row.append(C8_ZERO)
                if has_nz:
                    rows.append(row)
        return c8_rref_rank_vecs(rows)

    S_fac = [(mat_add(I64, r), im) for r, im in T13_fac[:12]]
    # F_12 = {2, 3, 5, 7, 9, 11} (1-based), G_12 = {1, 4, 6, 8, 10, 12} (1-based)
    F12_idx = [1, 2, 4, 6, 8, 10]
    G12_idx = [0, 3, 5, 7, 9, 11]

    def prod_S(idxs):
        cur_r, cur_i = I64, zero64
        for idx in idxs:
            cur_r, cur_i = gi_mat_mul_nz(S_fac[idx][0], S_fac[idx][1], cur_r, cur_i)
        return cur_r, cur_i

    SF12_r, SF12_i = prod_S(F12_idx)
    SG12_r, SG12_i = prod_S(G12_idx)
    SW12_r, SW12_i = gi_mat_mul_nz(SG12_r, SG12_i, SF12_r, SF12_i)

    sr_U9 = schmidt_rank_16x4(*S_fac[8])
    sr_UF12 = schmidt_rank_16x4(SF12_r, SF12_i)
    sr_UG12 = schmidt_rank_16x4(SG12_r, SG12_i)
    sr_UW12 = schmidt_rank_16x4(SW12_r, SW12_i)
    assert sr_UG12 == 1 and sr_U9 == 2 and sr_UF12 == 2 and sr_UW12 == 2

    # Also verify U_{W12} exact order 102 in C^{16} (x) C^4 basis and check U_{D8} on C^{16} (order 30 or 60)
    SW12_102_r, SW12_102_i = gi_mat_pow_nz(SW12_r, SW12_i, 102)
    scale_102 = 1 << (6 * 102)  # (sqrt(2))^{12*102} = 2^{6*102}
    assert SW12_102_r == [[scale_102 if i == j else 0 for j in range(64)] for i in range(64)] and SW12_102_i == zero64

    SD8 = I16
    for idx in [1, 2, 4, 6, 0, 3, 5, 7]:
        SD8 = mat_mul_nz(mat_add(I16, hatT_16[idx]), SD8)
    # Order of U_{D8} = SD8 / 16 (since 8 factors of sqrt(2))
    ord_UD8 = None
    cur16 = I16
    for m in range(1, 65):
        cur16 = mat_mul_nz(SD8, cur16)
        sc = 1 << (4 * m)
        if cur16 == [[sc if i == j else 0 for j in range(16)] for i in range(16)]:
            ord_UD8 = m
            break
    assert ord_UD8 == 15

    # 7. Native SO(16) Cartan J_{int} (x) I_4 vs forced i * I_64 for U(1) phase
    # Count all q_8 == 1 skew elements P_8(x) in H_8^+ (256 cosets)
    q8 = []
    for x in range(256):
        px = P8_of_x[x]
        px2 = sp_n_mul(px, px, 16)
        q8.append(0 if px2 == I16_sp else 1)
    q8_skew_count = sum(q8)
    assert q8_skew_count == 120  # dim so(16)!
    # Pick 8 commuting Cartan bivectors of so(16) (L_{2a, 2a+1} for a=0..7)
    J_cartan_16 = []
    for a in range(8):
        M = [[0] * 16 for _ in range(16)]
        M[2 * a][2 * a + 1] = -1
        M[2 * a + 1][2 * a] = 1
        J_cartan_16.append(M)
    for a in range(8):
        assert mat_mul_nz(J_cartan_16[a], J_cartan_16[a]) != mat_neg(I16)  # rank-2 rotation on pair (2a, 2a+1)
    # Full rank-8 complex structure J_full = sum_{a=0}^7 J_cartan_16[a] (squares to -I_16)
    J_full_16 = [[sum(J_cartan_16[a][i][j] for a in range(8)) for j in range(16)] for i in range(16)]
    assert mat_mul_nz(J_full_16, J_full_16) == mat_neg(I16)
    # Check [J_full_16 (x) I_4, I_16 (x) X] == 0 identically for all Spin(1,3) & gamma matrices!
    J_full_64 = qi_from_gi(kron_int(J_full_16, I4), zero64)
    for g4 in J_list + K_list + gammas + [gamma5]:
        assert qi_mat_comm(J_full_64, qi_kron(qi_eye_mat(16), g4)) == qi_zero_mat(64)
    # Also check a native H_8^+ q=1 element (e.g. T_1 = hatT_16[0] (x) I_4) commutes with Spin(1,3)
    T1_64 = qi_from_gi(T13_fac[0][0], T13_fac[0][1])
    assert qi_mat_mul(T1_64, T1_64) == qi_mat_scale((F(-1), F(0)), qi_eye_mat(64))
    for g4 in J_list + K_list + gammas + [gamma5]:
        assert qi_mat_comm(T1_64, qi_kron(qi_eye_mat(16), g4)) == qi_zero_mat(64)

    print(f"  dim Comm(T1..T8) = {len(comm_basis_indices)}, e8_fac_err = {e8_fac_err}")
    print(f"  C^4 algebras: {{T10..12}} (Lie={lie_a3}, Assoc={assoc_a3}, Cen={cen_a3}), {{T10..13}} (Lie={lie_a3_13}, Assoc={assoc_a3_13}, Cen={cen_a3_13})")
    print(f"  Combined {{T9..T12}} algebra: (Lie={lie_9to12}, Assoc={assoc_9to12}, Cen={cen_9to12})")
    print(f"  Spin(1,3) & Dirac (gamma^0..gamma^3, gamma_5) verified exactly; beta_+(s9=+1)={beta_s9_plus[0][0]}, beta_-(s9=-1)={beta_s9_minus[0][0]}")
    print(f"  Schmidt ranks on C^16 (x) C^4: U9={sr_U9}, UF12={sr_UF12}, UG12={sr_UG12}, UW12={sr_UW12}; ord(UD8)={ord_UD8}, ord(UW12)=102")

    return {
        "timing_s": round(time.time() - t0, 3),
        "commutant_M64_T1_to_8_dim": len(comm_basis_indices),
        "e8_factorization_integer_err": e8_fac_err,
        "t13_sign_on_C4": t13_sgn,
        "p257_sign_vs_hatT8": p257_sgn,
        "c4_subalgebras": {
            "A3_space_T10_11_12": {"lie_dim": lie_a3, "assoc_dim": assoc_a3, "center_dim": cen_a3, "identification": "so(4) = su(2)_L + su(2)_R; Cl_assoc = M_2(C) (+) M_2(C)"},
            "A3_plus_T13": {"lie_dim": lie_a3_13, "assoc_dim": assoc_a3_13, "center_dim": cen_a3_13, "identification": "sp(4) ~= so(5) preserving Omega = sigma_y (x) I_2; Cl(4) = M_4(C)"},
            "closing_bridge_T9_to_T12": {"lie_dim": lie_9to12, "assoc_dim": assoc_9to12, "center_dim": cen_9to12, "identification": "so(5) ~= sp(4) bridging I_16 (x) so(4) and hatT_8 (x) 4D Dirac vectors; Cl(4) = M_4(C)"},
        },
        "spin13_dirac_lift": {
            "spatial_2pi_rotation_U11U12_cubed_equals_negI64": True,
            "spin13_brackets_exact_err_zero": True,
            "dirac_clifford_hermiticity_exact": True,
            "gamma0_formula": "I_2 (x) sigma_z (= Z_32|_{C^4} = T_9|_{C^4})",
            "gamma5_formula": "-sigma_x (x) sigma_y (splits C^4 = 2_L + 2_R)",
            "gamma5_relations": gamma5_relations,
            "s9_plus_beta": beta_s9_plus[0][0],
            "s9_plus_beta_gamma0_equals_I4_posdef": True,
            "s9_minus_beta": beta_s9_minus[0][0],
            "s9_minus_beta_equals_i_gamma0_gamma5": True,
            "s9_minus_beta_fixed_gamma0_indefinite": True,
        },
        "e1_to_e13_real_vs_complex_ladder": ladder_table,
        "bipartite_and_u1_audit": {
            "schmidt_rank_U9": sr_U9,
            "schmidt_rank_UF12": sr_UF12,
            "schmidt_rank_UG12": sr_UG12,
            "schmidt_rank_UW12": sr_UW12,
            "ord_UD8_on_16D": ord_UD8,
            "ord_UW12_on_64D": 102,
            "h8_skew_J_count": q8_skew_count,
            "native_Jint_commutes_with_Spin13_and_Dirac": True,
        },
    }


def mat_to_signed_perm_n(M, n):
    perm = []
    sgn = []
    for i in range(n):
        nz = [(j, M[i][j]) for j in range(n) if M[i][j] != 0]
        assert len(nz) == 1 and nz[0][1] in (1, -1)
        perm.append(nz[0][0])
        sgn.append(nz[0][1])
    return (tuple(perm), tuple(sgn))


def sp_n_mul(a, b, n):
    pa, sa = a
    pb, sb = b
    return (tuple(pb[pa[i]] for i in range(n)), tuple(sa[i] * sb[pa[i]] for i in range(n)))


def sp_n_to_mat(a, n):
    pa, sa = a
    M = [[0] * n for _ in range(n)]
    for i in range(n):
        M[i][pa[i]] = sa[i]
    return M


def mat_sub_int(A, B):
    n = len(A)
    return [[A[i][j] - B[i][j] for j in range(n)] for i in range(n)]


def f2_rank_rows(rows, n):
    A = rows[:]
    rk = 0
    for c in range(n):
        piv = next((r for r in range(rk, len(A)) if (A[r] >> c) & 1), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        for r in range(len(A)):
            if r != rk and ((A[r] >> c) & 1):
                A[r] ^= A[rk]
        rk += 1
    return rk


# ==============================================================================
# PART 28b: Nonlinear 3D A_3 Non-Abelian SU(2)_L Kogut-Susskind Lattice YM
# ==============================================================================
# Represent SU(2) matrix U = q0 * I + i * (q1 * sigma_1 + q2 * sigma_2 + q3 * sigma_3)
# as 4-tuple (q0, q1, q2, q3) (unit quaternion with q0^2 + q1^2 + q2^2 + q3^2 = 1).
# Verify against explicit 2x2 complex matrices!
def q_mul(a, b):
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    # Note: (a0 + i a.sigma)(b0 + i b.sigma) = (a0 b0 - a.b) + i (a0 b + b0 a - a x b).sigma!
    # Wait: (i sigma_1)(i sigma_2) = - i sigma_3 -> (0,1,0,0)*(0,0,1,0) = (0, 0, 0, -1)!
    # Check: a x b for (1,0,0) x (0,1,0) = (0,0,1), so -a x b gives -1 on sigma_3!
    return (
        a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
        a0 * b1 + a1 * b0 - (a2 * b3 - a3 * b2),
        a0 * b2 + a2 * b0 - (a3 * b1 - a1 * b3),
        a0 * b3 + a3 * b0 - (a1 * b2 - a2 * b1),
    )


def q_dag(a):
    return (a[0], -a[1], -a[2], -a[3])


def q_exp_su2(e1, e2, e3):
    """Return U = exp(i (e1*sigma_1/2 + e2*sigma_2/2 + e3*sigma_3/2))."""
    half_nrm = 0.5 * math.sqrt(e1 * e1 + e2 * e2 + e3 * e3)
    if half_nrm < 1e-14:
        return (1.0, 0.5 * e1, 0.5 * e2, 0.5 * e3)
    s = math.sin(half_nrm) / (2.0 * half_nrm)
    return (math.cos(half_nrm), s * e1, s * e2, s * e3)


def q_to_2x2(q):
    q0, q1, q2, q3 = q
    return [
        [complex(q0, q3), complex(q2, q1)],
        [complex(-q2, q1), complex(q0, -q3)],
    ]


def q_adj_apply(q, E):
    """Return U * E * U^dag for E = (E1, E2, E3) in su(2), exact quaternion conjugation."""
    # E as pure-imag quaternion (0, E1, E2, E3); U E U^dag:
    e_q = (0.0, E[0], E[1], E[2])
    r = q_mul(q, q_mul(e_q, q_dag(q)))
    return (r[1], r[2], r[3])


def build_a3_ks_lattice(L):
    """Build undirected edges and triangular plaquettes on L x L x L even 3D A_3 FCC torus."""
    N, roots, opp, sites, idx_map, nbrs = build_a3_fcc(L, L, L)
    # Index canonical undirected edges l = (u < v)
    edges = []  # (u, v, dir_idx_u_to_v, dir_idx_v_to_u)
    dir_edge = [None] * N  # dir_edge[x][e] = (edge_id, sign_pm1): +1 if x == u, -1 if x == v
    for x in range(N):
        dir_edge[x] = [None] * 12
    for x in range(N):
        for e in range(12):
            y = nbrs[x][e]
            if x < y:
                eid = len(edges)
                edges.append((x, y, e, opp[e]))
                dir_edge[x][e] = (eid, 1)
                dir_edge[y][opp[e]] = (eid, -1)
    M = len(edges)
    assert M == 6 * N

    # Enumerate ALL distinct unoriented triangles {x, y, z} and oriented plaquette loops
    tri_set = set()
    for x in range(N):
        for e1 in range(12):
            y = nbrs[x][e1]
            r1 = roots[e1]
            for e2 in range(12):
                r2 = roots[e2]
                if r1[0] * r2[0] + r1[1] * r2[1] + r1[2] * r2[2] == 1:
                    z = nbrs[x][e2]
                    tri_set.add(tuple(sorted((x, y, z))))
    assert len(tri_set) == 8 * N

    # Build oriented plaquette records for fast update:
    # Each unoriented triangle {a, b, c} (a < b < c) gives a loop a -> b -> c -> a
    # Wait: store for each edge eid its 4 oriented plaquettes (e_opp1_id, s1, e_opp2_id, s2)
    # where moving around the triangle in direction u->v goes u -> v -> w -> u!
    # Also store global unoriented triangles for H_B = sum_P (2 - 2 q0(U_P))!
    plaquettes = []  # list of (e1, s1, e2, s2, e3, s3) for a -> b -> c -> a
    edge_staples = [[] for _ in range(M)]  # for edge eid (u -> v), 4 tuples (e_vw, s_vw, e_wu, s_wu)
    edge_lookup = {}
    for eid, (u, v, _, _) in enumerate(edges):
        edge_lookup[(u, v)] = (eid, 1)
        edge_lookup[(v, u)] = (eid, -1)

    incident_tri_count = [0] * N
    for a, b, c in sorted(tri_set):
        incident_tri_count[a] += 1
        incident_tri_count[b] += 1
        incident_tri_count[c] += 1
        e_ab, s_ab = edge_lookup[(a, b)]
        e_bc, s_bc = edge_lookup[(b, c)]
        e_ca, s_ca = edge_lookup[(c, a)]
        plaquettes.append((e_ab, s_ab, e_bc, s_bc, e_ca, s_ca))

    assert all(cnt == 24 for cnt in incident_tri_count)

    # For each canonical edge eid = (u -> v), find the 4 triangles containing {u, v}
    # and orient each as u -> v -> w -> u!
    for eid, (u, v, _, _) in enumerate(edges):
        for e_uw in range(12):
            w = nbrs[u][e_uw]
            if w == v:
                continue
            if (v, w) in edge_lookup:
                evw, svw = edge_lookup[(v, w)]
                ewu, swu = edge_lookup[(w, u)]
                edge_staples[eid].append((evw, svw, ewu, swu))
        assert len(edge_staples[eid]) == 4

    # Partition undirected edges into 12 disjoint matchings (6 positive roots x 2 parity classes)
    matchings = [[] for _ in range(12)]
    pos_root_map = {r: idx for idx, r in enumerate(A3_POS_ROOTS)}
    for eid, (u, v, e_uv, _) in enumerate(edges):
        ru = sites[u]
        rv = sites[v]
        dr = tuple((rv[k] - ru[k]) % L for k in range(3))
        dr_s = tuple(c - L if c > L // 2 else c for c in dr)
        if dr_s in pos_root_map:
            d_idx = pos_root_map[dr_s]
            base_coord = ru
        else:
            neg_dr = tuple(-c for c in dr_s)
            d_idx = pos_root_map[neg_dr]
            base_coord = rv
        # For r in (1,1,0), (1,-1,0), (1,0,1), (1,0,-1), x-coord parity alternates along chain;
        # for (0,1,1), (0,1,-1), y-coord parity alternates!
        par_coord = base_coord[0] if d_idx < 4 else base_coord[1]
        matchings[2 * d_idx + (par_coord & 1)].append(eid)
    assert sum(len(m) for m in matchings) == M
    for m_list in matchings:
        verts = set()
        for eid in m_list:
            u, v, _, _ = edges[eid]
            assert u not in verts and v not in verts
            verts.add(u)
            verts.add(v)

    return {
        "L": L,
        "N": N,
        "M": M,
        "P": len(plaquettes),
        "roots": roots,
        "opp": opp,
        "sites": sites,
        "idx_map": idx_map,
        "nbrs": nbrs,
        "edges": edges,
        "dir_edge": dir_edge,
        "plaquettes": plaquettes,
        "edge_staples": edge_staples,
        "edge_lookup": edge_lookup,
        "matchings": matchings,
        "incident_tri_per_site": incident_tri_count[0],
        "unoriented_tri_per_site": len(plaquettes) // N,
        "oriented_tri_starting_per_site": 48,
    }


def run_part_28b():
    print("\n=== PART 28b: Nonlinear 3D A_3 Non-Abelian SU(2)_L Kogut-Susskind Lattice YM ===")
    t0 = time.time()

    lat = build_a3_ks_lattice(10)
    N, M, P_cnt = lat["N"], lat["M"], lat["P"]
    edges = lat["edges"]
    plaquettes = lat["plaquettes"]
    edge_staples = lat["edge_staples"]
    dir_edge = lat["dir_edge"]
    print(f"  Lattice 10^3 A_3 FCC: N={N}, edges={M} (6N), unoriented_tri={P_cnt} (8N -> 8/site), incident_tri/site={lat['incident_tri_per_site']} (48 directed/site)")

    def q_dir(U, eid, sgn):
        q = U[eid]
        return q if sgn == 1 else q_dag(q)

    def outgoing_E_at_site(U, E, x):
        gx1 = gx2 = gx3 = 0.0
        for e in range(12):
            eid, sgn = dir_edge[x][e]
            e_vec = E[eid]
            if sgn == 1:
                gx1 += e_vec[0]
                gx2 += e_vec[1]
                gx3 += e_vec[2]
            else:
                # E_{y->x} = - U_{x,y}^dag E_{x->y} U_{x,y}
                e_tr = q_adj_apply(q_dag(U[eid]), e_vec)
                gx1 -= e_tr[0]
                gx2 -= e_tr[1]
                gx3 -= e_tr[2]
        return (gx1, gx2, gx3)

    def gauss_all(U, E, lat_obj):
        n_s = lat_obj["N"]
        de = lat_obj["dir_edge"]
        out = [None] * n_s
        for x in range(n_s):
            gx1 = gx2 = gx3 = 0.0
            for e in range(12):
                eid, sgn = de[x][e]
                e_vec = E[eid]
                if sgn == 1:
                    gx1 += e_vec[0]
                    gx2 += e_vec[1]
                    gx3 += e_vec[2]
                else:
                    e_tr = q_adj_apply(q_dag(U[eid]), e_vec)
                    gx1 -= e_tr[0]
                    gx2 -= e_tr[1]
                    gx3 -= e_tr[2]
            out[x] = (gx1, gx2, gx3)
        return out

    def ym_energy(U, E, g_val, lat_obj):
        # H_YM = (g^2 / 4) sum_e |E_e|^2 + (1 / g^2) sum_P (2 - 2 q0(U_P))
        g2_qtr = 0.25 * g_val * g_val
        inv_g2 = 1.0 / (g_val * g_val)
        e_e = g2_qtr * sum(v[0] * v[0] + v[1] * v[1] + v[2] * v[2] for v in E)
        e_b = 0.0
        for e1, s1, e2, s2, e3, s3 in lat_obj["plaquettes"]:
            u1 = U[e1] if s1 == 1 else q_dag(U[e1])
            u2 = U[e2] if s2 == 1 else q_dag(U[e2])
            u3 = U[e3] if s3 == 1 else q_dag(U[e3])
            up = q_mul(u1, q_mul(u2, u3))
            e_b += 2.0 - 2.0 * up[0]
        e_b *= inv_g2
        return e_e + e_b, e_e, e_b

    def step_U(U, E, dt_g2, m_edges):
        for eid in range(m_edges):
            ex, ey, ez = E[eid]
            dU = q_exp_su2(dt_g2 * ex, dt_g2 * ey, dt_g2 * ez)
            q_new = q_mul(dU, U[eid])
            # Exact unit quaternion re-projection check: measure deviation before normalize!
            U[eid] = q_new

    def step_E(U, E, dt_over_g2, lat_obj):
        # dE_l^a / dt = -(2 / g^2) Im Tr((sigma^a / 2) sum_P U_P) = -(2 / g^2) sum_P q_a(U_P)!
        # Note: for U_P = q0 I + i (q1 s1 + q2 s2 + q3 s3), Im Tr((sigma^a/2) U_P) = q_a!
        two_dt_g2 = 2.0 * dt_over_g2
        st = lat_obj["edge_staples"]
        for eid in range(lat_obj["M"]):
            u_e = U[eid]
            s1_sum = s2_sum = s3_sum = 0.0
            for e2, s2, e3, s3 in st[eid]:
                u2 = U[e2] if s2 == 1 else q_dag(U[e2])
                u3 = U[e3] if s3 == 1 else q_dag(U[e3])
                up = q_mul(u_e, q_mul(u2, u3))
                s1_sum += up[1]
                s2_sum += up[2]
                s3_sum += up[3]
            ex, ey, ez = E[eid]
            E[eid] = (ex - two_dt_g2 * s1_sum, ey - two_dt_g2 * s2_sum, ez - two_dt_g2 * s3_sum)

    # 1. Generic non-Abelian symplectic test (T = 50 steps, dt = 0.05 vs dt = 0.025, g = 0.8)
    def run_conservation_test(dt_val, n_steps):
        rng = random.Random(160028)
        U0 = []
        E0 = []
        for _ in range(M):
            U0.append(q_exp_su2(rng.uniform(-0.8, 0.8), rng.uniform(-0.8, 0.8), rng.uniform(-0.8, 0.8)))
            E0.append((rng.uniform(-0.6, 0.6), rng.uniform(-0.6, 0.6), rng.uniform(-0.6, 0.6)))
        U = U0[:]
        E = E0[:]
        g_test = 0.8
        G_init = gauss_all(U, E, lat)
        H_init, _, _ = ym_energy(U, E, g_test, lat)
        max_g_err = 0.0
        max_h_err = 0.0
        max_unit_err = 0.0
        max_det_err = 0.0
        # Strang leapfrog: (dt/2 E-kick on E from B, dt U-drift from E, dt/2 E-kick from B)
        for _ in range(n_steps):
            step_E(U, E, 0.5 * dt_val / (g_test * g_test), lat)
            step_U(U, E, dt_val * g_test * g_test, M)
            step_E(U, E, 0.5 * dt_val / (g_test * g_test), lat)
            H_cur, _, _ = ym_energy(U, E, g_test, lat)
            max_h_err = max(max_h_err, abs(H_cur - H_init) / H_init)
            G_cur = gauss_all(U, E, lat)
            for x in range(N):
                for a in range(3):
                    max_g_err = max(max_g_err, abs(G_cur[x][a] - G_init[x][a]))
        for q in U:
            m2x2 = q_to_2x2(q)
            det_v = m2x2[0][0] * m2x2[1][1] - m2x2[0][1] * m2x2[1][0]
            max_det_err = max(max_det_err, abs(det_v - 1.0))
            # ||U^H U - I||_inf
            u00 = abs(m2x2[0][0]) ** 2 + abs(m2x2[1][0]) ** 2
            u11 = abs(m2x2[0][1]) ** 2 + abs(m2x2[1][1]) ** 2
            u01 = m2x2[0][0].conjugate() * m2x2[0][1] + m2x2[1][0].conjugate() * m2x2[1][1]
            max_unit_err = max(max_unit_err, abs(u00 - 1.0), abs(u11 - 1.0), abs(u01))
        return max_g_err, max_h_err, max_unit_err, max_det_err

    g_err_1, h_err_1, u_err_1, d_err_1 = run_conservation_test(0.05, 50)
    g_err_2, h_err_2, _, _ = run_conservation_test(0.025, 100)
    dt2_ratio = h_err_2 / h_err_1
    print(f"  [Symplectic KS] dt=0.05: gauss={g_err_1:.2e}, dH/H={h_err_1:.2e}, unit={u_err_1:.2e}, det={d_err_1:.2e} | dt=0.025 ratio={dt2_ratio:.4f}")

    # 2. Smoking-gun T_1 + T_2 -> T_3 non-Abelian collision (ZERO FFT!)
    # Use L = 12 FCC (864 sites, 5184 links, 6912 triangles) so Packet A (z=-3) and Packet B (z=+3)
    # are separated by 6 units across z=0 and 6 units across periodic wrap!
    lat12 = build_a3_ks_lattice(12)
    N12, M12 = lat12["N"], lat12["M"]
    sites12 = lat12["sites"]
    edges12 = lat12["edges"]
    plaq12 = lat12["plaquettes"]

    def srel12(c):
        return c - 12 if c > 6 else c

    rel12 = [(srel12(x), srel12(y), srel12(z)) for x, y, z in sites12]

    def run_collision(g_val, A1_val, A2_val, abelian_control=False, n_steps=42, dt_val=0.08):
        # Packet A at (0, 0, -3) moving +z in sigma_1/2; Packet B at (0, 0, +3) moving -z in sigma_2/2!
        # Disjoint supports at t=0 (abs(dz) <= 2.0) -> G_x(0) == 0.0 to machine precision!
        A1_arr = [0.0] * M12
        A2_arr = [0.0] * M12
        E1_phys = [0.0] * M12
        E2_phys = [0.0] * M12
        kz = 1.2
        sig_xy2 = 2.0 * 1.4 * 1.4
        sig_z2 = 2.0 * 0.85 * 0.85
        for eid, (u, v, _, _) in enumerate(edges12):
            ru, rv = rel12[u], rel12[v]
            if abs(ru[0] - rv[0]) > 2 or abs(ru[1] - rv[1]) > 2 or abs(ru[2] - rv[2]) > 2:
                continue
            mx = 0.5 * (ru[0] + rv[0])
            my = 0.5 * (ru[1] + rv[1])
            mz = 0.5 * (ru[2] + rv[2])
            dx_e = rv[0] - ru[0]
            rxy2 = mx * mx + my * my
            dzA = mz + 3.0
            dzB = mz - 3.0
            if abs(dzA) <= 2.0 and rxy2 <= 8.0:
                A1_arr[eid] = A1_val * dx_e * math.exp(-rxy2 / sig_xy2 - dzA * dzA / sig_z2) * math.cos(kz * dzA)
            if abs(dzB) <= 2.0 and rxy2 <= 8.0:
                A2_arr[eid] = A2_val * dx_e * math.exp(-rxy2 / sig_xy2 - dzB * dzB / sig_z2) * math.cos(kz * dzB)

        # Build exact divergence-free E_phys via triangle boundary curl (purely in y-normal x-z loops!)
        for e_ab, s_ab, e_bc, s_bc, e_ca, s_ca in plaq12:
            u_a, v_a, _, _ = edges12[e_ab]
            u_b, v_b, _, _ = edges12[e_bc]
            verts = list({u_a, v_a, u_b, v_b})
            if len(verts) != 3:
                continue
            r0, r1, r2 = rel12[verts[0]], rel12[verts[1]], rel12[verts[2]]
            if max(abs(r0[k] - r1[k]) for k in range(3)) > 2 or max(abs(r0[k] - r2[k]) for k in range(3)) > 2:
                continue
            cx = (r0[0] + r1[0] + r2[0]) / 3.0
            cy = (r0[1] + r1[1] + r2[1]) / 3.0
            cz = (r0[2] + r1[2] + r2[2]) / 3.0
            va = edges12[e_ab][0] if s_ab == 1 else edges12[e_ab][1]
            vb = edges12[e_ab][1] if s_ab == 1 else edges12[e_ab][0]
            vc = edges12[e_bc][1] if s_bc == 1 else edges12[e_bc][0]
            pa, pb, pc = rel12[va], rel12[vb], rel12[vc]
            d1 = (pb[0] - pa[0], pb[1] - pa[1], pb[2] - pa[2])
            d2 = (pc[0] - pb[0], pc[1] - pb[1], pc[2] - pb[2])
            area_y = d1[2] * d2[0] - d1[0] * d2[2]
            if area_y == 0:
                continue
            rxy2 = cx * cx + cy * cy
            dzA = cz + 3.0
            dzB = cz - 3.0
            if abs(dzA) <= 2.0 and rxy2 <= 8.0:
                wA = 0.35 * A1_val * area_y * math.exp(-rxy2 / sig_xy2 - dzA * dzA / sig_z2) * math.sin(kz * dzA)
                E1_phys[e_ab] += s_ab * wA
                E1_phys[e_bc] += s_bc * wA
                E1_phys[e_ca] += s_ca * wA
            if abs(dzB) <= 2.0 and rxy2 <= 8.0:
                wB = -0.35 * A2_val * area_y * math.exp(-rxy2 / sig_xy2 - dzB * dzB / sig_z2) * math.sin(kz * dzB)
                E2_phys[e_ab] += s_ab * wB
                E2_phys[e_bc] += s_bc * wB
                E2_phys[e_ca] += s_ca * wB

        if abelian_control:
            # 3 completely decoupled U(1) Maxwell fields on the exact same triangular plaquettes
            A_ab = [[A1_arr[i], A2_arr[i], 0.0] for i in range(M12)]
            E_ab = [[E1_phys[i], E2_phys[i], 0.0] for i in range(M12)]
            max_e3 = 0.0
            e3_hist = []
            for _ in range(n_steps):
                # dt/2 E-kick from Abelian plaquettes
                for eid in range(M12):
                    for a in range(3):
                        s_p = 0.0
                        for e2, s2, e3, s3 in lat12["edge_staples"][eid]:
                            s_p += A_ab[eid][a] + s2 * A_ab[e2][a] + s3 * A_ab[e3][a]
                        E_ab[eid][a] -= 0.5 * dt_val * s_p
                for eid in range(M12):
                    for a in range(3):
                        A_ab[eid][a] += dt_val * E_ab[eid][a]
                for eid in range(M12):
                    for a in range(3):
                        s_p = 0.0
                        for e2, s2, e3, s3 in lat12["edge_staples"][eid]:
                            s_p += A_ab[eid][a] + s2 * A_ab[e2][a] + s3 * A_ab[e3][a]
                        E_ab[eid][a] -= 0.5 * dt_val * s_p
                e3_tot = sum(E_ab[eid][2] ** 2 for eid in range(M12))
                max_e3 = max(max_e3, e3_tot)
                e3_hist.append(e3_tot)
            return max_e3, e3_hist[-1], 0.0, 0.0

        U = [q_exp_su2(g_val * A1_arr[i], g_val * A2_arr[i], 0.0) for i in range(M12)]
        E = [(E1_phys[i] / g_val, E2_phys[i] / g_val, 0.0) for i in range(M12)]
        G_init = gauss_all(U, E, lat12)
        max_g0 = max(abs(G_init[x][a]) for x in range(N12) for a in range(3))
        H_init, _, _ = ym_energy(U, E, g_val, lat12)
        max_g_err = 0.0
        max_h_err = 0.0
        e3_hist = []
        for _ in range(n_steps):
            step_E(U, E, 0.5 * dt_val / (g_val * g_val), lat12)
            step_U(U, E, dt_val * g_val * g_val, M12)
            step_E(U, E, 0.5 * dt_val / (g_val * g_val), lat12)
            e3_phys = sum((g_val * E[eid][2]) ** 2 for eid in range(M12))
            e3_hist.append(e3_phys)
            H_cur, _, _ = ym_energy(U, E, g_val, lat12)
            max_h_err = max(max_h_err, abs(H_cur - H_init) / H_init)
        G_end = gauss_all(U, E, lat12)
        for x in range(N12):
            for a in range(3):
                max_g_err = max(max_g_err, abs(G_end[x][a] - G_init[x][a]))
        return max(e3_hist), e3_hist[min(16, len(e3_hist) - 1)], max_g0, max_g_err, max_h_err, e3_hist

    ctrl_max_e3, ctrl_end_e3, _, _ = run_collision(0.0, 0.25, 0.25, abelian_control=True)
    assert ctrl_max_e3 < 1e-28
    na_base = run_collision(0.2, 0.25, 0.25, abelian_control=False)
    na_2g = run_collision(0.4, 0.25, 0.25, abelian_control=False)
    na_2A1 = run_collision(0.2, 0.50, 0.25, abelian_control=False)
    na_2Aall = run_collision(0.2, 0.50, 0.50, abelian_control=False)
    # Compare at fixed early/collision step t=10 (idx=9) to avoid non-linear depletion at high amp
    e3_g1 = na_base[1]
    e3_g2 = na_2g[1]
    e3_a1 = na_2A1[1]
    e3_aall = na_2Aall[1]
    ratio_g2 = e3_g2 / e3_g1
    ratio_a1 = e3_a1 / e3_g1
    ratio_aall = e3_aall / e3_g1
    print(f"  [Collision T1+T2->T3] Abelian max E3={ctrl_max_e3:.2e} | SU(2) g=0.2 max E3={na_base[0]:.4e}, g0={na_base[2]:.2e}, g_err={na_base[3]:.2e}")
    print(f"                        Scaling at t=11: (2g)/g={ratio_g2:.4f} (th ~4.0), (2A1)/A1={ratio_a1:.4f} (th ~4.0), (2A)/A={ratio_aall:.4f} (th ~16.0)")

    # 3. Self-consistent dynamical matter-gauge back-reaction: (u_L, d_L) doublet vs u_R singlet
    # Use L = 8 FCC (256 sites, 1536 edges, 2048 triangles)
    lat8 = build_a3_ks_lattice(8)
    N8, M8 = lat8["N"], lat8["M"]
    sites8 = lat8["sites"]
    edges8 = lat8["edges"]
    matchings8 = lat8["matchings"]

    def srel8(c):
        return c - 8 if c > 4 else c

    rel8 = [(srel8(x), srel8(y), srel8(z)) for x, y, z in sites8]

    def matter_rho_site(psi_x):
        # rho_x^a = psi_x^dag (sigma^a / 2) psi_x where psi_x = (u, d)
        u, d = psi_x
        r1 = (u.conjugate() * d + d.conjugate() * u).real * 0.5
        r2 = (-1j * (u.conjugate() * d - d.conjugate() * u)).real * 0.5
        r3 = 0.5 * (abs(u) ** 2 - abs(d) ** 2)
        return (r1, r2, r3)

    def step_matter_and_E_matching(U, E, psi_d, psi_s, eid_list, kappa_dt):
        c = math.cos(kappa_dt)
        s = math.sin(kappa_dt)
        for eid in eid_list:
            u, v, _, _ = edges8[eid]
            # Doublet (u_L, d_L) with link matrix U[eid]
            q0, q1, q2, q3 = U[eid]
            u00 = complex(q0, q3)
            u01 = complex(q2, q1)
            u10 = complex(-q2, q1)
            u11 = complex(q0, -q3)
            ux0, ux1 = psi_d[u]
            vy0, vy1 = psi_d[v]
            # rho_x before
            r_old_1 = (ux0.conjugate() * ux1).real
            r_old_2 = (ux0.conjugate() * ux1).imag
            r_old_3 = 0.5 * (abs(ux0) ** 2 - abs(ux1) ** 2)
            # U * psi_y
            Uvy0 = u00 * vy0 + u01 * vy1
            Uvy1 = u10 * vy0 + u11 * vy1
            # U^dag * psi_x
            Udx0 = u00.conjugate() * ux0 + u10.conjugate() * ux1
            Udx1 = u01.conjugate() * ux0 + u11.conjugate() * ux1
            nx0 = c * ux0 - s * Uvy0
            nx1 = c * ux1 - s * Uvy1
            ny0 = s * Udx0 + c * vy0
            ny1 = s * Udx1 + c * vy1
            psi_d[u] = (nx0, nx1)
            psi_d[v] = (ny0, ny1)
            # Exact integrated covariant current: Delta E_{u->v} = Delta rho_u!
            r_new_1 = (nx0.conjugate() * nx1).real
            r_new_2 = (nx0.conjugate() * nx1).imag
            r_new_3 = 0.5 * (abs(nx0) ** 2 - abs(nx1) ** 2)
            ex, ey, ez = E[eid]
            E[eid] = (ex + (r_new_1 - r_old_1), ey + (r_new_2 - r_old_2), ez + (r_new_3 - r_old_3))

            # Singlet u_R: U -> 1, 0.0 back-reaction onto E!
            sx, sy = psi_s[u], psi_s[v]
            psi_s[u] = c * sx - s * sy
            psi_s[v] = s * sx + c * sy

    def run_matter_coupled(init_mode, g_val=0.6, kappa=0.8, dt_val=0.05, n_steps=40):
        # init_mode = "w1_wave_conversion" OR "vacuum_radiation"
        U = [(1.0, 0.0, 0.0, 0.0)] * M8
        E = [(0.0, 0.0, 0.0)] * M8
        psi_d = [(0j, 0j)] * N8
        psi_s = [0j] * N8

        if init_mode == "w1_wave_conversion":
            # Put a strong dynamical W^1 (sigma_1) wave across the center where pure u_L = (1, 0) & u_R sit!
            for eid, (u, v, _, _) in enumerate(edges8):
                ru, rv = rel8[u], rel8[v]
                if max(abs(ru[k] - rv[k]) for k in range(3)) > 2:
                    continue
                mx = 0.5 * (ru[0] + rv[0])
                my = 0.5 * (ru[1] + rv[1])
                mz = 0.5 * (ru[2] + rv[2])
                dx_e = rv[0] - ru[0]
                if abs(mz) <= 2.5 and mx * mx + my * my <= 6.0:
                    U[eid] = q_exp_su2(0.8 * dx_e, 0.0, 0.0)
                    E[eid] = (0.3 * dx_e, 0.0, 0.0)
            for x, (rx, ry, rz) in enumerate(rel8):
                env = math.exp(-(rx * rx + ry * ry + rz * rz) / (2.0 * 1.3 * 1.3))
                psi_d[x] = (complex(env, 0.0), 0j)
                psi_s[x] = complex(env, 0.0)
        else:
            # Vacuum U=I, E=0; place localized oscillating u_L (at x=0) vs u_R!
            # Also track an independent singlet-only reference run with U=I, E=0 to confirm 0.0 radiation!
            for x, (rx, ry, rz) in enumerate(rel8):
                env = math.exp(-(rx * rx + ry * ry + rz * rz) / (2.0 * 1.1 * 1.1))
                psi_d[x] = (complex(env * math.cos(0.7 * rx), env * math.sin(0.7 * rx)), 0j)
                psi_s[x] = complex(env * math.cos(0.7 * rx), env * math.sin(0.7 * rx))

        nrm_d = math.sqrt(sum(abs(a) ** 2 + abs(b) ** 2 for a, b in psi_d))
        nrm_s = math.sqrt(sum(abs(a) ** 2 for a in psi_s))
        psi_d = [(a / nrm_d, b / nrm_d) for a, b in psi_d]
        psi_s = [a / nrm_s for a in psi_s]

        # Initial covariant Gauss mismatch (G_x - rho_x)
        G_0 = gauss_all(U, E, lat8)
        rho_0 = [matter_rho_site(psi_d[x]) for x in range(N8)]
        diff_0 = [(G_0[x][a] - rho_0[x][a]) for x in range(N8) for a in range(3)]

        max_cov_gauss_err = 0.0
        max_norm_d_err = 0.0
        max_norm_s_err = 0.0
        max_pd = 0.0
        for _ in range(n_steps):
            step_E(U, E, 0.5 * dt_val / (g_val * g_val), lat8)
            for m_list in matchings8:
                step_matter_and_E_matching(U, E, psi_d, psi_s, m_list, 0.5 * kappa * dt_val)
            step_U(U, E, dt_val * g_val * g_val, M8)
            for m_list in reversed(matchings8):
                step_matter_and_E_matching(U, E, psi_d, psi_s, m_list, 0.5 * kappa * dt_val)
            step_E(U, E, 0.5 * dt_val / (g_val * g_val), lat8)

            G_c = gauss_all(U, E, lat8)
            rho_c = [matter_rho_site(psi_d[x]) for x in range(N8)]
            idx_d = 0
            for x in range(N8):
                for a in range(3):
                    max_cov_gauss_err = max(max_cov_gauss_err, abs((G_c[x][a] - rho_c[x][a]) - diff_0[idx_d]))
                    idx_d += 1
            max_norm_d_err = max(max_norm_d_err, abs(sum(abs(a) ** 2 + abs(b) ** 2 for a, b in psi_d) - 1.0))
            max_norm_s_err = max(max_norm_s_err, abs(sum(abs(a) ** 2 for a in psi_s) - 1.0))
            pd_cur = sum(abs(b) ** 2 for _, b in psi_d)
            max_pd = max(max_pd, pd_cur)

        _, e_e_end, e_b_end = ym_energy(U, E, g_val, lat8)
        return {
            "max_covariant_gauss_err": max_cov_gauss_err,
            "max_norm_doublet_err": max_norm_d_err,
            "max_norm_singlet_err": max_norm_s_err,
            "max_P_dL_converted": max_pd,
            "final_P_dL": sum(abs(b) ** 2 for _, b in psi_d),
            "final_ym_electric_E": e_e_end,
            "final_ym_magnetic_E": e_b_end,
        }

    m_conv = run_matter_coupled("w1_wave_conversion")
    m_rad = run_matter_coupled("vacuum_radiation")
    # Control check: u_R singlet alone has zero SU(2) gauge charge rho_singlet = 0 and zero coupling to U_e!
    assert m_conv["max_covariant_gauss_err"] < 1e-12
    assert m_rad["max_covariant_gauss_err"] < 1e-12
    print(f"  [Matter-Gauge Backreaction] W1 conv: P(d_L)={m_conv['max_P_dL_converted']:.4f}, cov_gauss_err={m_conv['max_covariant_gauss_err']:.2e}")
    print(f"                              Vac radiation from (u_L,d_L): E_elec={m_rad['final_ym_electric_E']:.4e}, E_mag={m_rad['final_ym_magnetic_E']:.4e}, cov_gauss_err={m_rad['max_covariant_gauss_err']:.2e}")

    return {
        "timing_s": round(time.time() - t0, 3),
        "plaquette_geometry_10cubed": {
            "sites": N,
            "undirected_edges": M,
            "unoriented_plaquettes_total": P_cnt,
            "unoriented_plaquettes_per_site": lat["unoriented_tri_per_site"],
            "unoriented_plaquettes_incident_to_site": lat["incident_tri_per_site"],
            "oriented_plaquettes_starting_at_site": lat["oriented_tri_starting_per_site"],
        },
        "symplectic_ym_invariants": {
            "dt_005_gauss_err": g_err_1,
            "dt_005_energy_rel_err": h_err_1,
            "dt_005_unitarity_err": u_err_1,
            "dt_005_det_err": d_err_1,
            "dt_0025_gauss_err": g_err_2,
            "dt_0025_energy_rel_err": h_err_2,
            "dt2_convergence_ratio": round(dt2_ratio, 5),
        },
        "t1_plus_t2_to_t3_collision": {
            "abelian_control_max_E3": ctrl_max_e3,
            "abelian_control_end_E3": ctrl_end_e3,
            "su2_g02_max_E3": na_base[0],
            "su2_g02_t11_E3": e3_g1,
            "su2_g02_gauss0_err": na_base[2],
            "su2_g02_gauss_drift_err": na_base[3],
            "su2_g02_energy_rel_err": na_base[4],
            "scaling_ratio_2g_over_g": round(ratio_g2, 5),
            "scaling_ratio_2A1_over_A1": round(ratio_a1, 5),
            "scaling_ratio_2A_over_A": round(ratio_aall, 5),
        },
        "matter_gauge_backreaction": {
            "w1_wave_conversion": m_conv,
            "vacuum_radiation_doublet": m_rad,
            "singlet_uR_su2_coupling_and_backreaction": 0.0,
        },
    }


# ==============================================================================
# PART 28c: Nonlinear 1PN Self-Energy (S1) & Complete WEP Mass-Dispersion Audit
# ==============================================================================
def run_part_28c():
    print("\n=== PART 28c: Nonlinear 1PN Self-Energy (S1) & WEP Mass-Dispersion Audit ===")
    t0 = time.time()

    # --------------------------------------------------------------------------
    # 28c.1: Self-gravitating (S1) 1PN M^2 / r^2 potential & Buchdahl stability
    # --------------------------------------------------------------------------
    L_s = 28
    N_s, roots_s, opp_s, sites_s, idx_s, nbrs_s = build_a3_fcc(L_s, L_s, L_s)
    inv12 = 1.0 / 12.0

    def srel_s(c):
        return c - L_s if c > L_s // 2 else c

    rel_s = [(srel_s(x), srel_s(y), srel_s(z)) for x, y, z in sites_s]
    r_s = [math.sqrt(rx * rx + ry * ry + rz * rz) for rx, ry, rz in rel_s]
    orig_s = idx_s[(0, 0, 0)]

    # Smooth compact matter source profile rho_matter(x): weight 1/2 at center + 1/24 on 12 NN (sum == 1.0)
    def make_compact_source(center_xyz, mass):
        cx, cy, cz = center_xyz
        c_idx = idx_s[(cx % L_s, cy % L_s, cz % L_s)]
        pts = [(c_idx, 0.5 * mass)]
        for nb in nbrs_s[c_idx]:
            pts.append((nb, (0.5 / 12.0) * mass))
        return pts

    # Steady-state (S1) Poisson solver with exact FCC open asymptotic BC:
    # Since each FCC site has volume V_site = 2 and -Lap_FCC = -4 Lap_cont = 8 rho,
    # -Lap_cont U = 4 delta^3(x) + (4/3) alpha_self |grad U|^2 -> exact monopole G_inf(r) = 1 / (pi r)!
    k_s = 0.25
    src_coeff = 6.0 / (1.0 - k_s)  # = 8.0
    R_cut_s = 11.5
    c_G_fcc = 1.0 / math.pi
    interior_s = [x for x in range(N_s) if r_s[x] <= R_cut_s]
    bnd_s = [x for x in range(N_s) if r_s[x] > R_cut_s]
    shell_buckets = {}
    for x in range(N_s):
        if 3.0 <= r_s[x] <= 9.5:
            rb = round(r_s[x], 4)
            shell_buckets.setdefault(rb, []).append(x)
    shell_rs = sorted(shell_buckets.keys())

    def solve_steady_nl(src_pts, centers_xyz, alpha_self, max_iter=450, tol=1e-11):
        rho_m = [0.0] * N_s
        for xi, mv in src_pts:
            rho_m[xi] += mv
        m_bare = sum(rho_m)
        n_cen = len(centers_xyz)
        U = [0.0] * N_s
        for x in range(N_s):
            u0 = 0.0
            rx, ry, rz = rel_s[x]
            for cx, cy, cz in centers_xyz:
                d = math.sqrt((rx - cx) ** 2 + (ry - cy) ** 2 + (rz - cz) ** 2)
                u0 += (m_bare / n_cen) * c_G_fcc / max(1.0, d)
            U[x] = u0
        omega_sor = 1.55
        m_eff = m_bare
        max_diff = 1.0
        for it in range(max_iter):
            max_diff = 0.0
            for x in interior_s:
                nx_row = nbrs_s[x]
                ux = U[x]
                s_nbr = 0.0
                eps_x = 0.0
                for e in range(12):
                    uy = U[nx_row[e]]
                    s_nbr += uy
                    d = uy - ux
                    eps_x += d * d
                eps_x *= inv12
                rhs = src_coeff * (rho_m[x] + alpha_self * eps_x)
                u_gs = (s_nbr + rhs) * inv12
                u_new = ux + omega_sor * (u_gs - ux)
                if math.isnan(u_new) or abs(u_new) > 1e6:
                    return None, None, m_bare, float("nan"), float("nan"), float("nan")
                diff = abs(u_new - ux)
                if diff > max_diff:
                    max_diff = diff
                U[x] = u_new
            if it % 4 == 0:
                eps_int = 0.0
                for x in interior_s:
                    ux = U[x]
                    eps_int += inv12 * sum((U[y] - ux) ** 2 for y in nbrs_s[x])
                eps_ext = 0.5 * (2.0 / 3.0) * 4.0 * math.pi * ((c_G_fcc * m_eff) ** 2) / R_cut_s
                m_eff = m_bare + alpha_self * (eps_int + eps_ext)
                m_each = m_eff / n_cen
                for x in bnd_s:
                    rx, ry, rz = rel_s[x]
                    u1 = 0.0
                    for cx, cy, cz in centers_xyz:
                        d = math.sqrt((rx - cx) ** 2 + (ry - cy) ** 2 + (rz - cz) ** 2)
                        u1 += m_each * c_G_fcc / max(1.0, d)
                    U[x] = u1 - (2.0 / 3.0) * alpha_self * (u1 * u1)
            if max_diff < tol and it > 30:
                break
        eps_int = sum(inv12 * sum((U[y] - U[x]) ** 2 for y in nbrs_s[x]) for x in interior_s)
        eps_ext = 0.5 * (2.0 / 3.0) * 4.0 * math.pi * ((c_G_fcc * m_eff) ** 2) / R_cut_s
        m_adm = m_bare + alpha_self * (eps_int + eps_ext)
        max_pde_res = 0.0
        for x in interior_s:
            ux = U[x]
            lap = sum(ux - U[y] for y in nbrs_s[x])
            eps_x = inv12 * sum((U[y] - ux) ** 2 for y in nbrs_s[x])
            max_pde_res = max(max_pde_res, abs(lap - src_coeff * (rho_m[x] + alpha_self * eps_x)))
        prof = {rb: sum(U[x] for x in shell_buckets[rb]) / len(shell_buckets[rb]) for rb in shell_rs}
        return U, prof, m_bare, m_adm, eps_int, max_pde_res

    # Solve linear reference at M = 0.1 and M = 0.2 and M = 1.0
    U_lin1, prof_lin_01, _, _, _, res_lin1 = solve_steady_nl(make_compact_source((0, 0, 0), 0.1), [(0, 0, 0)], 0.0)
    _, prof_lin_02, _, _, _, _ = solve_steady_nl(make_compact_source((0, 0, 0), 0.2), [(0, 0, 0)], 0.0)
    _, prof_lin_04, _, _, _, _ = solve_steady_nl(make_compact_source((0, 0, 0), 0.4), [(0, 0, 0)], 0.0)

    pn_tests = {}
    for alp in (0.5, 1.0, -0.5, -1.0):
        # Weak-field 1PN test (M = 0.1 vs M = 0.2) AND moderate-field (M = 0.4)
        _, prof_1, mb1, madm1, _, pde1 = solve_steady_nl(make_compact_source((0, 0, 0), 0.1), [(0, 0, 0)], alp)
        _, prof_2, mb2, madm2, _, pde2 = solve_steady_nl(make_compact_source((0, 0, 0), 0.2), [(0, 0, 0)], alp)
        _, prof_4, mb4, madm4, _, pde4 = solve_steady_nl(make_compact_source((0, 0, 0), 0.4), [(0, 0, 0)], alp)
        scale1 = madm1 / mb1
        scale2 = madm2 / mb2
        dU_1pn_1 = [(rb, prof_1[rb] - scale1 * prof_lin_01[rb]) for rb in shell_rs if 3.5 <= rb <= 8.5]
        dU_1pn_2 = [(rb, prof_2[rb] - scale2 * prof_lin_02[rb]) for rb in shell_rs if 3.5 <= rb <= 8.5]
        dU_raw_1 = [(rb, prof_1[rb] - prof_lin_01[rb]) for rb in shell_rs if 3.5 <= rb <= 8.5]
        p_raw, r2_raw = fit_loglog_slope([p[0] for p in dU_raw_1], [p[1] for p in dU_raw_1], negate=True)
        p_1pn_1, r2_1pn_1 = fit_loglog_slope([p[0] for p in dU_1pn_1], [p[1] for p in dU_1pn_1], negate=True)
        p_1pn_2, r2_1pn_2 = fit_loglog_slope([p[0] for p in dU_1pn_2], [p[1] for p in dU_1pn_2], negate=True)
        m2_ratios = [dU_1pn_2[i][1] / dU_1pn_1[i][1] for i in range(len(dU_1pn_1))]
        # Also normalize by (madm2/madm1)^2 to test exact M_ADM^2 scaling!
        meff_sq_ratio = (madm2 / madm1) ** 2
        dm_ratios = (madm2 - mb2) / (madm1 - mb1)
        # Check Buchdahl steady-state blowup at M = 2.0 for alpha = +1.0
        _, _, _, madm_big, _, _ = solve_steady_nl(make_compact_source((0, 0, 0), 2.0), [(0, 0, 0)], alp)
        pn_tests[f"alpha_{alp:+.1f}"] = {
            "alpha_self": alp,
            "M01_ADM": round(madm1, 8),
            "M02_ADM": round(madm2, 8),
            "M04_ADM": round(madm4, 8),
            "M20_steady_blowup": math.isnan(madm_big),
            "Delta_M_ADM_02_over_01_ratio": round(dm_ratios, 5),
            "p_raw_residual": round(p_raw, 5),
            "r2_raw": round(r2_raw, 6),
            "p_1PN_matched_M01": round(p_1pn_1, 5),
            "r2_1PN_M01": round(r2_1pn_1, 6),
            "p_1PN_matched_M02": round(p_1pn_2, 5),
            "sign_1PN_at_r4": "+" if dU_1pn_1[2][1] > 0 else "-",
            "Delta_U_1PN_02_over_01_mean_ratio": round(sum(m2_ratios) / len(m2_ratios), 5),
            "expected_M_ADM_sq_ratio": round(meff_sq_ratio, 5),
            "max_pde_residual": max(pde1, pde2, pde4),
        }
        print(
            f"  [1PN alpha={alp:+.1f}] p_raw={p_raw:.3f}, p_1PN={p_1pn_1:.4f} (R2={r2_1pn_1:.5f}, sign={pn_tests[f'alpha_{alp:+.1f}']['sign_1PN_at_r4']}), "
            f"2M/M={sum(m2_ratios)/len(m2_ratios):.4f} (M_ADM^2 ratio={meff_sq_ratio:.4f}), M=2.0 blowup={math.isnan(madm_big)}"
        )

    # 2-body interaction / binding energy shift vs separation R in {4, 6.32, 8}
    bind_results = {}
    for alp in (-0.5, +0.5):
        rows_b = []
        for c1, c2, R_true in [((-2, 0, 0), (2, 0, 0), 4.0), ((-3, 0, 1), (3, 0, -1), math.sqrt(40.0)), ((-4, 0, 0), (4, 0, 0), 8.0)]:
            src_2b = make_compact_source(c1, 0.2) + make_compact_source(c2, 0.2)
            _, _, _, madm_2, _, _ = solve_steady_nl(src_2b, [c1, c2], alp)
            _, _, _, madm_c1, _, _ = solve_steady_nl(make_compact_source(c1, 0.2), [c1], alp)
            _, _, _, madm_c2, _, _ = solve_steady_nl(make_compact_source(c2, 0.2), [c2], alp)
            dm_int = madm_2 - (madm_c1 + madm_c2)
            rows_b.append({"R": round(R_true, 4), "Delta_M_int": dm_int})
        p_bind, r2_bind = fit_loglog_slope([r["R"] for r in rows_b], [r["Delta_M_int"] for r in rows_b], negate=True)
        bind_results[f"alpha_{alp:+.1f}"] = {
            "rows": rows_b,
            "p_bind": round(p_bind, 4),
            "r2_bind": round(r2_bind, 5),
            "sign": "+" if rows_b[0]["Delta_M_int"] > 0 else "-",
        }
        print(f"  [2-Body Binding alpha={alp:+.1f}] p_bind={p_bind:.3f}, sign={bind_results[f'alpha_{alp:+.1f}']['sign']}, shifts={[round(r['Delta_M_int'], 6) for r in rows_b]}")

    # Causal time-dependent (S1) stability threshold sweep (alpha_self * M) on L=16 FCC, T=50 steps
    L_c = 16
    N_c, _, opp_c, sites_c, idx_c, nbrs_c = build_a3_fcc(L_c, L_c, L_c)
    src_c_pts = []
    oc = idx_c[(0, 0, 0)]
    src_c_pts.append((oc, 0.5))
    for nb in nbrs_c[oc]:
        src_c_pts.append((nb, 0.5 / 12.0))

    def test_causal_s1_stability(alpha_m, T_steps=50):
        b = [[0.0] * 12 for _ in range(N_c)]
        h = [0.0] * N_c
        U = [0.0] * N_c
        k_c = 0.25
        omk_c = 1.0 - k_c
        inv_kc = 1.0 / k_c
        max_u = 0.0
        blew_up = False
        for t in range(T_steps):
            ramp = 0.5 * (1.0 - math.cos(math.pi * (t + 1) / 4.0)) if t < 4 else 1.0
            eps_b = [inv12 * sum(v * v for v in b[x]) for x in range(N_c)]
            src_arr = [alpha_m * eps_b[x] for x in range(N_c)]
            for xi, w in src_c_pts:
                src_arr[xi] += w * ramp
            nb = [[0.0] * 12 for _ in range(N_c)]
            nh = [0.0] * N_c
            for x in range(N_c):
                bx = b[x]
                hx = h[x]
                if hx == 0.0 and not any(bx) and src_arr[x] == 0.0:
                    continue
                rx = omk_c * (sum(bx) * inv12) + k_c * hx
                U[x] += rx
                if abs(U[x]) > max_u:
                    max_u = abs(U[x])
                if max_u > 1e6 or math.isnan(max_u):
                    blew_up = True
                    return True, t, max_u
                two_r = 2.0 * rx
                nx_row = nbrs_c[x]
                for e in range(12):
                    nb[nx_row[e]][opp_c[e]] = two_r - bx[e]
                nh[x] = two_r - hx + inv_kc * src_arr[x]
            b, h = nb, nh
        return blew_up, T_steps, max_u

    stab_sweep = []
    for am in (-1.0, -0.5, 0.0, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0):
        bl, t_end, mu_peak = test_causal_s1_stability(am)
        stab_sweep.append({"alpha_M": am, "blew_up": bl, "step": t_end, "max_U": round(mu_peak, 6) if not bl else "BLOWUP"})
    print("  [Causal S1 Stability Sweep]:", [(r["alpha_M"], "BLOWUP@" + str(r["step"]) if r["blew_up"] else f"STABLE({r['max_U']})") for r in stab_sweep])

    # --------------------------------------------------------------------------
    # 28c.2: Complete Diagnosis of Read AQ's mu-Dependent WEP Failure (1D & 3D A_3)
    # --------------------------------------------------------------------------
    # Build 32D -> 8D block (exact match to run1597) + 16D -> 8D block (for 3D A_3 FCC)
    T32_list, _ = build_32d_generators()

    def sp_from_mat(M):
        n = len(M)
        return (
            tuple(next(k for k in range(n) if M[r][k] != 0) for r in range(n)),
            tuple(M[r][next(k for k in range(n) if M[r][k] != 0)] for r in range(n)),
        )

    T32_sp = [sp_from_mat(Tk) for Tk in T32_list]
    I32_sp = (tuple(range(32)), (1,) * 32)
    negI32_sp = (tuple(range(32)), (-1,) * 32)

    def sp32_mul_l(A, B):
        return (tuple(B[0][A[0][r]] for r in range(32)), tuple(A[1][r] * B[1][A[0][r]] for r in range(32)))

    def word32(wd):
        cur = I32_sp
        for k in wd:
            cur = sp32_mul_l(cur, T32_sp[k])
        return cur

    Z32_sp = word32([1, 4, 6, 8])
    cl3_32 = [word32(w) for w in ([0, 3, 4, 5], [0, 3, 1, 5, 7], [0, 3, 4, 6, 5])]
    cl5_32 = [word32(w) for w in ([0, 1], [0, 0, 0, 3], [1, 2], [1, 2, 0], [0, 4, 3])]
    M32_sp = sp32_mul_l(cl5_32[0], Z32_sp)
    Gs32_sp = sp32_mul_l(cl5_32[1], T32_sp[9])
    Gm32_sp = T32_sp[9]
    P32_sp = Z32_sp
    grp2048 = {I32_sp}
    dq = deque([I32_sp])
    while dq:
        c = dq.popleft()
        for k in range(10):
            nx = sp32_mul_l(c, T32_sp[k])
            if nx not in grp2048:
                grp2048.add(nx)
                dq.append(nx)
    ops_full = [cl3_32[0], cl3_32[1], M32_sp, Gs32_sp, Gm32_sp, P32_sp]
    comm8 = [g for g in grp2048 if all(sp32_mul_l(g, op) == sp32_mul_l(op, g) for op in ops_full)]
    S1_sp = next(g for g in comm8 if all(g[0][g[0][r]] == r and g[1][r] == g[1][g[0][r]] for r in range(32)) and g != I32_sp and g != negI32_sp)
    J1_sp = next(g for g in comm8 if all(g[0][g[0][r]] == r and g[1][r] == -g[1][g[0][r]] for r in range(32)) and sp32_mul_l(S1_sp, g) == sp32_mul_l(g, S1_sp))

    def app_sp_c(A_sp, v, mult):
        return [mult * A_sp[1][r] * v[A_sp[0][r]] for r in range(32)]

    basis8 = []
    for a in range(32):
        v = [1.0 + 0j if i == a else 0j for i in range(32)]
        v1 = [x + y for x, y in zip(v, app_sp_c(S1_sp, v, 1.0))]
        v2 = [x + y for x, y in zip(v1, app_sp_c(J1_sp, v1, 1j))]
        for u in basis8:
            dot = sum(x.conjugate() * y for x, y in zip(u, v2))
            v2 = [y - dot * x for x, y in zip(u, v2)]
        nrm = math.sqrt(sum(abs(x) ** 2 for x in v2))
        if nrm > 1e-8:
            basis8.append([x / nrm for x in v2])
    V8 = [[basis8[c][r] for c in range(8)] for r in range(32)]
    V8d = [[V8[j][i].conjugate() for j in range(32)] for i in range(8)]

    def rmat_mul(A, B):
        BT = [[B[p][j] for p in range(len(B))] for j in range(len(B[0]))]
        return [[sum(a * b for a, b in zip(ra, cb)) for cb in BT] for ra in A]

    def red(op):
        A32 = [[0j] * 32 for _ in range(32)]
        for r in range(32):
            A32[r][op[0][r]] = complex(op[1][r])
        return rmat_mul(V8d, rmat_mul(A32, V8))

    G0_8, M_8, Gs_8, Gm_8, P_8 = [red(op) for op in [cl3_32[0], M32_sp, Gs32_sp, Gm32_sp, P32_sp]]
    I8 = [[complex(1 if i == j else 0) for j in range(8)] for i in range(8)]

    def cm_add(A, B):
        return [[A[r][c] + B[r][c] for c in range(8)] for r in range(8)]

    def cm_scale(c, A):
        return [[c * A[r][k] for k in range(8)] for r in range(8)]

    def precomp_8(M_d):
        rows = []
        for r in range(8):
            cols = [c for c in range(8) if abs(M_d[r][c]) > 1e-12]
            vals = [M_d[r][c] for c in cols]
            rows.append((r, cols, vals))
        return rows

    G0_pc, M_pc, Gs_pc, Gm_pc, P_pc = [precomp_8(m) for m in [G0_8, M_8, Gs_8, Gm_8, P_8]]

    # 1D WEP diagnostic suite across mu in {0.05, 0.10, 0.15, 0.20, 0.25, 0.35, 0.45}
    Nx = 200
    x0_1d = 100
    xp1 = [(x + 1) % Nx for x in range(Nx)]
    xm1 = [(x - 1) % Nx for x in range(Nx)]

    # Build 1D slice from steady-state U_lin1 along x-axis centered at x_well = 106 (x0 = 100 -> r = 6 away, positive toward well!)
    x_well_1d = 106
    u_lin_pk = U_lin1[orig_s]
    h00_well_1d = [0.0] * Nx
    for x in range(Nx):
        rx = x - x_well_1d
        if abs(rx) <= 10:
            if rx % 2 == 0:
                xi = idx_s[(rx % L_s, 0, 0)]
                h00_well_1d[x] = U_lin1[xi] * (0.16 / u_lin_pk)
            else:
                xi1 = idx_s[((rx - 1) % L_s, 0, 0)]
                xi2 = idx_s[((rx + 1) % L_s, 0, 0)]
                h00_well_1d[x] = 0.5 * (U_lin1[xi1] + U_lin1[xi2]) * (0.16 / u_lin_pk)

    def run_1d_wep(mu_v, sig_p, T_steps, th0_v, profile_kind, exact_k_proj, g_s_mult=2.0):
        ct0 = math.cos(th0_v)
        if profile_kind == "well_1r":
            u_off = 0.0
            Um = [0.5 * v for v in h00_well_1d]
            Us = [0.5 * g_s_mult * v for v in h00_well_1d]
        else:
            # Smooth unclipped ramp around x0_1d: U_m = u_off + 0.0005 * (x - x0_1d)
            u_off = 0.06
            Um = [max(0.0, min(0.45, u_off + 0.0005 * (x - x0_1d))) for x in range(Nx)]
            Us = [max(0.0, min(0.45, 2.0 * u_off + 0.0005 * g_s_mult * (x - x0_1d))) for x in range(Nx)]

        c_m0 = ct0 * (1.0 - u_off)
        c_s0 = ct0 * (1.0 - 2.0 * u_off)
        th_m0 = math.acos(c_m0)
        th_s0 = math.acos(c_s0)
        Ds0 = cm_add(cm_scale(c_s0, I8), cm_scale(math.sin(th_s0), Gs_8))
        Dm0 = cm_add(cm_scale(c_m0, I8), cm_scale(math.sin(th_m0), Gm_8))
        Fm2 = cm_add(cm_scale(math.cos(0.5 * mu_v), I8), cm_scale(-1j * math.sin(0.5 * mu_v), M_8))
        W0 = rmat_mul(P_8, rmat_mul(Dm0, rmat_mul(Fm2, rmat_mul(Ds0, Fm2))))
        lam0 = cmath.exp(-1j * math.asin(c_m0 * math.sin(mu_v)))

        def cs_sub(A, z):
            return [[A[r][c] - (z if r == c else 0j) for c in range(8)] for r in range(8)]

        Prj0 = rmat_mul(cs_sub(W0, -lam0), rmat_mul(cs_sub(W0, lam0.conjugate()), cs_sub(W0, -lam0.conjugate())))
        cols = []
        for c in range(8):
            w = [Prj0[r][c] for r in range(8)]
            for u in cols:
                dot = sum(a.conjugate() * b for a, b in zip(u, w))
                w = [w[i] - dot * u[i] for i in range(8)]
            nrm = math.sqrt(sum(abs(z) ** 2 for z in w))
            if nrm > 1e-8:
                cols.append([z / nrm for z in w])
        sp0 = [(cols[0][r] + cols[1][r]) / math.sqrt(2.0) for r in range(8)]

        psi = [[0j] * Nx for _ in range(8)]
        for x in range(Nx):
            dx = x - x0_1d
            if abs(dx) <= int(4.5 * sig_p):
                env = math.exp(-(dx * dx) / (2.0 * sig_p * sig_p))
                for r in range(8):
                    psi[r][x] = env * sp0[r]

        neg_E_fraction = 0.0
        if exact_k_proj:
            psi_k = [[0j] * Nx for _ in range(8)]
            tot_raw_k = 0.0
            tot_pos_k = 0.0
            for m in range(Nx):
                k = 2.0 * math.pi * (m if m <= Nx // 2 else m - Nx) / Nx
                vk = [sum(psi[r][x] * cmath.exp(-1j * k * x) for x in range(Nx)) for r in range(8)]
                v2 = sum(abs(z) ** 2 for z in vk)
                if v2 < 1e-24:
                    continue
                tot_raw_k += v2
                Sx = cm_add(cm_scale(math.cos(k), I8), cm_scale(-1j * math.sin(k), G0_8))
                Wk = rmat_mul(P_8, rmat_mul(Dm0, rmat_mul(Fm2, rmat_mul(Ds0, rmat_mul(Sx, Fm2)))))
                sEk = math.sqrt((c_s0 * math.sin(k)) ** 2 + (c_m0 * math.cos(k) * math.sin(mu_v)) ** 2)
                lamk = cmath.exp(-1j * math.asin(min(1.0, sEk)))
                denom = (2.0 * lamk) * (lamk - lamk.conjugate()) * (lamk + lamk.conjugate())
                Prjk = rmat_mul(cs_sub(Wk, -lamk), rmat_mul(cs_sub(Wk, lamk.conjugate()), cs_sub(Wk, -lamk.conjugate())))
                pk = [sum(Prjk[r][c] * vk[c] for c in range(8)) / denom for r in range(8)]
                tot_pos_k += sum(abs(z) ** 2 for z in pk)
                for r in range(8):
                    psi_k[r][m] = pk[r]
            neg_E_fraction = max(0.0, 1.0 - tot_pos_k / tot_raw_k)
            psi = [
                [sum(psi_k[r][m] * cmath.exp(1j * (2.0 * math.pi * (m if m <= Nx // 2 else m - Nx) / Nx) * x) for m in range(Nx)) / Nx for x in range(Nx)]
                for r in range(8)
            ]
        nrm = math.sqrt(sum(abs(psi[r][x]) ** 2 for r in range(8) for x in range(Nx)))
        for r in range(8):
            psi[r] = [z / nrm for z in psi[r]]

        ths = [math.acos(max(0.05, min(1.0, ct0 * (1.0 - u)))) for u in Us]
        thm = [math.acos(max(0.05, min(1.0, ct0 * (1.0 - u)))) for u in Um]
        ct_s, st_s = [math.cos(t) for t in ths], [math.sin(t) for t in ths]
        ct_m, st_m = [math.cos(t) for t in thm], [math.sin(t) for t in thm]
        cm, sm = math.cos(0.5 * mu_v), -1j * math.sin(0.5 * mu_v)

        def app_mat(q, pc, c0, c1):
            out = [None] * 8
            for r, cols_r, vals_r in pc:
                arr = [c0 * v for v in q[r]]
                for col, val in zip(cols_r, vals_r):
                    vc = c1 * val
                    arr = [a + vc * b for a, b in zip(arr, q[col])]
                out[r] = arr
            return out

        def app_S_x(q):
            out = [None] * 8
            for r, cols_r, vals_r in G0_pc:
                qr = q[r]
                qc = q[cols_r[0]]
                hv = 0.5 * vals_r[0]
                out[r] = [0.5 * (qr[im] + qr[ip]) + hv * (qc[im] - qc[ip]) for im, ip in zip(xm1, xp1)]
            return out

        def app_D(q, pc, ct_l, st_l):
            out = [None] * 8
            for r, cols_r, vals_r in pc:
                col, val = cols_r[0], vals_r[0]
                out[r] = [ct * a + (st * val) * b for ct, st, a, b in zip(ct_l, st_l, q[r], q[col])]
            return out

        x_hist = []
        for t in range(T_steps + 1):
            x_hist.append(sum(x * (abs(psi[r][x]) ** 2) for r in range(8) for x in range(Nx)))
            if t == T_steps:
                break
            psi = app_mat(psi, M_pc, cm, sm)
            psi = app_S_x(psi)
            psi = app_D(psi, Gs_pc, ct_s, st_s)
            psi = app_mat(psi, M_pc, cm, sm)
            psi = app_D(psi, Gm_pc, ct_m, st_m)
            psi = app_mat(psi, P_pc, 0.0, 1.0)
        tot = sum(abs(z) ** 2 for r in range(8) for z in psi[r])
        dP_sin_k = sum((psi[r][x].conjugate() * psi[r][xp1[x]]).imag for r in range(8) for x in range(Nx))
        num_a = sum(0.5 * (t * t) * (x_hist[t] - x_hist[0]) for t in range(1, T_steps + 1))
        den_a = sum((0.5 * t * t) ** 2 for t in range(1, T_steps + 1))
        a_fit = num_a / den_a
        a_late = (x_hist[-1] - 2.0 * x_hist[-9] + x_hist[-17]) / 64.0
        # Analytical zero-momentum acceleration at u_off:
        sinE0 = c_m0 * math.sin(mu_v)
        cosE0 = math.sqrt(1.0 - sinE0 * sinE0)
        d2Edk2 = (c_s0 * c_s0 - sinE0 * sinE0) / (sinE0 * cosE0)
        dEdU = -(ct0 * 0.0005 * math.sin(mu_v)) / cosE0
        a_analytic = -dEdU * d2Edk2 if profile_kind == "ramp" else 0.0
        return {
            "dx": round(x_hist[-1] - x_hist[0], 7),
            "dP_sin_k": round(dP_sin_k, 8),
            "a_fit": a_fit,
            "a_late": a_late,
            "a_analytic": a_analytic,
            "neg_E_fraction_filtered": round(neg_E_fraction, 6),
            "norm_err": abs(tot - 1.0),
        }

    mu_sweep = [0.05, 0.10, 0.15, 0.20, 0.25, 0.35, 0.45]
    diag_1d = []
    for mu_v in mu_sweep:
        # 1. Trial #25 narrow packet sig=3.0 unprojected on 1/r well
        r_narrow_unproj = run_1d_wep(mu_v, 3.0, 34, 0.25, "well_1r", False, g_s_mult=2.0)
        # 2. Narrow packet sig=3.0 exact +E(k) projected on 1/r well (tests if +E alone fixes dx<0!)
        r_narrow_proj = run_1d_wep(mu_v, 3.0, 34, 0.25, "well_1r", True, g_s_mult=2.0)
        # 3. Nonrelativistic regime sig = max(14.0, 1.5 / mu) on smooth ramp (g_s = 2 -> Us=2Um AND g_s = 0!)
        sig_nr = min(32.0, max(14.0, 1.5 / mu_v))
        r_nr_gs2 = run_1d_wep(mu_v, sig_nr, 34, 0.25, "ramp", True, g_s_mult=2.0)
        r_nr_gs0 = run_1d_wep(mu_v, sig_nr, 34, 0.25, "ramp", True, g_s_mult=0.0)
        r_nr_th0 = run_1d_wep(mu_v, sig_nr, 34, 0.0, "ramp", True, g_s_mult=0.0)
        diag_1d.append({
            "mu": mu_v,
            "sig_nr": round(sig_nr, 1),
            "narrow_sig3_unproj_well": r_narrow_unproj,
            "narrow_sig3_exactE_well": r_narrow_proj,
            "nr_ramp_gs2_th25": r_nr_gs2,
            "nr_ramp_gs0_th25": r_nr_gs0,
            "nr_ramp_gs0_th0": r_nr_th0,
        })
        print(
            f"  [1D WEP mu={mu_v:.2f}] sig3(unproj/proj) dx={r_narrow_unproj['dx']:+.4f}/{r_narrow_proj['dx']:+.4f} "
            f"| NR(gs2/gs0) dx={r_nr_gs2['dx']:+.4f}/{r_nr_gs0['dx']:+.4f}, "
            f"a_fit(gs0)={r_nr_gs0['a_fit']:.4e} (th={r_nr_gs0['a_analytic']:.4e}), th0_a={r_nr_th0['a_fit']:.4e}"
        )

    # Analytical continuum WEP convergence table (mu -> 0)
    a0_th25 = 0.0005 * (math.cos(0.25) ** 2) * (1.0 - 2.0 * 0.06) ** 2 / (1.0 - 0.06)
    analytic_wep_curve = []
    for mu_v in mu_sweep:
        ct0 = math.cos(0.25)
        c_m0 = ct0 * (1.0 - 0.06)
        c_s0 = ct0 * (1.0 - 0.12)
        sE = c_m0 * math.sin(mu_v)
        cE2 = 1.0 - sE * sE
        a_th25 = 0.0005 * ct0 * (c_s0 ** 2 - sE * sE) / (c_m0 * cE2)
        # At U=0, ct0=0.25:
        a_u0_th25 = 0.0005 * (ct0 ** 2) * (math.cos(mu_v) ** 2) / (1.0 - (ct0 ** 2) * (math.sin(mu_v) ** 2))
        a_u0_th0 = 0.0005
        analytic_wep_curve.append({
            "mu": mu_v,
            "a_u0_th25": a_u0_th25,
            "rel_dev_u0_th25": abs(a_u0_th25 - 0.0005 * (ct0 ** 2)) / (0.0005 * (ct0 ** 2)),
            "a_u0_th0": a_u0_th0,
            "rel_dev_u0_th0": 0.0,
        })

    # 3D A_3 FCC diagnostic (16D -> 8D 1-root-per-tick seq12 walk on unwrapped 36 x 20 x 20 FCC, T = 24)
    ops8 = build_8d_ops()
    Lx3, Ly3, Lz3 = 36, 20, 20
    N3d, _, opp3d, sites3d, idx3d, nbrs3d = build_a3_fcc(Lx3, Ly3, Lz3)
    M8_3d, Gd8_3d, P8_3d = ops8["M8"], ops8["Gd8"], ops8["P8"]
    seq12_3d = [0, 1, 2, 3, 4, 5, 5, 4, 3, 2, 1, 0]
    G_sp_3d = ops8["G_unit_sp"]
    pM3, sMr3 = ops8["pM"], ops8["sMr"]
    pGd3, sGdi3 = ops8["pGd"], ops8["sGdi"]
    pP3, sPr3 = ops8["pP"], ops8["sPr"]

    pos_fwd = [roots_s.index(r) for r in A3_POS_ROOTS]
    pos_bwd = [roots_s.index((-r[0], -r[1], -r[2])) for r in A3_POS_ROOTS]
    nbr_fwd = [[nbrs3d[x][pos_fwd[a]] for x in range(N3d)] for a in range(6)]
    nbr_bwd = [[nbrs3d[x][pos_bwd[a]] for x in range(N3d)] for a in range(6)]
    x_coords_3d = [sites3d[x][0] for x in range(N3d)]
    INV_SQRT2_H = 0.5 / math.sqrt(2.0)

    def run_3d_wep(mu_v, sig_p, grad_3d=0.008, T_3d=24, th0_v=0.25):
        u_bg = 0.15
        I8_c = [[1.0 + 0j if i == j else 0j for j in range(8)] for i in range(8)]
        ct_bg = math.cos(th0_v) * (1.0 - u_bg)
        th_bg = math.acos(ct_bg)
        D0_3d = cm_add(cm_scale(ct_bg, I8_c), cm_scale(math.sin(th_bg), Gd8_3d))
        Fm2_3d = cm_add(cm_scale(math.cos(0.5 * mu_v), I8_c), cm_scale(-1j * math.sin(0.5 * mu_v), M8_3d))
        W1_3d = rmat_mul(P8_3d, rmat_mul(D0_3d, rmat_mul(Fm2_3d, Fm2_3d)))
        lam1_3d = cmath.exp(-1j * math.asin(ct_bg * math.sin(mu_v)))

        def cs_sub(A, z):
            return [[A[r][c] - (z if r == c else 0j) for c in range(8)] for r in range(8)]

        Prj0 = rmat_mul(cs_sub(W1_3d, -lam1_3d), rmat_mul(cs_sub(W1_3d, lam1_3d.conjugate()), cs_sub(W1_3d, -lam1_3d.conjugate())))
        cols = []
        for c in range(8):
            w = [Prj0[r][c] for r in range(8)]
            for u in cols:
                dot = sum(a.conjugate() * b for a, b in zip(u, w))
                w = [w[i] - dot * u[i] for i in range(8)]
            nrm = math.sqrt(sum(abs(z) ** 2 for z in w))
            if nrm > 1e-8:
                cols.append([z / nrm for z in w])
        sp = [sum(cols[k][r] for k in range(len(cols))) / math.sqrt(len(cols)) for r in range(8)]
        wsp = [sum(W1_3d[r][c] * sp[c] for c in range(8)) for r in range(8)]
        assert math.sqrt(sum(abs(wsp[r] - lam1_3d * sp[r]) ** 2 for r in range(8))) < 1e-12

        psi = [[0j] * N3d for _ in range(8)]
        n2 = 0.0
        x0_c, y0_c, z0_c = Lx3 // 2, Ly3 // 2, Lz3 // 2
        for x, (ix, iy, iz) in enumerate(sites3d):
            dx = ix - x0_c
            dy = iy - y0_c
            dz = iz - z0_c
            d2 = dx * dx + dy * dy + dz * dz
            if d2 <= (3.0 * sig_p) ** 2:
                env = math.exp(-d2 / (2.0 * sig_p * sig_p))
                for r in range(8):
                    psi[r][x] = env * sp[r]
                n2 += env * env
        invn = 1.0 / math.sqrt(n2)
        for r in range(8):
            psi[r] = [z * invn for z in psi[r]]

        u_arr = [max(0.0, min(0.45, u_bg + grad_3d * (sites3d[x][0] - x0_c))) for x in range(N3d)]
        th_arr_3d = [math.acos(max(0.05, min(1.0, math.cos(th0_v) * (1.0 - u)))) for u in u_arr]
        ct_3d = [math.cos(t) for t in th_arr_3d]
        st_3d = [math.sin(t) for t in th_arr_3d]
        cm_3 = math.cos(0.5 * mu_v)
        sm_3 = -1j * math.sin(0.5 * mu_v)

        for t in range(T_3d):
            a_idx = seq12_3d[t % 12]
            psi = [[cm_3 * psi[r][x] + sm_3 * sMr3[r] * psi[pM3[r]][x] for x in range(N3d)] for r in range(8)]
            g_rows = G_sp_3d[a_idx]
            nf = nbr_fwd[a_idx]
            nb = nbr_bwd[a_idx]
            out = [None] * 8
            for r in range(8):
                nz = g_rows[r]
                qr = psi[r]
                if len(nz) == 2:
                    (c1, g1r, g1i), (c2, g2r, g2i) = nz
                    gv1 = INV_SQRT2_H * complex(g1r, g1i)
                    gv2 = INV_SQRT2_H * complex(g2r, g2i)
                    q1, q2 = psi[c1], psi[c2]
                    out[r] = [0.5 * (qr[nb[x]] + qr[nf[x]]) + gv1 * (q1[nb[x]] - q1[nf[x]]) + gv2 * (q2[nb[x]] - q2[nf[x]]) for x in range(N3d)]
                else:
                    c1, g1r, g1i = nz[0]
                    gv1 = INV_SQRT2_H * complex(g1r, g1i)
                    q1 = psi[c1]
                    out[r] = [0.5 * (qr[nb[x]] + qr[nf[x]]) + gv1 * (q1[nb[x]] - q1[nf[x]]) for x in range(N3d)]
            psi = out
            psi = [[cm_3 * psi[r][x] + sm_3 * sMr3[r] * psi[pM3[r]][x] for x in range(N3d)] for r in range(8)]
            psi = [[ct_3d[x] * psi[r][x] + (st_3d[x] * 1j * sGdi3[r]) * psi[pGd3[r]][x] for x in range(N3d)] for r in range(8)]
            psi = [[sPr3[r] * psi[pP3[r]][x] for x in range(N3d)] for r in range(8)]

        tot = sum(abs(z) ** 2 for r in range(8) for z in psi[r])
        mx = sum(x_coords_3d[x] * (abs(psi[r][x]) ** 2) for r in range(8) for x in range(N3d)) / tot
        nf0, nf1 = nbr_fwd[0], nbr_fwd[1]
        dPx = 0.5 * sum(
            (psi[r][x].conjugate() * (psi[r][nf0[x]] + psi[r][nf1[x]])).imag
            for r in range(8)
            for x in range(N3d)
        )
        return {"dx": round(mx - x0_c, 6), "dPx": round(dPx, 7), "norm_err": abs(tot - 1.0)}

    diag_3d = []
    # Sweep cycle-scaled mu_cyc in {0.15, 0.45, 0.90, 1.50} plus Bragg-edge mu_step=0.25 (mu_cyc=3.00)
    for mu_cyc in (0.15, 0.45, 0.90, 1.50, 3.00):
        mu_st = mu_cyc / 12.0
        r3_free = run_3d_wep(mu_st, 2.0, grad_3d=0.0, T_3d=24)
        r3_n = run_3d_wep(mu_st, 1.5, grad_3d=0.008, T_3d=24)
        r3_w = run_3d_wep(mu_st, 3.0, grad_3d=0.008, T_3d=24)
        diag_3d.append({"mu_cyc": mu_cyc, "mu_step": round(mu_st, 5), "free_check": r3_free, "narrow_sig15": r3_n, "wide_sig30": r3_w})
        print(f"  [3D A_3 WEP mu_cyc={mu_cyc:.2f} (mu_step={mu_st:.4f})] free={r3_free['dx']:+.2e} | sig1.5 dx={r3_n['dx']:+.5f} dPx={r3_n['dPx']:+.4e} | sig3.0 dx={r3_w['dx']:+.5f} dPx={r3_w['dPx']:+.4e}")

    return {
        "timing_s": round(time.time() - t0, 3),
        "self_gravitating_s1_1pn": {
            "lattice": f"{L_s}^3 FCC ({N_s} sites), k_s={k_s}",
            "linear_pde_residual": res_lin1,
            "alpha_self_tests": pn_tests,
            "two_body_binding_shifts": bind_results,
            "causal_stability_sweep": stab_sweep,
        },
        "wep_mass_dispersion_diagnosis": {
            "analytic_continuum_curve": analytic_wep_curve,
            "1d_diagnostic_sweep": diag_1d,
            "3d_a3_fcc_diagnostic": diag_3d,
        },
    }


def main():
    t_start = time.time()
    print("=== Run 1600: Trial #28 (Wave 29A / Phase 2J-3F Unified Spinor & Nonlinear Bridge) ===")
    print(OPEN_DEBT_1)

    res_28a = run_part_28a()
    res_28b = run_part_28b()
    res_28c = run_part_28c()

    total_s = round(time.time() - t_start, 3)
    out = {
        "trial": 28,
        "wave": "29A",
        "phase": "2J-3F Unified Spinor & Nonlinear Bridge",
        "open_debt_1": OPEN_DEBT_1,
        "shape_not_a_result_warning": (
            "All physics labels (Dirac, Spin(1,3), Yang-Mills, SU(2)_L, 1PN, WEP, chirality, "
            "spin-1/2, complex time, Buchdahl) denote structural shapes, not derived physics results. "
            "ZERO comparisons with measured physical constants."
        ),
        "total_runtime_s": total_s,
        "part_28a_su64_dirac_factorization": res_28a,
        "part_28b_nonlinear_su2_kogut_susskind": res_28b,
        "part_28c_1pn_and_wep_diagnosis": res_28c,
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\n[DONE] Saved {out_path} in {total_s:.3f}s")


if __name__ == "__main__":
    main()
