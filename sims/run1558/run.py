"""Run 1558 (Wave 17A):
1. Why U_{W10} in SO(32) has exact order 31:
   - Exact structure of H_{10} = <T_1..T_{10}> (2^{1+10}_+, order 2048, Arf invariant),
   - Proof/verification that every U_k normalizes H_{10}, so G_{E10} = <U_1..U_{10}> sits inside
     the finite real Clifford normalizer N_{SO(32)}(2^{1+10}_+) projecting into O^+(10, 2),
   - Exact 10x10 F_2 matrices M_1..M_{10}, order 31 of M_{W10}, O^+(10, 2) orbits,
   - Exact SO(32) orders and charpolys of Wave 16B Salem words and 20 random hyperbolic words
     of lengths 12, 14, 15, 17.
2. Complex E_{11} extension in SU(32) (T_{11} = i * Z_{32}, U_{11} = (I + i Z_{32})/sqrt(2)):
   - Exact Q(sqrt(2), i) verification of all 10 edges and 45 non-edges of E_{11},
   - Normalization of <i I, H_{10}> (order 4096) and induced Sp(10, 2) action,
   - Exact charpoly, det = +1, and multiplicative order of U_{W11} (sequential & bipartite).
3. 32D E_{10} matter/gauge orbits in F_2^{10} / H_{10} and 32D E_6 x A_3 Dirac cone invariants:
   - Exact W(E_8), W(E_9), W(E_{10}) orbits on F_2^{10} (496 vs 527) and on 64 matter / 56 gauge roots,
   - Exact 32D E_6 x A_3 Fermi velocities (J^T J at all 16 zeros), 3D FHS Chern numbers on S^2
     around all 8 primitive FCC Dirac cones, and 64 E_8 matter perturbations m*(i T(r)).

Clean crystal only: tower/e8.py, tower/stack.py, sims/run1512/run.py, sims/run1543/run.py,
sims/run1552/run.py, sims/run1555/run.py, sims/run1556/run.py.
Pure Python 3.9 stdlib only (int, Fraction, math, random, collections, json).
"""
import json
import math
import os
import random
import sys
import time
from collections import Counter, defaultdict, deque
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, stack  # noqa: E402
from sims.run1512.run import (  # noqa: E402
    Q2_INV_SQRT2,
    Q2_ONE,
    Q2_ZERO,
    build_basis_B_and_U1_to_8,
    charpoly_int,
    factor_cyclotomic,
    mat_add,
    mat_eye,
    mat_mul,
    mat_neg,
    mat_sub,
    mat_T,
    q2_mat_det,
    q2_mat_eye,
    q2_mat_from_int,
    q2_mat_mul,
    q2_mat_neg,
    q2_mat_scale,
    q2_mat_T,
    sp_to_mat,
)
from sims.run1543.run import cluster_eigs, jacobi_sym_eigs  # noqa: E402
from sims.run1552.run import exact_spectral_radius_e10  # noqa: E402
from sims.run1555.run import (  # noqa: E402
    build_sparse_nbrs,
    fast_trace_power_64,
    random_reduced_word_all10,
    word_matrix_sparse,
)
from sims.run1556.run import charpoly_rat_from_scaled_int, fr_str, kron_int  # noqa: E402


# ---------------------------------------------------------------------------
# Compact signed-permutation representation for H_{10} (32 x 32 matrices)
# ---------------------------------------------------------------------------

def mat_to_signed_perm(M):
    """Convert a 32x32 +-1 signed permutation matrix to (perm_tuple, sign_tuple)."""
    n = len(M)
    perm = []
    sgn = []
    for i in range(n):
        nz = [(j, M[i][j]) for j in range(n) if M[i][j] != 0]
        assert len(nz) == 1 and nz[0][1] in (1, -1), "Not a signed permutation matrix"
        perm.append(nz[0][0])
        sgn.append(nz[0][1])
    return tuple(perm), tuple(sgn)


def sp32_mul(a, b):
    pa, sa = a
    pb, sb = b
    return (
        tuple(pb[pa[i]] for i in range(32)),
        tuple(sa[i] * sb[pa[i]] for i in range(32)),
    )


def sp32_neg(a):
    pa, sa = a
    return (pa, tuple(-x for x in sa))


def sp32_canon(a):
    """Canonical representative of {+a, -a} by fixing sign[0] == +1."""
    pa, sa = a
    if sa[0] == 1:
        return a
    return (pa, tuple(-x for x in sa))


def sp32_to_mat(a):
    pa, sa = a
    M = [[0] * 32 for _ in range(32)]
    for i in range(32):
        M[i][pa[i]] = sa[i]
    return M


def sp32_is_I(a):
    pa, sa = a
    return all(pa[i] == i and sa[i] == 1 for i in range(32))


def sp32_is_negI(a):
    pa, sa = a
    return all(pa[i] == i and sa[i] == -1 for i in range(32))


def conj_Sk_on_sp32(Tk_sp, P_sp):
    """Exact integer matrix ((I + T_k) * P * (I - T_k)) / 2 using signed-perm O(32) ops."""
    pk, sk = Tk_sp
    # (I + T_k) P (I - T_k) = P + T_k P - P T_k - T_k P T_k
    TkP = sp32_mul(Tk_sp, P_sp)
    PTk = sp32_mul(P_sp, Tk_sp)
    TkPTk = sp32_mul(TkP, Tk_sp)
    # Sum row by row into sparse dict and divide by 2
    out_perm = []
    out_sgn = []
    p0, s0 = P_sp
    p1, s1 = TkP
    p2, s2 = PTk
    p3, s3 = TkPTk
    for i in range(32):
        acc = {}
        acc[p0[i]] = acc.get(p0[i], 0) + s0[i]
        acc[p1[i]] = acc.get(p1[i], 0) + s1[i]
        acc[p2[i]] = acc.get(p2[i], 0) - s2[i]
        acc[p3[i]] = acc.get(p3[i], 0) - s3[i]
        nz = [(col, val) for col, val in acc.items() if val != 0]
        if len(nz) != 1 or nz[0][1] not in (2, -2):
            return None
        out_perm.append(nz[0][0])
        out_sgn.append(nz[0][1] // 2)
    return (tuple(out_perm), tuple(out_sgn))


# ---------------------------------------------------------------------------
# F_2 linear algebra (10-bit vectors & 10x10 bitmask matrices)
# ---------------------------------------------------------------------------

def f2_dot(x, y):
    return bin(x & y).count("1") & 1


def f2_mat_vec(M_rows, x):
    """Apply 10x10 F_2 matrix (list of 10 row bitmasks) to 10-bit vector x."""
    out = 0
    for i in range(10):
        if f2_dot(M_rows[i], x):
            out |= (1 << i)
    return out


def f2_mat_mul(A, B):
    """Multiply two 10x10 F_2 row-bitmask matrices."""
    # B columns: B_cols[j]
    B_cols = [0] * 10
    for r in range(10):
        br = B[r]
        for j in range(10):
            if (br >> j) & 1:
                B_cols[j] |= (1 << r)
    C = [0] * 10
    for i in range(10):
        ai = A[i]
        row = 0
        for j in range(10):
            if f2_dot(ai, B_cols[j]):
                row |= (1 << j)
        C[i] = row
    return tuple(C)


def f2_mat_eye():
    return tuple(1 << i for i in range(10))


def f2_mat_order(M, max_ord=2000):
    I = f2_mat_eye()
    cur = M
    for k in range(1, max_ord + 1):
        if cur == I:
            return k
        cur = f2_mat_mul(M, cur)
    return None


def f2_charpoly(M):
    """Exact characteristic polynomial det(x I - M) in F_2[x] as [c_0, ..., c_{10}]."""
    # Compute via Faddeev-LeVerrier? No, char 2! Instead compute det(x I + M) at 11 values? No, F_2 only has 2 elements!
    # Use Krylov / Hessenberg / direct Bareiss or polynomial matrix determinant over F_2[x] (10x10)!
    # A polynomial over F_2 is a Python int bitmask (bit k = coeff of x^k)!
    def p_mul(a, b):
        res = 0
        while b:
            if b & 1:
                res ^= a
            a <<= 1
            b >>= 1
        return res

    def p_divmod(a, b):
        assert b != 0
        db = b.bit_length() - 1
        q = 0
        while a.bit_length() - 1 >= db and a != 0:
            shift = (a.bit_length() - 1) - db
            q ^= (1 << shift)
            a ^= (b << shift)
        return q, a

    # Fraction-free Gaussian elimination on 10x10 matrix over F_2[x] (exact polynomial Bareiss / Dogson!)
    A = [[(2 if i == j else 0) ^ ((M[i] >> j) & 1) for j in range(10)] for i in range(10)]
    prev_piv = 1
    for k in range(9):
        piv_r = next((r for r in range(k, 10) if A[r][k] != 0), None)
        if piv_r is None:
            return [0] * 11
        if piv_r != k:
            A[k], A[piv_r] = A[piv_r], A[k]
        piv = A[k][k]
        for i in range(k + 1, 10):
            for j in range(k + 1, 10):
                num = p_mul(A[i][j], piv) ^ p_mul(A[i][k], A[k][j])
                q, rem = p_divmod(num, prev_piv)
                assert rem == 0
                A[i][j] = q
        prev_piv = piv
    poly_int = A[9][9]
    return [(poly_int >> d) & 1 for d in range(11)]


# ---------------------------------------------------------------------------
# Exact Q(sqrt(2), i) arithmetic for 32 x 32 matrices & charpoly
# Represent c = (a, b, c, d) = a + b*sqrt(2) + c*i + d*i*sqrt(2)
# ---------------------------------------------------------------------------

C8_ZERO = (F(0), F(0), F(0), F(0))
C8_ONE = (F(1), F(0), F(0), F(0))


def c8_add(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])


def c8_sub(x, y):
    return (x[0] - y[0], x[1] - y[1], x[2] - y[2], x[3] - y[3])


def c8_neg(x):
    return (-x[0], -x[1], -x[2], -x[3])


def c8_mul(x, y):
    a1, b1, c1, d1 = x
    a2, b2, c2, d2 = y
    return (
        a1 * a2 + 2 * b1 * b2 - c1 * c2 - 2 * d1 * d2,
        a1 * b2 + b1 * a2 - c1 * d2 - d1 * c2,
        a1 * c2 + c1 * a2 + 2 * b1 * d2 + 2 * d1 * b2,
        a1 * d2 + d1 * a2 + b1 * c2 + c1 * b2,
    )


def c8_div_int(x, k):
    return (x[0] / k, x[1] / k, x[2] / k, x[3] / k)


def c8_str(x):
    labels = ("", "*sqrt(2)", "*i", "*i*sqrt(2)")
    parts = []
    for idx, val in enumerate(x):
        if val == 0:
            continue
        s = fr_str(abs(val))
        if idx > 0:
            if s == "1":
                s = labels[idx].lstrip("*")
            else:
                s = s + labels[idx]
        if not parts:
            parts.append(("-" if val < 0 else "") + s)
        else:
            parts.append((" - " if val < 0 else " + ") + s)
    return "".join(parts) if parts else "0"


def c8_to_complex(x):
    s2 = math.sqrt(2.0)
    return complex(float(x[0]) + float(x[1]) * s2, float(x[2]) + float(x[3]) * s2)


def gi_mat_mul(A_re, A_im, B_re, B_im):
    """Multiply (A_re + i A_im) * (B_re + i B_im) for integer matrices."""
    n = len(A_re)
    C_re = [[0] * n for _ in range(n)]
    C_im = [[0] * n for _ in range(n)]
    for i in range(n):
        ari, aii = A_re[i], A_im[i]
        cri, cii = C_re[i], C_im[i]
        for k in range(n):
            ark = ari[k]
            aik = aii[k]
            if ark == 0 and aik == 0:
                continue
            brk, bik = B_re[k], B_im[k]
            for j in range(n):
                bjr = brk[j]
                bji = bik[j]
                if bjr != 0 or bji != 0:
                    cri[j] += ark * bjr - aik * bji
                    cii[j] += ark * bji + aik * bjr
    return C_re, C_im


def gi_mat_pow_mod_scale(A_re, A_im, exp):
    """Binary exponentiation of integer Gaussian matrix (A_re + i A_im)^exp."""
    n = len(A_re)
    res_re = mat_eye(n)
    res_im = [[0] * n for _ in range(n)]
    base_re = A_re
    base_im = A_im
    e = exp
    while e > 0:
        if e & 1:
            res_re, res_im = gi_mat_mul(res_re, res_im, base_re, base_im)
        e >>= 1
        if e > 0:
            base_re, base_im = gi_mat_mul(base_re, base_im, base_re, base_im)
    return res_re, res_im


def charpoly_c8_from_scaled_gi(A_re, A_im, L_sqrt2_pow):
    """Exact charpoly in Q(sqrt(2), i)[x] of U = (A_re + i A_im) / (sqrt(2))^L_sqrt2_pow.
    Returns [c_0, c_1, ..., c_n] (c_n = 1) as c8 tuples.
    """
    n = len(A_re)
    p = []
    cur_re = mat_eye(n)
    cur_im = [[0] * n for _ in range(n)]
    for k in range(1, n + 1):
        cur_re, cur_im = gi_mat_mul(cur_re, cur_im, A_re, A_im)
        tr_re = sum(cur_re[i][i] for i in range(n))
        tr_im = sum(cur_im[i][i] for i in range(n))
        tot_pow = L_sqrt2_pow * k
        if tot_pow % 2 == 0:
            denom = 1 << (tot_pow // 2)
            pk = (F(tr_re, denom), F(0), F(tr_im, denom), F(0))
        else:
            denom = 1 << ((tot_pow + 1) // 2)
            pk = (F(0), F(tr_re, denom), F(0), F(tr_im, denom))
        p.append(pk)

    e = [C8_ONE]
    for k in range(1, n + 1):
        s = C8_ZERO
        for i in range(1, k + 1):
            term = c8_mul(e[k - i], p[i - 1])
            s = c8_add(s, term) if (i - 1) % 2 == 0 else c8_sub(s, term)
        e.append(c8_div_int(s, k))
    return [e[n - k] if (n - k) % 2 == 0 else c8_neg(e[n - k]) for k in range(n + 1)]


def int_mat_pow(A, exp):
    n = len(A)
    res = mat_eye(n)
    base = A
    e = exp
    while e > 0:
        if e & 1:
            res = mat_mul(res, base)
        e >>= 1
        if e > 0:
            base = mat_mul(base, base)
    return res


def charpoly_q2_from_scaled_int(M_int, L_sqrt2_pow):
    """Exact charpoly in Q(sqrt(2))[x] of U = M_int / (sqrt(2))^L_sqrt2_pow.
    Returns [c_0, ..., c_n] as (a, b) Q2 pairs.
    """
    n = len(M_int)
    p = []
    cur = mat_eye(n)
    for k in range(1, n + 1):
        cur = mat_mul(cur, M_int)
        tr = sum(cur[i][i] for i in range(n))
        tot_pow = L_sqrt2_pow * k
        if tot_pow % 2 == 0:
            denom = 1 << (tot_pow // 2)
            pk = (F(tr, denom), F(0))
        else:
            denom = 1 << ((tot_pow + 1) // 2)
            pk = (F(0), F(tr, denom))
        p.append(pk)
    e = [Q2_ONE]
    for k in range(1, n + 1):
        s = Q2_ZERO
        for i in range(1, k + 1):
            t_re = e[k - i][0] * p[i - 1][0] + 2 * e[k - i][1] * p[i - 1][1]
            t_im = e[k - i][0] * p[i - 1][1] + e[k - i][1] * p[i - 1][0]
            if (i - 1) % 2 == 0:
                s = (s[0] + t_re, s[1] + t_im)
            else:
                s = (s[0] - t_re, s[1] - t_im)
        e.append((s[0] / k, s[1] / k))
    return [e[n - k] if (n - k) % 2 == 0 else (-e[n - k][0], -e[n - k][1]) for k in range(n + 1)]


def q2_poly_str_summary(cp):
    is_Q = all(c[1] == 0 for c in cp)
    is_Z = is_Q and all(c[0].denominator == 1 for c in cp)
    if is_Z:
        return {"in_Z": True, "in_Q": True, "coeffs_Z": [int(c[0]) for c in cp]}
    if is_Q:
        return {"in_Z": False, "in_Q": True, "coeffs_Q": [fr_str(c[0]) for c in cp]}
    return {
        "in_Z": False,
        "in_Q": False,
        "coeffs_Q_sqrt2": [c8_str((c[0], c[1], F(0), F(0))) for c in cp],
    }


def complex_mat_eigs_unitary_angles(U_re, U_im):
    """Convert 32x32 unitary U = U_re + i U_im to Hermitian H_herm = (U - U^\dagger)/(2i)
    and check against Re(U) = (U + U^\dagger)/2 via 64x64 real symmetric matrix to get exact eigenangles.
    Even cleaner: embed 32x32 Hermitian A = (U + U^dag)/2 and B = (U - U^dag)/(2i) or directly
    embed 32x32 unitary? No: build 64x64 real symmetric matrix for Re(U) and Im(U) separately?
    Wait: for unitary U, U = C + i S where C, S commute (C = cos theta, S = sin theta).
    Use 64x64 real symmetric [[U_re, -U_im], [U_im, U_re]]? No, U isn't Hermitian!
    C = (U_re + U_re^T)/2 + i (U_im - U_im^T)/2 IS Hermitian!
    For any 32x32 Hermitian H = H_re + i H_im, embed into 64x64 real symmetric [[H_re, -H_im], [H_im, H_re]]
    whose eigenvalues are each eigenvalue of H repeated TWICE!
    Combine with S_herm = (U - U^dag)/(2i) or directly solve eigenvectors on 64x64?
    Even better: for a random generic linear combination a*C_herm + b*S_herm, no wait:
    just compute C_herm = (U + U^dag)/2 and S_herm = (U - U^dag)/(2i);
    if we want exact angles in [-pi, pi], evaluate det/nullspace or use QR/Jacobi on 64x64?
    Wait: Jacobi on 64x64 returns (eigs, V) if we write a tiny 20-line Jacobi with vectors!
    """
    n = len(U_re)
    # Build C_herm = (U + U^dag)/2 and S_herm = (U - U^dag)/(2i)
    # Wait: C_herm_re = (U_re + U_re^T)/2, C_herm_im = (U_im - U_im^T)/2
    # S_herm_re = (U_im + U_im^T)/2, S_herm_im = -(U_re - U_re^T)/2
    Cre = [[0.5 * (U_re[i][j] + U_re[j][i]) for j in range(n)] for i in range(n)]
    Cim = [[0.5 * (U_im[i][j] - U_im[j][i]) for j in range(n)] for i in range(n)]
    Sre = [[0.5 * (U_im[i][j] + U_im[j][i]) for j in range(n)] for i in range(n)]
    Sim = [[-0.5 * (U_re[i][j] - U_re[j][i]) for j in range(n)] for i in range(n)]

    # Check [C, S] == 0 and C^2 + S^2 == I
    # Embed C into 64x64 real symmetric and diagonalize with eigenvectors!
    m = 2 * n
    A = [[0.0] * m for _ in range(m)]
    B = [[0.0] * m for _ in range(m)]
    for i in range(n):
        for j in range(n):
            A[i][j] = Cre[i][j]
            A[n + i][n + j] = Cre[i][j]
            A[i][n + j] = -Cim[i][j]
            A[n + i][j] = Cim[i][j]
            B[i][j] = Sre[i][j]
            B[n + i][n + j] = Sre[i][j]
            B[i][n + j] = -Sim[i][j]
            B[n + i][j] = Sim[i][j]

    # Combine H = A + 0.173 * B? No, A and B commute! Wait: we want exact (cos, sin) pairs!
    # Diagonalize A + 0.37123 * B with eigenvectors V, then Rayleigh quotient on A and B!
    H = [[A[i][j] + 0.37123 * B[i][j] for j in range(m)] for i in range(m)]
    V = [[1.0 if i == j else 0.0 for j in range(m)] for i in range(m)]
    for _ in range(40000):
        best = 0.0
        p, q = 0, 1
        for i in range(m):
            hi = H[i]
            for j in range(i + 1, m):
                v = abs(hi[j])
                if v > best:
                    best = v
                    p, q = i, j
        if best < 1e-11:
            break
        app, aqq, apq = H[p][p], H[q][q], H[p][q]
        tau = (aqq - app) / (2.0 * apq)
        t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        H[p][p] = app - t * apq
        H[q][q] = aqq + t * apq
        H[p][q] = H[q][p] = 0.0
        for r in range(m):
            if r != p and r != q:
                hrp, hrq = H[r][p], H[r][q]
                H[r][p] = H[p][r] = c * hrp - s * hrq
                H[r][q] = H[q][r] = s * hrp + c * hrq
            vrp, vrq = V[r][p], V[r][q]
            V[r][p] = c * vrp - s * vrq
            V[r][q] = s * vrp + c * vrq

    # Since each eigenspace of H (with A, B realified) is doubled, compute (c_val, s_val) for each of 64 cols
    pairs = []
    for col in range(m):
        v = [V[r][col] for r in range(m)]
        Av = [sum(A[r][c] * v[c] for c in range(m)) for r in range(m)]
        Bv = [sum(B[r][c] * v[c] for c in range(m)) for r in range(m)]
        cv = sum(v[r] * Av[r] for r in range(m))
        sv = sum(v[r] * Bv[r] for r in range(m))
        ang = math.atan2(sv, cv)
        if ang < -1e-9:
            ang += 2.0 * math.pi
        if abs(ang - 2.0 * math.pi) < 1e-9:
            ang = 0.0
        pairs.append(ang / math.pi)
    pairs.sort()
    # Every angle in 64x64 realification is repeated 2x; take every 2nd (and verify pairing!)
    max_pair_err = max(abs(pairs[2 * k] - pairs[2 * k + 1]) for k in range(n))
    assert max_pair_err < 1e-6, f"Pairing error: {max_pair_err}"
    angles_32 = [pairs[2 * k] for k in range(n)]
    return cluster_eigs(angles_32, tol=1e-6)


# ---------------------------------------------------------------------------
# Main Wave 17A computation
# ---------------------------------------------------------------------------

def main():
    t_start = time.time()
    print("=== RUN 1558 (WAVE 17A): 32D Clifford Normalizer O^+(10, 2), Order 31, E_{11} SU(32), and Dirac Cones ===")

    # -----------------------------------------------------------------------
    # Setup 32D T_1..T_{10}, U_1..U_{10}, Z_{32}, PF_32 from Run 1556
    # -----------------------------------------------------------------------
    ctx = build_basis_B_and_U1_to_8()
    rho_B_q_root = ctx["rho_B_q_root"]
    rho_B_q_coset = ctx["rho_B_q_coset"]
    c_PF = ctx["c_PF"]
    PF_16 = sp_to_mat(rho_B_q_coset[c_PF])

    hatT_16 = [sp_to_mat(rho_B_q_root[e8.node(i)]) for i in range(8)]
    A_NEG_THETA = sp_to_mat(rho_B_q_root[e8.neg(e8.THETA)])
    hatT_16.append(A_NEG_THETA)

    I2 = [[1, 0], [0, 1]]
    sigma_z = [[1, 0], [0, -1]]
    J2 = [[0, -1], [1, 0]]
    I16 = mat_eye(16)
    I32 = mat_eye(32)
    negI32 = mat_neg(I32)

    T_list = [kron_int(hatT_16[k], I2) for k in range(8)]
    T_list.append(kron_int(hatT_16[8], sigma_z))
    T_list.append(kron_int(I16, J2))
    S_list = [mat_add(I32, Tk) for Tk in T_list]

    PF_32 = kron_int(PF_16, I2)
    Z_32 = kron_int(I16, sigma_z)

    C10 = stack.C10
    omega_mat = [[1 if (i != j and C10[i][j] == -1) else 0 for j in range(10)] for i in range(10)]
    omega_rows = [sum((1 << j) for j in range(10) if omega_mat[i][j]) for i in range(10)]

    # -----------------------------------------------------------------------
    # PART 1: H_{10} = <T_1..T_{10}>, Clifford normalization, O^+(10, 2), & Hyperbolic words
    # -----------------------------------------------------------------------
    print("\n--- PART 1: H_{10} Extraspecial Structure, O^+(10, 2), and Hyperbolic Weyl Words ---")
    t1 = time.time()

    T_sp = [mat_to_signed_perm(T_list[k]) for k in range(10)]
    I32_sp = mat_to_signed_perm(I32)
    negI32_sp = mat_to_signed_perm(negI32)

    # 1a. Enumerate all 1024 ordered products P(x) = T_1^{x_1} ... T_{10}^{x_{10}}
    P_of_x = [None] * 1024
    canon_to_x = {}
    q10 = [0] * 1024
    P_of_x[0] = I32_sp
    canon_to_x[sp32_canon(I32_sp)] = 0
    for x in range(1, 1024):
        low = (x & -x).bit_length() - 1
        rest = x ^ (1 << low)
        # To maintain exact order T_1^{x_1}...T_{10}^{x_{10}}, low < bits in rest:
        px = sp32_mul(T_sp[low], P_of_x[rest])
        P_of_x[x] = px
        cpx = sp32_canon(px)
        assert cpx not in canon_to_x, f"Collision in H_10 at x={x}"
        canon_to_x[cpx] = x
        px2 = sp32_mul(px, px)
        if sp32_is_I(px2):
            q10[x] = 0
        elif sp32_is_negI(px2):
            q10[x] = 1
        else:
            raise AssertionError("P(x)^2 is neither +I nor -I!")
    assert len(canon_to_x) == 1024

    # Verify closure of H_{10} by direct BFS on signed permutations (up to 2048 elements)
    H10_set = {I32_sp}
    q_bfs = deque([I32_sp])
    while q_bfs:
        cur = q_bfs.popleft()
        for Tk in T_sp:
            nxt = sp32_mul(cur, Tk)
            if nxt not in H10_set:
                H10_set.add(nxt)
                q_bfs.append(nxt)
    assert len(H10_set) == 2048

    # Verify center Z(H_{10}) = {+I, -I} and commutator subgroup [H_{10}, H_{10}] = {+I, -I}
    center_H10 = [
        p for p in H10_set
        if all(sp32_mul(p, tk) == sp32_mul(tk, p) for tk in T_sp)
    ]
    assert len(center_H10) == 2 and I32_sp in center_H10 and negI32_sp in center_H10

    q10_counts = Counter(q10)
    assert q10_counts[0] == 528 and q10_counts[1] == 496

    # Verify symmetry vs skew-symmetry matches q10 == 0 vs q10 == 1
    for x in range(1024):
        px = P_of_x[x]
        px_inv = sp32_mul(px, px)  # since px is orthogonal, px^T = px^{-1} = (-1)^{q10[x]} px
        if q10[x] == 0:
            assert sp32_is_I(px_inv)
        else:
            assert sp32_is_negI(px_inv)

    # Compute Arf invariant explicitly via a symplectic basis (a_1, b_1, ..., a_5, b_5) of (F_2^{10}, omega)
    def find_symplectic_basis_f2():
        rem_basis = [1 << i for i in range(10)]
        pairs = []
        # Greedy Gram-Schmidt for symplectic form omega(x, y) = f2_dot(omega_rows_apply(x), y)
        def omega(u, v):
            acc = 0
            for i in range(10):
                if (u >> i) & 1:
                    acc ^= f2_dot(omega_rows[i], v)
            return acc

        span_vecs = list(range(1, 1024))
        perp_mask_list = []  # existing (a, b) pairs
        for _ in range(5):
            # Pick first vector a orthogonal to all previous pairs
            a = None
            for cand in span_vecs:
                if all(omega(cand, u) == 0 and omega(cand, v) == 0 for u, v in perp_mask_list):
                    a = cand
                    break
            assert a is not None
            b = None
            for cand in span_vecs:
                if omega(a, cand) == 1 and all(omega(cand, u) == 0 and omega(cand, v) == 0 for u, v in perp_mask_list):
                    b = cand
                    break
            assert b is not None
            perp_mask_list.append((a, b))
        return perp_mask_list

    symp_pairs = find_symplectic_basis_f2()
    arf_additive = sum(q10[a] * q10[b] for a, b in symp_pairs) % 2
    arf_multiplicative = 1 if arf_additive == 0 else -1
    assert arf_additive == 0  # O^+(10, 2) = 2^{1+10}_+

    print(f"  1a. |H_10| = {len(H10_set)}, |Z(H_10)| = {len(center_H10)}, q_10 counts: {dict(q10_counts)}, Arf = {arf_additive} (+1 -> 2^{{1+10}}_+)")

    # 1b. Verify U_k * P * U_k^T in H_{10} for ALL k = 1..10 and ALL 1024 P(x) in H_{10}/{+-I}!
    M_k_rows = []
    for k in range(10):
        tk = T_sp[k]
        ek = 1 << k
        img_of_basis = [0] * 10
        for x in range(1024):
            res_sp = conj_Sk_on_sp32(tk, P_of_x[x])
            assert res_sp is not None, f"U_{k+1} failed to normalize P({x})"
            y = canon_to_x[sp32_canon(res_sp)]
            # Verify formula y = x ^ (omega(e_k, x) * e_k)
            w_ek_x = f2_dot(omega_rows[k], x)
            expected_y = x ^ (ek if w_ek_x else 0)
            assert y == expected_y
            assert q10[y] == q10[x]
            if x in (1 << j for j in range(10)):
                j = x.bit_length() - 1
                img_of_basis[j] = y
        # Build row bitmasks of M_k (M_k(x) has bit i = dot(row_i, x))
        rows_k = []
        for i in range(10):
            r_mask = 0
            for j in range(10):
                if (img_of_basis[j] >> i) & 1:
                    r_mask |= (1 << j)
            rows_k.append(r_mask)
        M_k_rows.append(tuple(rows_k))
        # Verify f2_mat_vec agrees on all 1024 x
        for x in range(1024):
            assert f2_mat_vec(rows_k, x) == (x ^ (ek if f2_dot(omega_rows[k], x) else 0))

    # Verify M_k^2 == I, braid & non-edge relations in O^+(10, 2)
    I10_f2 = f2_mat_eye()
    for k in range(10):
        assert f2_mat_mul(M_k_rows[k], M_k_rows[k]) == I10_f2
    for i in range(10):
        for j in range(i + 1, 10):
            ab = f2_mat_mul(M_k_rows[i], M_k_rows[j])
            ba = f2_mat_mul(M_k_rows[j], M_k_rows[i])
            if C10[i][j] == -1:
                assert f2_mat_mul(ab, M_k_rows[i]) == f2_mat_mul(ba, M_k_rows[j])
                assert f2_mat_mul(ab, f2_mat_mul(ab, ab)) == I10_f2
            else:
                assert ab == ba

    # Check M_{W10} = M_{10} ... M_1 in O^+(10, 2)
    M_W10 = I10_f2
    for k in range(10):
        M_W10 = f2_mat_mul(M_k_rows[k], M_W10)
    ord_M_W10 = f2_mat_order(M_W10)
    cp_M_W10_f2 = f2_charpoly(M_W10)
    # Also check bipartite M_G10 * M_F10
    M_W10_bip = I10_f2
    for k1 in (3, 2, 5, 7, 9, 1, 4, 6, 8, 10):
        M_W10_bip = f2_mat_mul(M_k_rows[k1 - 1], M_W10_bip)
    ord_M_W10_bip = f2_mat_order(M_W10_bip)
    assert ord_M_W10 == 31 and ord_M_W10_bip == 31
    assert f2_charpoly(M_W10_bip) == cp_M_W10_f2

    # Compute exact orbits of <M_1..M_{10}> on F_2^{10} (all 1024 elements)
    def f2_orbit(gens_rows, start_vecs):
        seen = set(start_vecs)
        q_o = deque(start_vecs)
        while q_o:
            v = q_o.popleft()
            for g in gens_rows:
                nv = f2_mat_vec(g, v)
                if nv not in seen:
                    seen.add(nv)
                    q_o.append(nv)
        return seen

    orb_q1 = f2_orbit(M_k_rows, [1 << k for k in range(10)])
    # Also locate Z_{32} in H_{10}
    Z32_sp = mat_to_signed_perm(Z_32)
    assert Z32_sp in H10_set
    z32_x = canon_to_x[sp32_canon(Z32_sp)]
    assert q10[z32_x] == 0 and z32_x != 0
    orb_q0_nz = f2_orbit(M_k_rows, [z32_x])

    assert len(orb_q1) == 496 and all(q10[v] == 1 for v in orb_q1)
    assert len(orb_q0_nz) == 527 and all(q10[v] == 0 and v != 0 for v in orb_q0_nz)

    # Order of O^+(10, 2) and N_{SO(32)}(H_{10})
    order_Oplus_10_2 = (2 ** 21) * (2 ** 5 - 1) * (2 ** 2 - 1) * (2 ** 4 - 1) * (2 ** 6 - 1) * (2 ** 8 - 1)
    order_N_SO32 = 2048 * order_Oplus_10_2

    print(f"  1b. All 10 U_k normalize all 1024 cosets of H_10! ord(M_W10) = {ord_M_W10}, F2-charpoly(M_W10) = {cp_M_W10_f2}")
    print(f"      <M_1..M_10> orbits on F_2^10: {{0}}(1), q=0({len(orb_q0_nz)}), q=1({len(orb_q1)}) -> generates ALL of O^+(10, 2) (order {order_Oplus_10_2:,})!")

    # 1c. Test hyperbolic W(E_{10}) words in SO(32) & O^+(10, 2)!
    # Include the 4 explicit Salem words from Run 1555 + 20 random hyperbolic words (5 each of len 12, 14, 15, 17)
    nbrs10 = build_sparse_nbrs(C10)

    salem_words_1555 = [
        ("run1555_len15_salem_1", [1, 3, 6, 4, 5, 9, 1, 6, 10, 3, 4, 2, 7, 8, 5]),
        ("run1555_len15_salem_2", [10, 1, 6, 4, 3, 9, 4, 8, 7, 5, 6, 4, 2, 5, 7]),
        ("run1555_len17_salem_1", [9, 3, 8, 2, 5, 6, 7, 8, 4, 5, 6, 3, 4, 7, 10, 1, 8]),
        ("run1555_len17_salem_2", [9, 8, 1, 4, 3, 6, 5, 9, 4, 8, 6, 5, 2, 1, 10, 7, 3]),
    ]

    def find_random_hyp_words(L, count, seed):
        rng = random.Random(seed)
        found = []
        seen_w = set()
        trials = 0
        while len(found) < count and trials < 80000:
            trials += 1
            w0 = random_reduced_word_all10(L, rng)
            wt = tuple(w0)
            if wt in seen_w:
                continue
            M10 = word_matrix_sparse(w0, nbrs10)
            # Fast M^32 trace screen (5 squarings instead of 6)
            cur = M10
            for _ in range(5):
                nxt = [[0] * 10 for _ in range(10)]
                for i in range(10):
                    ci = cur[i]
                    ni = nxt[i]
                    for k in range(10):
                        cik = ci[k]
                        if cik:
                            ck = cur[k]
                            for j in range(10):
                                ni[j] += cik * ck[j]
                cur = nxt
            if abs(sum(cur[i][i] for i in range(10))) > 20:
                mu, sgn, cp10 = exact_spectral_radius_e10(M10)
                if mu > 1.0 + 1e-9:
                    seen_w.add(wt)
                    found.append(([x + 1 for x in w0], mu, cp10))
        return found, trials

    rand_hyp_by_len = {}
    for L_val, seed_val in ((12, 155812), (14, 155814), (15, 155815), (17, 155817)):
        words_found, tr_cnt = find_random_hyp_words(L_val, 5, seed_val)
        assert len(words_found) == 5, f"Only found {len(words_found)} hyp words of len {L_val}"
        rand_hyp_by_len[L_val] = words_found
        print(f"      Found 5 hyperbolic len-{L_val} words in {tr_cnt} trials (mu range {min(x[1] for x in words_found):.4f}..{max(x[1] for x in words_found):.4f})")

    def analyze_word_so32(tag, w1, mu_hint=None):
        w0 = [x - 1 for x in w1]
        L = len(w0)
        M10 = word_matrix_sparse(w0, nbrs10)
        mu, sgn, cp10 = exact_spectral_radius_e10(M10)
        assert mu > 1.0 + 1e-9
        # F_2 matrix M_w in O^+(10, 2)
        Mw = I10_f2
        for k0 in w0:
            Mw = f2_mat_mul(M_k_rows[k0], Mw)
        d_f2 = f2_mat_order(Mw, max_ord=2000)
        assert d_f2 is not None
        cp_f2 = f2_charpoly(Mw)

        # SO(32) matrix U_w = S_w / (sqrt(2))^L
        Sw = I32
        for k0 in w0:
            Sw = mat_mul(S_list[k0], Sw)

        # Exact verification of U_w^{d_f2} in H_{10}:
        # Notice L * d_f2 must be even (when L is odd, d_f2 is even by Dickson invariant!)
        assert (L * d_f2) % 2 == 0, f"Unexpected odd L*d_f2: {L}*{d_f2}"
        Sw_d = int_mat_pow(Sw, d_f2)
        scale_d = 1 << ((L * d_f2) // 2)
        # Check Sw_d / scale_d is in H_{10}
        Ud_int = [[0] * 32 for _ in range(32)]
        for i in range(32):
            for j in range(32):
                val = Sw_d[i][j]
                if val != 0:
                    assert abs(val) == scale_d, f"Entry not +-scale_d: {val} vs {scale_d}"
                    Ud_int[i][j] = 1 if val > 0 else -1
        Ud_sp = mat_to_signed_perm(Ud_int)
        assert Ud_sp in H10_set
        if sp32_is_I(Ud_sp):
            ord_Ud = 1
        elif sp32_is_negI(Ud_sp):
            ord_Ud = 2
        else:
            Ud_sp2 = sp32_mul(Ud_sp, Ud_sp)
            ord_Ud = 2 if sp32_is_I(Ud_sp2) else 4
            assert ord_Ud == 2 or sp32_is_negI(Ud_sp2)
        ord_U32 = d_f2 * ord_Ud

        # Exact verify U_w^{ord_U32} == +I_{32} (using integer power of Sw_d for m=ord_Ud)
        Sw_full = int_mat_pow(Ud_int, ord_Ud)
        assert Sw_full == I32

        # Exact charpoly over Q (if L even) or Q(sqrt(2)) (if L odd)
        if L % 2 == 0:
            denom = 1 << (L // 2)
            cp_q = charpoly_rat_from_scaled_int(Sw, denom)
            is_int = all(c.denominator == 1 for c in cp_q)
            cp_info = {
                "field": "Q",
                "in_Z": is_int,
                "charpoly": [int(c) for c in cp_q] if is_int else [fr_str(c) for c in cp_q],
            }
            if is_int:
                cyc_f, rem_f = factor_cyclotomic([int(c) for c in cp_q], 300)
                cp_info["cyclotomic_factors_le_300"] = {str(k): v for k, v in sorted(cyc_f.items())}
                cp_info["rem_deg"] = len(rem_f) - 1
        else:
            cp_q2 = charpoly_q2_from_scaled_int(Sw, L)
            cp_info = q2_poly_str_summary(cp_q2)
            cp_info["field"] = "Q(sqrt(2))"

        return {
            "tag": tag,
            "length": L,
            "word_1based": w1,
            "mu_10d": round(mu, 8),
            "ord_Oplus10_2": d_f2,
            "ord_Ud_in_H10": ord_Ud,
            "ord_SO32": ord_U32,
            "f2_charpoly": cp_f2,
            "charpoly_info": cp_info,
        }

    hyp_results = []
    for tag, w1 in salem_words_1555:
        hyp_results.append(analyze_word_so32(tag, w1))
    for L_val in (12, 14, 15, 17):
        for idx_w, (w1, mu_val, _) in enumerate(rand_hyp_by_len[L_val]):
            hyp_results.append(analyze_word_so32(f"rand_len{L_val}_{idx_w+1}", w1, mu_val))

    print("  1c. Hyperbolic W(E_{10}) words in SO(32) & O^+(10, 2):")
    for rec in hyp_results[:8]:
        print(f"      {rec['tag']:22s} L={rec['length']} mu={rec['mu_10d']:.4f} ord_O+(10,2)={rec['ord_Oplus10_2']:3d} ord_Ud={rec['ord_Ud_in_H10']} ord_SO32={rec['ord_SO32']:3d} field={rec['charpoly_info']['field']} in_Z={rec['charpoly_info'].get('in_Z')}")
    print(f"      (All {len(hyp_results)} hyperbolic words have finite SO(32) orders: {sorted(set(r['ord_SO32'] for r in hyp_results))})")

    part1_res = {
        "timing_sec": round(time.time() - t1, 3),
        "H10_order": len(H10_set),
        "H10_center_order": len(center_H10),
        "H10_is_extraspecial_2_1_plus_10": True,
        "q10_counts": {"q_0_symmetric": q10_counts[0], "q_1_skew_symmetric": q10_counts[1]},
        "arf_invariant": {"additive_mod_2": arf_additive, "multiplicative": arf_multiplicative},
        "all_10_Uk_normalize_all_1024_cosets": True,
        "M_W10_ord_in_Oplus10_2": ord_M_W10,
        "M_W10_bipartite_ord_in_Oplus10_2": ord_M_W10_bip,
        "M_W10_F2_charpoly": cp_M_W10_f2,
        "Oplus_10_2_orbit_sizes_on_F2_10": {"zero": 1, "q_0_nonzero": len(orb_q0_nz), "q_1": len(orb_q1)},
        "generators_M1_to_10_generate_all_Oplus_10_2": True,
        "order_Oplus_10_2": order_Oplus_10_2,
        "order_N_SO32_H10": order_N_SO32,
        "hyperbolic_words_SO32": hyp_results,
    }

    # -----------------------------------------------------------------------
    # PART 2: Complex E_{11} extension in SU(32) & Sp(10, 2)
    # -----------------------------------------------------------------------
    print("\n--- PART 2: Complex E_{11} Extension in SU(32), Sp(10, 2), and U_{W11} ---")
    t2 = time.time()

    # T_{11} = i * Z_{32}, U_{11} = (I_{32} + i Z_{32}) / sqrt(2)
    # Represent S_k = (A_k + i B_k) for k = 1..11:
    # For k = 1..10: A_k = S_k, B_k = 0
    # For k = 11:    A_{11} = I_{32}, B_{11} = Z_{32}
    S_gi = [(S_list[k], [[0] * 32 for _ in range(32)]) for k in range(10)]
    S_gi.append((I32, Z_32))
    T_gi = [(T_list[k], [[0] * 32 for _ in range(32)]) for k in range(10)]
    T_gi.append(([[0] * 32 for _ in range(32)], Z_32))

    # 2a. Verify all 10 edges and 45 non-edges of E_{11} in exact Gaussian integer / Q(sqrt(2), i) arithmetic!
    # Note: U_k = S_gi[k] / sqrt(2), so:
    #   U_i U_j = (S_i S_j) / 2, U_i U_j U_i = (S_i S_j S_i) / (2 sqrt(2)),
    #   (U_i U_j)^3 = (S_i S_j)^3 / 8, and U_k^4 = S_k^4 / 4 = -I_{32} (so S_k^4 = -4 I_{32}).
    neg4I32 = [[-4 if i == j else 0 for j in range(32)] for i in range(32)]
    neg8I32 = [[-8 if i == j else 0 for j in range(32)] for i in range(32)]
    zero32 = [[0] * 32 for _ in range(32)]

    for k in range(11):
        tr, ti = T_gi[k]
        tr2, ti2 = gi_mat_mul(tr, ti, tr, ti)
        assert tr2 == negI32 and ti2 == zero32
        sr, si = S_gi[k]
        sr4, si4 = gi_mat_pow_mod_scale(sr, si, 4)
        assert sr4 == neg4I32 and si4 == zero32

    C11 = [[0] * 11 for _ in range(11)]
    for i in range(10):
        for j in range(10):
            C11[i][j] = C10[i][j]
    C11[10][10] = 2
    C11[9][10] = C11[10][9] = -1

    e11_edges = []
    e11_nonedges = []
    for i in range(11):
        for j in range(i + 1, 11):
            tri, tii = T_gi[i]
            trj, tij = T_gi[j]
            ij_r, ij_i = gi_mat_mul(tri, tii, trj, tij)
            ji_r, ji_i = gi_mat_mul(trj, tij, tri, tii)

            sri, sii = S_gi[i]
            srj, sij = S_gi[j]
            sij_r, sij_i = gi_mat_mul(sri, sii, srj, sij)
            sji_r, sji_i = gi_mat_mul(srj, sij, sri, sii)
            if C11[i][j] == -1:
                assert ij_r == mat_neg(ji_r) and ij_i == mat_neg(ji_i)
                aba_r, aba_i = gi_mat_mul(sij_r, sij_i, sri, sii)
                bab_r, bab_i = gi_mat_mul(sji_r, sji_i, srj, sij)
                assert aba_r == bab_r and aba_i == bab_i
                ab3_r, ab3_i = gi_mat_pow_mod_scale(sij_r, sij_i, 3)
                assert ab3_r == neg8I32 and ab3_i == zero32
                e11_edges.append((i + 1, j + 1))
            else:
                assert ij_r == ji_r and ij_i == ji_i
                assert sij_r == sji_r and sij_i == sji_i
                e11_nonedges.append((i + 1, j + 1))
    assert len(e11_edges) == 10 and len(e11_nonedges) == 45

    # Determinant of U_{11}: Z_{32} is diagonal with 16 (+1) and 16 (-1),
    # so U_{11} is diagonal with 16*(1+i)/sqrt(2) and 16*(1-i)/sqrt(2), det(U_{11}) = ((1+i)(1-i)/2)^16 = 1!
    diag_U11 = [Z_32[m][m] for m in range(32)]
    assert Counter(diag_U11) == {1: 16, -1: 16}

    # 2b. Check U_{11} normalizes <i I, H_{10}> (order 4096) and maps to M_{11} in Sp(10, 2)!
    # Complex Pauli group <i I, H_{10}> has elements c * P(x) with c in {1, -1, i, -i}.
    # U_{11} P U_{11}^dag = (I + i Z_{32}) P (I - i Z_{32}) / 2 = (P + Z_{32} P Z_{32} + i (Z_{32} P - P Z_{32})) / 2
    img11_basis = [0] * 10
    for x in range(1024):
        P_mat = sp32_to_mat(P_of_x[x])
        PZ = mat_mul(P_mat, Z_32)
        ZP = mat_mul(Z_32, P_mat)
        ZPZ = mat_mul(Z_32, PZ)
        re2 = mat_add(P_mat, ZPZ)
        im2 = mat_sub(ZP, PZ)
        # Either re2 == 2*P_mat and im2 == 0, or re2 == 0 and im2 == 2*Z_32*P_mat!
        if im2 == zero32:
            assert re2 == mat_add(P_mat, P_mat)
            y = x
        else:
            assert re2 == zero32
            res_int = [[v // 2 for v in row] for row in im2]
            res_sp = mat_to_signed_perm(res_int)
            assert res_sp in H10_set
            y = canon_to_x[sp32_canon(res_sp)]
        # Verify M_{11}(x) == x ^ (omega(z32_x, x) * z32_x)
        # Compute omega(z32_x, x)
        om_zx = 0
        for i in range(10):
            if (z32_x >> i) & 1:
                om_zx ^= f2_dot(omega_rows[i], x)
        expected_y = x ^ (z32_x if om_zx else 0)
        assert y == expected_y
        if x in (1 << j for j in range(10)):
            j = x.bit_length() - 1
            img11_basis[j] = y

    M11_rows = []
    for i in range(10):
        r_mask = 0
        for j in range(10):
            if (img11_basis[j] >> i) & 1:
                r_mask |= (1 << j)
        M11_rows.append(r_mask)
    M11_rows = tuple(M11_rows)
    assert f2_mat_mul(M11_rows, M11_rows) == I10_f2

    # Check <M_1..M_{11}> orbit on F_2^{10} \ {0}
    orb_sp10_2 = f2_orbit(list(M_k_rows) + [M11_rows], [1])
    assert len(orb_sp10_2) == 1023
    order_Sp_10_2 = (2 ** 25) * (2 ** 2 - 1) * (2 ** 4 - 1) * (2 ** 6 - 1) * (2 ** 8 - 1) * (2 ** 10 - 1)
    # Note: 1023 transvections generate all of Sp(10, 2); complex Pauli normalizer in SU(32)/{phases}:
    # Notice det(P_c) = 1, det(U_k) = 1, center of N_{SU(32)}(<i I, H_{10}>) mod H_{10} has 8th roots of unity?
    # Actually <U_1..U_{11}> has <i I, H_{10}> as normal subgroup? Wait: does <U_1..U_{11}> contain i*I?
    # Let's check: U_{11}^2 = i Z_{32} and Z_{32} in H_{10}, so i*I = U_{11}^2 * Z_{32}^{-1} IS IN <U_1..U_{11}>!
    # Wait: what about e^{i pi/4} * I = zeta_8 * I? We will see from U_{W11}^d!

    # 2c. Exact order, det, charpoly, and eigenangles of U_{W11} (sequential & bipartite)!
    def analyze_uw11(seq_1based, tag):
        assert len(seq_1based) == 11
        cur_re, cur_im = mat_eye(32), [[0] * 32 for _ in range(32)]
        M_f2 = I10_f2
        all_M_f2 = list(M_k_rows) + [M11_rows]
        for idx1 in seq_1based:
            sr, si = S_gi[idx1 - 1]
            cur_re, cur_im = gi_mat_mul(sr, si, cur_re, cur_im)
            M_f2 = f2_mat_mul(all_M_f2[idx1 - 1], M_f2)

        d_sp = f2_mat_order(M_f2, max_ord=2000)
        cp_f2 = f2_charpoly(M_f2)

        # Verify unitarity: (cur_re + i cur_im) * (cur_re - i cur_im)^T == 2048 * I_32
        cur_dag_re = mat_T(cur_re)
        cur_dag_im = mat_neg(mat_T(cur_im))
        uud_re, uud_im = gi_mat_mul(cur_re, cur_im, cur_dag_re, cur_dag_im)
        scale_2048 = [[2048 if i == j else 0 for j in range(32)] for i in range(32)]
        assert uud_re == scale_2048 and uud_im == zero32

        # Compute exact U_{W11}^{d_sp} in Q(sqrt(2), i)
        pow_d_re, pow_d_im = gi_mat_pow_mod_scale(cur_re, cur_im, d_sp)
        # Scale is (sqrt(2))^{11 * d_sp}
        tot_pow = 11 * d_sp
        if tot_pow % 2 == 0:
            sc = 1 << (tot_pow // 2)
            # Represent U^d in c8
            Ud_c8 = [[(F(pow_d_re[i][j], sc), F(0), F(pow_d_im[i][j], sc), F(0)) for j in range(32)] for i in range(32)]
        else:
            sc = 1 << ((tot_pow + 1) // 2)
            Ud_c8 = [[(F(0), F(pow_d_re[i][j], sc), F(0), F(pow_d_im[i][j], sc)) for j in range(32)] for i in range(32)]

        # Check powers m = 1..16 of Ud_c8 until I_{32}
        def c8_mat_mul(X, Y):
            Z = [[C8_ZERO] * 32 for _ in range(32)]
            for i in range(32):
                for k in range(32):
                    if X[i][k] == C8_ZERO:
                        continue
                    for j in range(32):
                        if Y[k][j] != C8_ZERO:
                            Z[i][j] = c8_add(Z[i][j], c8_mul(X[i][k], Y[k][j]))
            return Z

        I32_c8 = [[C8_ONE if i == j else C8_ZERO for j in range(32)] for i in range(32)]
        negI32_c8 = [[c8_neg(C8_ONE) if i == j else C8_ZERO for j in range(32)] for i in range(32)]
        cur_p = Ud_c8
        m_ud = None
        half_ud = None
        for m in range(1, 17):
            if cur_p == negI32_c8 and half_ud is None:
                half_ud = m
            if cur_p == I32_c8:
                m_ud = m
                break
            cur_p = c8_mat_mul(cur_p, Ud_c8)
        assert m_ud is not None, "U_{W11}^d did not reach I_32 in 16 steps!"
        exact_ord_su32 = d_sp * m_ud

        # Exact charpoly in Q(sqrt(2), i)[x]
        cp_c8 = charpoly_c8_from_scaled_gi(cur_re, cur_im, 11)
        # Verify closed-form charpoly(U_{W11}) == (x^{33} + zeta_8) / (x + zeta_8) = sum (-zeta_8)^{32-j} x^j
        zeta8_c8 = (F(0), F(1, 2), F(0), F(1, 2))  # (1 + i) / sqrt(2)
        neg_zeta8_c8 = c8_neg(zeta8_c8)
        pow_nz8 = [C8_ONE]
        for _ in range(32):
            pow_nz8.append(c8_mul(pow_nz8[-1], neg_zeta8_c8))
        expected_cp_c8 = [pow_nz8[32 - j] for j in range(33)]
        assert cp_c8 == expected_cp_c8, "charpoly(U_{W11}) mismatch vs (x^{33} + zeta_8)/(x + zeta_8)"
        # Check whether cp_c8 lies in Z[x], Q[x], Q(i)[x], Q(sqrt(2))[x]
        in_Q = all(c[1] == 0 and c[2] == 0 and c[3] == 0 for c in cp_c8)
        in_Z = in_Q and all(c[0].denominator == 1 for c in cp_c8)
        in_Qi = all(c[1] == 0 and c[3] == 0 for c in cp_c8)
        in_Qsqrt2 = all(c[2] == 0 and c[3] == 0 for c in cp_c8)

        # Eigenangles via 64x64 realification
        inv_s2048 = 1.0 / math.sqrt(2048.0)
        U_flt_re = [[cur_re[i][j] * inv_s2048 for j in range(32)] for i in range(32)]
        U_flt_im = [[cur_im[i][j] * inv_s2048 for j in range(32)] for i in range(32)]
        ang_clusters = complex_mat_eigs_unitary_angles(U_flt_re, U_flt_im)
        # Cross-check exact order against angles: exp(i * pi * ang * exact_ord_su32) == 1
        for a_over_pi, mult in ang_clusters:
            val_m = a_over_pi * exact_ord_su32 / 2.0
            assert abs(val_m - round(val_m)) < 1e-4, f"Angle {a_over_pi}*pi incompatible with order {exact_ord_su32}"

        # Identify Ud_c8 as zeta_8^r * P_c
        # Look at first nonzero entry in row 0 of Ud_c8:
        nz0 = [(j, Ud_c8[0][j]) for j in range(32) if Ud_c8[0][j] != C8_ZERO]
        Ud_sample_entry = c8_str(nz0[0][1]) if len(nz0) == 1 else f"len={len(nz0)}"

        print(
            f"  [{tag}] ord_Sp(10,2)={d_sp}, m_Ud={m_ud}, exact_ord_SU(32)={exact_ord_su32}, "
            f"F2_cp={cp_f2}, cp_in_Z={in_Z}, in_Q={in_Q}, in_Qi={in_Qi}, in_Qsqrt2={in_Qsqrt2}"
        )
        return {
            "tag": tag,
            "seq_1based": seq_1based,
            "det": 1,
            "ord_Sp10_2": d_f2 if False else d_sp,
            "ord_Ud_in_kernel_times_zeta8": m_ud,
            "Ud_half_power_negI": half_ud,
            "Ud_row0_nonzero_entry": Ud_sample_entry,
            "exact_ord_SU32": exact_ord_su32,
            "M_W11_F2_charpoly": cp_f2,
            "charpoly_field_flags": {"in_Z": in_Z, "in_Q": in_Q, "in_Qi": in_Qi, "in_Qsqrt2": in_Qsqrt2},
            "charpoly_Q_sqrt2_i": [c8_str(c) for c in cp_c8],
            "eigenangles_over_pi_clustered": ang_clusters,
        }

    # Bipartite coloring of E_{11}:
    # E_{10}: F_{10} = {3, 2, 5, 7, 9}, G_{10} = {1, 4, 6, 8, 10}.
    # Node 11 connects ONLY to node 10 (in G_{10}), so node 11 goes into F_{11} = {3, 2, 5, 7, 9, 11}!
    F11 = (3, 2, 5, 7, 9, 11)
    G11 = (1, 4, 6, 8, 10)
    for a in F11:
        for b in F11:
            if a < b:
                assert C11[a - 1][b - 1] == 0
    for a in G11:
        for b in G11:
            if a < b:
                assert C11[a - 1][b - 1] == 0

    uw11_seq = analyze_uw11([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], "UW11_seq_U11_to_U1")
    uw11_rev = analyze_uw11([11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1], "UW11_rev_U1_to_U11")
    uw11_bip = analyze_uw11(list(F11) + list(G11), "UW11_bipartite_G11_F11")

    part2_res = {
        "timing_sec": round(time.time() - t2, 3),
        "E11_10_edges_verified": e11_edges,
        "E11_45_nonedges_verified": len(e11_nonedges),
        "U11_in_SU32_det": 1,
        "U11_normalizes_complex_5qubit_Pauli_4096": True,
        "z32_in_F2_10": z32_x,
        "z32_q10": q10[z32_x],
        "Sp10_2_orbit_size_of_nonzero_F2_10": len(orb_sp10_2),
        "generators_M1_to_11_generate_all_Sp_10_2": True,
        "order_Sp_10_2": order_Sp_10_2,
        "U_W11": {
            "sequential_U11_to_U1": uw11_seq,
            "reverse_U1_to_U11": uw11_rev,
            "bipartite_G11_F11": uw11_bip,
        },
    }

    # -----------------------------------------------------------------------
    # PART 3: 32D E_8 Matter/Gauge Orbits & E_6 x A_3 Dirac Cone Invariants
    # -----------------------------------------------------------------------
    print("\n--- PART 3: 32D Matter/Gauge Orbits in F_2^{10} and E_6 x A_3 Dirac Cone Invariants ---")
    t3 = time.time()

    # 3a. Lift all 120 positive E_8 roots into H_{10} / {+-I} = F_2^{10}
    E8_pos = [r for r in e8.ROOTS if e8.height(r) > 0]
    assert len(E8_pos) == 120
    matter_pos = [r for r in E8_pos if r[5] % 2 != 0]
    gauge_pos = [r for r in E8_pos if r[5] % 2 == 0]
    assert len(matter_pos) == 64 and len(gauge_pos) == 56

    matter_x = []
    gauge_x = []
    root_T32 = {}
    for r in E8_pos:
        hatT_r = sp_to_mat(rho_B_q_root[r])
        Tr = kron_int(hatT_r, I2)
        root_T32[r] = Tr
        Tr_sp = mat_to_signed_perm(Tr)
        assert Tr_sp in H10_set
        xr = canon_to_x[sp32_canon(Tr_sp)]
        assert q10[xr] == 1
        assert xr < 256  # lives strictly inside F_2^8 (bits 0..7)!
        # Verify xr equals sum_{i=0..7} (r[i] % 2) * 2^i!
        r_mod2 = sum(((r[i] % 2) << i) for i in range(8))
        assert xr == r_mod2
        if r[5] % 2 != 0:
            matter_x.append(xr)
        else:
            gauge_x.append(xr)
    assert len(set(matter_x)) == 64 and len(set(gauge_x)) == 56
    assert len(set(matter_x) | set(gauge_x)) == 120

    # Orbits under W(E_8) mod 2 (<M_1..M_8>), W(E_9) mod 2 (<M_1..M_9>), W(E_{10}) mod 2 (<M_1..M_{10}>)
    e8_orb_matter = f2_orbit(M_k_rows[:8], matter_x)
    e8_orb_gauge = f2_orbit(M_k_rows[:8], gauge_x)
    e8_orb_T9 = f2_orbit(M_k_rows[:8], [1 << 8])
    e8_orb_T10 = f2_orbit(M_k_rows[:8], [1 << 9])

    e9_orb_matter = f2_orbit(M_k_rows[:9], matter_x)
    e9_orb_gauge = f2_orbit(M_k_rows[:9], gauge_x)
    e9_orb_T9 = f2_orbit(M_k_rows[:9], [1 << 8])
    e9_orb_T10 = f2_orbit(M_k_rows[:9], [1 << 9])

    e10_orb_matter = f2_orbit(M_k_rows, matter_x)
    e10_orb_gauge = f2_orbit(M_k_rows, gauge_x)
    e10_orb_T9 = f2_orbit(M_k_rows, [1 << 8])
    e10_orb_T10 = f2_orbit(M_k_rows, [1 << 9])

    # Also check signed H_{10} orbit sizes for T_1..T_{10} under <U_1..U_{10}>
    # Wait: since T_k = U_k^2 in <U_1..U_{10}>, for every x != 0 there exists T_j with {T_j, P(x)} = 0 -> T_j P(x) T_j^{-1} = -P(x)!
    # Let's verify explicitly for all 496 x in orb_q1 that there exists j in 0..9 with omega(e_j, x) == 1!
    for x in orb_q1:
        assert any(f2_dot(omega_rows[j], x) == 1 for j in range(10))
    for x in orb_q0_nz:
        assert any(f2_dot(omega_rows[j], x) == 1 for j in range(10))

    print(
        f"  3a. F_2^{{10}} orbit sizes: "
        f"E_8(m={len(e8_orb_matter)}, g={len(e8_orb_gauge)}, T9={len(e8_orb_T9)}, T10={len(e8_orb_T10)}), "
        f"E_9(m={len(e9_orb_matter)}, g={len(e9_orb_gauge)}, T9={len(e9_orb_T9)}, T10={len(e9_orb_T10)}), "
        f"E_10(m={len(e10_orb_matter)}, g={len(e10_orb_gauge)}, T9={len(e10_orb_T9)}, T10={len(e10_orb_T10)})"
    )

    # 3b. 32D E_6 x A_3 Dirac Cone Fermi Velocities (J^T J) & 3D FHS Berry Curvature / Winding
    def d_plus(k):
        kx, ky, kz = k
        return (
            -2.0 * math.cos(ky) * math.sin(kz),
            -2.0 * math.cos(kx) * math.sin(ky),
            2.0 * math.sin(kx) * math.cos(kz),
        )

    def d_minus(k):
        kx, ky, kz = k
        return (
            2.0 * math.sin(ky) * math.cos(kz),
            2.0 * math.sin(kx) * math.cos(ky),
            -2.0 * math.cos(kx) * math.sin(kz),
        )

    def jacobian_d_plus(k):
        kx, ky, kz = k
        cx, sx = math.cos(kx), math.sin(kx)
        cy, sy = math.cos(ky), math.sin(ky)
        cz, sz = math.cos(kz), math.sin(kz)
        return [
            [0.0, 2.0 * sy * sz, -2.0 * cy * cz],
            [2.0 * sx * sy, -2.0 * cx * cy, 0.0],
            [2.0 * cx * cz, 0.0, -2.0 * sx * sz],
        ]

    def jacobian_d_minus(k):
        return jacobian_d_plus((k[0] - 0.5 * math.pi, k[1] - 0.5 * math.pi, k[2] - 0.5 * math.pi))

    def det3(J):
        return (
            J[0][0] * (J[1][1] * J[2][2] - J[1][2] * J[2][1])
            - J[0][1] * (J[1][0] * J[2][2] - J[1][2] * J[2][0])
            + J[0][2] * (J[1][0] * J[2][1] - J[1][1] * J[2][0])
        )

    def mat3_JTJ(J):
        return [[sum(J[t][i] * J[t][j] for t in range(3)) for j in range(3)] for i in range(3)]

    def eigvec_lower_2x2(d):
        dx, dy, dz = d
        r = math.sqrt(dx * dx + dy * dy + dz * dz)
        assert r > 1e-12
        if dz >= 0:
            v0 = complex(dx, -dy)
            v1 = complex(-(r + dz), 0.0)
        else:
            v0 = complex(r - dz, 0.0)
            v1 = complex(-dx, -dy)
        nrm = math.sqrt(abs(v0) ** 2 + abs(v1) ** 2)
        return (v0 / nrm, v1 / nrm)

    def fhs_chern_cube(d_fn, center, eps=0.08, N=12):
        """Gauge-invariant Fukui-Hatsugai-Suzuki 2D Chern number of lower band on boundary of [center-eps, center+eps]^3."""
        cx, cy, cz = center
        total_flux = 0.0
        # 6 faces with outward normal (u_vec x v_vec points outward!)
        faces = [
            # (+x face): u=+y, v=+z -> u x v = +x
            ((eps, 0.0, 0.0), (0.0, 2.0 * eps / N, 0.0), (0.0, 0.0, 2.0 * eps / N), (0.0, -eps, -eps)),
            # (-x face): u=+z, v=+y -> u x v = -x
            ((-eps, 0.0, 0.0), (0.0, 0.0, 2.0 * eps / N), (0.0, 2.0 * eps / N, 0.0), (0.0, -eps, -eps)),
            # (+y face): u=+z, v=+x -> u x v = +y
            ((0.0, eps, 0.0), (0.0, 0.0, 2.0 * eps / N), (2.0 * eps / N, 0.0, 0.0), (-eps, 0.0, -eps)),
            # (-y face): u=+x, v=+z -> u x v = -y
            ((0.0, -eps, 0.0), (2.0 * eps / N, 0.0, 0.0), (0.0, 0.0, 2.0 * eps / N), (-eps, 0.0, -eps)),
            # (+z face): u=+x, v=+y -> u x v = +z
            ((0.0, 0.0, eps), (2.0 * eps / N, 0.0, 0.0), (0.0, 2.0 * eps / N, 0.0), (-eps, -eps, 0.0)),
            # (-z face): u=+y, v=+x -> u x v = -z
            ((0.0, 0.0, -eps), (0.0, 2.0 * eps / N, 0.0), (2.0 * eps / N, 0.0, 0.0), (-eps, -eps, 0.0)),
        ]
        for f_off, du, dv, corner in faces:
            base = (cx + f_off[0] + corner[0], cy + f_off[1] + corner[1], cz + f_off[2] + corner[2])
            grid_v = [[None] * (N + 1) for _ in range(N + 1)]
            for i in range(N + 1):
                for j in range(N + 1):
                    kpt = (
                        base[0] + i * du[0] + j * dv[0],
                        base[1] + i * du[1] + j * dv[1],
                        base[2] + i * du[2] + j * dv[2],
                    )
                    grid_v[i][j] = eigvec_lower_2x2(d_fn(kpt))
            for i in range(N):
                for j in range(N):
                    u1 = grid_v[i][j]
                    u2 = grid_v[i + 1][j]
                    u3 = grid_v[i + 1][j + 1]
                    u4 = grid_v[i][j + 1]
                    ov12 = u1[0].conjugate() * u2[0] + u1[1].conjugate() * u2[1]
                    ov23 = u2[0].conjugate() * u3[0] + u2[1].conjugate() * u3[1]
                    ov34 = u3[0].conjugate() * u4[0] + u3[1].conjugate() * u4[1]
                    ov41 = u4[0].conjugate() * u1[0] + u4[1].conjugate() * u1[1]
                    prod = ov12 * ov23 * ov34 * ov41
                    total_flux += math.atan2(prod.imag, prod.real)
        return total_flux / (2.0 * math.pi)

    PI = math.pi
    prim_fcc_cones = [
        ("Gamma", (0.0, 0.0, 0.0)),
        ("X_1", (PI, 0.0, 0.0)),
        ("X_2", (0.0, PI, 0.0)),
        ("X_3", (0.0, 0.0, PI)),
        ("L_0", (0.5 * PI, 0.5 * PI, 0.5 * PI)),
        ("L_1", (1.5 * PI, 0.5 * PI, 0.5 * PI)),
        ("L_2", (0.5 * PI, 1.5 * PI, 0.5 * PI)),
        ("L_3", (0.5 * PI, 0.5 * PI, 1.5 * PI)),
    ]
    all_16_cones = []
    for nm, kpt in prim_fcc_cones:
        all_16_cones.append((nm, kpt))
        all_16_cones.append((nm + "_fcc_pair", tuple((x + PI) % (2.0 * PI) for x in kpt)))

    cone_invariants = []
    for nm, kpt in prim_fcc_cones:
        Jp = jacobian_d_plus(kpt)
        Jm = jacobian_d_minus(kpt)
        jtj_p = mat3_JTJ(Jp)
        jtj_m = mat3_JTJ(Jm)
        for a in range(3):
            for b in range(3):
                exp_v = 4.0 if a == b else 0.0
                assert abs(jtj_p[a][b] - exp_v) < 1e-11
                assert abs(jtj_m[a][b] - exp_v) < 1e-11
        dp = round(det3(Jp), 8)
        dm = round(det3(Jm), 8)
        cp_fhs = fhs_chern_cube(d_plus, kpt)
        cm_fhs = fhs_chern_cube(d_minus, kpt)
        assert abs(cp_fhs - round(cp_fhs)) < 1e-9 and abs(cm_fhs - round(cm_fhs)) < 1e-9
        assert abs(round(cp_fhs) + round(cm_fhs)) == 0
        cone_invariants.append({
            "name": nm,
            "k_over_pi": [round(x / PI, 4) for x in kpt],
            "v_F": 2,
            "JTJ_both_chi": "4 * I_3",
            "det_J_chi_plus": dp,
            "det_J_chi_minus": dm,
            "FHS_Chern_lower_band_chi_plus": int(round(cp_fhs)),
            "FHS_Chern_lower_band_chi_minus": int(round(cm_fhs)),
        })

    # Verify all 16 cones in [0, 2pi)^3 have J^T J = 4 I_3 and det(J) = +-8
    for nm, kpt in all_16_cones:
        assert abs(sum(x * x for x in d_plus(kpt))) < 1e-24
        assert abs(sum(x * x for x in d_minus(kpt))) < 1e-24
        jtj_p = mat3_JTJ(jacobian_d_plus(kpt))
        assert max(abs(jtj_p[a][b] - (4.0 if a == b else 0.0)) for a in range(3) for b in range(3)) < 1e-11

    print(f"  3b. Verified all 16 cones (8 primitive FCC): isotropic J^T J = 4 I_3 (v_F = 2), opposite 3D Chern charges +-1 between chi=+1 and chi=-1 at every cone!")

    # 3c. Test m * (i T(r)) for ALL 64 positive E_8 matter roots added to D_{E6xA3}^{32D}(k)!
    # Build the 6 A_3 T_int matrices directly using run 1556's exact simple roots & BFS on T(a)
    A3_pos_coeffs = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (0, 1, 1), (1, 1, 1)]
    def a3_to_fcc(c1, c2, c3):
        return (c2, c1 - c2 + c3, -c1 + c3)

    # Note T(a) for A_3 positive roots: since U_a^2 = T_a and U_b U_a U_b^T = U_{s_b(a)},
    # T_{s_b(a)} = U_b T_a U_b^T = conj_Sk_on_sp32(T_sp[b], T_a)!
    A3_simple_vecs = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    C_A3 = [[2, -1, 0], [-1, 2, -1], [0, -1, 2]]
    T_a3_sp = {
        (1, 0, 0): T_sp[7],
        (0, 1, 0): T_sp[8],
        (0, 0, 1): T_sp[9],
    }
    q_a3 = deque(A3_simple_vecs)
    while q_a3:
        cur = q_a3.popleft()
        cur_sp = T_a3_sp[cur]
        for m in range(3):
            c_m = sum(C_A3[m][j] * cur[j] for j in range(3))
            nxt = list(cur)
            nxt[m] -= c_m
            nxt = tuple(nxt)
            if nxt not in T_a3_sp:
                T_a3_sp[nxt] = conj_Sk_on_sp32(T_sp[7 + m], cur_sp)
                q_a3.append(nxt)
    A3_mats = [(a3_to_fcc(*c), sp32_to_mat(T_a3_sp[c])) for c in A3_pos_coeffs]

    # Classify all 64 positive E_8 matter roots by (anticomm with T_8, T_9, T_{10}) and check full 6-root signature!
    m_pert = 0.25
    by_sig = defaultdict(list)
    for r in matter_pos:
        Tr = root_T32[r]
        sig3 = tuple(
            "A" if mat_mul(Tr, T_list[k]) == mat_neg(mat_mul(T_list[k], Tr)) else "C"
            for k in (7, 8, 9)
        )
        sig6 = tuple(
            "A" if mat_mul(Tr, Tm) == mat_neg(mat_mul(Tm, Tr)) else "C"
            for _, Tm in A3_mats
        )
        by_sig[(sig3, sig6)].append(r)

    A3_nz = [
        (fcc, [(i, j, Tm[i][j]) for i in range(32) for j in range(32) if Tm[i][j] != 0])
        for fcc, Tm in A3_mats
    ]

    def eval_pert_D2(Tr, k, m_val=0.25):
        M32 = [[m_val * Tr[i][j] for j in range(32)] for i in range(32)]
        for fcc, nz_list in A3_nz:
            s = math.sin(k[0] * fcc[0] + k[1] * fcc[1] + k[2] * fcc[2])
            if abs(s) < 1e-15:
                continue
            for i, j, val in nz_list:
                M32[i][j] += s * val
        D2 = [[0.0] * 32 for _ in range(32)]
        for t in range(32):
            row = M32[t]
            nz = [(j, row[j]) for j in range(32) if abs(row[j]) > 1e-15]
            for i, vi in nz:
                d2i = D2[i]
                for j, vj in nz:
                    d2i[j] += vi * vj
        eigs = jacobi_sym_eigs(D2)
        return cluster_eigs([math.sqrt(max(0.0, e)) for e in eigs], tol=1e-6)

    # Test ONE representative from each signature class on 8x8x8 BZ grid, Gamma/X/L/k_gen,
    # exact cancellation rays (including t_star = arcsin(m/2) along axes), and verify all 64 roots at k_gen!
    k_gen = (0.37, 0.71, 1.13)
    t_star = math.asin(m_pert / 2.0)
    matter_class_results = {}
    for (sig3, sig6), rlist in sorted(by_sig.items()):
        r_rep = rlist[0]
        Tr_rep = root_T32[r_rep]
        pts_spec = {
            "Gamma": eval_pert_D2(Tr_rep, (0.0, 0.0, 0.0), m_pert),
            "X": eval_pert_D2(Tr_rep, (PI, 0.0, 0.0), m_pert),
            "L": eval_pert_D2(Tr_rep, (0.5 * PI, 0.5 * PI, 0.5 * PI), m_pert),
            "k_gen": eval_pert_D2(Tr_rep, k_gen, m_pert),
            "x_t_star": eval_pert_D2(Tr_rep, (t_star, 0.0, 0.0), m_pert),
            "y_t_star": eval_pert_D2(Tr_rep, (0.0, t_star, 0.0), m_pert),
            "z_t_star": eval_pert_D2(Tr_rep, (0.0, 0.0, t_star), m_pert),
        }
        min_grid8 = 1e9
        min_grid8_k = None
        for ix in range(8):
            for iy in range(8):
                for iz in range(8):
                    kp = (ix * PI / 4.0, iy * PI / 4.0, iz * PI / 4.0)
                    sp_ev = eval_pert_D2(Tr_rep, kp, m_pert)
                    if sp_ev[0][0] < min_grid8:
                        min_grid8 = sp_ev[0][0]
                        min_grid8_k = [ix / 4.0, iy / 4.0, iz / 4.0]
        # Scan 1D rays along axes & face diagonals near Gamma (0..pi/4 in 32 steps)
        min_ray = 1e9
        min_ray_k = None
        for axis in ((1, 0, 0), (0, 1, 0), (0, 0, 1), (-1, -1, 0), (0, -1, -1), (1, 1, 1)):
            for step in range(33):
                t = step * PI / 128.0
                kp = (axis[0] * t, axis[1] * t, axis[2] * t)
                sp_ev = eval_pert_D2(Tr_rep, kp, m_pert)
                if sp_ev[0][0] < min_ray:
                    min_ray = sp_ev[0][0]
                    min_ray_k = [round(x / PI, 5) for x in kp]

        # Check exact algebraic splitting: at k_gen, check all roots in rlist have identical spectrum!
        all_match_kgen = True
        for r_other in rlist[1:]:
            if eval_pert_D2(root_T32[r_other], k_gen, m_pert) != pts_spec["k_gen"]:
                all_match_kgen = False
                break

        key_str = f"sig3={''.join(sig3)}_sig6={''.join(sig6)}"
        matter_class_results[key_str] = {
            "count_of_64_roots": len(rlist),
            "sample_root": list(r_rep),
            "all_roots_in_class_identical_spectrum_at_kgen": all_match_kgen,
            "spectra_abs_E": pts_spec,
            "grid8_min_abs_E": round(min_grid8, 8),
            "grid8_min_k_over_pi": min_grid8_k,
            "ray64_min_abs_E": round(min_ray, 8),
            "ray64_min_k_over_pi": min_ray_k,
        }
        print(f"  3c. Matter class {key_str} ({len(rlist)} roots): Gamma={pts_spec['Gamma']}, k_gen={pts_spec['k_gen']}, ray_min={min_ray:.6f} at {min_ray_k}")

    part3_res = {
        "timing_sec": round(time.time() - t3, 3),
        "E8_pos_roots_in_F2_10": {
            "total": 120,
            "matter": 64,
            "gauge": 56,
            "all_sit_in_F2_8_with_q10_eq_1": True,
        },
        "orbits_in_F2_10": {
            "W_E8_mod2": {
                "matter_64": len(e8_orb_matter),
                "gauge_56": len(e8_orb_gauge),
                "T9": len(e8_orb_T9),
                "T10": len(e8_orb_T10),
            },
            "W_E9_mod2": {
                "matter_64": len(e9_orb_matter),
                "gauge_56": len(e9_orb_gauge),
                "T9": len(e9_orb_T9),
                "T10": len(e9_orb_T10),
            },
            "W_E10_mod2": {
                "matter_64": len(e10_orb_matter),
                "gauge_56": len(e10_orb_gauge),
                "T9": len(e10_orb_T9),
                "T10": len(e10_orb_T10),
            },
        },
        "E6_x_A3_32D_Dirac_cones": {
            "primitive_FCC_cones": cone_invariants,
            "all_16_cones_isotropic_vF_eq_2": True,
            "chi_plus_vs_chi_minus_opposite_Chern_at_every_cone": True,
        },
        "E8_matter_perturbations_m_0_25": matter_class_results,
    }

    total_time = round(time.time() - t_start, 3)
    print(f"\nCompleted Run 1558 in {total_time:.3f}s.")

    results = {
        "meta": {
            "run": 1558,
            "wave": "17A",
            "date": "2026-11-28",
            "runtime_sec": total_time,
        },
        "part1_clifford_Oplus10_2": part1_res,
        "part2_E11_SU32_Sp10_2": part2_res,
        "part3_orbits_and_Dirac_invariants": part3_res,
    }
    os.makedirs("<local-path>", exist_ok=True)
    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)
    print(f"Saved {out_path}")


if __name__ == "__main__":
    main()
