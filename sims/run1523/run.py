"""Run 1523: 16D Weil walks, destructive interference, spectra, and day entanglement dynamics.

Clean crystal only (tower/ and runs 1506, 1510, 1512, 1519).
Pure Python 3.9 stdlib only (int, Fraction, Q(sqrt(2)), dyadic Z[sqrt(2)], Q(sqrt(2), i)).
"""
import itertools
import json
import math
import os
import sys
import time
from collections import Counter, defaultdict, deque
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8
from sims.run1512.run import (
    Q2_INV_SQRT2,
    Q2_ONE,
    Q2_ZERO,
    _dyadic_from_q2,
    _dyadic_mul,
    build_basis_B_and_U1_to_8,
    charpoly_int,
    charpoly_q2,
    factor_cyclotomic,
    mat_add,
    mat_eye,
    mat_mul,
    mat_neg,
    mat_scale,
    mat_T,
    q2,
    q2_add,
    q2_div,
    q2_is_zero,
    q2_mat_det,
    q2_mat_eye,
    q2_mat_from_int,
    q2_mat_mul,
    q2_mat_neg,
    q2_mat_scale,
    q2_mat_T,
    q2_mat_trace,
    q2_mul,
    q2_neg,
    q2_str,
    q2_sub,
    q2_to_float,
    sp_to_mat,
)
from sims.run1519.run import (
    QC_I,
    QC_ONE,
    QC_ZERO,
    build_U1_to_U9,
    build_tensor_basis_14_x_69,
    build_tensor_basis_D5_x_A3,
    dyadic_to_q2_mat,
    eval_U_word_dyadic,
    op_schmidt_analysis,
    permute_tensor_factors_2_4_2_to_4_4,
    permute_vec_2_4_2_to_4_4,
    qc_add,
    qc_conj,
    qc_div,
    qc_from_int,
    qc_from_q2,
    qc_is_zero,
    qc_mat_conj_T,
    qc_mat_eye,
    qc_mat_from_q2,
    qc_mat_vec,
    qc_neg,
    qc_str,
    qc_sub,
    qc_to_complex,
    qc_to_q2,
    qc_vec_inner,
    topo_orders_for_orient,
)


def qc_mul(x, y):
    a1, b1, c1, d1 = x
    a2, b2, c2, d2 = y
    if (a1 == 0 and b1 == 0 and c1 == 0 and d1 == 0) or (a2 == 0 and b2 == 0 and c2 == 0 and d2 == 0):
        return QC_ZERO
    # Fast paths when purely real or purely imaginary
    if c1 == 0 and d1 == 0 and c2 == 0 and d2 == 0:
        return (a1 * a2 + 2 * b1 * b2, a1 * b2 + b1 * a2, F(0), F(0))
    ra = (a1 * a2 + 2 * b1 * b2) - (c1 * c2 + 2 * d1 * d2)
    rb = (a1 * b2 + b1 * a2) - (c1 * d2 + d1 * c2)
    rc = (a1 * c2 + 2 * b1 * d2) + (c1 * a2 + 2 * d1 * b2)
    rd = (a1 * d2 + b1 * c2) + (c1 * b2 + d1 * a2)
    return (ra, rb, rc, rd)


def qc_mat_mul(A, B):
    n = len(A)
    m = len(B[0])
    klen = len(B)
    res = [[QC_ZERO] * m for _ in range(n)]
    for i in range(n):
        ra = A[i]
        ri = res[i]
        for k in range(klen):
            aik = ra[k]
            if aik[0] == 0 and aik[1] == 0 and aik[2] == 0 and aik[3] == 0:
                continue
            bk = B[k]
            for j in range(m):
                bkj = bk[j]
                if bkj[0] == 0 and bkj[1] == 0 and bkj[2] == 0 and bkj[3] == 0:
                    continue
                prod = qc_mul(aik, bkj)
                cur = ri[j]
                ri[j] = (cur[0] + prod[0], cur[1] + prod[1], cur[2] + prod[2], cur[3] + prod[3])
    return res


def qc_rank(M):
    m = len(M)
    n = len(M[0])
    A = [row[:] for row in M]
    r = 0
    for c in range(n):
        p = next((rr for rr in range(r, m) if not (A[rr][c][0] == 0 and A[rr][c][1] == 0 and A[rr][c][2] == 0 and A[rr][c][3] == 0)), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        pv = A[r][c]
        if pv != QC_ONE:
            A[r] = [qc_div(x, pv) if not (x[0] == 0 and x[1] == 0 and x[2] == 0 and x[3] == 0) else QC_ZERO for x in A[r]]
        ar = A[r]
        for rr in range(r + 1, m):
            fac = A[rr][c]
            if not (fac[0] == 0 and fac[1] == 0 and fac[2] == 0 and fac[3] == 0):
                arr = A[rr]
                for k in range(c, n):
                    ark = ar[k]
                    if not (ark[0] == 0 and ark[1] == 0 and ark[2] == 0 and ark[3] == 0):
                        arr[k] = qc_sub(arr[k], qc_mul(fac, ark))
        r += 1
    return r


# ---------------------------------------------------------------------------
# Fast exact Hermitian charpoly & Jacobi eigenvalues (pure Python stdlib)
# ---------------------------------------------------------------------------
def jacobi_real_sym_eigvals(A_in, max_sweeps=60, tol=1e-15):
    """Exact-precision floating Jacobi eigenvalues of a real symmetric matrix."""
    n = len(A_in)
    A = [row[:] for row in A_in]
    for _ in range(max_sweeps):
        off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                v = abs(A[p][q])
                if v > off:
                    off = v
        if off < tol:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = A[p][q]
                if abs(apq) < tol * 0.1:
                    continue
                app = A[p][p]
                aqq = A[q][q]
                tau = (aqq - app) / (2.0 * apq)
                t = math.copysign(1.0 / (abs(tau) + math.sqrt(1.0 + tau * tau)), tau) if tau != 0.0 else 1.0
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                A[p][p] = app - t * apq
                A[q][q] = aqq + t * apq
                A[p][q] = A[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp = A[r][p]
                        arq = A[r][q]
                        A[r][p] = A[p][r] = c * arp - s * arq
                        A[r][q] = A[q][r] = s * arp + c * arq
    return sorted(A[i][i] for i in range(n))


def hermitian_eigvals_float(R_qc):
    """Eigenvalues of a dxd complex Hermitian matrix R_qc via 2d x 2d real symmetric embedding."""
    d = len(R_qc)
    M = [[0.0] * (2 * d) for _ in range(2 * d)]
    for i in range(d):
        for j in range(d):
            z = qc_to_complex(R_qc[i][j])
            M[2 * i][2 * j] = z.real
            M[2 * i + 1][2 * j + 1] = z.real
            M[2 * i][2 * j + 1] = -z.imag
            M[2 * i + 1][2 * j] = z.imag
    eigs8 = jacobi_real_sym_eigvals(M)
    eigs = []
    for k in range(d):
        a, b = eigs8[2 * k], eigs8[2 * k + 1]
        assert abs(a - b) < 1e-10, f"Pair mismatch in Hermitian Jacobi: {a} vs {b}"
        eigs.append(0.5 * (a + b))
    return sorted(eigs, reverse=True)


def fast_hermitian_charpoly_q2(R):
    """Fast exact charpoly over Q(sqrt(2)) for 2x2 or 4x4 Hermitian R over Q(sqrt(2), i)."""
    n = len(R)
    if n == 2:
        tr = qc_to_q2(qc_add(R[0][0], R[1][1]))
        det = qc_to_q2(qc_sub(qc_mul(R[0][0], R[1][1]), qc_mul(R[0][1], R[1][0])))
        return [Q2_ONE, q2_neg(tr), det]
    # For n=4: compute R^2 once, then Tr(R), Tr(R^2), Tr(R^3), Tr(R^4)
    p1 = qc_to_q2(qc_add(qc_add(R[0][0], R[1][1]), qc_add(R[2][2], R[3][3])))
    R2 = qc_mat_mul(R, R)
    p2 = qc_to_q2(qc_add(qc_add(R2[0][0], R2[1][1]), qc_add(R2[2][2], R2[3][3])))
    acc3 = QC_ZERO
    acc4 = QC_ZERO
    for i in range(4):
        for j in range(4):
            r2ij = R2[i][j]
            if not qc_is_zero(r2ij):
                acc3 = qc_add(acc3, qc_mul(r2ij, R[j][i]))
                acc4 = qc_add(acc4, qc_mul(r2ij, R2[j][i]))
    p3 = qc_to_q2(acc3)
    p4 = qc_to_q2(acc4)
    ps = [p1, p2, p3, p4]
    e = [Q2_ONE]
    for k in range(1, 5):
        s = Q2_ZERO
        for i in range(1, k + 1):
            term = q2_mul(e[k - i], ps[i - 1])
            s = q2_add(s, term) if (i - 1) % 2 == 0 else q2_sub(s, term)
        e.append(q2_div(s, q2(k)))
    return [e[k] if k % 2 == 0 else q2_neg(e[k]) for k in range(5)]


def vn_entropy_from_eigs(eigs):
    s = 0.0
    for lam in eigs:
        if lam > 1e-13:
            s -= lam * math.log(lam)
    return 0.0 if abs(s) < 1e-13 else s


def fast_state_entanglement(vec16, dA, dB):
    """Exact rank, exact charpoly of smaller rho over Q(sqrt(2)), eigenvalues, and von Neumann entropy."""
    Psi = [[vec16[a * dB + b] for b in range(dB)] for a in range(dA)]
    rank = qc_rank(Psi)
    if dA <= dB:
        R = qc_mat_mul(Psi, qc_mat_conj_T(Psi))
    else:
        R = qc_mat_mul(qc_mat_conj_T(Psi), Psi)
    cp = fast_hermitian_charpoly_q2(R)
    if len(R) == 2:
        # Exact quadratic formula from cp = [1, -tr, det]
        tr = q2_to_float(q2_neg(cp[1]))
        det = q2_to_float(cp[2])
        disc = max(0.0, tr * tr - 4.0 * det)
        sd = math.sqrt(disc)
        eigs = sorted([0.5 * (tr + sd), 0.5 * (tr - sd)], reverse=True)
    else:
        eigs = hermitian_eigvals_float(R)
        # Cross-check charpoly residual
        cp_f = [q2_to_float(c) for c in cp]
        for ev in eigs:
            val = 0.0
            for c in cp_f:
                val = val * ev + c
            assert abs(val) < 1e-9, f"Charpoly mismatch: val={val}, ev={ev}, cp={cp_f}"
    S = vn_entropy_from_eigs(eigs)
    return {
        "rank": rank,
        "charpoly": tuple(q2_str(c) for c in cp),
        "eigs": [round(max(0.0, x), 12) for x in eigs],
        "entropy": round(S, 12),
    }


# ---------------------------------------------------------------------------
# Polynomial factoring helpers over Z[x] for walk spectra
# ---------------------------------------------------------------------------
def poly_eval_float(coeffs, x):
    acc = 0.0
    for c in coeffs:
        acc = acc * x + c
    return acc


def factor_even_int_poly_x2(coeffs):
    """Given monic integer polynomial in x where odd powers vanish, express in y = x^2."""
    deg = len(coeffs) - 1
    assert deg % 2 == 0
    for k in range(1, deg, 2):
        assert coeffs[k] == 0
    return [coeffs[2 * j] for j in range(deg // 2 + 1)]


def _all_divisors(n):
    """Exact divisors of positive integer n via prime factorization."""
    n = abs(n)
    if n == 0:
        return []
    factors = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            factors[d] = factors.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        factors[n] = factors.get(n, 0) + 1
    divs = [1]
    for p, e in factors.items():
        cur = []
        pe = 1
        for _ in range(e + 1):
            cur.extend(x * pe for x in divs)
            pe *= p
        divs = cur
    return sorted(divs)


def try_rational_roots_int_poly(coeffs):
    """Find all integer roots (with multiplicity) of monic integer polynomial."""
    cur = coeffs[:]
    roots = Counter()
    def div_x_minus_r(p, r):
        q = []
        rem = 0
        for c in p:
            val = c + rem * r
            q.append(val)
            rem = val
        return q[:-1], rem

    while len(cur) > 1 and cur[-1] == 0:
        roots[0] += 1
        cur = cur[:-1]
    if len(cur) > 1:
        last = abs(cur[-1])
        divs = _all_divisors(last)
        for r in sorted([d for d in divs] + [-d for d in divs]):
            while len(cur) > 1:
                q, rem = div_x_minus_r(cur, r)
                if rem == 0:
                    roots[r] += 1
                    cur = q
                else:
                    break
    return dict(sorted(roots.items())), cur


def q2_poly_eval_real_roots_approx(cp_q2):
    """Real eigenvalues of symmetric matrix from Q(sqrt(2)) charpoly via companion / numerical check."""
    pass


# ---------------------------------------------------------------------------
# Part 1: Exact interference & spectra of 16D Weil walks in SO(16)
# ---------------------------------------------------------------------------
def run_part1(ctx, U_exact, P, PH):
    rho_B_q_root = ctx["rho_B_q_root"]
    U_dy = [_dyadic_from_q2(M) for M in U_exact]

    # 1a. Check U_i + U_i^T and U_i - U_i^T for i = 1..9
    I16_int = mat_eye(16)
    T_roots = [e8.node(i) for i in range(8)] + [e8.THETA]
    T_mats_int = [sp_to_mat(rho_B_q_root[r]) for r in T_roots]
    U_s_int = []
    # Recover exact integer sqrt(2)*U_i from U_exact
    sym_part_signs = []
    skew_part_signs = []
    for idx in range(9):
        M = U_exact[idx]
        # Verify each entry has a=0, b in {0, 1/2, -1/2}
        M_int = []
        for row in M:
            r_int = []
            for a, b in row:
                assert a == 0 and (b * 2).denominator == 1
                r_int.append(int(b * 2))
            M_int.append(r_int)
        U_s_int.append(M_int)
        sym = mat_add(M_int, mat_T(M_int))
        skew = mat_add(M_int, mat_neg(mat_T(M_int)))
        if sym == mat_scale(2, I16_int):
            sym_part_signs.append("+1")
        elif sym == mat_scale(-2, I16_int):
            sym_part_signs.append("-1")
        else:
            raise AssertionError(f"U_{idx+1} + U_{idx+1}^T is not +-sqrt(2)*I")
        Ti = T_mats_int[idx]
        assert mat_T(Ti) == mat_neg(Ti)
        if skew == mat_scale(2, Ti):
            skew_part_signs.append("+1")
        elif skew == mat_scale(-2, Ti):
            skew_part_signs.append("-1")
        else:
            raise AssertionError(f"U_{idx+1} - U_{idx+1}^T != +-sqrt(2)*hat{{T}}_{idx+1}")

    # H_8 = sum_{i=1}^8 (U_i + U_i^T), H_9 = sum_{i=1}^9 (U_i + U_i^T)
    H8_coeff = sum(1 if s == "+1" else -1 for s in sym_part_signs[:8])
    H9_coeff = sum(1 if s == "+1" else -1 for s in sym_part_signs[:9])

    # 1b. Skew-walk integer matrices K_8 = sum_{i=1}^8 hat{T}_i, K_9 = sum_{i=1}^9 hat{T}_i
    #     Hermitian A_8 = i * K_8, A_9 = i * K_9
    K8 = [[0] * 16 for _ in range(16)]
    for i in range(8):
        K8 = mat_add(K8, T_mats_int[i])
    K9 = mat_add(K8, T_mats_int[8])
    assert mat_T(K8) == mat_neg(K8) and mat_T(K9) == mat_neg(K9)

    # Note: charpoly(i * K)(x) = det(xI - iK).
    # Since K^T = -K, (iK)^2 = -K^2!
    # Wait: Tr((iK)^m) = i^m Tr(K^m) = 0 for odd m, (-1)^{m/2} Tr(K^m) for even m.
    # Equivalently, let A_qc = i * K in Q(sqrt(2), i) and compute via charpoly_int of -K^2?
    # Better: compute traces of A_qc directly OR compute charpoly_int(K8) and substitute x -> -i*x:
    # det(xI - iK) = (-i)^16 det(ix I + K) = det(ix I - K) since K is real skew -> det(tI - K) has even degree in t!
    # Let p_K(t) = charpoly_int(K). Since K is 16x16 skew-symmetric, p_K(t) = sum c_{2m} t^{16-2m}.
    # Then det(x I - iK) = det(i( -ix I - K)) = i^{16} p_K(-ix) = p_K(-ix)!
    # Substitute t = -ix: t^{16-2m} = (-1)^{8-m} x^{16-2m}, so coeff of x^{16-2m} is (-1)^{8-m} * c_{2m}!
    # Cross-check with direct Q(sqrt(2), i) trace formula on A_qc!
    def skew_to_hermitian_charpoly(K):
        cp_K = charpoly_int(K)
        # Verify odd coeffs are 0
        for j in range(1, 16, 2):
            assert cp_K[j] == 0
        cp_A = []
        for idx, c in enumerate(cp_K):
            deg_term = 16 - idx
            if deg_term % 2 == 1:
                cp_A.append(0)
            else:
                # (-ix)^{2m} = (-1)^m x^{2m}
                m = deg_term // 2
                cp_A.append(c if m % 2 == 0 else -c)
        # Cross-check against -K^2 eigenvalues: det(yI - (-K^2)) = (p_A_in_y(y))^2
        neg_K2 = mat_neg(mat_mul(K, K))
        cp_negK2 = charpoly_int(neg_K2)
        cp_A_in_y = factor_even_int_poly_x2(cp_A)
        # Square cp_A_in_y
        sq_y = [0] * (2 * len(cp_A_in_y) - 1)
        for i1, a1 in enumerate(cp_A_in_y):
            for i2, a2 in enumerate(cp_A_in_y):
                sq_y[i1 + i2] += a1 * a2
        assert sq_y == cp_negK2
        roots_y, rem_y = try_rational_roots_int_poly(cp_A_in_y)
        # Also get numerical eigenvalues via Jacobi on neg_K2 (lambda = +- sqrt(y))
        eigs_y = jacobi_real_sym_eigvals([[float(x) for x in row] for row in neg_K2])
        return {
            "charpoly_A_Z": cp_A,
            "charpoly_A_in_y_eq_x2": cp_A_in_y,
            "integer_roots_in_y": {str(k): v for k, v in roots_y.items()},
            "remaining_y_poly": rem_y,
            "approx_pos_eigs": sorted({round(math.sqrt(max(0.0, y)), 9) for y in eigs_y}),
        }

    A8_spec = skew_to_hermitian_charpoly(K8)
    A9_spec = skew_to_hermitian_charpoly(K9)

    # 1c. S_8 = sum_{i=1}^8 U_i, S_9 = sum_{i=1}^9 U_i
    # S8_s = sqrt(2) * S_8 (integer), S9_s = sqrt(2) * S_9 (integer)
    S8_s = [[0] * 16 for _ in range(16)]
    for i in range(8):
        S8_s = mat_add(S8_s, U_s_int[i])
    S9_s = mat_add(S8_s, U_s_int[8])

    S8_exact = q2_mat_scale(Q2_INV_SQRT2, q2_mat_from_int(S8_s))
    S9_exact = q2_mat_scale(Q2_INV_SQRT2, q2_mat_from_int(S9_s))
    assert S8_s == K8
    assert S9_s == mat_add(I16_int, K9)

    cp_S8_s = charpoly_int(S8_s)
    cp_S9_s = charpoly_int(S9_s)
    roots_S8_s, rem_S8_s = try_rational_roots_int_poly(cp_S8_s)
    roots_S9_s, rem_S9_s = try_rational_roots_int_poly(cp_S9_s)

    # Also check singular values^2 of S_8 and S_9: eigenvalues of S^T S (integer matrix = (S_s^T S_s) / 2)
    S8_gram_2 = mat_mul(mat_T(S8_s), S8_s)
    S9_gram_2 = mat_mul(mat_T(S9_s), S9_s)
    cp_S8_gram2 = charpoly_int(S8_gram_2)
    cp_S9_gram2 = charpoly_int(S9_gram_2)
    roots_S8_g2, rem_S8_g2 = try_rational_roots_int_poly(cp_S8_g2 := cp_S8_gram2)
    roots_S9_g2, rem_S9_g2 = try_rational_roots_int_poly(cp_S9_gram2)

    # 1d. U_F9, U_G9, U_W9_bip, U_W9_hub, U_W (E8), M_9 = (U_F9 + U_F9^T) + (U_G9 + U_G9^T), W_FG = U_F9 + U_G9
    bip_orient = (0, 1, 0, 0, 1, 0, 1, 0)
    hub_orient = (0, 0, 1, 1, 1, 1, 1, 1)
    ord_bip = topo_orders_for_orient(bip_orient)
    ord_hub = topo_orders_for_orient(hub_orient)

    UF9_dy = eval_U_word_dyadic(U_dy, (3, 2, 5, 7, 9))
    UG9_dy = eval_U_word_dyadic(U_dy, (1, 4, 6, 8))
    UF9 = dyadic_to_q2_mat(UF9_dy)
    UG9 = dyadic_to_q2_mat(UG9_dy)
    UW9_bip_dy = eval_U_word_dyadic(U_dy, ord_bip)
    UW9_hub_dy = eval_U_word_dyadic(U_dy, ord_hub)
    UW9_bip = dyadic_to_q2_mat(UW9_bip_dy)
    UW9_hub = dyadic_to_q2_mat(UW9_hub_dy)
    assert UW9_bip == q2_mat_mul(UG9, UF9)

    # E8 day U_W = U_G8 * U_F8: F8 = {3,2,5,7}, G8 = {1,4,6,8}
    UF8_dy = eval_U_word_dyadic(U_dy, (3, 2, 5, 7))
    UG8_dy = eval_U_word_dyadic(U_dy, (1, 4, 6, 8))
    UW_dy = _dyadic_mul(UG8_dy, UF8_dy)
    UW = dyadic_to_q2_mat(UW_dy)
    # Check order and charpoly of E8's UW
    I16_q2 = q2_mat_eye(16)
    cur = I16_q2
    UW_order = None
    UW_pow15_scalar = None
    UW_pow30_scalar = None
    for k in range(1, 61):
        cur = q2_mat_mul(cur, UW)
        if k == 15:
            UW_pow15_scalar = "+I" if cur == I16_q2 else ("-I" if cur == q2_mat_neg(I16_q2) else "non-scalar")
        if k == 30:
            UW_pow30_scalar = "+I" if cur == I16_q2 else ("-I" if cur == q2_mat_neg(I16_q2) else "non-scalar")
        if cur == I16_q2 and UW_order is None:
            UW_order = k
    cp_UW = charpoly_q2(UW)
    assert all(c[1] == 0 and c[0].denominator == 1 for c in cp_UW)
    cyc_UW, rem_UW = factor_cyclotomic([int(c[0]) for c in cp_UW], 60)
    assert rem_UW == [1]

    # Verify W(E8) translation vectors for bip_orient and hub_orient!
    def e8_reflect9(j, v):
        return e8.mirror_node(j - 1, v) if j <= 8 else e8.add(e8.mirror_root(e8.THETA, v), e8.THETA)

    def e8_trans30(order):
        v = (0,) * 8
        for _ in range(30):
            for j in order:
                v = e8_reflect9(j, v)
        return v

    T_bip_chk = e8_trans30(ord_bip)
    T_hub_chk = e8_trans30(ord_hub)
    assert T_bip_chk == (-1, 0, 0, -3, 0, -2, 0, -1)
    assert T_hub_chk == (3, 6, 8, 15, 10, 6, 3, 1)

    # M_9 = (U_F9 + U_F9^T) + (U_G9 + U_G9^T) and W_FG = U_F9 + U_G9
    M9 = q2_mat_add(q2_mat_add(UF9, q2_mat_T(UF9)), q2_mat_add(UG9, q2_mat_T(UG9)))
    W_FG = q2_mat_add(UF9, UG9)
    cp_M9 = charpoly_q2(M9)
    cp_WFG = charpoly_q2(W_FG)

    # Check if M9 has rational or integer entries (or Q(sqrt(2)))
    M9_has_sqrt2 = any(c[1] != 0 for row in M9 for c in row)
    M9_float = [[q2_to_float(x) for x in row] for row in M9]
    M9_eigs = jacobi_real_sym_eigvals(M9_float)
    # Also check if cp_M9 has integer coefficients
    cp_M9_is_int = all(c[1] == 0 and c[0].denominator == 1 for c in cp_M9)
    cp_WFG_is_int = all(c[1] == 0 and c[0].denominator == 1 for c in cp_WFG)
    M9_roots = try_rational_roots_int_poly([int(c[0]) for c in cp_M9]) if cp_M9_is_int else None
    WFG_roots = try_rational_roots_int_poly([int(c[0]) for c in cp_WFG]) if cp_WFG_is_int else None

    # Factor M9 charpoly into exact integer irreducible factors and find M9 Basis B connected components
    def poly_exact_div(a, b):
        n = a[:]
        d = len(b) - 1
        q = []
        for i in range(len(n) - d):
            c = n[i] // b[0]
            if c * b[0] != n[i]:
                return None, None
            q.append(c)
            for j in range(len(b)):
                n[i + j] -= c * b[j]
        return q, n[len(n) - d:]

    m9_rem = [int(c[0]) for c in cp_M9]
    for fac in ([1, 0, -2], [1, 0, -2], [1, -2, -2], [1, -2, -2], [1, -4, 2]):
        m9_rem, rem_chk = poly_exact_div(m9_rem, fac)
        assert rem_chk is not None and all(x == 0 for x in rem_chk)
    assert m9_rem == [1, 0, -14, 0, 44, 0, -8]

    adj_m9 = {i: [j for j in range(16) if not q2_is_zero(M9[i][j])] for i in range(16)}
    seen_m9 = set()
    m9_components = []
    for i in range(16):
        if i in seen_m9:
            continue
        comp = []
        st = [i]
        seen_m9.add(i)
        while st:
            u = st.pop()
            comp.append(u)
            for v in adj_m9[u]:
                if v not in seen_m9:
                    seen_m9.add(v)
                    st.append(v)
        m9_components.append(sorted(comp))

    # 1e. Destructive interference & revival tests across operators on Basis B and Tensor Basis!
    # Basis B states |t> = standard basis vectors of R^16
    # Tensor basis states |pf>|a>|b> = columns of P (in Basis B coordinates), or standard basis in TB!
    # Note: in Basis B, each U_j is signed monomial-like (2 nonzeros per col), so |U_j| in Basis B is clean.
    # Let's test interference in BOTH bases using exact componentwise matrix walks!
    def mat_abs_q2(M):
        return [[abs(q2_to_float(x)) for x in row] for row in M]

    def mat_abs_qc(M):
        return [[abs(qc_to_complex(x)) for x in row] for row in M]

    def mat_mul_float(A, B):
        n = len(A)
        m = len(B[0])
        klen = len(B)
        res = [[0.0] * m for _ in range(n)]
        for i in range(n):
            for k in range(klen):
                aik = A[i][k]
                if aik == 0.0:
                    continue
                for j in range(m):
                    res[i][j] += aik * B[k][j]
        return res

    def analyze_walk_interference_q2(name, step_mats_q2, max_k=20, basis_label="Basis_B"):
        """Compute W^k where W = sum(step_mats_q2), compare zeros of W^k vs (sum |W_m|)^k."""
        # Sum matrix in Q(sqrt(2))
        W = [[Q2_ZERO] * 16 for _ in range(16)]
        for M in step_mats_q2:
            W = q2_mat_add(W, M)
        # Positive-weight sum matrix in float (for reachability / unsigned upper bound > 0)
        W_abs = [[0.0] * 16 for _ in range(16)]
        for M in step_mats_q2:
            Ma = mat_abs_q2(M)
            for i in range(16):
                for j in range(16):
                    W_abs[i][j] += Ma[i][j]

        cur_W = q2_mat_eye(16)
        cur_abs = [[1.0 if i == j else 0.0 for j in range(16)] for i in range(16)]
        by_k = []
        first_zero_k = None
        total_destr_zeros = 0
        for k in range(1, max_k + 1):
            cur_W = q2_mat_mul(cur_W, W)
            cur_abs = mat_mul_float(cur_abs, W_abs)
            # Count across all 16 initial states (columns j = 0..15)
            destr_zeros = 0
            unreach_zeros = 0
            nonzero_entries = 0
            per_col_destr = []
            for j in range(16):
                dz_j = 0
                for i in range(16):
                    is_z = q2_is_zero(cur_W[i][j])
                    if is_z:
                        if cur_abs[i][j] > 1e-9:
                            destr_zeros += 1
                            dz_j += 1
                        else:
                            unreach_zeros += 1
                    else:
                        nonzero_entries += 1
                per_col_destr.append(dz_j)
            total_destr_zeros += destr_zeros
            if destr_zeros > 0 and first_zero_k is None:
                first_zero_k = k
            # Check revival (any column proportional to a single basis state, or equal to +-I)
            is_scalar = (cur_W == q2_mat_eye(16)) or (cur_W == q2_mat_neg(q2_mat_eye(16)))
            revival_cols = sum(1 for j in range(16) if sum(1 for i in range(16) if not q2_is_zero(cur_W[i][j])) == 1)
            by_k.append({
                "k": k,
                "destructive_zeros": destr_zeros,
                "unreachable_zeros": unreach_zeros,
                "nonzero_entries": nonzero_entries,
                "revival_cols": revival_cols,
                "is_pm_I": is_scalar,
            })
        return {
            "name": name,
            "basis": basis_label,
            "first_destructive_zero_k": first_zero_k,
            "total_destructive_zeros_k1_to_max": total_destr_zeros,
            "by_k": by_k,
        }

    def analyze_walk_interference_qc(name, step_mats_qc, max_k=20, basis_label="Tensor_Basis"):
        W = [[QC_ZERO] * 16 for _ in range(16)]
        for M in step_mats_qc:
            for i in range(16):
                for j in range(16):
                    W[i][j] = qc_add(W[i][j], M[i][j])
        W_abs = [[0.0] * 16 for _ in range(16)]
        for M in step_mats_qc:
            Ma = mat_abs_qc(M)
            for i in range(16):
                for j in range(16):
                    W_abs[i][j] += Ma[i][j]
        cur_W = qc_mat_eye(16)
        cur_abs = [[1.0 if i == j else 0.0 for j in range(16)] for i in range(16)]
        by_k = []
        first_zero_k = None
        total_destr_zeros = 0
        for k in range(1, max_k + 1):
            cur_W = qc_mat_mul(cur_W, W)
            cur_abs = mat_mul_float(cur_abs, W_abs)
            destr_zeros = 0
            unreach_zeros = 0
            nonzero_entries = 0
            for j in range(16):
                for i in range(16):
                    if qc_is_zero(cur_W[i][j]):
                        if cur_abs[i][j] > 1e-9:
                            destr_zeros += 1
                        else:
                            unreach_zeros += 1
                    else:
                        nonzero_entries += 1
            total_destr_zeros += destr_zeros
            if destr_zeros > 0 and first_zero_k is None:
                first_zero_k = k
            revival_cols = sum(1 for j in range(16) if sum(1 for i in range(16) if not qc_is_zero(cur_W[i][j])) == 1)
            by_k.append({
                "k": k,
                "destructive_zeros": destr_zeros,
                "unreachable_zeros": unreach_zeros,
                "nonzero_entries": nonzero_entries,
                "revival_cols": revival_cols,
            })
        return {
            "name": name,
            "basis": basis_label,
            "first_destructive_zero_k": first_zero_k,
            "total_destructive_zeros_k1_to_max": total_destr_zeros,
            "by_k": by_k,
        }

    def to_tb_qc(M_q2):
        return qc_mat_mul(PH, qc_mat_mul(qc_mat_from_q2(M_q2), P))

    U_tb = [to_tb_qc(M) for M in U_exact]
    UF9_tb = to_tb_qc(UF9)
    UG9_tb = to_tb_qc(UG9)
    T_q2 = [q2_mat_from_int(M) for M in T_mats_int]
    A_qc_mats = [qc_mat_mul([[qc_mul(QC_I, qc_from_int(x)) for x in row] for row in M], qc_mat_eye(16)) for M in T_mats_int]
    A_tb_mats = [qc_mat_mul(PH, qc_mat_mul(M, P)) for M in A_qc_mats]

    interference = {
        "S8_BasisB": analyze_walk_interference_q2("S_8 = sum U_1..U_8", U_exact[:8], 20, "Basis_B"),
        "S9_BasisB": analyze_walk_interference_q2("S_9 = sum U_1..U_9", U_exact[:9], 20, "Basis_B"),
        "S8_TensorBasis": analyze_walk_interference_qc("S_8 = sum U_1..U_8", U_tb[:8], 20, "Tensor_Basis"),
        "S9_TensorBasis": analyze_walk_interference_qc("S_9 = sum U_1..U_9", U_tb[:9], 20, "Tensor_Basis"),
        "UF9_plus_UG9_BasisB": analyze_walk_interference_q2("U_F9 + U_G9", [UF9, UG9], 20, "Basis_B"),
        "UF9_plus_UG9_TensorBasis": analyze_walk_interference_qc("U_F9 + U_G9", [UF9_tb, UG9_tb], 20, "Tensor_Basis"),
        "M9_BasisB": analyze_walk_interference_q2("M_9 = (UF9+UF9^T)+(UG9+UG9^T)", [UF9, q2_mat_T(UF9), UG9, q2_mat_T(UG9)], 20, "Basis_B"),
        "A8_BasisB": analyze_walk_interference_qc("A_8 = i sum T_1..T_8", A_qc_mats[:8], 20, "Basis_B"),
        "A9_BasisB": analyze_walk_interference_qc("A_9 = i sum T_1..T_9", A_qc_mats[:9], 20, "Basis_B"),
        "A9_TensorBasis": analyze_walk_interference_qc("A_9 = i sum T_1..T_9", A_tb_mats[:9], 20, "Tensor_Basis"),
    }

    # Explicitly enumerate all words at k=2 and k=3 for S_9 in Basis B and (U_F9 + U_G9) at k=2..6 to find concrete cancelling examples!
    # Find concrete exact-zero destructive interference witness for S_9 in Basis B
    S9_witnesses = []
    # Check k=1, 2, 3 for S_9 on Basis B |0>
    for k in (1, 2, 3):
        # Accumulate contributions from each word of length k applied to e_0
        col_contribs = defaultdict(list)  # target_row -> list of (word, val_q2)
        for word in itertools.product(range(9), repeat=k):
            # Apply U_{word[-1]} ... U_{word[0]} to e_0 (so word[0] first)
            vec = [Q2_ONE if i == 0 else Q2_ZERO for i in range(16)]
            for idx_w in word:
                M = U_exact[idx_w]
                vec = [
                    sum_q2([q2_mul(M[r][c], vec[c]) for c in range(16) if not q2_is_zero(vec[c])])
                    for r in range(16)
                ]
            for r in range(16):
                if not q2_is_zero(vec[r]):
                    col_contribs[r].append((word, vec[r]))
        for r in range(16):
            terms = col_contribs[r]
            if terms:
                tot = sum_q2([v for _, v in terms])
                if q2_is_zero(tot):
                    S9_witnesses.append({
                        "k": k,
                        "start_state": "|0>_B",
                        "target_row": r,
                        "num_nonzero_words": len(terms),
                        "sample_words": [([x + 1 for x in w], q2_str(v)) for w, v in terms[:6]],
                    })
                    break

    # Also check (U_F9 + U_G9)^k exact word witness on Basis B |0>
    WFG_witnesses = []
    fg_mats = {"F": UF9, "G": UG9}
    for k in range(1, 7):
        col_contribs = defaultdict(list)
        for word in itertools.product(("F", "G"), repeat=k):
            vec = [Q2_ONE if i == 0 else Q2_ZERO for i in range(16)]
            for ch in word:
                M = fg_mats[ch]
                vec = [
                    sum_q2([q2_mul(M[r][c], vec[c]) for c in range(16) if not q2_is_zero(vec[c])])
                    for r in range(16)
                ]
            for r in range(16):
                if not q2_is_zero(vec[r]):
                    col_contribs[r].append((word, vec[r]))
        for r in range(16):
            terms = col_contribs[r]
            if terms:
                tot = sum_q2([v for _, v in terms])
                if q2_is_zero(tot):
                    WFG_witnesses.append({
                        "k": k,
                        "start_state": "|0>_B",
                        "target_row": r,
                        "num_nonzero_words": len(terms),
                        "sample_words": [("".join(w), q2_str(v)) for w, v in terms[:6]],
                    })
                    break

    # 1f. Support sizes and exact revivals of unitary walk U_W9^k (k=0..30) on Basis B and Tensor Basis
    def unitary_walk_support_and_revivals(U_mat_qc, max_k=30, label="UW9", is_tb=True):
        cur = qc_mat_eye(16)
        I16_qc = qc_mat_eye(16)
        step_stats = []
        exact_revivals_k = []
        basis_perm_k = []
        for k in range(0, max_k + 1):
            if k > 0:
                cur = qc_mat_mul(cur, U_mat_qc)
            supp_sizes = []
            exact_cols_to_self = 0
            perm_cols = 0
            for j in range(16):
                nz = [i for i in range(16) if not qc_is_zero(cur[i][j])]
                supp_sizes.append(len(nz))
                if len(nz) == 1:
                    perm_cols += 1
                    if nz[0] == j and cur[j][j] == QC_ONE:
                        exact_cols_to_self += 1
            if exact_cols_to_self == 16 and k > 0:
                exact_revivals_k.append(k)
            if perm_cols == 16 and k > 0:
                basis_perm_k.append(k)
            step_stats.append({
                "k": k,
                "min_support": min(supp_sizes),
                "max_support": max(supp_sizes),
                "zero_entries_total": sum(16 - s for s in supp_sizes),
                "single_state_cols": perm_cols,
                "exact_self_cols": exact_cols_to_self,
            })
        return {
            "label": label,
            "basis": "Tensor_Basis" if is_tb else "Basis_B",
            "exact_full_revivals_k": exact_revivals_k,
            "all_cols_single_basis_state_k": basis_perm_k,
            "steps": step_stats,
        }

    UW9_bip_tb = to_tb_qc(UW9_bip)
    UW9_hub_tb = to_tb_qc(UW9_hub)
    UW_tb = to_tb_qc(UW)

    unitary_revivals = {
        "UW9_bip_BasisB": unitary_walk_support_and_revivals(qc_mat_from_q2(UW9_bip), 30, "UW9_bip", False),
        "UW9_bip_TensorBasis": unitary_walk_support_and_revivals(UW9_bip_tb, 30, "UW9_bip", True),
        "UW9_hub_BasisB": unitary_walk_support_and_revivals(qc_mat_from_q2(UW9_hub), 30, "UW9_hub", False),
        "UW9_hub_TensorBasis": unitary_walk_support_and_revivals(UW9_hub_tb, 30, "UW9_hub", True),
        "UW_E8_BasisB": unitary_walk_support_and_revivals(qc_mat_from_q2(UW), 30, "UW_E8", False),
        "UW_E8_TensorBasis": unitary_walk_support_and_revivals(UW_tb, 30, "UW_E8", True),
    }

    return {
        "U_sym_parts_signs_pm_sqrt2_I": sym_part_signs,
        "U_skew_parts_signs_pm_sqrt2_T": skew_part_signs,
        "H8_coeff_of_sqrt2_I": H8_coeff,
        "H9_coeff_of_sqrt2_I": H9_coeff,
        "A8_hermitian_spectrum": A8_spec,
        "A9_hermitian_spectrum": A9_spec,
        "S8_sqrt2_charpoly_Z": cp_S8_s,
        "S8_sqrt2_int_roots": {str(k): v for k, v in roots_S8_s.items()},
        "S8_sqrt2_rem_poly": rem_S8_s,
        "S8_gram2_int_roots": {str(k): v for k, v in roots_S8_g2.items()},
        "S8_gram2_rem_poly": rem_S8_g2,
        "S9_sqrt2_charpoly_Z": cp_S9_s,
        "S9_sqrt2_int_roots": {str(k): v for k, v in roots_S9_s.items()},
        "S9_sqrt2_rem_poly": rem_S9_s,
        "S9_gram2_int_roots": {str(k): v for k, v in roots_S9_g2.items()},
        "S9_gram2_rem_poly": rem_S9_g2,
        "M9_has_sqrt2_entries": M9_has_sqrt2,
        "M9_charpoly_Qsqrt2": [q2_str(c) for c in cp_M9],
        "M9_int_roots": {str(k): v for k, v in M9_roots[0].items()} if M9_roots else None,
        "M9_rem_poly": M9_roots[1] if M9_roots else None,
        "M9_exact_factors": ["(x^2 - 2)^2", "(x^2 - 2x - 2)^2", "(x^2 - 4x + 2)", "x^6 - 14x^4 + 44x^2 - 8"],
        "M9_BasisB_components": m9_components,
        "M9_approx_eigs": [round(x, 9) for x in M9_eigs],
        "W_FG_charpoly_Qsqrt2": [q2_str(c) for c in cp_WFG],
        "W_FG_int_roots": {str(k): v for k, v in WFG_roots[0].items()} if WFG_roots else None,
        "W_FG_rem_poly": WFG_roots[1] if WFG_roots else None,
        "UW_E8_order": UW_order,
        "UW_E8_pow15": UW_pow15_scalar,
        "UW_E8_pow30": UW_pow30_scalar,
        "UW_E8_cyclotomic": {str(k): v for k, v in cyc_UW.items()},
        "T_bip_verified": list(T_bip_chk),
        "T_hub_verified": list(T_hub_chk),
        "interference_walks": interference,
        "S9_BasisB_exact_zero_witnesses": S9_witnesses,
        "WFG_BasisB_exact_zero_witnesses": WFG_witnesses,
        "unitary_revivals": unitary_revivals,
        "_UW9_bip": UW9_bip,
        "_UW9_hub": UW9_hub,
        "_UW": UW,
        "_UW9_bip_tb": UW9_bip_tb,
        "_UW9_hub_tb": UW9_hub_tb,
        "_UW_tb": UW_tb,
    }


def q2_mat_add(A, B):
    return [[q2_add(a, b) for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def sum_q2(lst):
    acc = Q2_ZERO
    for x in lst:
        acc = q2_add(acc, x)
    return acc


# ---------------------------------------------------------------------------
# Part 2 & Part 3: Entanglement dynamics & P_F chirality oscillation
# ---------------------------------------------------------------------------
def run_parts_2_and_3(ctx, U_exact, P, PH, P44, P44H, p1):
    # Conjugator V in SO(16) from bip_orient to hub_orient via BFS on source/sink flips
    EDGES9_1BASED = e8.EDGES + [(8, 9)]
    bip_orient = (0, 1, 0, 0, 1, 0, 1, 0)
    hub_orient = (0, 0, 1, 1, 1, 1, 1, 1)

    q = deque([(bip_orient, ())])
    seen = {bip_orient}
    hub_path = None
    while q:
        cur_o, path = q.popleft()
        if cur_o == hub_orient:
            hub_path = path
            break
        indeg = {n: 0 for n in range(1, 10)}
        outdeg = {n: 0 for n in range(1, 10)}
        inc_edges = defaultdict(list)
        for idx, ((a, b), bit) in enumerate(zip(EDGES9_1BASED, cur_o)):
            u, w = (a, b) if bit == 1 else (b, a)
            outdeg[u] += 1
            indeg[w] += 1
            inc_edges[u].append(idx)
            inc_edges[w].append(idx)
        for node in range(1, 10):
            if indeg[node] == 0 or outdeg[node] == 0:
                nxt_o = list(cur_o)
                for e_idx in inc_edges[node]:
                    nxt_o[e_idx] ^= 1
                nxt_o = tuple(nxt_o)
                if nxt_o not in seen:
                    seen.add(nxt_o)
                    kind = "src" if indeg[node] == 0 else "snk"
                    q.append((nxt_o, path + ((node, kind),)))
    assert hub_path is not None

    # Build exact V in SO(16) such that U_W9_hub = V * U_W9_bip * V^T
    V = q2_mat_eye(16)
    for node, kind in hub_path:
        Un = U_exact[node - 1] if kind == "src" else q2_mat_T(U_exact[node - 1])
        V = q2_mat_mul(Un, V)
    assert q2_mat_mul(V, q2_mat_mul(p1["_UW9_bip"], q2_mat_T(V))) == p1["_UW9_hub"]
    V_tb = qc_mat_mul(PH, qc_mat_mul(qc_mat_from_q2(V), P))
    V_perm44 = permute_tensor_factors_2_4_2_to_4_4(V_tb)
    V_44 = qc_mat_mul(P44H, qc_mat_mul(qc_mat_from_q2(V), P44))
    V_op_ranks = {
        "PF_D5_vs_A3": op_schmidt_analysis(V_tb, 8, 2, "V across (PF,D5)|A3")["op_schmidt_rank"],
        "D5_vs_PF_A3": op_schmidt_analysis(V_perm44, 4, 4, "V across D5|(PF,A3)")["op_schmidt_rank"],
        "PF_vs_D5_A3": op_schmidt_analysis(V_tb, 2, 8, "V across PF|(D5,A3)")["op_schmidt_rank"],
        "14_vs_69": op_schmidt_analysis(V_44, 4, 4, "V across {1..4}|{6..9}")["op_schmidt_rank"],
    }

    # Change of basis between Tensor Basis (P) and {1..4}|{6..9} (P44): T_tb_to_44 = P44^H * P
    T_tb_to_44 = qc_mat_mul(P44H, P)
    T_44_to_tb = qc_mat_mul(PH, P44)

    # Precompute powers of UW9_bip, UW9_hub, UW_E8 in Basis B (converted to TB and 44)
    # Better: evolve directly in TB (for P-basis states) and in 44 (for P44-basis states)!
    UW9_bip_tb = p1["_UW9_bip_tb"]
    UW9_hub_tb = p1["_UW9_hub_tb"]
    UW_tb = p1["_UW_tb"]

    UW9_bip_44 = qc_mat_mul(P44H, qc_mat_mul(qc_mat_from_q2(p1["_UW9_bip"]), P44))
    UW9_hub_44 = qc_mat_mul(P44H, qc_mat_mul(qc_mat_from_q2(p1["_UW9_hub"]), P44))
    UW_44 = qc_mat_mul(P44H, qc_mat_mul(qc_mat_from_q2(p1["_UW"]), P44))

    def analyze_day_trajectory(U_tb, U_44, max_k, name):
        # 1. Operator Schmidt ranks across k = 0..max_k
        op_traj = []
        cur_tb = qc_mat_eye(16)
        cur_44 = qc_mat_eye(16)
        # Also track entanglement & <P_F> for ALL 16 initial TB product states |pf>|a>|b>
        # State indices in TB: idx = 8*pf + 2*a + b (pf in 0..1, a in 0..3, b in 0..1)
        # Note: cur_tb columns are the evolved states U^k |pf>|a>|b> in TB!
        # And cur_44 columns are the evolved states U^k |a'>|b'> in {1..4}|{6..9} basis!
        state_traj_tb = [[] for _ in range(16)]
        state_traj_44 = [[] for _ in range(16)]
        step_summary = []

        for k in range(0, max_k + 1):
            if k > 0:
                cur_tb = qc_mat_mul(cur_tb, U_tb)
                cur_44 = qc_mat_mul(cur_44, U_44)

            # Operator Schmidt ranks at step k (fast rank only + full charpoly at key k)
            cur_perm44 = permute_tensor_factors_2_4_2_to_4_4(cur_tb)
            def op_rank(M, dA, dB):
                Op = [[M[a1 * dB + b1][a2 * dB + b2] for b1 in range(dB) for b2 in range(dB)] for a1 in range(dA) for a2 in range(dA)]
                return qc_rank(Op)

            op_ranks = {
                "PFD5_A3": op_rank(cur_tb, 8, 2),
                "D5_PFA3": op_rank(cur_perm44, 4, 4),
                "PF_D5A3": op_rank(cur_tb, 2, 8),
                "14_69": op_rank(cur_44, 4, 4),
            }
            op_traj.append({"k": k, **op_ranks})

            # State trajectories for all 16 TB states and all 16 P44 states
            s_pfd5_a3 = []
            s_d5_pfa3 = []
            s_pf_d5a3 = []
            s_14_69 = []
            pf_exps = []

            r_pfd5_a3 = Counter()
            r_d5_pfa3 = Counter()
            r_pf_d5a3 = Counter()
            r_14_69 = Counter()

            for idx in range(16):
                col_tb = [cur_tb[r][idx] for r in range(16)]
                col_44 = [cur_44[r][idx] for r in range(16)]

                a1 = fast_state_entanglement(col_tb, 8, 2)
                a2 = fast_state_entanglement(permute_vec_2_4_2_to_4_4(col_tb), 4, 4)
                a3 = fast_state_entanglement(col_tb, 2, 8)
                a4 = fast_state_entanglement(col_44, 4, 4)

                # Exact <psi_k | P_F | psi_k> in Q(sqrt(2))!
                # Rows 0..7 are V_+ (+1), rows 8..15 are V_- (-1)
                w_plus = Q2_ZERO
                w_minus = Q2_ZERO
                for r in range(8):
                    w_plus = q2_add(w_plus, qc_to_q2(qc_mul(qc_conj(col_tb[r]), col_tb[r])))
                for r in range(8, 16):
                    w_minus = q2_add(w_minus, qc_to_q2(qc_mul(qc_conj(col_tb[r]), col_tb[r])))
                pf_exp = q2_sub(w_plus, w_minus)

                state_traj_tb[idx].append({
                    "k": k,
                    "PFD5_A3": a1,
                    "D5_PFA3": a2,
                    "PF_D5A3": a3,
                    "PF_exp_q2": q2_str(pf_exp),
                    "PF_exp_float": round(q2_to_float(pf_exp), 12),
                })
                state_traj_44[idx].append({
                    "k": k,
                    "14_69": a4,
                })

                s_pfd5_a3.append(a1["entropy"])
                s_d5_pfa3.append(a2["entropy"])
                s_pf_d5a3.append(a3["entropy"])
                s_14_69.append(a4["entropy"])
                pf_exps.append(pf_exp)

                r_pfd5_a3[a1["rank"]] += 1
                r_d5_pfa3[a2["rank"]] += 1
                r_pf_d5a3[a3["rank"]] += 1
                r_14_69[a4["rank"]] += 1

            step_summary.append({
                "k": k,
                "op_ranks": op_ranks,
                "PFD5_A3_ranks": dict(r_pfd5_a3),
                "D5_PFA3_ranks": dict(r_d5_pfa3),
                "PF_D5A3_ranks": dict(r_pf_d5a3),
                "14_69_ranks": dict(r_14_69),
                "mean_S_PFD5_A3": round(sum(s_pfd5_a3) / 16.0, 12),
                "max_S_PFD5_A3": round(max(s_pfd5_a3), 12),
                "mean_S_D5_PFA3": round(sum(s_d5_pfa3) / 16.0, 12),
                "max_S_D5_PFA3": round(max(s_d5_pfa3), 12),
                "mean_S_PF_D5A3": round(sum(s_pf_d5a3) / 16.0, 12),
                "max_S_PF_D5A3": round(max(s_pf_d5a3), 12),
                "mean_S_14_69": round(sum(s_14_69) / 16.0, 12),
                "max_S_14_69": round(max(s_14_69), 12),
                "PF_exp_Vplus_set": sorted({q2_str(pf_exps[i]) for i in range(8)}),
                "PF_exp_Vminus_set": sorted({q2_str(pf_exps[i]) for i in range(8, 16)}),
                "PF_exp_Vplus_mean": round(sum(q2_to_float(pf_exps[i]) for i in range(8)) / 8.0, 12),
                "PF_exp_Vminus_mean": round(sum(q2_to_float(pf_exps[i]) for i in range(8, 16)) / 8.0, 12),
            })

        return {
            "name": name,
            "max_k": max_k,
            "step_summary": step_summary,
            "state_0_tb_traj": state_traj_tb[0],   # |+> |0> |0>
            "state_8_tb_traj": state_traj_tb[8],   # |-> |0> |0>
            "state_0_44_traj": state_traj_44[0],   # |0> |0> in {1..4}|{6..9}
            "_all_state_traj_tb": state_traj_tb,
            "_all_state_traj_44": state_traj_44,
        }

    traj_bip = analyze_day_trajectory(UW9_bip_tb, UW9_bip_44, 30, "UW9_bip")
    traj_hub = analyze_day_trajectory(UW9_hub_tb, UW9_hub_44, 30, "UW9_hub")
    traj_e8 = analyze_day_trajectory(UW_tb, UW_44, 30, "UW_E8")

    # Compare bip vs hub: how many (k, state) pairs differ in entropy / rank / <P_F>?
    bip_vs_hub = {
        "steps_with_diff_op_ranks": [],
        "steps_with_diff_mean_S_PFD5_A3": [],
        "steps_with_diff_mean_S_D5_PFA3": [],
        "steps_with_diff_mean_S_PF_D5A3": [],
        "steps_with_diff_mean_S_14_69": [],
        "steps_with_diff_PF_exp_Vplus_mean": [],
        "state_0_diff_D5_PFA3_steps": [],
    }
    for k in range(31):
        sb = traj_bip["step_summary"][k]
        sh = traj_hub["step_summary"][k]
        if sb["op_ranks"] != sh["op_ranks"]:
            bip_vs_hub["steps_with_diff_op_ranks"].append({"k": k, "bip": sb["op_ranks"], "hub": sh["op_ranks"]})
        if abs(sb["mean_S_PFD5_A3"] - sh["mean_S_PFD5_A3"]) > 1e-10:
            bip_vs_hub["steps_with_diff_mean_S_PFD5_A3"].append(k)
        if abs(sb["mean_S_D5_PFA3"] - sh["mean_S_D5_PFA3"]) > 1e-10:
            bip_vs_hub["steps_with_diff_mean_S_D5_PFA3"].append(k)
        if abs(sb["mean_S_PF_D5A3"] - sh["mean_S_PF_D5A3"]) > 1e-10:
            bip_vs_hub["steps_with_diff_mean_S_PF_D5A3"].append(k)
        if abs(sb["mean_S_14_69"] - sh["mean_S_14_69"]) > 1e-10:
            bip_vs_hub["steps_with_diff_mean_S_14_69"].append(k)
        if abs(sb["PF_exp_Vplus_mean"] - sh["PF_exp_Vplus_mean"]) > 1e-10:
            bip_vs_hub["steps_with_diff_PF_exp_Vplus_mean"].append(k)
        if abs(traj_bip["state_0_tb_traj"][k]["D5_PFA3"]["entropy"] - traj_hub["state_0_tb_traj"][k]["D5_PFA3"]["entropy"]) > 1e-10:
            bip_vs_hub["state_0_diff_D5_PFA3_steps"].append(k)

    # Check if <psi_k | P_F | psi_k> has an exact period dividing 30 on any state in bip or hub
    def find_pf_periods(traj):
        periods = []
        for idx in range(16):
            seq = [step["PF_exp_q2"] for step in traj["_all_state_traj_tb"][idx]]
            p_found = None
            for d in (1, 2, 3, 5, 6, 10, 15, 30):
                if all(seq[k] == seq[k + d] for k in range(31 - d)):
                    p_found = d
                    break
            periods.append(p_found)
        return dict(Counter(periods))

    # Explicit k=1 and k=15 state vectors on |+>|0>|0>_TB and |0>|0>_44 for bip vs hub
    def col0_tb_amps(M_tb):
        return [
            {"pf": r >> 3, "d5": (r >> 1) & 3, "a3": r & 1, "amp": qc_str(M_tb[r][0])}
            for r in range(16) if not qc_is_zero(M_tb[r][0])
        ]

    def col0_44_amps(M_44):
        return [
            {"1..4": r >> 2, "6..9": r & 3, "amp": qc_str(M_44[r][0])}
            for r in range(16) if not qc_is_zero(M_44[r][0])
        ]

    def mat_pow_qc(M, k):
        c = qc_mat_eye(16)
        for _ in range(k):
            c = qc_mat_mul(c, M)
        return c

    state_witnesses = {
        "bip_k1_plus00_TB": col0_tb_amps(UW9_bip_tb),
        "hub_k1_plus00_TB": col0_tb_amps(UW9_hub_tb),
        "bip_k15_plus00_TB": col0_tb_amps(mat_pow_qc(UW9_bip_tb, 15)),
        "hub_k15_plus00_TB": col0_tb_amps(mat_pow_qc(UW9_hub_tb, 15)),
        "bip_k15_00_44": col0_44_amps(mat_pow_qc(UW9_bip_44, 15)),
        "hub_k15_00_44": col0_44_amps(mat_pow_qc(UW9_hub_44, 15)),
    }

    return {
        "hub_conjugation_from_bip": {
            "path_source_sink": [(n, knd) for n, knd in hub_path],
            "conjugator_V_op_schmidt_ranks": V_op_ranks,
        },
        "state_witnesses_k1_k15": state_witnesses,
        "traj_UW9_bip": {k: v for k, v in traj_bip.items() if not k.startswith("_")},
        "traj_UW9_hub": {k: v for k, v in traj_hub.items() if not k.startswith("_")},
        "traj_UW_E8": {k: v for k, v in traj_e8.items() if not k.startswith("_")},
        "bip_vs_hub_comparison": bip_vs_hub,
        "PF_expectation_periods": {
            "UW9_bip": find_pf_periods(traj_bip),
            "UW9_hub": find_pf_periods(traj_hub),
            "UW_E8": find_pf_periods(traj_e8),
        },
    }


def main():
    t0 = time.time()
    os.makedirs("<local-path>", exist_ok=True)
    ctx = build_basis_B_and_U1_to_8()
    U_exact = build_U1_to_U9(ctx)
    P, PH, _, _ = build_tensor_basis_D5_x_A3(ctx, U_exact)
    P44, P44H = build_tensor_basis_14_x_69(ctx)
    print(f"[t={time.time()-t0:.2f}s] Built U_1..U_9 and tensor bases", flush=True)

    p1 = run_part1(ctx, U_exact, P, PH)
    print(f"[t={time.time()-t0:.2f}s] Finished Part 1 (Weil walk spectra & interference)", flush=True)

    p23 = run_parts_2_and_3(ctx, U_exact, P, PH, P44, P44H, p1)
    print(f"[t={time.time()-t0:.2f}s] Finished Parts 2 & 3 (Entanglement dynamics & P_F oscillation)", flush=True)

    p1_clean = {k: v for k, v in p1.items() if not k.startswith("_")}
    elapsed = round(time.time() - t0, 3)

    results = {
        "meta": {
            "run": 1523,
            "date": "2026-11-28",
            "elapsed_sec": elapsed,
            "python_version": sys.version.split()[0],
        },
        "part1_weil_walks_interference_spectra": p1_clean,
        "part2_and_3_entanglement_and_PF": p23,
    }
    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)

    print(f"\nRun 1523 completed in {elapsed}s")
    print("=== PART 1: Spectra & Interference ===")
    print("  U_i + U_i^T signs of +-sqrt(2)*I:", p1_clean["U_sym_parts_signs_pm_sqrt2_I"])
    print("  U_i - U_i^T signs of +-sqrt(2)*T_i:", p1_clean["U_skew_parts_signs_pm_sqrt2_T"])
    print("  H_8 = %d*sqrt(2)*I, H_9 = %d*sqrt(2)*I" % (p1_clean["H8_coeff_of_sqrt2_I"], p1_clean["H9_coeff_of_sqrt2_I"]))
    print("  A_8 spectrum (x^2 roots & rem):", p1_clean["A8_hermitian_spectrum"])
    print("  A_9 spectrum (x^2 roots & rem):", p1_clean["A9_hermitian_spectrum"])
    print("  sqrt(2)*S_8 charpoly & roots:", p1_clean["S8_sqrt2_int_roots"], "rem:", p1_clean["S8_sqrt2_rem_poly"])
    print("  sqrt(2)*S_9 charpoly & roots:", p1_clean["S9_sqrt2_int_roots"], "rem:", p1_clean["S9_sqrt2_rem_poly"])
    print("  M_9 charpoly:", p1_clean["M9_charpoly_Qsqrt2"])
    print("  M_9 int_roots:", p1_clean["M9_int_roots"], "rem:", p1_clean["M9_rem_poly"], "approx_eigs:", p1_clean["M9_approx_eigs"])
    print("  W_FG charpoly:", p1_clean["W_FG_charpoly_Qsqrt2"], "roots:", p1_clean["W_FG_int_roots"], "rem:", p1_clean["W_FG_rem_poly"])
    print("  UW_E8 order:", p1_clean["UW_E8_order"], "pow15:", p1_clean["UW_E8_pow15"], "pow30:", p1_clean["UW_E8_pow30"], "cyc:", p1_clean["UW_E8_cyclotomic"])
    for k, v in p1_clean["interference_walks"].items():
        first_3 = [(s["k"], s["destructive_zeros"], s["unreachable_zeros"], s["revival_cols"]) for s in v["by_k"][:6]]
        print(f"  Walk {k}: first_destr_k={v['first_destructive_zero_k']}, total_destr={v['total_destructive_zeros_k1_to_max']}, k=1..6={first_3}")
    print("  S9 witnesses:", p1_clean["S9_BasisB_exact_zero_witnesses"])
    print("  WFG witnesses:", p1_clean["WFG_BasisB_exact_zero_witnesses"])
    for k, v in p1_clean["unitary_revivals"].items():
        print(f"  Unitary {k}: full_revivals={v['exact_full_revivals_k']}, perm_k={v['all_cols_single_basis_state_k']}")

    print("\n=== PARTS 2 & 3: Day Entanglement & P_F ===")
    print("  Hub conjugator path:", p23["hub_conjugation_from_bip"])
    print("  Bip vs Hub diff summary:", p23["bip_vs_hub_comparison"])
    print("  P_F periods:", p23["PF_expectation_periods"])
    for tag in ("traj_UW9_bip", "traj_UW9_hub", "traj_UW_E8"):
        print(f"\n  --- {tag} ---")
        for row in p23[tag]["step_summary"]:
            print(
                f"    k={row['k']:2d} | op={row['op_ranks']} | "
                f"meanS=(PFD5|A3:{row['mean_S_PFD5_A3']:.4f}, D5|PFA3:{row['mean_S_D5_PFA3']:.4f}, "
                f"PF|D5A3:{row['mean_S_PF_D5A3']:.4f}, 14|69:{row['mean_S_14_69']:.4f}) | "
                f"<PF>+={row['PF_exp_Vplus_mean']:+.4f}, <PF>-={row['PF_exp_Vminus_mean']:+.4f}"
            )


if __name__ == "__main__":
    main()
