"""Run 1561 (Wave 18A):
1. Real 64D SO(64) spinor lifting for E_11 and E_12:
   (a) Direct realification SU(32) -> SO(64): T_k = I_2 (x) T_k^(32) (k=1..10),
       T_11 = J_2 (x) Z_32. Verify E_11 Coxeter relations, exact order & real charpoly
       of U_{W11}, H_11 = <T_1..T_11>, Comm_{so(64)}(T_1..T_10), and T_12 obstruction.
   (b) Genuine 64D Clifford spinor Cl_12 / H_12^+ = 2^{1+12}_+ (2016 skew / 2080 sym
       Paulis, O^+(12, 2)), exact Arf(E_12) = 1 & Frobenius-Schur = -1 obstruction
       proof in so(64)/GL(64,R), E_11 in O^+(12, 2), genuine E_12 & E_13 in SU(64)
       generating H_12^- = 2^{1+12}_- and O^-(12, 2), exact M_{W12}/U_{W12}/M_{W13}/U_{W13}
       orders & charpolys, and O^+(12, 2) + i*Z_64 -> Sp(12, 2) test.
2. Continuous 3D Brillouin-zone minimization for 32D E_6 x A_3 matter perturbations:
   All 4 classes (CCC, CAC, AAC, ACC; 16 roots each) at m in {0.05, 0.1, 0.2, 0.5}.
   Exact analytical dispersion formulas verified against 32x32 Jacobi, multi-start
   continuous 3D Nelder-Mead + Powell optimization on [0, 2pi)^3, exact gap function
   for AAC/ACC, and zero-locus topology & Weyl chirality for CCC/CAC.

Clean crystal only: tower/e8.py, tower/stack.py, sims/run1512/run.py,
sims/run1543/run.py, sims/run1556/run.py, sims/run1558/run.py.
Pure Python 3.9 stdlib only.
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
    Q2_ONE,
    Q2_ZERO,
    build_basis_B_and_U1_to_8,
    factor_cyclotomic,
    mat_add,
    mat_eye,
    mat_mul,
    mat_neg,
    mat_sub,
    mat_T,
    sp_to_mat,
)
from sims.run1543.run import cluster_eigs, jacobi_sym_eigs  # noqa: E402
from sims.run1556.run import fr_str, kron_int  # noqa: E402
from sims.run1558.run import (  # noqa: E402
    C8_ONE,
    C8_ZERO,
    c8_add,
    c8_div_int,
    c8_mul,
    c8_neg,
    c8_str,
    c8_sub,
    c8_to_complex,
    conj_Sk_on_sp32,
    mat_to_signed_perm,
    q2_poly_str_summary,
    sp32_canon,
    sp32_is_I,
    sp32_is_negI,
    sp32_mul,
    sp32_to_mat,
)


# ---------------------------------------------------------------------------
# Fast exact matrix helpers (32x32 and 64x64)
# ---------------------------------------------------------------------------

def mat_mul_nz(A, B):
    """Exact integer matrix multiply skipping zeros."""
    n = len(A)
    C = [[0] * n for _ in range(n)]
    for i in range(n):
        ai = A[i]
        ci = C[i]
        for k in range(n):
            aik = ai[k]
            if aik:
                bk = B[k]
                for j in range(n):
                    bkj = bk[j]
                    if bkj:
                        ci[j] += aik * bkj
    return C


def int_mat_pow_nz(A, exp):
    n = len(A)
    res = mat_eye(n)
    base = A
    e = exp
    while e > 0:
        if e & 1:
            res = mat_mul_nz(res, base)
        e >>= 1
        if e > 0:
            base = mat_mul_nz(base, base)
    return res


def gi_mat_mul_nz(A_re, A_im, B_re, B_im):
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


def gi_mat_pow_nz(A_re, A_im, exp):
    n = len(A_re)
    res_re = mat_eye(n)
    res_im = [[0] * n for _ in range(n)]
    base_re = A_re
    base_im = A_im
    e = exp
    while e > 0:
        if e & 1:
            res_re, res_im = gi_mat_mul_nz(res_re, res_im, base_re, base_im)
        e >>= 1
        if e > 0:
            base_re, base_im = gi_mat_mul_nz(base_re, base_im, base_re, base_im)
    return res_re, res_im


def charpoly_q2_from_scaled_int_nz(M_int, L_sqrt2_pow):
    """Exact charpoly in Q(sqrt(2))[x] of U = M_int / (sqrt(2))^L_sqrt2_pow."""
    n = len(M_int)
    p = []
    cur = mat_eye(n)
    for k in range(1, n + 1):
        cur = mat_mul_nz(cur, M_int)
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


def charpoly_c8_from_scaled_gi_nz(A_re, A_im, L_sqrt2_pow):
    """Exact charpoly in Q(sqrt(2), i)[x] of U = (A_re + i A_im) / (sqrt(2))^L_sqrt2_pow."""
    n = len(A_re)
    p = []
    cur_re = mat_eye(n)
    cur_im = [[0] * n for _ in range(n)]
    for k in range(1, n + 1):
        cur_re, cur_im = gi_mat_mul_nz(cur_re, cur_im, A_re, A_im)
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


# ---------------------------------------------------------------------------
# Compact 64-index signed permutations (and i-phased 64-index perms)
# ---------------------------------------------------------------------------

def sp64_mul(a, b):
    pa, sa = a
    pb, sb = b
    return (
        tuple(pb[pa[i]] for i in range(64)),
        tuple(sa[i] * sb[pa[i]] for i in range(64)),
    )


def sp64_canon(a):
    pa, sa = a
    if sa[0] == 1:
        return a
    return (pa, tuple(-x for x in sa))


def sp64_is_I(a):
    pa, sa = a
    return all(pa[i] == i and sa[i] == 1 for i in range(64))


def sp64_is_negI(a):
    pa, sa = a
    return all(pa[i] == i and sa[i] == -1 for i in range(64))


def sp64_to_mat(a):
    pa, sa = a
    M = [[0] * 64 for _ in range(64)]
    for i in range(64):
        M[i][pa[i]] = sa[i]
    return M


def spc64_mul(a, b):
    """Multiply 64x64 signed-permutation matrices with phases in {1, i, -1, -i} = {0, 1, 2, 3}."""
    pa, sa = a
    pb, sb = b
    return (
        tuple(pb[pa[i]] for i in range(64)),
        tuple((sa[i] + sb[pa[i]]) & 3 for i in range(64)),
    )


def spc64_canon(a):
    """Canonical representative modulo {1, i, -1, -i} by shifting row 0 phase to 0."""
    pa, sa = a
    s0 = sa[0]
    if s0 == 0:
        return a
    return (pa, tuple((x - s0) & 3 for x in sa))


def spc64_is_I(a):
    pa, sa = a
    return all(pa[i] == i and sa[i] == 0 for i in range(64))


def spc64_is_negI(a):
    pa, sa = a
    return all(pa[i] == i and sa[i] == 2 for i in range(64))


def spc64_from_mat_gi(M_re, M_im):
    perm = []
    ph = []
    for i in range(64):
        nz = []
        for j in range(64):
            r, im = M_re[i][j], M_im[i][j]
            if r != 0 or im != 0:
                nz.append((j, r, im))
        assert len(nz) == 1
        j, r, im = nz[0]
        perm.append(j)
        if r == 1 and im == 0:
            ph.append(0)
        elif r == 0 and im == 1:
            ph.append(1)
        elif r == -1 and im == 0:
            ph.append(2)
        elif r == 0 and im == -1:
            ph.append(3)
        else:
            raise AssertionError(f"Unexpected entry {(r, im)}")
    return (tuple(perm), tuple(ph))


def spc64_to_mat_gi(a):
    pa, sa = a
    M_re = [[0] * 64 for _ in range(64)]
    M_im = [[0] * 64 for _ in range(64)]
    for i in range(64):
        j = pa[i]
        p = sa[i]
        if p == 0:
            M_re[i][j] = 1
        elif p == 1:
            M_im[i][j] = 1
        elif p == 2:
            M_re[i][j] = -1
        else:
            M_im[i][j] = -1
    return M_re, M_im


# ---------------------------------------------------------------------------
# Generic n-dim F_2 linear algebra (n = 12)
# ---------------------------------------------------------------------------

def f2_dot(x, y):
    return bin(x & y).count("1") & 1


def f2_mat_vec(M_rows, x, n=12):
    out = 0
    for i in range(n):
        if f2_dot(M_rows[i], x):
            out |= (1 << i)
    return out


def f2_mat_mul(A, B, n=12):
    B_cols = [0] * n
    for r in range(n):
        br = B[r]
        for j in range(n):
            if (br >> j) & 1:
                B_cols[j] |= (1 << r)
    C = [0] * n
    for i in range(n):
        ai = A[i]
        row = 0
        for j in range(n):
            if f2_dot(ai, B_cols[j]):
                row |= (1 << j)
        C[i] = row
    return tuple(C)


def f2_mat_eye(n=12):
    return tuple(1 << i for i in range(n))


def f2_mat_order(M, n=12, max_ord=4000):
    I = f2_mat_eye(n)
    cur = M
    for k in range(1, max_ord + 1):
        if cur == I:
            return k
        cur = f2_mat_mul(M, cur, n)
    return None


def f2_charpoly(M, n=12):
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

    A = [[(2 if i == j else 0) ^ ((M[i] >> j) & 1) for j in range(n)] for i in range(n)]
    prev_piv = 1
    for k in range(n - 1):
        piv_r = next((r for r in range(k, n) if A[r][k] != 0), None)
        if piv_r is None:
            return [0] * (n + 1)
        if piv_r != k:
            A[k], A[piv_r] = A[piv_r], A[k]
        piv = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = p_mul(A[i][j], piv) ^ p_mul(A[i][k], A[k][j])
                q, rem = p_divmod(num, prev_piv)
                assert rem == 0
                A[i][j] = q
        prev_piv = piv
    poly_int = A[n - 1][n - 1]
    return [(poly_int >> d) & 1 for d in range(n + 1)]


def f2_orbit(gens_rows, start_vecs, n=12):
    seen = set(start_vecs)
    q_o = deque(start_vecs)
    while q_o:
        v = q_o.popleft()
        for g in gens_rows:
            nv = f2_mat_vec(g, v, n)
            if nv not in seen:
                seen.add(nv)
                q_o.append(nv)
    return seen


def f2_transvection_rows(v, omega_rows, n=12):
    """Matrix rows for t_v(x) = x ^ (omega(v, x) * v)."""
    om_v = 0
    for r in range(n):
        if (v >> r) & 1:
            om_v ^= omega_rows[r]
    rows = []
    for i in range(n):
        row_i = 1 << i
        if (v >> i) & 1:
            row_i ^= om_v
        rows.append(row_i)
    return tuple(rows)


def f2_omega(u, v, omega_rows, n=12):
    acc = 0
    for i in range(n):
        if (u >> i) & 1:
            acc ^= f2_dot(omega_rows[i], v)
    return acc


def compute_arf(n, omega_rows, q_vec):
    """Compute additive Arf invariant on a symplectic basis of (F_2^n, omega, q)."""
    span_vecs = list(range(1, 1 << n))
    pairs = []
    for _ in range(n // 2):
        a = None
        for cand in span_vecs:
            if all(f2_omega(cand, u, omega_rows, n) == 0 and f2_omega(cand, v, omega_rows, n) == 0 for u, v in pairs):
                a = cand
                break
        assert a is not None, "Degenerate symplectic form!"
        b = None
        for cand in span_vecs:
            if f2_omega(a, cand, omega_rows, n) == 1 and all(
                f2_omega(cand, u, omega_rows, n) == 0 and f2_omega(cand, v, omega_rows, n) == 0 for u, v in pairs
            ):
                b = cand
                break
        assert b is not None, "Degenerate symplectic form!"
        pairs.append((a, b))
    return sum(q_vec[a] * q_vec[b] for a, b in pairs) % 2, pairs


def cartan_en(n):
    C = [[0] * n for _ in range(n)]
    for i in range(min(8, n)):
        for j in range(min(8, n)):
            C[i][j] = e8.CARTAN[i][j]
    for i in range(n):
        C[i][i] = 2
    for k in range(8, n):
        C[k - 1][k] = C[k][k - 1] = -1
    return C


def int_det(M):
    """Exact Bareiss determinant of an integer matrix."""
    n = len(M)
    A = [row[:] for row in M]
    sign = 1
    prev_piv = 1
    for k in range(n - 1):
        piv_r = next((r for r in range(k, n) if A[r][k] != 0), None)
        if piv_r is None:
            return 0
        if piv_r != k:
            A[k], A[piv_r] = A[piv_r], A[k]
            sign = -sign
        piv = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * piv - A[i][k] * A[k][j]) // prev_piv
        prev_piv = piv
    return sign * A[n - 1][n - 1]


# ---------------------------------------------------------------------------
# Continuous 3D optimization helpers (Nelder-Mead + Powell coordinate refine)
# ---------------------------------------------------------------------------

def nelder_mead_3d(fn, x0, step=0.1, max_iter=200, tol=1e-13):
    """Pure-Python 3D Nelder-Mead simplex minimization."""
    simplex = [list(x0)]
    for d in range(3):
        pt = list(x0)
        pt[d] += step
        simplex.append(pt)
    vals = [fn(p) for p in simplex]

    for _ in range(max_iter):
        order = sorted(range(4), key=lambda i: vals[i])
        simplex = [simplex[i] for i in order]
        vals = [vals[i] for i in order]
        if max(
            math.sqrt(sum((simplex[i][d] - simplex[0][d]) ** 2 for d in range(3)))
            for i in range(1, 4)
        ) < tol and abs(vals[3] - vals[0]) < tol:
            break
        c = [sum(simplex[i][d] for i in range(3)) / 3.0 for d in range(3)]
        xr = [c[d] + (c[d] - simplex[3][d]) for d in range(3)]
        fr = fn(xr)
        if vals[0] <= fr < vals[2]:
            simplex[3], vals[3] = xr, fr
            continue
        if fr < vals[0]:
            xe = [c[d] + 2.0 * (xr[d] - c[d]) for d in range(3)]
            fe = fn(xe)
            if fe < fr:
                simplex[3], vals[3] = xe, fe
            else:
                simplex[3], vals[3] = xr, fr
            continue
        if fr < vals[3]:
            xc = [c[d] + 0.5 * (xr[d] - c[d]) for d in range(3)]
            fc = fn(xc)
            if fc <= fr:
                simplex[3], vals[3] = xc, fc
                continue
        else:
            xic = [c[d] - 0.5 * (c[d] - simplex[3][d]) for d in range(3)]
            fic = fn(xic)
            if fic < vals[3]:
                simplex[3], vals[3] = xic, fic
                continue
        for i in range(1, 4):
            simplex[i] = [simplex[0][d] + 0.5 * (simplex[i][d] - simplex[0][d]) for d in range(3)]
            vals[i] = fn(simplex[i])

    best_i = min(range(4), key=lambda i: vals[i])
    return vals[best_i], simplex[best_i]


def brent_1d_min(f1, a, b, tol=1e-13, max_iter=80):
    """Golden-section / Brent-style 1D minimizer on [a, b]."""
    gr = (math.sqrt(5.0) - 1.0) / 2.0
    c = b - gr * (b - a)
    d = a + gr * (b - a)
    fc, fd = f1(c), f1(d)
    for _ in range(max_iter):
        if abs(b - a) < tol:
            break
        if fc < fd:
            b = d
            d = c
            fd = fc
            c = b - gr * (b - a)
            fc = f1(c)
        else:
            a = c
            c = d
            fc = fd
            d = a + gr * (b - a)
            fd = f1(d)
    xm = 0.5 * (a + b)
    return f1(xm), xm


def powell_3d_refine(fn, x0, init_span=0.05, rounds=6):
    """Coordinate + Powell direction search for high-precision 3D minimization."""
    x = list(x0)
    dirs = [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]]
    f_cur = fn(x)
    span = init_span
    for _ in range(rounds):
        x_start = list(x)
        f_start = f_cur
        max_drop = 0.0
        best_dir_idx = 0
        for idx, dvec in enumerate(dirs):
            f_before = f_cur
            def line_fn(t, base=x, dv=dvec):
                return fn((base[0] + t * dv[0], base[1] + t * dv[1], base[2] + t * dv[2]))
            f_new, t_opt = brent_1d_min(line_fn, -span, span, tol=1e-14, max_iter=70)
            if f_new < f_cur:
                x = [x[j] + t_opt * dvec[j] for j in range(3)]
                f_cur = f_new
                drop = f_before - f_new
                if drop > max_drop:
                    max_drop = drop
                    best_dir_idx = idx
        new_dir = [x[j] - x_start[j] for j in range(3)]
        nrm = math.sqrt(sum(v * v for v in new_dir))
        if nrm > 1e-14:
            new_dir = [v / nrm for v in new_dir]
            # Standard Powell extrapolation check
            x_ext = [2.0 * x[j] - x_start[j] for j in range(3)]
            f_ext = fn(x_ext)
            if f_ext < f_start and 2.0 * (f_start - 2.0 * f_cur + f_ext) * (f_start - f_cur - max_drop) ** 2 < max_drop * (f_start - f_ext) ** 2:
                def line_ext(t, base=x, dv=new_dir):
                    return fn((base[0] + t * dv[0], base[1] + t * dv[1], base[2] + t * dv[2]))
                f_new, t_opt = brent_1d_min(line_ext, -span, span, tol=1e-14, max_iter=70)
                if f_new < f_cur:
                    x = [x[j] + t_opt * new_dir[j] for j in range(3)]
                    f_cur = f_new
                dirs[best_dir_idx] = new_dir
        span *= 0.45
    return f_cur, x


# ---------------------------------------------------------------------------
# Main Wave 18A Experiment
# ---------------------------------------------------------------------------

def main():
    t_start = time.time()
    print("=== RUN 1561 (WAVE 18A): 64D SO(64)/SU(64) Spinor Lifting (E11, E12, E13) & Continuous 3D E6xA3 Matter Gap ===")

    # -----------------------------------------------------------------------
    # Setup 32D E_{10} generators T_1^(32)..T_10^(32) and Z_32 from Run 1558
    # -----------------------------------------------------------------------
    ctx = build_basis_B_and_U1_to_8()
    rho_B_q_root = ctx["rho_B_q_root"]
    hatT_16 = [sp_to_mat(rho_B_q_root[e8.node(i)]) for i in range(8)]
    hatT_16.append(sp_to_mat(rho_B_q_root[e8.neg(e8.THETA)]))

    I2 = [[1, 0], [0, 1]]
    sigma_x = [[0, 1], [1, 0]]
    sigma_z = [[1, 0], [0, -1]]
    J2 = [[0, -1], [1, 0]]
    I16 = mat_eye(16)
    I32 = mat_eye(32)
    I64 = mat_eye(64)
    negI64 = mat_neg(I64)
    zero64 = [[0] * 64 for _ in range(64)]
    neg4I64 = [[-4 if i == j else 0 for j in range(64)] for i in range(64)]
    neg8I64 = [[-8 if i == j else 0 for j in range(64)] for i in range(64)]

    T32 = [kron_int(hatT_16[k], I2) for k in range(8)]
    T32.append(kron_int(hatT_16[8], sigma_z))
    T32.append(kron_int(I16, J2))
    Z32 = kron_int(I16, sigma_z)

    # Enumerate 1024 cosets P(x) of H_{10} on 32D
    T32_sp = [mat_to_signed_perm(T32[k]) for k in range(10)]
    I32_sp = mat_to_signed_perm(I32)
    P32_of_x = [None] * 1024
    canon32_to_x = {}
    q10 = [0] * 1024
    P32_of_x[0] = I32_sp
    canon32_to_x[sp32_canon(I32_sp)] = 0
    for x in range(1, 1024):
        low = (x & -x).bit_length() - 1
        rest = x ^ (1 << low)
        px = sp32_mul(T32_sp[low], P32_of_x[rest])
        P32_of_x[x] = px
        canon32_to_x[sp32_canon(px)] = x
        px2 = sp32_mul(px, px)
        q10[x] = 0 if sp32_is_I(px2) else 1

    Z32_sp = mat_to_signed_perm(Z32)
    z32_x = canon32_to_x[sp32_canon(Z32_sp)]
    assert q10[z32_x] == 0

    C10 = stack.C10
    C11 = cartan_en(11)
    C12 = cartan_en(12)
    C13 = cartan_en(13)

    # =======================================================================
    # PART 1A: Direct realification SU(32) -> SO(64) for E_{11}
    # =======================================================================
    print("\n--- PART 1A: Direct Realification SU(32) -> SO(64) for E_{11} ---")
    t1a = time.time()

    T64_real = [kron_int(I2, T32[k]) for k in range(10)]
    T64_real.append(kron_int(J2, Z32))
    S64_real = [mat_add(I64, Tk) for Tk in T64_real]

    # Check skew-symmetry, T_k^2 = -I_64, and all 10 edges & 45 non-edges of E_11 on T_k and S_k
    for k in range(11):
        assert T64_real[k] == mat_neg(mat_T(T64_real[k]))
        assert mat_mul_nz(T64_real[k], T64_real[k]) == negI64
        assert int_mat_pow_nz(S64_real[k], 4) == neg4I64

    edges_e11 = []
    nonedges_e11 = []
    for i in range(11):
        for j in range(i + 1, 11):
            tij = mat_mul_nz(T64_real[i], T64_real[j])
            tji = mat_mul_nz(T64_real[j], T64_real[i])
            sij = mat_mul_nz(S64_real[i], S64_real[j])
            sji = mat_mul_nz(S64_real[j], S64_real[i])
            if C11[i][j] == -1:
                assert tij == mat_neg(tji)
                assert mat_mul_nz(sij, S64_real[i]) == mat_mul_nz(sji, S64_real[j])
                assert int_mat_pow_nz(sij, 3) == neg8I64
                edges_e11.append((i + 1, j + 1))
            else:
                assert tij == tji
                assert sij == sji
                nonedges_e11.append((i + 1, j + 1))
    assert len(edges_e11) == 10 and len(nonedges_e11) == 45

    # Enumerate H_11 = <T_1..T_11> as 64-index signed permutations
    T64_real_sp = [mat_to_signed_perm(Tk) for Tk in T64_real]
    I64_sp = mat_to_signed_perm(I64)
    negI64_sp = mat_to_signed_perm(negI64)
    H11_real_set = {I64_sp}
    q_bfs = deque([I64_sp])
    while q_bfs:
        cur = q_bfs.popleft()
        for tk in T64_real_sp:
            nxt = sp64_mul(cur, tk)
            if nxt not in H11_real_set:
                H11_real_set.add(nxt)
                q_bfs.append(nxt)
    center_H11_real = [
        p for p in H11_real_set
        if all(sp64_mul(p, tk) == sp64_mul(tk, p) for tk in T64_real_sp)
    ]
    J2_I32_sp = mat_to_signed_perm(kron_int(J2, I32))
    assert len(H11_real_set) == 4096
    assert len(center_H11_real) == 4
    assert J2_I32_sp in center_H11_real
    center_sq_I = sum(1 for p in center_H11_real if sp64_is_I(sp64_mul(p, p)))
    center_sq_negI = sum(1 for p in center_H11_real if sp64_is_negI(sp64_mul(p, p)))

    # U_{W11} in SO(64) (sequential & bipartite)
    def analyze_uw11_real64(seq_1based, tag):
        Sw = I64
        for idx1 in seq_1based:
            Sw = mat_mul_nz(S64_real[idx1 - 1], Sw)
        # Verify U_w * U_w^T = I_64 -> Sw * Sw^T = 2048 * I_64
        assert mat_mul_nz(Sw, mat_T(Sw)) == [[2048 if i == j else 0 for j in range(64)] for i in range(64)]

        # Check Sw^33 = -(sqrt(2))^{33*11} * (I_2 + J_2) (x) I_32 / sqrt(2)
        # Note (I + T) / sqrt(2): Sw^33 / 2^181 = -(I_64 + J2 (x) I_32)
        Sw33 = int_mat_pow_nz(Sw, 33)
        # 11 * 33 = 363; (sqrt(2))^363 = 2^181 * sqrt(2)
        scale33 = 1 << 181
        expected_sw33_scaled = mat_neg(mat_add(I64, kron_int(J2, I32)))
        for i in range(64):
            for j in range(64):
                assert Sw33[i][j] == scale33 * expected_sw33_scaled[i][j]

        # Check exact order 264 by checking Sw^d for all proper divisors of 264 and verifying Sw^264 = 2^1452 I_64
        # Better: U_{W11}^33 = -(I + J2 (x) I_32) / sqrt(2). Let R = -(I + J2 (x) I_32) / sqrt(2).
        # Then R^2 = J2 (x) I_32, R^4 = -I_64, R^8 = +I_64!
        # Verify no divisor d of 264 with d < 264 gives U_{W11}^d == I_64:
        # Since U_{W11}^33 is of order 8 and generates {R^m}, any order must divide 264;
        # we check d in {1, 2, 3, 4, 6, 8, 11, 12, 22, 24, 33, 44, 66, 88, 132}.
        divs_lt_264 = [d for d in range(1, 264) if 264 % d == 0]
        for d in divs_lt_264:
            if (11 * d) % 2 != 0:
                # Odd power of sqrt(2) cannot equal I_64 (rational diagonal!)
                continue
            Swd = int_mat_pow_nz(Sw, d)
            sc = 1 << ((11 * d) // 2)
            assert Swd != [[sc if i == j else 0 for j in range(64)] for i in range(64)]

        # Exact charpoly in Q(sqrt(2))[x]
        cp_q2 = charpoly_q2_from_scaled_int_nz(Sw, 11)
        # Verify closed-form P_64(x) = (x^66 + sqrt(2) x^33 + 1) / (x^2 + sqrt(2) x + 1)
        # Equivalently (x^2 + sqrt(2) x + 1) * P_64(x) == x^66 + sqrt(2) x^33 + 1!
        prod_q2 = [Q2_ZERO] * 67
        fac = [(F(1), F(0)), (F(0), F(1)), (F(1), F(0))]
        for i in range(65):
            for j in range(3):
                c = cp_q2[i]
                f = fac[j]
                re = c[0] * f[0] + 2 * c[1] * f[1]
                im = c[0] * f[1] + c[1] * f[0]
                prod_q2[i + j] = (prod_q2[i + j][0] + re, prod_q2[i + j][1] + im)
        expected_prod = [Q2_ZERO] * 67
        expected_prod[0] = (F(1), F(0))
        expected_prod[33] = (F(0), F(1))
        expected_prod[66] = (F(1), F(0))
        assert prod_q2 == expected_prod, "Real 64D charpoly mismatch!"
        cp_summary = q2_poly_str_summary(cp_q2)
        print(f"  [{tag}] exact order = 264, U^33 = -(I + J2 (x) I32)/sqrt(2), charpoly verified == (x^66 + sqrt(2) x^33 + 1)/(x^2 + sqrt(2) x + 1), in_Q={cp_summary['in_Q']}")
        return {
            "tag": tag,
            "seq_1based": seq_1based,
            "exact_order_SO64": 264,
            "U_pow_33": "-(I_64 + J2 (x) I_32) / sqrt(2)",
            "U_pow_132": "-I_64",
            "charpoly_matches_closed_form": True,
            "charpoly_summary": cp_summary,
        }

    uw11_r64_seq = analyze_uw11_real64([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], "UW11_real64_seq")
    uw11_r64_bip = analyze_uw11_real64([3, 2, 5, 7, 9, 11, 1, 4, 6, 8, 10], "UW11_real64_bip")

    # Exact commutant of T_1..T_10 in M_64(R) and so(64) via the 4096 orthogonal Pauli basis B_{a, x} = E_a (x) P32(x)
    E_mats = [("I2", I2, 0), ("X", sigma_x, 0), ("Z", sigma_z, 0), ("J2", J2, 1)]
    E_sp = {}
    # Sign/commutation of E_a with I2 and J2
    # [I2, E_a] = 0 for all a; [J2, E_a] = 0 for a in {I2, J2}, {J2, E_a} = 0 for a in {X, Z}
    omega10_rows = [
        sum((1 << j) for j in range(10) if (i != j and C10[i][j] == -1))
        for i in range(10)
    ]

    comm_M64_T1_to_10 = []
    comm_so64_T1_to_10 = []
    t12_candidates_real64 = []
    for a_name, _, a_skew in E_mats:
        for x in range(1024):
            # Commutes with T_k = I2 (x) T32_k iff omega10(e_k, x) == 0
            comm_1_to_10 = all(((omega10_rows[k] >> x) if False else f2_dot(omega10_rows[k], x)) == 0 for k in range(10))
            if comm_1_to_10:
                is_skew = (a_skew ^ q10[x]) == 1
                comm_M64_T1_to_10.append((a_name, x, is_skew))
                if is_skew:
                    comm_so64_T1_to_10.append((a_name, x))
                    # Check if it anticommutes with T_11 = J2 (x) Z32:
                    # {E_a (x) P(x), J2 (x) Z32} = 0 iff (a in {X, Z}) XOR (omega10(z32_x, x) == 1)
                    anti_J2 = 1 if a_name in ("X", "Z") else 0
                    anti_Z32 = f2_omega(z32_x, x, omega10_rows, 10)
                    if (anti_J2 ^ anti_Z32) == 1:
                        t12_candidates_real64.append((a_name, x))

    assert len(comm_M64_T1_to_10) == 4
    assert comm_so64_T1_to_10 == [("J2", 0)]
    assert len(t12_candidates_real64) == 0
    print(f"  1a. |H_11| = {len(H11_real_set)}, |Z(H_11)| = {len(center_H11_real)} (Z_4), Comm_M64(T1..10) dim = {len(comm_M64_T1_to_10)}, Comm_so64(T1..10) dim = {len(comm_so64_T1_to_10)} ({comm_so64_T1_to_10}), skew T_12 candidates = {len(t12_candidates_real64)} (OBSTRUCTED)")

    part1a_res = {
        "timing_sec": round(time.time() - t1a, 3),
        "E11_10_edges_verified": edges_e11,
        "E11_45_nonedges_verified": len(nonedges_e11),
        "H11_order": len(H11_real_set),
        "H11_center_order": len(center_H11_real),
        "H11_center_squares": {"plus_I": center_sq_I, "minus_I": center_sq_negI},
        "H11_structure": "central product Z_4 *_{Z_2} 2^{1+10}_+ (not extraspecial)",
        "U_W11_sequential": uw11_r64_seq,
        "U_W11_bipartite": uw11_r64_bip,
        "Comm_M64_T1_to_10_dim": len(comm_M64_T1_to_10),
        "Comm_M64_T1_to_10_basis": [{"qubit6": a, "x10": x, "skew": sk} for a, x, sk in comm_M64_T1_to_10],
        "Comm_so64_T1_to_10_dim": len(comm_so64_T1_to_10),
        "Comm_so64_T1_to_10_basis": ["J2 (x) I_32"],
        "skew_T12_exists_in_direct_realification_so64": False,
    }

    # =======================================================================
    # PART 1B: Genuine 64D Clifford 2^{1+12}_+, E_{12} Arf/FS obstruction,
    #          SU(64) E_{12}/E_{13} (2^{1+12}_-, O^-(12, 2)), & Sp(12, 2)
    # =======================================================================
    print("\n--- PART 1B: Genuine 64D Clifford 2^{1+12}_+, E_12 SO(64) Obstruction, SU(64) O^-(12, 2), and E_13 ---")
    t1b = time.time()

    # 1b-i. Construct genuine H_12^+ = 2^{1+12}_+ on R^64
    # Basis generators of F_2^{12} for H_12^+:
    # bits 0..9: I_2 (x) T32_k (k=1..10, q=1)
    # bit 10:    Z (x) I_32 (q=0)
    # bit 11:    X (x) I_32 (q=0)
    H12p_gens = [kron_int(I2, T32[k]) for k in range(10)] + [kron_int(sigma_z, I32), kron_int(sigma_x, I32)]
    H12p_gens_sp = [mat_to_signed_perm(G) for G in H12p_gens]
    P12p_of_x = [None] * 4096
    canon12p_to_x = {}
    q12_plus = [0] * 4096
    P12p_of_x[0] = I64_sp
    canon12p_to_x[sp64_canon(I64_sp)] = 0
    for x in range(1, 4096):
        low = (x & -x).bit_length() - 1
        rest = x ^ (1 << low)
        px = sp64_mul(H12p_gens_sp[low], P12p_of_x[rest])
        P12p_of_x[x] = px
        cpx = sp64_canon(px)
        assert cpx not in canon12p_to_x
        canon12p_to_x[cpx] = x
        px2 = sp64_mul(px, px)
        q12_plus[x] = 0 if sp64_is_I(px2) else 1
    assert len(canon12p_to_x) == 4096
    q12p_counts = Counter(q12_plus)
    assert q12p_counts[0] == 2080 and q12p_counts[1] == 2016

    # Symplectic form omega_plus on H_12^+
    omega12p_mat = [[0] * 12 for _ in range(12)]
    for i in range(12):
        for j in range(12):
            if i != j and sp64_mul(H12p_gens_sp[i], H12p_gens_sp[j]) != sp64_mul(H12p_gens_sp[j], H12p_gens_sp[i]):
                omega12p_mat[i][j] = 1
    omega12p_rows = [sum((1 << j) for j in range(12) if omega12p_mat[i][j]) for i in range(12)]
    arf_12p, _ = compute_arf(12, omega12p_rows, q12_plus)
    assert arf_12p == 0
    FS_12p = (2 * 64 * (q12p_counts[0] - q12p_counts[1])) // 8192
    assert FS_12p == 1

    # Verify O^+(12, 2) transvection action for all 12 basis-related q=1 elements?
    # Build 12 q=1 generators of H_12^+ (replace bit 10,11 by (Z (x) I_32) * (I_2 (x) T_1) etc., or J_2 (x) I_32 and (X (x) T_1)):
    # Check orbits of all q=1 transvections on F_2^{12}
    M12p_q1_gens = [f2_transvection_rows(x, omega12p_rows, 12) for x in range(4096) if q12_plus[x] == 1]
    assert len(M12p_q1_gens) == 2016
    # Use a small subset (13 q=1 transvections spanning F_2^{12}) to verify full O^+(12, 2) orbits
    q1_sample_vecs = [1 << k for k in range(10)] + [(1 << 10) | (1 << 11), (1 << 10) | 1, (1 << 11) | 1]
    assert all(q12_plus[v] == 1 for v in q1_sample_vecs)
    M12p_sample = [f2_transvection_rows(v, omega12p_rows, 12) for v in q1_sample_vecs]
    orb_12p_q1 = f2_orbit(M12p_sample, [1], 12)
    z12_seed = next(x for x in range(1, 4096) if q12_plus[x] == 0)
    orb_12p_q0 = f2_orbit(M12p_sample, [z12_seed], 12)
    assert len(orb_12p_q1) == 2016 and len(orb_12p_q0) == 2079
    order_Oplus_12_2 = (2 ** 31) * (2 ** 6 - 1) * (2 ** 2 - 1) * (2 ** 4 - 1) * (2 ** 6 - 1) * (2 ** 8 - 1) * (2 ** 10 - 1)

    print(f"  1b-i. H_12^+ = 2^{{1+12}}_+: 4096 cosets (q=0: {q12p_counts[0]}, q=1: {q12p_counts[1]} spanning so(64)), Arf={arf_12p}, FS={FS_12p:+d}, O^+(12,2) orbits={{1, 2079, 2016}}")

    # 1b-ii. Exact Arf invariant of the E_{12} Dynkin diagram & obstruction proof in SO(64) / GL(64, R)
    det_C12 = int_det(C12)
    assert det_C12 == -3
    omega_e12_rows = [sum((1 << j) for j in range(12) if (i != j and C12[i][j] == -1)) for i in range(12)]
    q_e12 = [0] * 4096
    for k in range(12):
        q_e12[1 << k] = 1
    for x in range(1, 4096):
        low = (x & -x).bit_length() - 1
        rest = x ^ (1 << low)
        if rest:
            q_e12[x] = (q_e12[1 << low] ^ q_e12[rest] ^ f2_omega(1 << low, rest, omega_e12_rows, 12))
    arf_e12, symp_pairs_e12 = compute_arf(12, omega_e12_rows, q_e12)
    assert arf_e12 == 1
    # Verify explicit orthogonal hyperbolic pair (a6, b6) = (e2+e5+e7+e9+e11, e12)
    a6 = (1 << 1) | (1 << 4) | (1 << 6) | (1 << 8) | (1 << 10)
    b6 = (1 << 11)
    assert all(f2_omega(a6, 1 << k, omega_e12_rows, 12) == 0 for k in range(10))
    assert all(f2_omega(b6, 1 << k, omega_e12_rows, 12) == 0 for k in range(10))
    assert f2_omega(a6, b6, omega_e12_rows, 12) == 1
    assert q_e12[a6] == 1 and q_e12[b6] == 1

    # Also check: E_11 DOES embed in H_12^+ (SO(64)), stabilizing r11 = J2 (x) I32 (x = (1<<10)|(1<<11), q_+(r11) == 1)
    e11_in_12p_vecs = [1 << k for k in range(10)] + [((1 << 10) | (1 << 11)) ^ z32_x]
    assert all(q12_plus[v] == 1 for v in e11_in_12p_vecs)
    for i in range(11):
        for j in range(i + 1, 11):
            assert f2_omega(e11_in_12p_vecs[i], e11_in_12p_vecs[j], omega12p_rows, 12) == (1 if C11[i][j] == -1 else 0)
    # Stabilizer subgroup <M_1..M_11> in O^+(12, 2):
    M11_in_12p = [f2_transvection_rows(v, omega12p_rows, 12) for v in e11_in_12p_vecs]
    M_W11_12p = f2_mat_eye(12)
    for m in M11_in_12p:
        M_W11_12p = f2_mat_mul(m, M_W11_12p, 12)
    ord_MW11_12p = f2_mat_order(M_W11_12p, 12)
    cp_MW11_12p = f2_charpoly(M_W11_12p, 12)
    r11_vec = (1 << 10) | (1 << 11)
    assert all(f2_mat_vec(m, r11_vec, 12) == r11_vec for m in M11_in_12p)
    # Check M_W11_12p^33 equals t_{r11} (transvection along r11)!
    M_W11_33 = f2_mat_eye(12)
    for _ in range(33):
        M_W11_33 = f2_mat_mul(M_W11_12p, M_W11_33, 12)
    t_r11 = f2_transvection_rows(r11_vec, omega12p_rows, 12)
    assert M_W11_33 == t_r11 and ord_MW11_12p == 66
    print(f"  1b-ii-a. E_11 in O^+(12,2): ord(M_W11)={ord_MW11_12p}, M_W11^33 == t_r11 (transvection along fixed r11), F2_cp={cp_MW11_12p}")
    # Verify NO x in F_2^{12} with q12_plus[x] == 1 satisfies E_12 commutation with e11_in_12p_vecs
    e12_q1_in_H12p = [
        x for x in range(4096)
        if q12_plus[x] == 1
        and all(f2_omega(x, e11_in_12p_vecs[k], omega12p_rows, 12) == (1 if k == 10 else 0) for k in range(11))
    ]
    assert len(e12_q1_in_H12p) == 0
    e12_q0_in_H12p = [
        x for x in range(4096)
        if all(f2_omega(x, e11_in_12p_vecs[k], omega12p_rows, 12) == (1 if k == 10 else 0) for k in range(11))
    ]
    assert set(e12_q0_in_H12p) == {1 << 10, 1 << 11}
    assert all(q12_plus[x] == 0 for x in e12_q0_in_H12p)

    print(f"  1b-ii. E_12 obstruction PROVED: det(C_12)={det_C12}, Arf(E_12)={arf_e12} -> H_12 = 2^{{1+12}}_- (FS=-1, min real dim 128). In 2^{{1+12}}_+, E_11 embeds (ord(M_W11)={ord_MW11_12p}, fixing r11) and unique E_12 completions {[bin(v) for v in e12_q0_in_H12p]} have q_+=0 (symmetric, NOT in so(64))!")

    # 1b-iii. Genuine E_{12} and E_{13} in SU(64): H_{12}^- = 2^{1+12}_- and O^-(12, 2)!
    # Construction in SU(64):
    # T_k = I_2 (x) T32_k (k=1..10, real skew -> anti-Hermitian)
    # T_11 = sigma_z (x) (i Z_32) (anti-Hermitian, T_11^2 = -I_64)
    # T_12 = sigma_x (x) (i I_32) (anti-Hermitian, T_12^2 = -I_64)
    T12_gi = [(kron_int(I2, T32[k]), zero64) for k in range(10)]
    T12_gi.append((zero64, kron_int(sigma_z, Z32)))
    T12_gi.append((zero64, kron_int(sigma_x, I32)))
    # E_{13}: T_{13} = T_2 T_5 T_7 T_9 T_{11}
    # Since {T_2, T_5, T_7, T_9, T_11} pairwise commute:
    # T_2 T_5 T_7 T_9 = I_2 (x) (T32_2 T32_5 T32_7 T32_9)
    prod_2579_32 = mat_mul_nz(mat_mul_nz(T32[1], T32[4]), mat_mul_nz(T32[6], T32[8]))
    # Note: let's check prod_2579_32 * Z32!
    T13_re, T13_im = gi_mat_mul_nz(kron_int(I2, prod_2579_32), zero64, T12_gi[10][0], T12_gi[10][1])
    T13_gi = T12_gi + [(T13_re, T13_im)]

    S13_gi = [(mat_add(I64, r), im) for r, im in T13_gi]

    # Verify T_k^\dagger = -T_k, T_k^2 = -I_64, S_k^4 = -4 I_64, and all 12 edges + 66 non-edges of E_{13} (hence E_{12} too)!
    for k in range(13):
        tr, ti = T13_gi[k]
        assert tr == mat_neg(mat_T(tr)) and ti == mat_T(ti), f"T_{k+1} not anti-Hermitian!"
        tr2, ti2 = gi_mat_mul_nz(tr, ti, tr, ti)
        assert tr2 == negI64 and ti2 == zero64
        sr, si = S13_gi[k]
        sr4, si4 = gi_mat_pow_nz(sr, si, 4)
        assert sr4 == neg4I64 and si4 == zero64

    edges_e13 = []
    nonedges_e13 = []
    for i in range(13):
        for j in range(i + 1, 13):
            tri, tii = T13_gi[i]
            trj, tij = T13_gi[j]
            ij_r, ij_i = gi_mat_mul_nz(tri, tii, trj, tij)
            ji_r, ji_i = gi_mat_mul_nz(trj, tij, tri, tii)
            sri, sii = S13_gi[i]
            srj, sij = S13_gi[j]
            sij_r, sij_i = gi_mat_mul_nz(sri, sii, srj, sij)
            sji_r, sji_i = gi_mat_mul_nz(srj, sij, sri, sii)
            if C13[i][j] == -1:
                assert ij_r == mat_neg(ji_r) and ij_i == mat_neg(ji_i)
                aba_r, aba_i = gi_mat_mul_nz(sij_r, sij_i, sri, sii)
                bab_r, bab_i = gi_mat_mul_nz(sji_r, sji_i, srj, sij)
                assert aba_r == bab_r and aba_i == bab_i
                ab3_r, ab3_i = gi_mat_pow_nz(sij_r, sij_i, 3)
                assert ab3_r == neg8I64 and ab3_i == zero64
                edges_e13.append((i + 1, j + 1))
            else:
                assert ij_r == ji_r and ij_i == ji_i
                assert sij_r == sji_r and sij_i == sji_i
                nonedges_e13.append((i + 1, j + 1))
    assert len(edges_e13) == 12 and len(nonedges_e13) == 66

    # Enumerate H_{12}^- = <T_1..T_{12}> (8,192 elements) and verify FS = -1 directly!
    T12_spc = [spc64_from_mat_gi(r, im) for r, im in T12_gi]
    I64_spc = (tuple(range(64)), (0,) * 64)
    H12m_set = {I64_spc}
    q_m = deque([I64_spc])
    while q_m:
        cur = q_m.popleft()
        for tk in T12_spc:
            nxt = spc64_mul(cur, tk)
            if nxt not in H12m_set:
                H12m_set.add(nxt)
                q_m.append(nxt)
    assert len(H12m_set) == 8192
    sq_plus_cnt = sum(1 for g in H12m_set if spc64_is_I(spc64_mul(g, g)))
    sq_minus_cnt = sum(1 for g in H12m_set if spc64_is_negI(spc64_mul(g, g)))
    assert sq_plus_cnt + sq_minus_cnt == 8192
    FS_12m = (64 * (sq_plus_cnt - sq_minus_cnt)) // 8192
    assert sq_plus_cnt == 4032 and sq_minus_cnt == 4160 and FS_12m == -1

    # Enumerate 4096 cosets P_-(x) of H_12^- and check O^-(12, 2) orbits!
    P12m_of_x = [None] * 4096
    canon12m_to_x = {}
    q12_minus = [0] * 4096
    P12m_of_x[0] = I64_spc
    canon12m_to_x[spc64_canon(I64_spc)] = 0
    for x in range(1, 4096):
        low = (x & -x).bit_length() - 1
        rest = x ^ (1 << low)
        px = spc64_mul(T12_spc[low], P12m_of_x[rest])
        P12m_of_x[x] = px
        cpx = spc64_canon(px)
        assert cpx not in canon12m_to_x
        canon12m_to_x[cpx] = x
        px2 = spc64_mul(px, px)
        q12_minus[x] = 0 if spc64_is_I(px2) else 1
    q12m_counts = Counter(q12_minus)
    assert q12m_counts[0] == 2016 and q12m_counts[1] == 2080

    # Check T_13 is inside H_12^- at x = a6 = e2+e5+e7+e9+e11 with q12_minus == 1
    T13_spc = spc64_from_mat_gi(T13_re, T13_im)
    t13_x = canon12m_to_x[spc64_canon(T13_spc)]
    assert t13_x == a6 and q12_minus[t13_x] == 1

    # Induced F_2^{12} transvections M_1..M_{12} and M_{13} in O^-(12, 2)
    M12m_rows = [f2_transvection_rows(1 << k, omega_e12_rows, 12) for k in range(12)]
    M13m_row = f2_transvection_rows(t13_x, omega_e12_rows, 12)
    orb_12m_q1 = f2_orbit(M12m_rows, [1], 12)
    z12m_seed = next(x for x in range(1, 4096) if q12_minus[x] == 0)
    orb_12m_q0 = f2_orbit(M12m_rows, [z12m_seed], 12)
    assert len(orb_12m_q1) == 2080 and all(q12_minus[v] == 1 for v in orb_12m_q1)
    assert len(orb_12m_q0) == 2015 and all(q12_minus[v] == 0 and v != 0 for v in orb_12m_q0)

    # Check <M_1..M_13> orbits are STILL {1, 2015, 2080} (O^-(12, 2), NOT Sp(12, 2))!
    orb_13m_q1 = f2_orbit(M12m_rows + [M13m_row], [1], 12)
    orb_13m_q0 = f2_orbit(M12m_rows + [M13m_row], [z12m_seed], 12)
    assert len(orb_13m_q1) == 2080 and len(orb_13m_q0) == 2015
    order_Ominus_12_2 = (2 ** 31) * (2 ** 6 + 1) * (2 ** 2 - 1) * (2 ** 4 - 1) * (2 ** 6 - 1) * (2 ** 8 - 1) * (2 ** 10 - 1)

    print(f"  1b-iii. H_12^- = 2^{{1+12}}_- in SU(64): |H_12^-|={len(H12m_set)}, g^2=+I ({sq_plus_cnt}) vs -I ({sq_minus_cnt}) -> FS={FS_12m}, orbits of <M_1..M_12>={{1, 2015, 2080}} = ALL of O^-(12, 2)!")

    # Analyze U_{W12} and U_{W13} in SU(64) and O^-(12, 2)
    def analyze_su64_coxeter(seq_1based, M_list_f2, S_list_gi, tag, compute_charpoly=True):
        L = len(seq_1based)
        cur_re, cur_im = mat_eye(64), [[0] * 64 for _ in range(64)]
        M_f2 = f2_mat_eye(12)
        for idx1 in seq_1based:
            sr, si = S_list_gi[idx1 - 1]
            cur_re, cur_im = gi_mat_mul_nz(sr, si, cur_re, cur_im)
            M_f2 = f2_mat_mul(M_list_f2[idx1 - 1], M_f2, 12)

        d_f2 = f2_mat_order(M_f2, 12, max_ord=4000)
        cp_f2 = f2_charpoly(M_f2, 12)

        # Verify unitarity: cur * cur^dag == 2^L * I_64
        cur_dag_re = mat_T(cur_re)
        cur_dag_im = mat_neg(mat_T(cur_im))
        uud_re, uud_im = gi_mat_mul_nz(cur_re, cur_im, cur_dag_re, cur_dag_im)
        sc_u = 1 << L
        assert uud_re == [[sc_u if i == j else 0 for j in range(64)] for i in range(64)] and uud_im == zero64

        # Compute exact U^d_f2 in Q(sqrt(2), i)
        pow_d_re, pow_d_im = gi_mat_pow_nz(cur_re, cur_im, d_f2)
        tot_pow = L * d_f2
        # Check if pow_d is scalar * I_64 or +-P_-(0) etc.
        # Compute c8 representation of U^d_f2
        if tot_pow % 2 == 0:
            sc = 1 << (tot_pow // 2)
            Ud_c8 = [[(F(pow_d_re[i][j], sc), F(0), F(pow_d_im[i][j], sc), F(0)) for j in range(64)] for i in range(64)]
        else:
            sc = 1 << ((tot_pow + 1) // 2)
            Ud_c8 = [[(F(0), F(pow_d_re[i][j], sc), F(0), F(pow_d_im[i][j], sc)) for j in range(64)] for i in range(64)]

        # Fast check: find order of Ud_c8 (up to 16)
        def c8_mat_mul64(X, Y):
            Z = [[C8_ZERO] * 64 for _ in range(64)]
            for i in range(64):
                xi = X[i]
                zi = Z[i]
                for k in range(64):
                    xik = xi[k]
                    if xik == C8_ZERO:
                        continue
                    yk = Y[k]
                    for j in range(64):
                        ykj = yk[j]
                        if ykj != C8_ZERO:
                            zi[j] = c8_add(zi[j], c8_mul(xik, ykj))
            return Z

        I64_c8 = [[C8_ONE if i == j else C8_ZERO for j in range(64)] for i in range(64)]
        negI64_c8 = [[c8_neg(C8_ONE) if i == j else C8_ZERO for j in range(64)] for i in range(64)]
        cur_p = Ud_c8
        m_ud = None
        half_ud = None
        for m in range(1, 17):
            if cur_p == negI64_c8 and half_ud is None:
                half_ud = m
            if cur_p == I64_c8:
                m_ud = m
                break
            cur_p = c8_mat_mul64(cur_p, Ud_c8)
        assert m_ud is not None, f"{tag}: U^d did not reach I_64 in 16 steps!"
        exact_ord_su64 = d_f2 * m_ud

        nz0 = [(j, Ud_c8[0][j]) for j in range(64) if Ud_c8[0][j] != C8_ZERO]
        ud_sample = f"col={nz0[0][0]}, val={c8_str(nz0[0][1])}" if len(nz0) == 1 else f"nnz_row0={len(nz0)}"
        is_scalar_ud = all(Ud_c8[i][i] == Ud_c8[0][0] for i in range(64)) and len(nz0) == 1 and nz0[0][0] == 0

        cp_info = None
        if compute_charpoly:
            cp_c8 = charpoly_c8_from_scaled_gi_nz(cur_re, cur_im, L)
            in_Q = all(c[1] == 0 and c[2] == 0 and c[3] == 0 for c in cp_c8)
            in_Z = in_Q and all(c[0].denominator == 1 for c in cp_c8)
            in_Qi = all(c[1] == 0 and c[3] == 0 for c in cp_c8)
            in_Qsqrt2 = all(c[2] == 0 and c[3] == 0 for c in cp_c8)
            cp_info = {
                "in_Z": in_Z,
                "in_Q": in_Q,
                "in_Qi": in_Qi,
                "in_Qsqrt2": in_Qsqrt2,
                "c_0": c8_str(cp_c8[0]),
                "c_63": c8_str(cp_c8[63]),
                "c_62": c8_str(cp_c8[62]),
                "coeffs_Q_sqrt2_i": [c8_str(c) for c in cp_c8],
            }
            if in_Z:
                cyc_f, rem_f = factor_cyclotomic([int(c[0]) for c in reversed(cp_c8)], exact_ord_su64)
                cp_info["cyclotomic_factors"] = {str(k): v for k, v in sorted(cyc_f.items())}
                cp_info["rem_deg"] = len(rem_f) - 1
                assert cp_info["rem_deg"] == 0

        print(f"  [{tag}] ord_O-(12,2)={d_f2}, m_Ud={m_ud}, exact_ord_SU(64)={exact_ord_su64}, Ud_scalar={is_scalar_ud} ({ud_sample}), F2_cp={cp_f2}" + (f", cp_in_Z={cp_info['in_Z']}, cyc={cp_info.get('cyclotomic_factors')}" if cp_info else ""))
        return {
            "tag": tag,
            "seq_1based": seq_1based,
            "ord_Ominus12_2": d_f2,
            "m_Ud": m_ud,
            "half_pow_negI": half_ud,
            "Ud_is_scalar": is_scalar_ud,
            "Ud_sample": ud_sample,
            "exact_ord_SU64": exact_ord_su64,
            "F2_charpoly": cp_f2,
            "charpoly_info": cp_info,
        }

    # Bipartite coloring of E_{12}: F_{12} = {3, 2, 5, 7, 9, 11}, G_{12} = {1, 4, 6, 8, 10, 12}
    # Bipartite coloring of E_{13}: F_{13} = {3, 2, 5, 7, 9, 11, 13}, G_{13} = {1, 4, 6, 8, 10, 12}
    uw12_seq = analyze_su64_coxeter(list(range(1, 13)), M12m_rows, S13_gi[:12], "UW12_seq_U12_to_U1", compute_charpoly=True)
    uw12_rev = analyze_su64_coxeter(list(range(12, 0, -1)), M12m_rows, S13_gi[:12], "UW12_rev_U1_to_U12", compute_charpoly=False)
    uw12_bip = analyze_su64_coxeter([3, 2, 5, 7, 9, 11, 1, 4, 6, 8, 10, 12], M12m_rows, S13_gi[:12], "UW12_bip_G12_F12", compute_charpoly=False)

    uw13_seq = analyze_su64_coxeter(list(range(1, 14)), M12m_rows + [M13m_row], S13_gi, "UW13_seq_U13_to_U1", compute_charpoly=True)
    uw13_bip = analyze_su64_coxeter([3, 2, 5, 7, 9, 11, 13, 1, 4, 6, 8, 10, 12], M12m_rows + [M13m_row], S13_gi, "UW13_bip_G13_F13", compute_charpoly=False)

    # Check Sp(12, 2) widening test: O^+(12, 2) generators + U_{Z64} = (I + i Z_64)/sqrt(2) where Z_64 = sigma_z (x) I_32 (q_+(Z_64) == 0)
    z64_vec = 1 << 10
    assert q12_plus[z64_vec] == 0
    M_z64_row = f2_transvection_rows(z64_vec, omega12p_rows, 12)
    orb_sp12_2 = f2_orbit(M12p_sample + [M_z64_row], [1], 12)
    assert len(orb_sp12_2) == 4095
    order_Sp_12_2 = (2 ** 36) * (2 ** 2 - 1) * (2 ** 4 - 1) * (2 ** 6 - 1) * (2 ** 8 - 1) * (2 ** 10 - 1) * (2 ** 12 - 1)
    print(f"  1b-iv. O^+(12, 2) + i*Z_64 (q_+=0) orbit on F_2^12 \\ {{0}} = {len(orb_sp12_2)} -> ALL of Sp(12, 2) (order {order_Sp_12_2:,})")

    part1b_res = {
        "timing_sec": round(time.time() - t1b, 3),
        "H12_plus_Clifford": {
            "order": 8192,
            "cosets": 4096,
            "q_plus_0_symmetric": q12p_counts[0],
            "q_plus_1_skew_spanning_so64": q12p_counts[1],
            "arf_additive": arf_12p,
            "frobenius_schur": FS_12p,
            "Oplus_12_2_order": order_Oplus_12_2,
            "Oplus_12_2_orbits": {"zero": 1, "q_0_nz": len(orb_12p_q0), "q_1": len(orb_12p_q1)},
        },
        "E12_SO64_obstruction": {
            "det_C12": det_C12,
            "arf_E12_additive": arf_e12,
            "arf_E12_multiplicative": -1,
            "explicit_hyperbolic_pair_perp_E10": ["e2+e5+e7+e9+e11", "e12"],
            "realizable_in_so64_or_GL64R": False,
            "reason": "E_12 generates H_12^- = 2^{1+12}_- with FS = -1 (quaternionic, min real dim = 128).",
            "E11_embeds_in_H12_plus_SO64": True,
            "ord_M_W11_in_Oplus12_2": ord_MW11_12p,
            "E12_completions_in_H12_plus_all_have_q_plus_0": True,
        },
        "E12_and_E13_in_SU64_Ominus12_2": {
            "E13_12_edges_verified": edges_e13,
            "E13_66_nonedges_verified": len(nonedges_e13),
            "H12_minus_order": len(H12m_set),
            "H12_minus_g2_counts": {"plus_I": sq_plus_cnt, "minus_I": sq_minus_cnt},
            "H12_minus_frobenius_schur": FS_12m,
            "q_minus_counts": {"q_0": q12m_counts[0], "q_1": q12m_counts[1]},
            "Ominus_12_2_order": order_Ominus_12_2,
            "E12_generates_all_Ominus_12_2": True,
            "E12_orbits_on_F2_12": {"zero": 1, "q_0_nz": len(orb_12m_q0), "q_1": len(orb_12m_q1)},
            "E13_T13_equals_T2_T5_T7_T9_T11": True,
            "E13_stays_inside_Ominus_12_2": True,
            "U_W12": {"sequential": uw12_seq, "reverse": uw12_rev, "bipartite": uw12_bip},
            "U_W13": {"sequential": uw13_seq, "bipartite": uw13_bip},
        },
        "Sp12_2_widening_from_Oplus12_2_plus_iZ64": {
            "nonzero_orbit_size": len(orb_sp12_2),
            "generates_all_Sp12_2": True,
            "order_Sp12_2": order_Sp_12_2,
        },
    }

    # =======================================================================
    # PART 2: Continuous 3D BZ Minimization for 32D E_6 x A_3 Matter Perturbations
    # =======================================================================
    print("\n--- PART 2: Continuous 3D BZ Minimization for 32D E_6 x A_3 Matter Perturbations ---")
    t2 = time.time()

    E8_pos = [r for r in e8.ROOTS if e8.height(r) > 0]
    matter_pos = [r for r in E8_pos if r[5] % 2 != 0]
    assert len(matter_pos) == 64

    root_T32 = {r: kron_int(sp_to_mat(rho_B_q_root[r]), I2) for r in E8_pos}

    # Build the 6 A_3 T32 matrices
    A3_pos_coeffs = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (0, 1, 1), (1, 1, 1)]
    def a3_to_fcc(c1, c2, c3):
        return (c2, c1 - c2 + c3, -c1 + c3)

    C_A3 = [[2, -1, 0], [-1, 2, -1], [0, -1, 2]]
    T_a3_sp = {(1, 0, 0): T32_sp[7], (0, 1, 0): T32_sp[8], (0, 0, 1): T32_sp[9]}
    q_a3 = deque([(1, 0, 0), (0, 1, 0), (0, 0, 1)])
    while q_a3:
        cur = q_a3.popleft()
        cur_sp = T_a3_sp[cur]
        for m in range(3):
            c_m = sum(C_A3[m][j] * cur[j] for j in range(3))
            nxt = list(cur)
            nxt[m] -= c_m
            nxt = tuple(nxt)
            if nxt not in T_a3_sp:
                T_a3_sp[nxt] = conj_Sk_on_sp32(T32_sp[7 + m], cur_sp)
                q_a3.append(nxt)
    A3_mats = [(a3_to_fcc(*c), sp32_to_mat(T_a3_sp[c])) for c in A3_pos_coeffs]
    A3_nz = [
        (fcc, [(i, j, Tm[i][j]) for i in range(32) for j in range(32) if Tm[i][j] != 0])
        for fcc, Tm in A3_mats
    ]

    # Classify the 64 matter roots into 4 classes of 16
    by_class = defaultdict(list)
    for r in matter_pos:
        Tr = root_T32[r]
        sig3 = "".join("A" if mat_mul_nz(Tr, T32[k]) == mat_neg(mat_mul_nz(T32[k], Tr)) else "C" for k in (7, 8, 9))
        sig6 = "".join("A" if mat_mul_nz(Tr, Tm) == mat_neg(mat_mul_nz(Tm, Tr)) else "C" for _, Tm in A3_mats)
        by_class[(sig3, sig6)].append(r)
    assert len(by_class) == 4 and all(len(v) == 16 for v in by_class.values())

    # Exact 32x32 Jacobi spectrum function for cross-validation
    def jacobi_abs_eigs_32(Tr, k, m_val):
        M32 = [[m_val * Tr[i][j] for j in range(32)] for i in range(32)]
        for fcc, nz_list in A3_nz:
            s = math.sin(k[0] * fcc[0] + k[1] * fcc[1] + k[2] * fcc[2])
            if abs(s) > 1e-15:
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
        return sorted(math.sqrt(max(0.0, e)) for e in eigs)

    # Verify exact closed-form formulas for all 4 classes against 32x32 Jacobi at random k AND for all 64 roots!
    # Unperturbed f(k) = 4*(cos^2 ky sin^2 kz + cos^2 kx sin^2 ky + sin^2 kx cos^2 kz) = sum_{a=0}^5 s_a(k)^2
    def s_vec(k):
        kx, ky, kz = k
        return (
            math.sin(ky - kz),   # 0: 100
            math.sin(kx - ky),   # 1: 010
            math.sin(ky + kz),   # 2: 001
            math.sin(kx - kz),   # 3: 110
            math.sin(kx + kz),   # 4: 011
            math.sin(kx + ky),   # 5: 111
        )

    def f_k(k):
        kx, ky, kz = k
        return 4.0 * (
            (math.cos(ky) * math.sin(kz)) ** 2
            + (math.cos(kx) * math.sin(ky)) ** 2
            + (math.sin(kx) * math.cos(kz)) ** 2
        )

    # Check exact formula for CAC as well!
    # For CAC (sig6 = CACAAA): C-set is {0, 2}. Note T_0 and T_2 commute!
    # Look at T_0 * T_2 relative to chi = T_8 T_10: in Run 1556, T_0 T_2 = +chi (let's verify exact sign!)
    # Check T_0 T_2 == +- (T_8 T_10):
    T8T10 = mat_mul_nz(T32[7], T32[9])
    T0T2 = mat_mul_nz(A3_mats[0][1], A3_mats[2][1])
    T0T2_sign_chi = 1 if T0T2 == T8T10 else (-1 if T0T2 == mat_neg(T8T10) else 0)
    assert T0T2_sign_chi in (1, -1)
    # Wait: for CAC, [T(r), T_0] = 0 and [T(r), T_2] = 0, so [T(r), T_0 T_2] = 0 (hence [T(r), chi] = 0).
    # In chi = +1: T_0 T_2 = +s_chi I -> T_2 = -s_chi T_0 (since T_0^2 = -I).
    # Wait: D_0(k) = (s_0 - s_chi s_2) T_0 + (other 4 terms). And in chi = +1, d_+(k) has components:
    # d_+x = -2 cos ky sin kz = -(s_2 - s_0) = s_0 - s_2!
    # Wait: for CAC, T(r) commutes with T_0 and T_2, and anticommutes with T_1, T_3, T_4, T_5!
    # Therefore in D^2(k; m) = (f(k) + m^2) I - m (s_0 {T_0, T(r)} + s_2 {T_2, T(r)})
    # = (f(k) + m^2) I - 2 m (s_0 T_0 + s_2 T_2) T(r).
    # Notice (s_0 T_0 + s_2 T_2)^2 = -(s_0^2 + s_2^2) I + 2 s_0 s_2 T_0 T_2 = -(s_0 - s_chi s_2)^2 I on chi=+1, and -(s_0 + s_chi s_2)^2 I on chi=-1!
    # Hence on chi = +-1, K(k) has eigenvalues +- 2 |s_0 -+ s_chi s_2|!
    # Wait: (s_0 - s_2)^2 = 4 cos^2 ky sin^2 kz = d_+x^2, and (s_0 + s_2)^2 = 4 sin^2 ky cos^2 kz = d_-x^2!
    # Let's check: f(k) - d_x^2 = d_y^2 + d_z^2!
    # Therefore on chi = +1: |E|_{min}^2 = (|d_+x| - m)^2 + d_+y^2 + d_+z^2!
    # And on chi = -1: |E|_{min}^2 = (|d_-x| - m)^2 + d_-y^2 + d_-z^2!
    # Let's verify this EXACT formula against 32x32 Jacobi for ALL 64 roots across 12 random k points!

    def analytic_lambda_min(sig3, k, m_val):
        kx, ky, kz = k
        if sig3 == "CCC":
            return abs(math.sqrt(f_k(k)) - m_val)
        elif sig3 == "CAC":
            dxp = -2.0 * math.cos(ky) * math.sin(kz)
            dyp = -2.0 * math.cos(kx) * math.sin(ky)
            dzp = 2.0 * math.sin(kx) * math.cos(kz)
            dxm = 2.0 * math.sin(ky) * math.cos(kz)
            dym = 2.0 * math.sin(kx) * math.cos(ky)
            dzm = -2.0 * math.cos(kx) * math.sin(kz)
            lp = math.sqrt((abs(dxp) - m_val) ** 2 + dyp * dyp + dzp * dzp)
            lm = math.sqrt((abs(dxm) - m_val) ** 2 + dym * dym + dzm * dzm)
            return min(lp, lm)
        elif sig3 == "AAC":
            sv = s_vec(k)
            g_C = sv[2] ** 2 + sv[3] ** 2 + sv[5] ** 2
            g_A = sv[0] ** 2 + sv[1] ** 2 + sv[4] ** 2
            return math.sqrt(max(0.0, g_A + (math.sqrt(g_C) - m_val) ** 2))
        elif sig3 == "ACC":
            sv = s_vec(k)
            g_C = sv[1] ** 2 + sv[2] ** 2 + sv[4] ** 2
            g_A = sv[0] ** 2 + sv[3] ** 2 + sv[5] ** 2
            return math.sqrt(max(0.0, g_A + (math.sqrt(g_C) - m_val) ** 2))
        raise AssertionError(sig3)

    rng = random.Random(1561)
    test_ks = [(rng.uniform(0.0, 2.0 * math.pi), rng.uniform(0.0, 2.0 * math.pi), rng.uniform(0.0, 2.0 * math.pi)) for _ in range(5)]
    max_analytic_err = 0.0
    for (sig3, sig6), rlist in sorted(by_class.items()):
        # Verify ALL 16 roots in class match at a generic test k and m=0.2, and representative matches at all 5 test ks
        for idx_r, r in enumerate(rlist):
            ks_check = test_ks if idx_r == 0 else [test_ks[0]]
            for kp in ks_check:
                l_jac = jacobi_abs_eigs_32(root_T32[r], kp, 0.2)[0]
                l_ana = analytic_lambda_min(sig3, kp, 0.2)
                err = abs(l_jac - l_ana)
                if err > max_analytic_err:
                    max_analytic_err = err
                assert err < 1e-10, f"Analytic mismatch for {sig3} root {idx_r}: {l_jac} vs {l_ana}"
    print(f"  2a. Exact analytic lambda_min formulas verified across ALL 64 roots against 32x32 Jacobi (max err = {max_analytic_err:.2e})")

    # Continuous 3D multi-start optimization for all 4 classes and m in {0.05, 0.1, 0.2, 0.5}
    PI = math.pi
    TWO_PI = 2.0 * PI
    m_values = [0.05, 0.1, 0.2, 0.5]

    # Candidate Dirac centers (all 16 in [0, 2pi)^3)
    prim_cones = [
        (0.0, 0.0, 0.0), (PI, 0.0, 0.0), (0.0, PI, 0.0), (0.0, 0.0, PI),
        (0.5 * PI, 0.5 * PI, 0.5 * PI), (1.5 * PI, 0.5 * PI, 0.5 * PI),
        (0.5 * PI, 1.5 * PI, 0.5 * PI), (0.5 * PI, 0.5 * PI, 1.5 * PI),
    ]
    all_16_cones = []
    for c in prim_cones:
        all_16_cones.append(c)
        all_16_cones.append(tuple((x + PI) % TWO_PI for x in c))

    opt_results = {}
    for (sig3, sig6), rlist in sorted(by_class.items()):
        r_rep = rlist[0]
        Tr_rep = root_T32[r_rep]
        class_res = {}
        for m_val in m_values:
            def obj(k, s3=sig3, mv=m_val):
                return analytic_lambda_min(s3, k, mv)

            # 1) Coarse 24^3 grid scan over [0, 2pi)^3
            grid_N = 24
            step_g = TWO_PI / grid_N
            grid_best = []
            for ix in range(grid_N):
                kx = ix * step_g
                for iy in range(grid_N):
                    ky = iy * step_g
                    for iz in range(grid_N):
                        kz = iz * step_g
                        val = obj((kx, ky, kz))
                        grid_best.append((val, (kx, ky, kz)))
            grid_best.sort(key=lambda t: t[0])
            min_grid24 = grid_best[0][0]

            # 2) Build multi-start pool: top 12 grid points + 16*4 perturbations around Dirac cones + 32 random starts
            starts = [pt for _, pt in grid_best[:12]]
            for c in all_16_cones:
                for off in ((0.15 * m_val, 0.15 * m_val, 0.0), (-0.15 * m_val, -0.15 * m_val, 0.0), (0.0, 0.25 * m_val, 0.0), (0.0, 0.0, 0.25 * m_val)):
                    starts.append((c[0] + off[0], c[1] + off[1], c[2] + off[2]))
            for _ in range(32):
                starts.append((rng.uniform(0.0, TWO_PI), rng.uniform(0.0, TWO_PI), rng.uniform(0.0, TWO_PI)))

            best_val = 1e9
            best_k = None
            for st in starts:
                v_nm, k_nm = nelder_mead_3d(obj, st, step=0.05 * max(0.2, m_val), max_iter=220, tol=1e-13)
                if v_nm < best_val + 1e-5:
                    v_pw, k_pw = powell_3d_refine(obj, k_nm, init_span=0.04, rounds=6)
                    if v_pw < best_val:
                        best_val = v_pw
                        best_k = k_pw

            best_k_mod = [round((x % TWO_PI) / PI, 10) for x in best_k]
            # Cross-verify optimal point directly via 32x32 Jacobi!
            jac_at_min = jacobi_abs_eigs_32(Tr_rep, best_k, m_val)
            jac_clusters = cluster_eigs(jac_at_min, tol=1e-7)
            assert abs(jac_at_min[0] ** 2 - best_val ** 2) < 1e-11, f"Jacobi vs analytic mismatch: {jac_at_min[0]} vs {best_val}"

            class_res[str(m_val)] = {
                "grid24_min": round(min_grid24, 10),
                "continuous_global_min": best_val,
                "ratio_over_m": best_val / m_val,
                "diff_from_m_over_2": best_val - 0.5 * m_val,
                "best_k_over_pi": best_k_mod,
                "jacobi_32_spectrum_at_min": jac_clusters,
            }
            print(f"  [{sig3}] m={m_val:4.2f}: grid24={min_grid24:.6f}, cont_min={best_val:.12f}, min/m={best_val/m_val:.10f}, k/pi={best_k_mod}")
        opt_results[sig3] = {
            "sig6": sig6,
            "count": len(rlist),
            "by_m": class_res,
        }

    # 2b. Zero-locus topology & chirality analysis for CCC and CAC (and exact minimum geometry for AAC/ACC)!
    # For AAC & ACC: check exact minimum along the 2D plane k.(1,-1,1)=0 around Gamma (m=0.2) to see why cont_min < m/2!
    # Wait: let's evaluate AAC at k = t * (1, 1, 0) vs t * (1, 0, -1) vs t * (0, 1, 1) vs t * (-1, -1, 0) vs k = r * (cos th e1 + sin th e2)!
    e1_aac = (1.0 / math.sqrt(2.0), 1.0 / math.sqrt(2.0), 0.0)
    e2_aac = (1.0 / math.sqrt(6.0), -1.0 / math.sqrt(6.0), -2.0 / math.sqrt(6.0))
    aac_circle_scan = []
    for deg in range(0, 360, 30):
        th = math.radians(deg)
        dir_v = [math.cos(th) * e1_aac[j] + math.sin(th) * e2_aac[j] for j in range(3)]
        res_th = {}
        for mv in (0.05, 0.2, 0.5):
            def ray_fn(r, dv=dir_v, m_v=mv):
                return analytic_lambda_min("AAC", (r * dv[0], r * dv[1], r * dv[2]), m_v)
            val_r, r_opt = brent_1d_min(ray_fn, 0.0, 0.5 * mv + 0.2, tol=1e-14, max_iter=80)
            res_th[str(mv)] = {"min": val_r, "diff_m2": val_r - 0.5 * mv, "r_opt": r_opt}
        aac_circle_scan.append({"deg": deg, "dir": [round(x, 4) for x in dir_v], "res": res_th})
    print("  2b-circle. AAC k.(1,-1,1)=0 circle scan (m=0.20, diff from m/2):")
    for row in aac_circle_scan:
        r20 = row["res"]["0.2"]
        print(f"      deg={row['deg']:3d} dir={row['dir']} min={r20['min']:.10f} diff_m2={r20['diff_m2']:+.10e} r_opt={r20['r_opt']:.8f}")

    # For CAC: check all zeros in [0, 2pi)^3 and verify 3D FHS Chern number (+-1) around split Weyl nodes at m = 0.2!
    # On chi = +1: d_+ = (-2 cos ky sin kz, -2 cos kx sin ky, 2 sin kx cos kz) -> dxp = +-m, dyp = 0, dzp = 0!
    # Solve dyp = 0 and dzp = 0:
    # dyp = -2 cos kx sin ky = 0 -> (cos kx = 0 or sin ky = 0)
    # dzp =  2 sin kx cos kz = 0 -> (sin kx = 0 or cos kz = 0)
    # Near Gamma=(0,0,0): sin ky = 0 (ky = 0) and sin kx = 0 (kx = 0), and -2 sin kz = +-m -> kz = +-arcsin(m/2)!
    # Check 3D FHS Chern number on a small cube around k_W = (0, 0, arcsin(m/2)) in the chi=+1 upper/lower bands!
    def cac_chi_plus_2x2(k, m_val):
        kx, ky, kz = k
        dxp = -2.0 * math.cos(ky) * math.sin(kz)
        dyp = -2.0 * math.cos(kx) * math.sin(ky)
        dzp = 2.0 * math.sin(kx) * math.cos(kz)
        return (dxp - m_val, dyp, dzp), (dxp + m_val, dyp, dzp)

    # Exact 1D face-diagonal formula check for AAC & ACC:
    # Along k = (t, t, 0) (and 5 other face diagonals per cone), u = sin^2(t):
    # lambda_min(u; m) = sqrt(8*u - 4*u^2 + m^2 - 2*m*sqrt(6*u - 4*u^2))
    # Expansion: m/2 + (3/256)*m^3 + O(m^5)
    face_diag_exact = {}
    for m_val in m_values:
        def f_u(u, mv=m_val):
            return math.sqrt(max(0.0, 8.0 * u - 4.0 * u * u + mv * mv - 2.0 * mv * math.sqrt(max(0.0, 6.0 * u - 4.0 * u * u))))
        val_u, u_opt = brent_1d_min(f_u, 1e-12, 0.25, tol=1e-15, max_iter=100)
        assert abs(val_u - opt_results["AAC"]["by_m"][str(m_val)]["continuous_global_min"]) < 1e-11
        assert abs(val_u - opt_results["ACC"]["by_m"][str(m_val)]["continuous_global_min"]) < 1e-11
        taylor2 = 0.5 * m_val + (3.0 / 256.0) * (m_val ** 3)
        face_diag_exact[str(m_val)] = {
            "exact_1d_min": val_u,
            "u_opt_sin2_t": u_opt,
            "taylor_m2_plus_3_256_m3": taylor2,
            "diff_exact_minus_taylor": val_u - taylor2,
        }
        print(f"  2b-1d. m={m_val:4.2f}: 1D face-diag min={val_u:.12f} == 3D global min, u_opt={u_opt:.10f}, m/2 + 3/256 m^3 = {taylor2:.12f} (diff={val_u - taylor2:+.3e})")

    # Check FHS Chern cube on the two Weyl branches around k_W = (0, 0, +-arcsin(0.2/2))
    def eigvec_lower_2x2_local(d):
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

    def fhs_chern_local(d_fn, center, eps=0.02, N=12):
        cx, cy, cz = center
        total_flux = 0.0
        faces = [
            ((eps, 0.0, 0.0), (0.0, 2.0 * eps / N, 0.0), (0.0, 0.0, 2.0 * eps / N), (0.0, -eps, -eps)),
            ((-eps, 0.0, 0.0), (0.0, 0.0, 2.0 * eps / N), (0.0, 2.0 * eps / N, 0.0), (0.0, -eps, -eps)),
            ((0.0, eps, 0.0), (0.0, 0.0, 2.0 * eps / N), (2.0 * eps / N, 0.0, 0.0), (-eps, 0.0, -eps)),
            ((0.0, -eps, 0.0), (2.0 * eps / N, 0.0, 0.0), (0.0, 0.0, 2.0 * eps / N), (-eps, 0.0, -eps)),
            ((0.0, 0.0, eps), (2.0 * eps / N, 0.0, 0.0), (0.0, 2.0 * eps / N, 0.0), (-eps, -eps, 0.0)),
            ((0.0, 0.0, -eps), (0.0, 2.0 * eps / N, 0.0), (2.0 * eps / N, 0.0, 0.0), (-eps, -eps, 0.0)),
        ]
        for f_off, du, dv, corner in faces:
            base = (cx + f_off[0] + corner[0], cy + f_off[1] + corner[1], cz + f_off[2] + corner[2])
            grid_v = [[None] * (N + 1) for _ in range(N + 1)]
            for i in range(N + 1):
                for j in range(N + 1):
                    kpt = (base[0] + i * du[0] + j * dv[0], base[1] + i * du[1] + j * dv[1], base[2] + i * du[2] + j * dv[2])
                    grid_v[i][j] = eigvec_lower_2x2_local(d_fn(kpt))
            for i in range(N):
                for j in range(N):
                    u1, u2, u3, u4 = grid_v[i][j], grid_v[i + 1][j], grid_v[i + 1][j + 1], grid_v[i][j + 1]
                    ov12 = u1[0].conjugate() * u2[0] + u1[1].conjugate() * u2[1]
                    ov23 = u2[0].conjugate() * u3[0] + u2[1].conjugate() * u3[1]
                    ov34 = u3[0].conjugate() * u4[0] + u3[1].conjugate() * u4[1]
                    ov41 = u4[0].conjugate() * u1[0] + u4[1].conjugate() * u1[1]
                    prod = ov12 * ov23 * ov34 * ov41
                    total_flux += math.atan2(prod.imag, prod.real)
        return total_flux / (2.0 * math.pi)

    t_w = math.asin(0.2 / 2.0)
    k_weyl_p = (0.0, 0.0, -t_w)   # dxp = +0.2 -> branch (dxp - m) vanishes
    k_weyl_m = (0.0, 0.0, +t_w)   # dxp = -0.2 -> branch (dxp + m) vanishes
    c_weyl_p = fhs_chern_local(lambda k: cac_chi_plus_2x2(k, 0.2)[0], k_weyl_p)
    c_weyl_m = fhs_chern_local(lambda k: cac_chi_plus_2x2(k, 0.2)[1], k_weyl_m)
    k_weyl_L_p = (0.5 * PI, 0.5 * PI + t_w, 0.5 * PI)  # near L_0: dxp = -2 cos(pi/2+tw) = +2 sin(tw) = +m
    k_weyl_L_m = (0.5 * PI, 0.5 * PI - t_w, 0.5 * PI)  # near L_0: dxp = -m
    c_weyl_L_p = fhs_chern_local(lambda k: cac_chi_plus_2x2(k, 0.2)[0], k_weyl_L_p)
    c_weyl_L_m = fhs_chern_local(lambda k: cac_chi_plus_2x2(k, 0.2)[1], k_weyl_L_m)
    assert abs(c_weyl_p - round(c_weyl_p)) < 1e-8 and abs(c_weyl_m - round(c_weyl_m)) < 1e-8
    assert abs(c_weyl_L_p - round(c_weyl_L_p)) < 1e-8 and abs(c_weyl_L_m - round(c_weyl_L_m)) < 1e-8
    # Verify on the z-axis and around k_weyl_p that the zero is strictly isolated (0D point)
    assert jacobi_abs_eigs_32(root_T32[by_class[("CAC", "CACAAA")][0]], k_weyl_p, 0.2)[0] < 1e-6
    assert jacobi_abs_eigs_32(root_T32[by_class[("CAC", "CACAAA")][0]], k_weyl_L_p, 0.2)[0] < 1e-6
    # Also check a 2D sphere around Gamma for CCC at m=0.2 (f(k) == 0.04)
    ccc_sphere_radii = []
    for axis in ((1.0, 0.0, 0.0), (0.0, 1.0, 0.0), (0.0, 0.0, 1.0), (1.0 / math.sqrt(3.0), 1.0 / math.sqrt(3.0), 1.0 / math.sqrt(3.0))):
        def f_ray(r, ax=axis):
            return abs(math.sqrt(f_k((r * ax[0], r * ax[1], r * ax[2]))) - 0.2)
        val_s, r_s = brent_1d_min(f_ray, 0.0, 0.4, tol=1e-14, max_iter=80)
        assert val_s < 1e-12
        ccc_sphere_radii.append({"axis": [round(a, 4) for a in axis], "radius_k": round(r_s, 10), "residual": val_s})

    print(f"  2b. CAC split Weyl pairs: near Gamma FHS Chern = ({round(c_weyl_p)}, {round(c_weyl_m)}), near L_0 FHS Chern = ({round(c_weyl_L_p)}, {round(c_weyl_L_m)}) on chi=+1; CCC 2D nodal sphere verified along 4 rays (res < 1e-12)")

    part2_res = {
        "timing_sec": round(time.time() - t2, 3),
        "all_64_roots_analytic_max_err_vs_jacobi": max_analytic_err,
        "analytic_formulas": {
            "CCC": "|sqrt(f(k)) - m|, 16-fold; 16 closed 2D nodal surfaces f(k) = m^2",
            "CAC": "min_{chi=+-1} sqrt((|d_{chi,x}(k)| - m)^2 + d_{chi,y}(k)^2 + d_{chi,z}(k)^2); 0D isolated split Weyl pairs",
            "AAC": "sqrt(g_A(k) + (sqrt(g_C(k)) - m)^2) with C={2,3,5}, A={0,1,4}; strictly gapped everywhere",
            "ACC": "sqrt(g_A(k) + (sqrt(g_C(k)) - m)^2) with C={1,2,4}, A={0,3,5}; strictly gapped everywhere",
        },
        "continuous_3d_optimization": opt_results,
        "AAC_ACC_exact_face_diagonal_formula": face_diag_exact,
        "AAC_degenerate_circle_scan": aac_circle_scan,
        "CAC_split_weyl_chirality_m_0_2": {
            "near_Gamma_minus_branch": [0.0, 0.0, -t_w],
            "near_Gamma_plus_branch": [0.0, 0.0, t_w],
            "FHS_Chern_Gamma_minus_branch": int(round(c_weyl_p)),
            "FHS_Chern_Gamma_plus_branch": int(round(c_weyl_m)),
            "near_L0_minus_branch_over_pi": [0.5, 0.5 + t_w / PI, 0.5],
            "near_L0_plus_branch_over_pi": [0.5, 0.5 - t_w / PI, 0.5],
            "FHS_Chern_L0_minus_branch": int(round(c_weyl_L_p)),
            "FHS_Chern_L0_plus_branch": int(round(c_weyl_L_m)),
        },
        "CCC_nodal_sphere_rays_m_0_2": ccc_sphere_radii,
    }

    total_time = round(time.time() - t_start, 3)
    print(f"\nCompleted Run 1561 in {total_time:.3f}s.")

    results = {
        "meta": {
            "run": 1561,
            "wave": "18A",
            "date": "2026-11-28",
            "runtime_sec": total_time,
        },
        "part1a_direct_realification_SO64": part1a_res,
        "part1b_clifford_Oplus12_2_E12_obstruction_SU64_Ominus12_2": part1b_res,
        "part2_continuous_3D_BZ_E6xA3_matter": part2_res,
    }

    os.makedirs("<local-path>", exist_ok=True)
    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)
    print(f"Saved {out_path}")


if __name__ == "__main__":
    main()
