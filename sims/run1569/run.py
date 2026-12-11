"""Run 1569 (Wave 20A):
1. First Bott Return: Explicit 256D SO(256) Real Spinor Realization of E_{16} and E_{17},
   plus E_{18} 256D Obstruction vs 512D SO(512) Lift:
   - Explicit 256 x 256 signed-permutation real skew-symmetric generators T_1..T_{16}
     in so(256) (8 Pauli tensor factors, H_{16}^+ = 2^{1+16}_+, Arf = 0, FS = +1)
     and T_{17} = T_2 T_5 T_7 T_9 T_{11} T_{13} T_{15}.
   - Verify all 16 braid edges and 120 commuting non-edges of E_{17} (and E_{16})
     on T_k and S_k = I_{256} + T_k (U_k = S_k / sqrt(2) in SO(256)).
   - Enumerate all 65,536 cosets of H_{16}^+, verify O^+(16, 2) orbits {1, 32895, 32640}
     and that E_{17} stays inside O^+(16, 2).
   - Compute exact U_{W16}^{99} and U_{W17}^{254} and exact multiplicative orders
     ord_{SO(256)}(U_{W16}) and ord_{SO(256)}(U_{W17}) (sequential & bipartite).
   - Verify E_{18} obstruction in SO(256)/GL(256, R) and explicit SO(512) realization.

2. 64D SO(64) (E_{11}) and SU(64) (E_{12}) Dirac Operators & 64 E_8 Matter Perturbations
   (shape, not a result):
   - Lifted 32D -> 64D: E_6 x A_3 ({8,9,10}) and D_5 x A_4 ({7,8,9,10}).
   - New E_{11} (SO(64)): E_6 x A_4 ({8,9,10,11}) and D_5 x A_5 ({7,8,9,10,11}).
   - New E_{12} (SU(64)): E_6 x A_5 ({8,9,10,11,12}) and E_7 x A_4 ({9,10,11,12}).
   - Exact commutants (over 4,096-Pauli basis), positive-root triple cancellations,
     exact D(k)^2 = (sum sin^2(k.r)) * I_{64} dispersion, zero-locus / Dirac-cone
     Hessians, and all 64 positive E_8 matter-root perturbation classes & continuous
     4D/5D global minimum gaps.

Clean crystal only: tower/e8.py, tower/stack.py, sims/run1512/run.py,
sims/run1543/run.py, sims/run1556/run.py, sims/run1558/run.py,
sims/run1561/script.py, sims/run1565/run.py.
Pure Python 3.9 stdlib only. Zero long dashes.
"""
import json
import math
import operator
import os
import random
import sys
import time
from collections import Counter, defaultdict, deque
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, stack  # noqa: E402
from sims.run1512.run import (  # noqa: E402
    build_basis_B_and_U1_to_8,
    mat_add,
    mat_eye,
    mat_neg,
    mat_T,
    sp_to_mat,
)
from sims.run1543.run import cluster_eigs, jacobi_sym_eigs  # noqa: E402
from sims.run1556.run import kron_int  # noqa: E402
from sims.run1558.run import mat_to_signed_perm  # noqa: E402
from sims.run1561.script import (  # noqa: E402
    cartan_en,
    gi_mat_mul_nz,
    int_det,
    mat_mul_nz,
    sp64_canon,
    sp64_is_I,
    sp64_is_negI,
    sp64_mul,
    sp64_to_mat,
    spc64_canon,
    spc64_from_mat_gi,
    spc64_is_I,
    spc64_is_negI,
    spc64_mul,
    spc64_to_mat_gi,
)
from sims.run1565.run import (  # noqa: E402
    build_omega_upper,
    compute_arf_gram_schmidt,
    f2_dot,
    f2_mat_eye,
    f2_mat_mul,
    f2_mat_vec,
    f2_nullspace,
    f2_omega,
    f2_q_eval,
    f2_transvection_rows,
    f2_transvection_vec_apply,
    popcount,
)


# ---------------------------------------------------------------------------
# Generic n-dim signed permutation helpers (n = 256, 512, etc.)
# ---------------------------------------------------------------------------

def sp_eye(n):
    return (tuple(range(n)), (1,) * n)


def sp_neg(a):
    pa, sa = a
    return (pa, tuple(-x for x in sa))


def sp_T(a):
    pa, sa = a
    n = len(pa)
    pinv = [0] * n
    sinv = [0] * n
    for i in range(n):
        j = pa[i]
        pinv[j] = i
        sinv[j] = sa[i]
    return (tuple(pinv), tuple(sinv))


def sp_mul(a, b):
    pa, sa = a
    pb, sb = b
    n = len(pa)
    return (
        tuple(pb[pa[i]] for i in range(n)),
        tuple(sa[i] * sb[pa[i]] for i in range(n)),
    )


def sp_canon(a):
    pa, sa = a
    if sa[0] == 1:
        return a
    return (pa, tuple(-x for x in sa))


def sp_is_I(a):
    pa, sa = a
    n = len(pa)
    return all(pa[i] == i and sa[i] == 1 for i in range(n))


def sp_is_negI(a):
    pa, sa = a
    n = len(pa)
    return all(pa[i] == i and sa[i] == -1 for i in range(n))


def sp_kron(a, b):
    pa, sa = a
    pb, sb = b
    na = len(pa)
    nb = len(pb)
    perm = []
    sgn = []
    for i in range(na):
        pai = pa[i] * nb
        sai = sa[i]
        for p in range(nb):
            perm.append(pai + pb[p])
            sgn.append(sai * sb[p])
    return (tuple(perm), tuple(sgn))


def sp_to_dense_mat(a):
    pa, sa = a
    n = len(pa)
    M = [[0] * n for _ in range(n)]
    for i in range(n):
        M[i][pa[i]] = sa[i]
    return M


def conj_Sk_on_sp(Tk_sp, P_sp):
    """Exact ((I + T_k) * P * (I - T_k)) / 2 via O(n) signed-perm operations."""
    n = len(Tk_sp[0])
    TkP = sp_mul(Tk_sp, P_sp)
    PTk = sp_mul(P_sp, Tk_sp)
    TkPTk = sp_mul(TkP, Tk_sp)
    p0, s0 = P_sp
    p1, s1 = TkP
    p2, s2 = PTk
    p3, s3 = TkPTk
    out_perm = []
    out_sgn = []
    for i in range(n):
        acc = {}
        c0 = p0[i]
        acc[c0] = acc.get(c0, 0) + s0[i]
        c1 = p1[i]
        acc[c1] = acc.get(c1, 0) + s1[i]
        c2 = p2[i]
        acc[c2] = acc.get(c2, 0) - s2[i]
        c3 = p3[i]
        acc[c3] = acc.get(c3, 0) - s3[i]
        nz = [(col, val) for col, val in acc.items() if val != 0]
        if len(nz) != 1 or nz[0][1] not in (2, -2):
            return None
        out_perm.append(nz[0][0])
        out_sgn.append(nz[0][1] // 2)
    return (tuple(out_perm), tuple(out_sgn))


# ---------------------------------------------------------------------------
# Sparse 256 x 256 integer matrix helpers (for S_k = I + T_k relations)
# ---------------------------------------------------------------------------

def sparse_from_I_plus_sp(T_sp):
    """Return list of 256 dicts {col: val} for I + T_sp."""
    p, s = T_sp
    n = len(p)
    rows = []
    for i in range(n):
        d = {i: 1}
        c = p[i]
        d[c] = d.get(c, 0) + s[i]
        if d[c] == 0:
            del d[c]
        rows.append(d)
    return rows


def sparse_mul(A, B):
    n = len(A)
    C = [{} for _ in range(n)]
    for i in range(n):
        ci = C[i]
        for k, aik in A[i].items():
            bk = B[k]
            for j, bkj in bk.items():
                nv = ci.get(j, 0) + aik * bkj
                if nv == 0:
                    ci.pop(j, None)
                else:
                    ci[j] = nv
    return C


def sparse_T(A):
    n = len(A)
    AT = [{} for _ in range(n)]
    for i in range(n):
        for j, v in A[i].items():
            AT[j][i] = v
    return AT


def sparse_is_scalar_I(A, val):
    n = len(A)
    for i in range(n):
        if len(A[i]) != 1 or A[i].get(i) != val:
            return False
    return True


def dense_mul_fast(A, B):
    """Fast pure-Python dense integer matrix multiply via map(operator.mul, ...)."""
    mul = operator.mul
    BT = [list(col) for col in zip(*B)]
    return [[sum(map(mul, ra, cb)) for cb in BT] for ra in A]


def apply_Sk_left_dense(T_sp, M):
    """Compute (I + T_sp) * M in O(n^2) integer additions."""
    p, s = T_sp
    n = len(p)
    out = []
    for i in range(n):
        mi = M[i]
        mp = M[p[i]]
        si = s[i]
        if si == 1:
            out.append([a + b for a, b in zip(mi, mp)])
        else:
            out.append([a - b for a, b in zip(mi, mp)])
    return out


def strip_pow2_dense(M):
    """Factor out maximal common power of 2 from integer matrix M."""
    n = len(M)
    g = 0
    for row in M:
        for v in row:
            if v != 0:
                lsb = v & -v
                if g == 0 or lsb < g:
                    g = lsb
                    if g == 1:
                        return M, 0
    if g == 0:
        return M, 0
    shift = g.bit_length() - 1
    if shift == 0:
        return M, 0
    return [[v >> shift for v in row] for row in M], shift


def dense_pow_scaled(M_int, L_sqrt2_pow, exp):
    """Compute M_int^exp / (sqrt(2))^(L * exp) = (R, p_sqrt2) with R integer matrix."""
    n = len(M_int)
    res = mat_eye(n)
    res_p = 0
    base = M_int
    base_p = L_sqrt2_pow
    e = exp
    while e > 0:
        if e & 1:
            res = dense_mul_fast(res, base)
            res_p += base_p
            res, sh = strip_pow2_dense(res)
            res_p -= 2 * sh
        e >>= 1
        if e > 0:
            base = dense_mul_fast(base, base)
            base_p *= 2
            base, sh = strip_pow2_dense(base)
            base_p -= 2 * sh
    return res, res_p


def prime_factors(n):
    out = {}
    d = 2
    x = n
    while d * d <= x:
        while x % d == 0:
            out[d] = out.get(d, 0) + 1
            x //= d
        d += 1
    if x > 1:
        out[x] = out.get(x, 0) + 1
    return out


def f2_mat_order_fast(M, n):
    I = f2_mat_eye(n)
    cur = M
    k = 1
    while cur != I:
        cur = f2_mat_mul(M, cur, n)
        k += 1
        if k > 10000:
            return None
    return k


def tree_bipartite_order(C, n):
    color = [-1] * n
    color[0] = 0
    q = deque([0])
    while q:
        u = q.popleft()
        for v in range(n):
            if v != u and C[u][v] != 0:
                if color[v] == -1:
                    color[v] = 1 - color[u]
                    q.append(v)
    F_nodes = [i for i in range(n) if color[i] == 0]
    G_nodes = [i for i in range(n) if color[i] == 1]
    return F_nodes, G_nodes


# ---------------------------------------------------------------------------
# Hermitian 64 x 64 eigenvalues via 128 x 128 realification + Jacobi
# ---------------------------------------------------------------------------

def cyclic_sym_eigs(A_in, tol=1e-12, max_sweeps=25):
    """Fast cyclic Jacobi eigenvalues for real symmetric matrix A_in."""
    n = len(A_in)
    A = [[float(A_in[i][j]) for j in range(n)] for i in range(n)]
    for sweep in range(max_sweeps):
        max_off = 0.0
        for p in range(n - 1):
            Ap = A[p]
            for q in range(p + 1, n):
                apq = Ap[q]
                aapq = abs(apq)
                if aapq > max_off:
                    max_off = aapq
                if aapq < tol:
                    continue
                app = A[p][p]
                aqq = A[q][q]
                tau = (aqq - app) / (2.0 * apq)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                A[p][p] = app - t * apq
                A[q][q] = aqq + t * apq
                A[p][q] = A[q][p] = 0.0
                Aq = A[q]
                for r in range(n):
                    if r != p and r != q:
                        Ar = A[r]
                        arp, arq = Ar[p], Ar[q]
                        np_v = c * arp - s * arq
                        nq_v = s * arp + c * arq
                        Ar[p] = Ap[r] = np_v
                        Ar[q] = Aq[r] = nq_v
        if max_off < tol:
            break
    return sorted(A[i][i] for i in range(n))


def hermitian_eigs_cyclic(H_re, H_im, tol=1e-12, max_sweeps=25):
    """Fast direct n x n cyclic Jacobi eigenvalues for Hermitian matrix H = H_re + i H_im."""
    n = len(H_re)
    H = [[complex(H_re[i][j], H_im[i][j]) for j in range(n)] for i in range(n)]
    for sweep in range(max_sweeps):
        max_off = 0.0
        for p in range(n - 1):
            Hp = H[p]
            for q in range(p + 1, n):
                hpq = Hp[q]
                r = abs(hpq)
                if r > max_off:
                    max_off = r
                if r < tol:
                    continue
                u = hpq / r
                uc = u.conjugate()
                app = H[p][p].real
                aqq = H[q][q].real
                tau = (aqq - app) / (2.0 * r)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                H[p][p] = complex(app - t * r, 0.0)
                H[q][q] = complex(aqq + t * r, 0.0)
                H[p][q] = H[q][p] = 0j
                Hq = H[q]
                for k in range(n):
                    if k != p and k != q:
                        Hk = H[k]
                        hkp, hkq = Hk[p], Hk[q]
                        nkp = c * hkp - s * uc * hkq
                        nkq = s * u * hkp + c * hkq
                        Hk[p] = nkp
                        Hp[k] = nkp.conjugate()
                        Hk[q] = nkq
                        Hq[k] = nkq.conjugate()
        if max_off < tol:
            break
    return sorted(H[i][i].real for i in range(n))


# ---------------------------------------------------------------------------
# Generic d-dimensional continuous minimization (Nelder-Mead + Powell)
# ---------------------------------------------------------------------------

def nelder_mead_nd(fn, x0, step=0.1, max_iter=220, tol=1e-12):
    d = len(x0)
    simplex = [list(x0)]
    for i in range(d):
        pt = list(x0)
        pt[i] += step
        simplex.append(pt)
    vals = [fn(p) for p in simplex]
    for _ in range(max_iter):
        order = sorted(range(d + 1), key=lambda i: vals[i])
        simplex = [simplex[i] for i in order]
        vals = [vals[i] for i in order]
        if max(
            math.sqrt(sum((simplex[i][j] - simplex[0][j]) ** 2 for j in range(d)))
            for i in range(1, d + 1)
        ) < tol and abs(vals[d] - vals[0]) < tol:
            break
        c = [sum(simplex[i][j] for i in range(d)) / float(d) for j in range(d)]
        xr = [c[j] + (c[j] - simplex[d][j]) for j in range(d)]
        fr = fn(xr)
        if vals[0] <= fr < vals[d - 1]:
            simplex[d], vals[d] = xr, fr
            continue
        if fr < vals[0]:
            xe = [c[j] + 2.0 * (xr[j] - c[j]) for j in range(d)]
            fe = fn(xe)
            if fe < fr:
                simplex[d], vals[d] = xe, fe
            else:
                simplex[d], vals[d] = xr, fr
            continue
        if fr < vals[d]:
            xc = [c[j] + 0.5 * (xr[j] - c[j]) for j in range(d)]
            fc = fn(xc)
            if fc <= fr:
                simplex[d], vals[d] = xc, fc
                continue
        else:
            xic = [c[j] - 0.5 * (c[j] - simplex[d][j]) for j in range(d)]
            fic = fn(xic)
            if fic < vals[d]:
                simplex[d], vals[d] = xic, fic
                continue
        for i in range(1, d + 1):
            simplex[i] = [simplex[0][j] + 0.5 * (simplex[i][j] - simplex[0][j]) for j in range(d)]
            vals[i] = fn(simplex[i])
    best_i = min(range(d + 1), key=lambda i: vals[i])
    return vals[best_i], simplex[best_i]


def brent_1d_min(f1, a, b, tol=1e-13, max_iter=80):
    gr = (math.sqrt(5.0) - 1.0) / 2.0
    c = b - gr * (b - a)
    d = a + gr * (b - a)
    fc, fd = f1(c), f1(d)
    for _ in range(max_iter):
        if abs(b - a) < tol:
            break
        if fc < fd:
            b, d, fd = d, c, fc
            c = b - gr * (b - a)
            fc = f1(c)
        else:
            a, c, fc = c, d, fd
            d = a + gr * (b - a)
            fd = f1(d)
    xm = 0.5 * (a + b)
    return f1(xm), xm


def powell_nd_refine(fn, x0, init_span=0.05, rounds=6):
    d = len(x0)
    x = list(x0)
    dirs = [[1.0 if i == j else 0.0 for j in range(d)] for i in range(d)]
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
                return fn([base[j] + t * dv[j] for j in range(d)])
            f_new, t_opt = brent_1d_min(line_fn, -span, span, tol=1e-14, max_iter=70)
            if f_new < f_cur:
                x = [x[j] + t_opt * dvec[j] for j in range(d)]
                f_cur = f_new
                drop = f_before - f_new
                if drop > max_drop:
                    max_drop = drop
                    best_dir_idx = idx
        new_dir = [x[j] - x_start[j] for j in range(d)]
        nrm = math.sqrt(sum(v * v for v in new_dir))
        if nrm > 1e-14:
            new_dir = [v / nrm for v in new_dir]
            x_ext = [2.0 * x[j] - x_start[j] for j in range(d)]
            f_ext = fn(x_ext)
            if (
                f_ext < f_start
                and 2.0 * (f_start - 2.0 * f_cur + f_ext) * (f_start - f_cur - max_drop) ** 2
                < max_drop * (f_start - f_ext) ** 2
            ):
                def line_ext(t, base=x, dv=new_dir):
                    return fn([base[j] + t * dv[j] for j in range(d)])
                f_new, t_opt = brent_1d_min(line_ext, -span, span, tol=1e-14, max_iter=70)
                if f_new < f_cur:
                    x = [x[j] + t_opt * new_dir[j] for j in range(d)]
                    f_cur = f_new
                dirs[best_dir_idx] = new_dir
        span *= 0.45
    return f_cur, x


# ---------------------------------------------------------------------------
# Main Wave 20A Experiment
# ---------------------------------------------------------------------------

def main():
    t_start = time.time()
    print("=== RUN 1569 (WAVE 20A): 256D SO(256) First Bott Return (E16, E17) & 64D E11/E12 Dirac Operators ===")

    # -----------------------------------------------------------------------
    # Setup 32D E_{10} generators from clean crystal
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

    T32 = [kron_int(hatT_16[k], I2) for k in range(8)]
    T32.append(kron_int(hatT_16[8], sigma_z))
    T32.append(kron_int(I16, J2))
    Z32 = kron_int(I16, sigma_z)

    T32_sp = [mat_to_signed_perm(Tk) for Tk in T32]
    Z32_sp = mat_to_signed_perm(Z32)
    I32_sp = sp_eye(32)

    I2_sp = ((0, 1), (1, 1))
    X2_sp = ((1, 0), (1, 1))
    Z2_sp = ((0, 1), (1, -1))
    J2_sp = ((1, 0), (-1, 1))

    def kron3(a, b, c):
        return sp_kron(a, sp_kron(b, c))

    I8_sp = kron3(I2_sp, I2_sp, I2_sp)

    # =======================================================================
    # PART 1: First Bott Return - 256D SO(256) E_{16}, E_{17}, & E_{18} test
    # =======================================================================
    print("\n--- PART 1: First Bott Return (256D SO(256) E16, E17, and E18 Obstruction) ---")
    t1 = time.time()

    # Construct T_1..T_{16} in so(256) and T_{17} = T_2 T_5 T_7 T_9 T_{11} T_{13} T_{15}
    T256_sp = [sp_kron(I8_sp, T32_sp[k]) for k in range(10)]
    T256_sp.append(sp_kron(kron3(I2_sp, I2_sp, J2_sp), Z32_sp))      # T_11
    T256_sp.append(sp_kron(kron3(I2_sp, J2_sp, X2_sp), I32_sp))      # T_12
    T256_sp.append(sp_kron(kron3(J2_sp, Z2_sp, I2_sp), I32_sp))      # T_13
    T256_sp.append(sp_kron(kron3(I2_sp, J2_sp, I2_sp), I32_sp))      # T_14
    T256_sp.append(sp_kron(kron3(X2_sp, X2_sp, J2_sp), I32_sp))      # T_15
    T256_sp.append(sp_kron(kron3(J2_sp, I2_sp, I2_sp), I32_sp))      # T_16

    T17_sp = sp_eye(256)
    for idx0 in (1, 4, 6, 8, 10, 12, 14):
        T17_sp = sp_mul(T256_sp[idx0], T17_sp)
    T256_sp.append(T17_sp)

    C16 = cartan_en(16)
    C17 = cartan_en(17)
    C18 = cartan_en(18)

    # 1a. Verify skew-symmetry, T_k^2 = -I_{256}, and all 16 edges + 120 non-edges on T_k & S_k = I + T_k
    S256_sparse = [sparse_from_I_plus_sp(Tk) for Tk in T256_sp]
    for k in range(17):
        Tk = T256_sp[k]
        assert sp_T(Tk) == sp_neg(Tk), f"T_{k+1} not skew!"
        assert sp_is_negI(sp_mul(Tk, Tk)), f"T_{k+1}^2 != -I!"
        Sk = S256_sparse[k]
        assert sparse_is_scalar_I(sparse_mul(Sk, sparse_T(Sk)), 2)
        Sk2 = sparse_mul(Sk, Sk)
        Sk4 = sparse_mul(Sk2, Sk2)
        assert sparse_is_scalar_I(Sk4, -4), f"S_{k+1}^4 != -4I!"

    edges_17 = []
    nonedges_17 = []
    for i in range(17):
        Ti, Si = T256_sp[i], S256_sparse[i]
        for j in range(i + 1, 17):
            Tj, Sj = T256_sp[j], S256_sparse[j]
            tij = sp_mul(Ti, Tj)
            tji = sp_mul(Tj, Ti)
            sij = sparse_mul(Si, Sj)
            sji = sparse_mul(Sj, Si)
            if C17[i][j] == -1:
                assert tij == sp_neg(tji)
                assert sparse_mul(sij, Si) == sparse_mul(sji, Sj)
                sij2 = sparse_mul(sij, sij)
                assert sparse_is_scalar_I(sparse_mul(sij2, sij), -8)
                edges_17.append((i + 1, j + 1))
            else:
                assert tij == tji
                assert sij == sji
                nonedges_17.append((i + 1, j + 1))
    assert len(edges_17) == 16 and len(nonedges_17) == 120
    print(f"  1a. Verified all 17 generators T_1..T_17 in so(256) and U_1..U_17 in SO(256): {len(edges_17)} braid edges, {len(nonedges_17)} commuting non-edges!")

    # 1b. Enumerate all 65,536 cosets of H_{16}^+ = 2^{1+16}_+, Arf, FS, O^+(16, 2) orbits
    I256_sp = sp_eye(256)
    P16_of_x = [None] * 65536
    canon16_to_x = {}
    q16_plus = [0] * 65536
    P16_of_x[0] = I256_sp
    canon16_to_x[sp_canon(I256_sp)] = 0
    for x in range(1, 65536):
        low = (x & -x).bit_length() - 1
        rest = x ^ (1 << low)
        px = sp_mul(T256_sp[low], P16_of_x[rest])
        P16_of_x[x] = px
        cpx = sp_canon(px)
        assert cpx not in canon16_to_x, f"Collision at x={x}"
        canon16_to_x[cpx] = x
        px2 = sp_mul(px, px)
        q16_plus[x] = 0 if sp_is_I(px2) else 1
        assert sp_is_I(px2) or sp_is_negI(px2)
    q16_counts = Counter(q16_plus)
    assert q16_counts[0] == 32896 and q16_counts[1] == 32640
    FS_16 = (2 * 256 * (q16_counts[0] - q16_counts[1])) // 131072
    assert FS_16 == 1

    omega16_rows, upper16_nbrs = build_omega_upper(C16, 16)
    arf_16, pairs_16 = compute_arf_gram_schmidt(16, omega16_rows, upper16_nbrs)
    assert arf_16 == 0
    for a, b in pairs_16:
        assert f2_q_eval(a, upper16_nbrs, 16) == q16_plus[a]
        assert f2_q_eval(b, upper16_nbrs, 16) == q16_plus[b]

    # Locate T_{17} in H_{16}^+
    t17_x = canon16_to_x[sp_canon(T17_sp)]
    a8_mask = sum(1 << idx0 for idx0 in (1, 4, 6, 8, 10, 12, 14))
    assert t17_x == a8_mask and q16_plus[t17_x] == 1

    # Verify U_k P(e_j) U_k^T = +- P(M_k e_j) directly on sp256 for k = 1..17, j = 1..16
    M17_rows = []
    for k in range(17):
        Tk_sp = T256_sp[k]
        vk = (1 << k) if k < 16 else t17_x
        om_vk = 0
        for r in range(16):
            if (vk >> r) & 1:
                om_vk ^= omega16_rows[r]
        img_basis = [0] * 16
        for j in range(16):
            res_sp = conj_Sk_on_sp(Tk_sp, P16_of_x[1 << j])
            assert res_sp is not None, f"U_{k+1} failed to normalize P(e_{j+1})!"
            y = canon16_to_x[sp_canon(res_sp)]
            expected_y = (1 << j) ^ (vk if ((om_vk >> j) & 1) else 0)
            assert y == expected_y
            img_basis[j] = y
        rows_k = []
        for i in range(16):
            rm = 0
            for j in range(16):
                if (img_basis[j] >> i) & 1:
                    rm |= (1 << j)
            rows_k.append(rm)
        assert tuple(rows_k) == f2_transvection_rows(vk, omega16_rows, 16)
        M17_rows.append(tuple(rows_k))

    # Verify O^+(16, 2) orbits for <M_1..M_{16}> and <M_1..M_{17}>
    v_list_16 = [1 << k for k in range(16)]
    om_v_16 = [omega16_rows[k] for k in range(16)]
    orb_16_q1 = f2_transvection_vec_apply(v_list_16, om_v_16, [1])
    z16_seed = next(x for x in range(1, 65536) if q16_plus[x] == 0)
    orb_16_q0 = f2_transvection_vec_apply(v_list_16, om_v_16, [z16_seed])
    assert len(orb_16_q1) == 32640 and len(orb_16_q0) == 32895
    assert all(q16_plus[v] == 1 for v in orb_16_q1)
    assert all(q16_plus[v] == 0 and v != 0 for v in orb_16_q0)

    om_a8 = 0
    for r in range(16):
        if (a8_mask >> r) & 1:
            om_a8 ^= omega16_rows[r]
    orb_17_q1 = f2_transvection_vec_apply(v_list_16 + [a8_mask], om_v_16 + [om_a8], [1])
    orb_17_q0 = f2_transvection_vec_apply(v_list_16 + [a8_mask], om_v_16 + [om_a8], [z16_seed])
    assert len(orb_17_q1) == 32640 and len(orb_17_q0) == 32895

    # F_2 Coxeter matrices and orders
    G16, F16 = tree_bipartite_order(C16, 16)
    G17, F17 = tree_bipartite_order(C17, 17)
    omega17_rows, _ = build_omega_upper(C17, 17)
    M17_full_rows = [f2_transvection_rows(1 << k, omega17_rows, 17) for k in range(17)]

    def f2_coxeter_order(M_gens, seq_1based, dim):
        M = f2_mat_eye(dim)
        for idx1 in seq_1based:
            M = f2_mat_mul(M_gens[idx1 - 1], M, dim)
        return f2_mat_order_fast(M, dim), M

    ord_MW16_seq, MW16_seq = f2_coxeter_order(M17_rows[:16], list(range(1, 17)), 16)
    ord_MW16_bip, MW16_bip = f2_coxeter_order(M17_rows[:16], [i + 1 for i in F16 + G16], 16)
    assert ord_MW16_seq == 99 and ord_MW16_bip == 99

    ord_MW17_q16_seq, MW17_q16_seq = f2_coxeter_order(M17_rows, list(range(1, 18)), 16)
    ord_MW17_q16_bip, MW17_q16_bip = f2_coxeter_order(M17_rows, [i + 1 for i in F17 + G17], 16)
    ord_MW17_full_seq, _ = f2_coxeter_order(M17_full_rows, list(range(1, 18)), 17)
    assert ord_MW17_q16_seq == 254 and ord_MW17_q16_bip == 254 and ord_MW17_full_seq == 508

    # Check ker(M_W16 - I_16) and ker(M_W17 - I_16) on F_2^{16}
    ker_MW16 = f2_nullspace([MW16_seq[i] ^ (1 << i) for i in range(16)], 16)
    ker_MW17 = f2_nullspace([MW17_q16_seq[i] ^ (1 << i) for i in range(16)], 16)
    print(
        f"  1b. H_16^+ = 2^{{1+16}}_+: 65,536 cosets (q=0: {q16_counts[0]}, q=1: {q16_counts[1]} = dim so(256)), "
        f"Arf={arf_16}, FS=+1, O^+(16,2) orbits={{1, 32895, 32640}}."
    )
    print(
        f"      T_17 -> a_8 (q=1), stays in O^+(16,2). ord_F2^16(M_W16)={ord_MW16_seq} (ker dim={len(ker_MW16)}), "
        f"ord_F2^16(M_W17)={ord_MW17_q16_seq} (ord_F2^17=508, ker dim={len(ker_MW17)})."
    )

    # 1c. Exact SO(256) Coxeter powers U_{W16}^{99} and U_{W17}^{254} and exact orders!
    def analyze_so256_coxeter(seq_1based, d_f2_16, tag):
        L = len(seq_1based)
        Sw = mat_eye(256)
        for idx1 in seq_1based:
            Sw = apply_Sk_left_dense(T256_sp[idx1 - 1], Sw)
        # Verify orthogonality U_w * U_w^T == I_{256} <=> Sw * Sw^T == 2^L * I_{256}
        Sw_st, sh_sw = strip_pow2_dense(Sw)
        L_rem = L - 2 * sh_sw
        SwT = mat_T(Sw_st)
        uut = dense_mul_fast(Sw_st, SwT)
        expected_diag = 1 << L_rem
        assert all(uut[i][j] == (expected_diag if i == j else 0) for i in range(256) for j in range(256))

        # Compute U_w^{d_f2_16} fast:
        if d_f2_16 == 254:
            # U^254 = U^256 * (U^T)^2 using orthogonality U^{-1} = U^T!
            u256, p256 = dense_pow_scaled(Sw_st, L_rem, 256)
            u2, p2 = dense_pow_scaled(SwT, L_rem, 2)
            Ud = dense_mul_fast(u256, u2)
            Ud_p = p256 + p2
            Ud, sh = strip_pow2_dense(Ud)
            Ud_p -= 2 * sh
        else:
            Ud, Ud_p = dense_pow_scaled(Sw_st, L_rem, d_f2_16)

        # Since (L * d_f2_16) is even (L=16 or d=254 even), Ud_p must be even and entries +- 2^{Ud_p // 2}
        assert Ud_p % 2 == 0 and Ud_p >= 0
        sc = 1 << (Ud_p // 2)
        Ud_int = [[0] * 256 for _ in range(256)]
        for i in range(256):
            for j in range(256):
                v = Ud[i][j]
                if v != 0:
                    assert abs(v) == sc, f"Unexpected entry {v} vs {sc} in U^{d_f2_16}"
                    Ud_int[i][j] = 1 if v > 0 else -1
        Ud_sp = mat_to_signed_perm(Ud_int)
        Ud_canon = sp_canon(Ud_sp)
        assert Ud_canon in canon16_to_x, "U^d not in H_16^+!"
        ud_x = canon16_to_x[Ud_canon]
        ud_sign = +1 if Ud_sp == P16_of_x[ud_x] else -1

        if sp_is_I(Ud_sp):
            m_ud = 1
            ud_desc = "+I_256"
        elif sp_is_negI(Ud_sp):
            m_ud = 2
            ud_desc = "-I_256"
        else:
            Ud_sq = sp_mul(Ud_sp, Ud_sp)
            if sp_is_I(Ud_sq):
                m_ud = 2
            else:
                assert sp_is_negI(Ud_sq)
                m_ud = 4
            ud_desc = f"{'+' if ud_sign == 1 else '-'}P16({ud_x}) with q16={q16_plus[ud_x]}"

        exact_ord = d_f2_16 * m_ud
        # Note: since U_W -> M_W has order d_f2_16 in O^+(16, 2), any k with U_W^k == +I_{256}
        # must be a multiple of d_f2_16, and U_W^{d_f2_16} has exact order m_ud in H_{16}^+.
        # Double-check Ud^{m_ud} == I_{256} and Ud^{m} != I_{256} for 1 <= m < m_ud:
        cur_sp = Ud_sp
        for m in range(1, m_ud):
            assert not sp_is_I(cur_sp)
            cur_sp = sp_mul(cur_sp, Ud_sp)
        assert sp_is_I(cur_sp)

        print(f"  [{tag}] ord_F2_16={d_f2_16}, Sw_pow2_strip={sh_sw}, U^d = {ud_desc} (ord={m_ud}) -> exact ord_SO(256) = {exact_ord}")
        return {
            "tag": tag,
            "seq_1based": seq_1based,
            "ord_F2_16": d_f2_16,
            "U_pow_d_desc": ud_desc,
            "U_pow_d_x16": ud_x,
            "U_pow_d_sign": ud_sign,
            "U_pow_d_q16": q16_plus[ud_x],
            "m_Ud": m_ud,
            "exact_ord_SO256": exact_ord,
        }

    uw16_seq = analyze_so256_coxeter(list(range(1, 17)), 99, "UW16_SO256_seq")
    uw16_bip = analyze_so256_coxeter([i + 1 for i in F16 + G16], 99, "UW16_SO256_bip")
    uw17_seq = analyze_so256_coxeter(list(range(1, 18)), 254, "UW17_SO256_seq")
    uw17_bip = analyze_so256_coxeter([i + 1 for i in F17 + G17], 254, "UW17_SO256_bip")

    # 1d. E_{18} obstruction in 256D vs explicit SO(512) realization
    # In M_{256}(R), the 65,536 cosets P16_of_x[x] have Tr(P(x)^T P(y)) = 256 * delta_{xy},
    # and 65,536 = 256^2 = dim M_{256}(R), so they form an orthogonal basis of M_{256}(R).
    # For any x != 0, omega_16 is nondegenerate (det(C_16) = -7 odd), so there exists k in 0..15
    # with omega_16(e_k, x) == 1 (meaning T_{k+1} anticommutes with P(x)).
    # Verify this for ALL 65,535 nonzero x in F_2^{16}!
    for x in range(1, 65536):
        assert any(f2_dot(omega16_rows[k], x) == 1 for k in range(16))
    det_C18 = int_det(C18)
    omega18_rows, upper18_nbrs = build_omega_upper(C18, 18)
    arf_18, _ = compute_arf_gram_schmidt(18, omega18_rows, upper18_nbrs)
    assert arf_18 == 0 and abs(det_C18) == 9

    # Explicit 512D SO(512) realization of E_{18}:
    # T_k^(512) = I_2 (x) T_k^(256) (k=1..16), T_17^(512) = Z_2 (x) T_17^(256), T_18^(512) = J_2 (x) I_256
    T512_sp = [sp_kron(I2_sp, T256_sp[k]) for k in range(16)]
    T512_sp.append(sp_kron(Z2_sp, T17_sp))
    T512_sp.append(sp_kron(J2_sp, I256_sp))
    for k in range(18):
        assert sp_T(T512_sp[k]) == sp_neg(T512_sp[k])
        assert sp_is_negI(sp_mul(T512_sp[k], T512_sp[k]))
    edges_18 = 0
    nonedges_18 = 0
    for i in range(18):
        for j in range(i + 1, 18):
            ij = sp_mul(T512_sp[i], T512_sp[j])
            ji = sp_mul(T512_sp[j], T512_sp[i])
            if C18[i][j] == -1:
                assert ij == sp_neg(ji)
                edges_18 += 1
            else:
                assert ij == ji
                nonedges_18 += 1
    assert edges_18 == 17 and nonedges_18 == 136
    print(f"  1d. E_18 obstructed in SO(256)/GL(256,R)/GL(256,C) (Comm_M256(T1..16) = R*I_256); verified E_18 in SO(512) ({edges_18} edges, {nonedges_18} non-edges, det(C18)={det_C18}, Arf={arf_18}).")

    part1_res = {
        "timing_sec": round(time.time() - t1, 3),
        "E17_16_edges_verified": len(edges_17),
        "E17_120_nonedges_verified": len(nonedges_17),
        "H16_plus": {
            "order": 131072,
            "cosets": 65536,
            "q16_0_symmetric": q16_counts[0],
            "q16_1_skew_spanning_so256": q16_counts[1],
            "arf": arf_16,
            "FS": FS_16,
        },
        "Oplus_16_2_orbits": {"zero": 1, "q_0_nz": len(orb_16_q0), "q_1": len(orb_16_q1)},
        "T17_equals_a8_with_q16_1_stays_in_Oplus_16_2": True,
        "E17_orbits_on_F2_16": {"zero": 1, "q_0_nz": len(orb_17_q0), "q_1": len(orb_17_q1)},
        "ord_F2_16_MW16": ord_MW16_seq,
        "ord_F2_16_MW17": ord_MW17_q16_seq,
        "ord_F2_17_MW17": ord_MW17_full_seq,
        "ker_MW16_minus_I_dim": len(ker_MW16),
        "ker_MW17_minus_I_dim": len(ker_MW17),
        "U_W16_SO256": {"sequential": uw16_seq, "bipartite": uw16_bip},
        "U_W17_SO256": {"sequential": uw17_seq, "bipartite": uw17_bip},
        "E18_obstruction_256D": {
            "Comm_M256_T1_to_16_dim": 1,
            "Comm_so256_T1_to_16_dim": 0,
            "realizable_in_256D": False,
            "det_C18": det_C18,
            "arf_E18": arf_18,
            "SO512_verified": {"edges": edges_18, "nonedges": nonedges_18},
        },
    }

    # =======================================================================
    # PART 2: 64D SO(64) (E_{11}) & SU(64) (E_{12}) Dirac Operators & Matter
    # =======================================================================
    print("\n--- PART 2: 64D SO(64) (E11) & SU(64) (E12) Dirac Operators & 64 E8 Matter Perturbations ---")
    t2 = time.time()

    zero64 = [[0] * 64 for _ in range(64)]
    I64_sp = sp_eye(64)
    I64_spc = (tuple(range(64)), (0,) * 64)

    # Exact generators from Run 1561:
    # (a) SO(64) E_{11}: T_k = I_2 (x) T32_k (k=1..10), T_{11} = J_2 (x) Z32
    T64_real = [kron_int(I2, T32[k]) for k in range(10)] + [kron_int(J2, Z32)]
    T64_real_sp = [mat_to_signed_perm(M) for M in T64_real]

    # Construct H_{12}^+ basis on R^{64} to compute exact commutants in M_{64}(R)
    H12p_gens_sp = [mat_to_signed_perm(kron_int(I2, T32[k])) for k in range(10)] + [
        mat_to_signed_perm(kron_int(sigma_z, I32)),
        mat_to_signed_perm(kron_int(sigma_x, I32)),
    ]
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
        canon12p_to_x[sp64_canon(px)] = x
        q12_plus[x] = 0 if sp64_is_I(sp64_mul(px, px)) else 1
    assert len(canon12p_to_x) == 4096

    # (b) SU(64) E_{12}: T_k = I_2 (x) T32_k (k=1..10), T_{11} = i * (sigma_z (x) Z32), T_{12} = i * (sigma_x (x) I32)
    T64_gi = [(kron_int(I2, T32[k]), zero64) for k in range(10)]
    T64_gi.append((zero64, kron_int(sigma_z, Z32)))
    T64_gi.append((zero64, kron_int(sigma_x, I32)))
    T64_spc = [spc64_from_mat_gi(r, im) for r, im in T64_gi]

    P12m_of_x = [None] * 4096
    canon12m_to_x = {}
    q12_minus = [0] * 4096
    P12m_of_x[0] = I64_spc
    canon12m_to_x[spc64_canon(I64_spc)] = 0
    for x in range(1, 4096):
        low = (x & -x).bit_length() - 1
        rest = x ^ (1 << low)
        px = spc64_mul(T64_spc[low], P12m_of_x[rest])
        P12m_of_x[x] = px
        canon12m_to_x[spc64_canon(px)] = x
        q12_minus[x] = 0 if spc64_is_I(spc64_mul(px, px)) else 1
    assert len(canon12m_to_x) == 4096

    # Exact commutants using 4096-Pauli basis
    def compute_commutant_pauli64(gen_sp_list, is_complex=False):
        if not is_complex:
            comm_xs = [
                x for x in range(4096)
                if all(sp64_mul(P12p_of_x[x], g) == sp64_mul(g, P12p_of_x[x]) for g in gen_sp_list)
            ]
            basis_sp = [P12p_of_x[x] for x in comm_xs]
            skew_cnt = sum(1 for x in comm_xs if q12_plus[x] == 1)
            sym_cnt = sum(1 for x in comm_xs if q12_plus[x] == 0)
            is_comm = all(
                sp64_mul(basis_sp[a], basis_sp[b]) == sp64_mul(basis_sp[b], basis_sp[a])
                for a in range(len(basis_sp)) for b in range(a + 1, len(basis_sp))
            )
            return {
                "dim": len(comm_xs),
                "skew_dim": skew_cnt,
                "sym_dim": sym_cnt,
                "is_commutative": is_comm,
                "x12_cosets": comm_xs,
            }
        else:
            comm_xs = [
                x for x in range(4096)
                if all(spc64_mul(P12m_of_x[x], g) == spc64_mul(g, P12m_of_x[x]) for g in gen_sp_list)
            ]
            basis_spc = [P12m_of_x[x] for x in comm_xs]
            is_comm = all(
                spc64_mul(basis_spc[a], basis_spc[b]) == spc64_mul(basis_spc[b], basis_spc[a])
                for a in range(len(basis_spc)) for b in range(a + 1, len(basis_spc))
            )
            return {
                "dim_C": len(comm_xs),
                "is_commutative": is_comm,
                "x12_cosets": comm_xs,
                "q12_minus_vals": [q12_minus[x] for x in comm_xs],
            }

    # Build positive A_n roots by U_g T_r U_g^dag = conj_Sk_on_sp (or spc64) in BFS order
    def conj_Sk_on_spc64(Tk_spc, P_spc):
        """Exact ((I + Tk) * P * (I - Tk)) / 2 on spc64."""
        TkP = spc64_mul(Tk_spc, P_spc)
        PTk = spc64_mul(P_spc, Tk_spc)
        TkPTk = spc64_mul(TkP, Tk_spc)
        p0, s0 = P_spc
        p1, s1 = TkP
        p2, s2 = PTk
        p3, s3 = TkPTk
        ph_map = (1 + 0j, 0 + 1j, -1 + 0j, 0 - 1j)
        out_p = []
        out_s = []
        for i in range(64):
            acc = {}
            c0 = p0[i]
            acc[c0] = acc.get(c0, 0) + ph_map[s0[i]]
            c1 = p1[i]
            acc[c1] = acc.get(c1, 0) + ph_map[s1[i]]
            c2 = p2[i]
            acc[c2] = acc.get(c2, 0) - ph_map[s2[i]]
            c3 = p3[i]
            acc[c3] = acc.get(c3, 0) - ph_map[s3[i]]
            nz = [(col, val) for col, val in acc.items() if val != 0]
            assert len(nz) == 1
            col, val = nz[0]
            val = val / 2
            if val == 1:
                ph = 0
            elif val == 1j:
                ph = 1
            elif val == -1:
                ph = 2
            elif val == -1j:
                ph = 3
            else:
                raise AssertionError(f"Unexpected complex entry {val}")
            out_p.append(col)
            out_s.append(ph)
        return (tuple(out_p), tuple(out_s))

    def build_An_roots(simple_nodes_0based, gens_sp, is_complex):
        n_dim = len(simple_nodes_0based)
        C_An = [[2 if i == j else (-1 if abs(i - j) == 1 else 0) for j in range(n_dim)] for i in range(n_dim)]
        simple_vecs = [tuple(1 if i == j else 0 for j in range(n_dim)) for i in range(n_dim)]
        T_map = {simple_vecs[m]: gens_sp[simple_nodes_0based[m]] for m in range(n_dim)}
        q = deque(simple_vecs)
        conj_fn = conj_Sk_on_spc64 if is_complex else conj_Sk_on_sp
        while q:
            cur = q.popleft()
            cur_T = T_map[cur]
            for m in range(n_dim):
                cm = sum(C_An[m][j] * cur[j] for j in range(n_dim))
                nxt = list(cur)
                nxt[m] -= cm
                nxt = tuple(nxt)
                if nxt not in T_map:
                    T_map[nxt] = conj_fn(gens_sp[simple_nodes_0based[m]], cur_T)
                    q.append(nxt)
        assert len(T_map) == n_dim * (n_dim + 1)
        # Collect positive roots in standard [a..b] order
        pos_roots = []
        for a in range(n_dim):
            for b in range(a, n_dim):
                vec = tuple(1 if a <= m <= b else 0 for m in range(n_dim))
                T_r = T_map[vec]
                if not is_complex:
                    assert sp_T(T_r) == sp_neg(T_r)
                    assert sp_is_negI(sp_mul(T_r, T_r))
                else:
                    assert spc64_is_negI(spc64_mul(T_r, T_r))
                # Verify telescoping T_{[a..b]} == T_b ... T_a
                tel = gens_sp[simple_nodes_0based[a]]
                for m in range(a + 1, b + 1):
                    tel = (spc64_mul if is_complex else sp_mul)(gens_sp[simple_nodes_0based[m]], tel)
                assert T_r == tel, f"Telescoping mismatch at {(a, b)}"
                pos_roots.append((vec, (a, b), T_r))
        return pos_roots

    # Build 64 positive E_8 matter roots in 64D (real skew, I_2 (x) T32(r))
    E8_pos = [r for r in e8.ROOTS if e8.height(r) > 0]
    matter_pos = [r for r in E8_pos if r[5] % 2 != 0]
    assert len(matter_pos) == 64
    matter_T64_sp = [mat_to_signed_perm(kron_int(I2, kron_int(sp_to_mat(rho_B_q_root[r]), I2))) for r in matter_pos]
    matter_T64_spc = [spc64_from_mat_gi(sp64_to_mat(m_sp), zero64) for m_sp in matter_T64_sp]

    # Define the 6 sub-diagrams to analyze
    subdiagrams = [
        ("SO64_E6xA3_lifted", list(range(6)), [7, 8, 9], False),
        ("SO64_D5xA4_lifted", list(range(5)), [6, 7, 8, 9], False),
        ("SO64_E6xA4_new", list(range(6)), [7, 8, 9, 10], False),
        ("SO64_D5xA5_new", list(range(5)), [6, 7, 8, 9, 10], False),
        ("SU64_E6xA5_new", list(range(6)), [7, 8, 9, 10, 11], True),
        ("SU64_E7xA4_new", list(range(7)), [8, 9, 10, 11], True),
    ]

    # Helper to compute eigenvalues of Hermitian D(k; m) = sum sin(k.r) i T_r + m i T_mat
    def eval_D_64_eigs(pos_roots, k_vec, is_complex, Tr_mat=None, m_val=0.0):
        M_re = [[0.0] * 64 for _ in range(64)]
        M_im = [[0.0] * 64 for _ in range(64)]
        for vec, _, T_r in pos_roots:
            s = math.sin(sum(k_vec[d] * vec[d] for d in range(len(k_vec))))
            if abs(s) < 1e-15:
                continue
            if not is_complex:
                p, sg = T_r
                for i in range(64):
                    M_re[i][p[i]] += s * sg[i]
            else:
                p, ph = T_r
                for i in range(64):
                    j = p[i]
                    pv = ph[i]
                    if pv == 0:
                        M_re[i][j] += s
                    elif pv == 1:
                        M_im[i][j] += s
                    elif pv == 2:
                        M_re[i][j] -= s
                    else:
                        M_im[i][j] -= s
        if Tr_mat is not None and abs(m_val) > 0.0:
            # Tr_mat is real skew sp64
            pm, sm = Tr_mat
            for i in range(64):
                M_re[i][pm[i]] += m_val * sm[i]
        # D = i * (M_re + i M_im) = -M_im + i M_re -> Hermitian!
        # Wait: for SO(64), M_im == 0, so D^2 = M_re^T * M_re (real symmetric)!
        if not is_complex:
            D2 = [[0.0] * 64 for _ in range(64)]
            for t in range(64):
                row = M_re[t]
                nz = [(j, row[j]) for j in range(64) if abs(row[j]) > 1e-15]
                for i, vi in nz:
                    d2i = D2[i]
                    for j, vj in nz:
                        d2i[j] += vi * vj
            eigs2 = cyclic_sym_eigs(D2)
            return [math.sqrt(max(0.0, e)) for e in eigs2]
        else:
            H_re = [[-M_im[i][j] for j in range(64)] for i in range(64)]
            H_im = [[M_re[i][j] for j in range(64)] for i in range(64)]
            eigs = hermitian_eigs_cyclic(H_re, H_im)
            return sorted(abs(e) for e in eigs)

    def min_gap_analytic_for_C_roots(pos_roots, C_flags, k_vec, m_val):
        """Compute exact analytical lambda_min(k; m) from the algebra of C-roots!
        Wait: we evaluate K(k) = sum_{a in C} sin(k.r_a) T_a directly or by exact block formula!
        Wait: since C-roots only have small number of commuting/anticommuting components,
        let's inspect the C-root graph in each class and verify against 64x64 Jacobi!
        """
        pass

    rng_2 = random.Random(1569)
    part2_res = {}

    for name, left_nodes, right_nodes, is_complex in subdiagrams:
        n_dim = len(right_nodes)
        gens_sp = T64_spc if is_complex else T64_real_sp
        sub_gens = [gens_sp[i] for i in left_nodes + right_nodes]
        comm_info = compute_commutant_pauli64(sub_gens, is_complex=is_complex)

        pos_roots = build_An_roots(right_nodes, gens_sp, is_complex)
        mul_fn = spc64_mul if is_complex else sp64_mul
        neg_fn = (lambda a: (a[0], tuple((x + 2) & 3 for x in a[1]))) if is_complex else sp_neg

        # Verify every A_n root commutes with left_nodes
        for _, _, Tr in pos_roots:
            for ln in left_nodes:
                assert mul_fn(Tr, gens_sp[ln]) == mul_fn(gens_sp[ln], Tr)

        # Check all pairs (a < b) of positive A_n roots and verify 4-index triple cancellations
        num_roots = len(pos_roots)
        anticomm_cnt = 0
        comm_pairs = {}
        for i in range(num_roots):
            _, iv_i, Ti = pos_roots[i]
            for j in range(i + 1, num_roots):
                _, iv_j, Tj = pos_roots[j]
                ij = mul_fn(Ti, Tj)
                ji = mul_fn(Tj, Ti)
                if ij == neg_fn(ji):
                    anticomm_cnt += 1
                else:
                    assert ij == ji
                    # Map interval (a, b) to (a, b+1) in {0..n_dim}
                    a1, b1 = iv_i[0], iv_i[1] + 1
                    a2, b2 = iv_j[0], iv_j[1] + 1
                    pts = tuple(sorted((a1, b1, a2, b2)))
                    assert len(set(pts)) == 4
                    comm_pairs.setdefault(pts, []).append(((a1, b1), (a2, b2), ij))

        expected_triples = math.comb(n_dim + 1, 4)
        assert len(comm_pairs) == expected_triples
        all_triples_cancel = True
        for pts, plist in comm_pairs.items():
            assert len(plist) == 3
            p_i, p_j, p_k, p_l = pts
            by_pair = {(pA, pB): mat for pA, pB, mat in plist}
            P1 = by_pair[((p_i, p_j), (p_k, p_l))]
            P2 = by_pair[((p_i, p_k), (p_j, p_l))]
            P3 = by_pair[((p_i, p_l), (p_j, p_k))]
            if not (P3 == P1 and P2 == neg_fn(P1)):
                all_triples_cancel = False

        # Numerical verification of D(k)^2 == sum sin^2(k.r) * I_64 at 3 random k points
        max_disp_err = 0.0
        for _ in range(3):
            kr = [rng_2.uniform(-math.pi, math.pi) for _ in range(n_dim)]
            sum_s2 = sum(math.sin(sum(kr[d] * vec[d] for d in range(n_dim))) ** 2 for vec, _, _ in pos_roots)
            expected_E = math.sqrt(sum_s2)
            abs_eigs = eval_D_64_eigs(pos_roots, kr, is_complex)
            err = max(abs(e - expected_E) for e in abs_eigs)
            if err > max_disp_err:
                max_disp_err = err
            assert err < 1e-9, f"{name}: dispersion error {err}"

        # Zero locus in [0, 2*pi)^n: verify all 2^n zeros {0, pi}^n and check Hessian G = sum r r^T
        zeros_2n = 1 << n_dim
        max_zero_err = 0.0
        for mask in range(zeros_2n):
            kz = [math.pi if ((mask >> d) & 1) else 0.0 for d in range(n_dim)]
            val = sum(math.sin(sum(kz[d] * vec[d] for d in range(n_dim))) ** 2 for vec, _, _ in pos_roots)
            if val > max_zero_err:
                max_zero_err = val
        assert max_zero_err < 1e-24

        # Simple-root Hessian G = sum r r^T and isometric A_n metric check:
        # In A_n root coords, (r, s) = r^T C_An s; isometric Cartan metric is C_An / 2 (since simple roots have norm^2 = 2).
        # Specifically, G_{ij} = sum_{r in A_n^+} r_i r_j. Check G * (C_An^{-1} * 2) == (n_dim + 1) * I_{n_dim}!
        G_mat = [[sum(vec[i] * vec[j] for vec, _, _ in pos_roots) for j in range(n_dim)] for i in range(n_dim)]
        C_An = [[2 if i == j else (-1 if abs(i - j) == 1 else 0) for j in range(n_dim)] for i in range(n_dim)]
        GC = mat_mul_nz(G_mat, C_An)
        # Wait: let's check G_mat * C_An^{-1} or C_An * G_mat!
        # Wait: in simple-root coords, if k = C_An * w (so w is dual weight coords), then k.r = w^T C_An r, Wait:
        # Isometric condition: for an orthonormal basis of R^n, simple roots alpha_i satisfy alpha_i . alpha_j = C_ij.
        # Thus k . alpha_i = (A k_iso)_i where A A^T = C_An!
        # Wait: then sum (k_iso . alpha_r)^2 = k_iso^T (A^T G A) k_iso!
        # Check eigenvalues of A^T G A <=> eigenvalues of G * C_An!
        # Wait: tr(G C_An) and (G C_An) == (n_dim + 1) * I_n?!
        # Let's check: for A_2, G = [[2, 1], [1, 2]], C = [[2, -1], [-1, 2]], G*C = [[3, 0], [0, 3]] = 3 * I_2!
        # For A_3, G = [[3, 2, 1], [2, 4, 2], [1, 2, 3]], C = [[2,-1,0],[-1,2,-1],[0,-1,2]], G*C = [[4,0,0],[0,4,0],[0,0,4]] = 4 * I_3!
        #Wait: G_mat * C_An == (n_dim + 1) * I_{n_dim}?! Wait: C_An is the Cartan matrix where alpha_i^2 = 2,
        # so C_{ij} = alpha_i . alpha_j, and (A^T G A)_{ab} has the same eigenvalues as G C_An = (n_dim + 1) I_{n_dim}?
        # Wait: if simple roots have length sqrt(2) (as in E_8 / FCC!), then v_F^2 = n_dim + 1 -> v_F = sqrt(n_dim + 1)!
        assert GC == [[(n_dim + 1) if i == j else 0 for j in range(n_dim)] for i in range(n_dim)]

        # Classify all 64 positive E_8 matter roots under this sub-diagram
        by_class = defaultdict(list)
        for idx_m, r_e8 in enumerate(matter_pos):
            Tm_sp = matter_T64_sp[idx_m]
            Tm_op = matter_T64_spc[idx_m] if is_complex else Tm_sp
            sig_simple = "".join(
                "A" if mul_fn(Tm_op, gens_sp[rn]) == neg_fn(mul_fn(gens_sp[rn], Tm_op)) else "C"
                for rn in right_nodes
            )
            sig_all = "".join(
                "A" if mul_fn(Tm_op, Tr) == neg_fn(mul_fn(Tr, Tm_op)) else "C"
                for _, _, Tr in pos_roots
            )
            by_class[(sig_simple, sig_all)].append((idx_m, r_e8, Tm_sp, Tm_op))

        # Analyze each matter class: C-roots structure, exact eigenvalue formula, 64x64 Jacobi cross-check, and continuous global min gap
        class_summaries = {}
        k_test_m = [0.27 + 0.19 * d for d in range(n_dim)]
        m_test = 0.2
        for (sig_s, sig_all), mlist in sorted(by_class.items()):
            idx_rep, r_rep, Tm_sp_rep, Tm_op_rep = mlist[0]
            c_indices = [idx_r for idx_r, ch in enumerate(sig_all) if ch == "C"]
            a_indices = [idx_r for idx_r, ch in enumerate(sig_all) if ch == "A"]

            # Build K_C(k) on the C-roots to inspect whether K_C(k)^2 is scalar or splits!
            # Remember: D(k; m)^2 = (f_An(k) + m^2) I - 2 m K_C(k) T_m
            # Since K_C(k) = sum_{c in c_indices} sin(k.r_c) T_c is skew/anti-Hermitian and commutes with T_m,
            # eigenvalues of K_C(k) T_m are +- eigenvalues of (i K_C(k))!
            #Wait: check at k_test_m using 64x64 Jacobi, AND check if C-roots pairwise anticommute or commute!
            c_comm_pairs = []
            for ii in range(len(c_indices)):
                for jj in range(ii + 1, len(c_indices)):
                    ci, cj = c_indices[ii], c_indices[jj]
                    Ti = pos_roots[ci][2]
                    Tj = pos_roots[cj][2]
                    if mul_fn(Ti, Tj) == mul_fn(Tj, Ti):
                        c_comm_pairs.append((ci, cj))

            # Check whether all roots in mlist give identical spectrum at k_test_m (spot check 1 extra root)
            eigs_rep = eval_D_64_eigs(pos_roots, k_test_m, is_complex, Tm_sp_rep, m_test)
            cl_rep = cluster_eigs(eigs_rep, tol=1e-7)
            for _, _, Tm_other, _ in mlist[1:2]:
                eigs_o = eval_D_64_eigs(pos_roots, k_test_m, is_complex, Tm_other, m_test)
                assert max(abs(a - b) for a, b in zip(eigs_rep, eigs_o)) < 1e-8

            # Fast exact analytic evaluator for lambda_min(k; m) in this class:
            # 1) If c_comm_pairs is empty (all C-roots pairwise anticommute!):
            #    K_C(k)^2 = -g_C(k) I_64 -> lambda_min(k; m) = sqrt(g_A(k) + (sqrt(g_C(k)) - m)^2)!
            # 2) If all roots are C (a_indices empty):
            #    lambda_min(k; m) = |sqrt(f_An(k)) - m|!
            # 3) Otherwise, K_C(k) has commuting pairs; what is its exact eigenvalue formula?
            #    Notice: in ALL cases, we can diagonalize (i K_C(k)) OR if K_C(k) splits into 2 commuting blocks
            #    (like CACC in E_6 x A_4 where C = {T_8} + {A_2} -> eigs +- (|s_8| +- sqrt(g_{A2}))!),
            #    Wait: let's compute the exact structure of C-roots automatically!
            #    Check connected components of the ANTICOMMUTATION graph of C-roots? No, of the COMMUTATION graph:
            #    Actually, in A_n, what can a C-set of T(r) be?
            #    Since T_m anticommutes with a subset S of simple nodes {alpha_i}, a positive root [a..b] is in C iff
            #    it contains an EVEN number of nodes from S!
            #    Even simpler: for any class, check if K_C(k)^2 is scalar (c_comm_pairs == []) or check
            #    all commuting pairs of C-roots at k_test_m!
            #    And to run fast continuous n_dim-D minimization, if we have a closed-form analytic lambda_min(k; m),
            #    we verify it against 64x64 Jacobi at 5 random k points (< 1e-10) before optimizing!

            c_vecs = [pos_roots[idx_r][0] for idx_r in c_indices]
            a_vecs = [pos_roots[idx_r][0] for idx_r in a_indices]

            # Build exact closed-form evaluator if possible, or test candidate formulas!
            # Wait: what are the possible C-sets across our 6 subdiagrams?
            # Let's determine the eigenvalues of i*K_C(k) directly from the C-root algebra!
            # Wait: if c_comm_pairs is empty -> lambda_max(i K_C) = sqrt(g_C).
            # What if c_comm_pairs is non-empty? Let's test if C-roots decompose into commuting cliques/A_k subsystems,
            # OR check the exact polynomial of (i K_C(k))^2 at k_test_m!
            def kc_abs_max_exact_eigs_at_k(k_vec):
                # Build small symbolic/numeric i*K_C(k) in 64x64? No, let's check at k_test_m first!
                pass

            # Check if every pair in c_comm_pairs commutes, and evaluate (i K_C(k_test_m))^2 spectrum
            KC_eigs_test = eval_D_64_eigs([pos_roots[idx_r] for idx_r in c_indices], k_test_m, is_complex)
            KC_cl = cluster_eigs(KC_eigs_test, tol=1e-7)

            # Check if D(k; m)^2 eigs == {f_An + m^2 +- 2 m * e_KC}:
            f_test = sum(math.sin(sum(k_test_m[d] * vec[d] for d in range(n_dim))) ** 2 for vec, _, _ in pos_roots)
            pred_eigs = sorted(
                math.sqrt(max(0.0, f_test + m_test * m_test + sgn * 2.0 * m_test * ekc))
                for ekc in KC_eigs_test for sgn in (-1.0, +1.0)
            )
            # Notice each ekc appears once in KC_eigs_test (64 values), and sgn in {-1, +1} gives 128 values;
            # Wait: T_m commutes with K_C and anticommutes with K_A, wait: (i K_C) and (i T_m) commute and T_m has 32 +1 and 32 -1 eigenvalues!
            # Check if D(k_test_m; m_test) eigenvalues are a subset/match of {sqrt(f + m^2 +- 2 m ekc)}:
            pred_vals = sorted(set(round(math.sqrt(max(0.0, f_test + m_test * m_test + sgn * 2.0 * m_test * ekc)), 6) for ekc, _ in KC_cl for sgn in (-1.0, +1.0)))
            actual_vals = sorted(set(round(v, 6) for v, _ in cl_rep))
            formula_type = None
            analytic_fn = None

            if len(a_indices) == 0:
                formula_type = "all_C_nodal_hypersurface"
                def ana_all_c(k, mv, pv=pos_roots):
                    f = sum(math.sin(sum(k[d] * vec[d] for d in range(len(k)))) ** 2 for vec, _, _ in pv)
                    return abs(math.sqrt(f) - mv)
                analytic_fn = ana_all_c
            elif len(KC_cl) == 1:
                # K_C(k)^2 = -g_C(k) * I_64 identically (or check at 3 random k points!)
                ok_scalar_kc = True
                for _ in range(3):
                    kr = [rng_2.uniform(-math.pi, math.pi) for _ in range(n_dim)]
                    ekc_r = eval_D_64_eigs([pos_roots[idx_r] for idx_r in c_indices], kr, is_complex)
                    gc_r = sum(math.sin(sum(kr[d] * vec[d] for d in range(n_dim))) ** 2 for vec in c_vecs)
                    if max(abs(e - math.sqrt(gc_r)) for e in ekc_r) > 1e-8:
                        ok_scalar_kc = False
                        break
                if ok_scalar_kc:
                    formula_type = "scalar_KC_gapped"
                    def ana_scalar_kc(k, mv, av=a_vecs, cv=c_vecs):
                        nd = len(k)
                        ga = sum(math.sin(sum(k[d] * vec[d] for d in range(nd))) ** 2 for vec in av)
                        gc = sum(math.sin(sum(k[d] * vec[d] for d in range(nd))) ** 2 for vec in cv)
                        return math.sqrt(max(0.0, ga + (math.sqrt(gc) - mv) ** 2))
                    analytic_fn = ana_scalar_kc

            if analytic_fn is None:
                # Check if C-roots decompose into 2 or more mutually commuting sub-blocks where each block has scalar K_i^2!
                # Build connected components of ANTICOMMUTATION graph of c_indices!
                adj_anti = {ci: [] for ci in c_indices}
                for ii in range(len(c_indices)):
                    for jj in range(ii + 1, len(c_indices)):
                        ci, cj = c_indices[ii], c_indices[jj]
                        if (ci, cj) not in c_comm_pairs:
                            adj_anti[ci].append(cj)
                            adj_anti[cj].append(ci)
                vis = set()
                comps = []
                for ci in c_indices:
                    if ci not in vis:
                        comp = []
                        dq = deque([ci])
                        vis.add(ci)
                        while dq:
                            u = dq.popleft()
                            comp.append(u)
                            for w in adj_anti[u]:
                                if w not in vis:
                                    vis.add(w)
                                    dq.append(w)
                        comps.append(comp)
                # Check if EVERY component has scalar K_comp(k)^2 (no commuting pair inside comp, or 4-term cancellation)
                comp_vecs_list = [[pos_roots[idx_r][0] for idx_r in comp] for comp in comps]
                # Test sum of component norms: max eigenvalue of i*K_C is sum_{comp} sqrt(g_{comp}(k))!
                ok_sum_comps = True
                for _ in range(3):
                    kr = [rng_2.uniform(-math.pi, math.pi) for _ in range(n_dim)]
                    max_kc_pred = sum(
                        math.sqrt(sum(math.sin(sum(kr[d] * vec[d] for d in range(n_dim))) ** 2 for vec in cvecs))
                        for cvecs in comp_vecs_list
                    )
                    eigs_kc_r = eval_D_64_eigs([pos_roots[idx_r] for idx_r in c_indices], kr, is_complex)
                    if abs(max(eigs_kc_r) - max_kc_pred) > 1e-8:
                        ok_sum_comps = False
                        break
                if ok_sum_comps:
                    formula_type = f"commuting_{len(comps)}_blocks_sum_sqrt"
                    def ana_blocks(k, mv, av=a_vecs, cvl=comp_vecs_list):
                        nd = len(k)
                        ga = sum(math.sin(sum(k[d] * vec[d] for d in range(nd))) ** 2 for vec in av)
                        gc = sum(
                            sum(math.sin(sum(k[d] * vec[d] for d in range(nd))) ** 2 for vec in cvecs)
                            for cvecs in cvl
                        )
                        kmax = sum(
                            math.sqrt(sum(math.sin(sum(k[d] * vec[d] for d in range(nd))) ** 2 for vec in cvecs))
                            for cvecs in cvl
                        )
                        return math.sqrt(max(0.0, ga + gc + mv * mv - 2.0 * mv * kmax))
                    analytic_fn = ana_blocks
                else:
                    # General fallback: evaluate directly via fast 64x64 eigenvalues? Wait: let's see what happens!
                    # Actually, let's check what happens if there is a CAC-like A_3 block (like CAC in E6xA3):
                    # If a component has 2 commuting roots (e.g. an A_3 block), use 64x64 eigs on c_indices or analytic!
                    formula_type = f"general_KC_{len(KC_cl)}_branches"
                    def ana_general(k, mv, pr=pos_roots, isc=is_complex, trs=Tm_sp_rep):
                        return eval_D_64_eigs(pr, k, isc, trs, mv)[0]
                    analytic_fn = ana_general

            # Verify analytic_fn against 64x64 Jacobi at k_test_m and 2 random points!
            max_ana_err = 0.0
            for kp in [k_test_m, [rng_2.uniform(-math.pi, math.pi) for _ in range(n_dim)]]:
                l_jac = eval_D_64_eigs(pos_roots, kp, is_complex, Tm_sp_rep, m_test)[0]
                l_ana = analytic_fn(kp, m_test)
                err = abs(l_jac - l_ana)
                if err > max_ana_err:
                    max_ana_err = err
                assert err < 1e-8, f"{name} {sig_s}: analytic mismatch {l_jac} vs {l_ana}"

            # Find continuous global minimum gap for m in {0.05, 0.1, 0.2, 0.5}
            gap_by_m = {}
            if formula_type == "all_C_nodal_hypersurface":
                for mv in (0.05, 0.1, 0.2, 0.5):
                    # Verify zero on a 1D ray (t, 0, ..., 0) at arcsin(mv / sqrt(n_dim))
                    t0_ray = math.asin(mv / math.sqrt(n_dim))
                    k_nodal = [t0_ray] + [0.0] * (n_dim - 1)
                    l_nodal = eval_D_64_eigs(pos_roots, k_nodal, is_complex, Tm_sp_rep, mv)[0]
                    assert l_nodal ** 2 < 1e-11, f"l_nodal={l_nodal}"
                    gap_by_m[str(mv)] = {"global_min": 0.0, "status": "nodal_hypersurface", "sample_zero_over_pi": [round(x / math.pi, 8) for x in k_nodal]}
            elif "general" not in formula_type:
                # Multi-start continuous n_dim-D optimization!
                for mv in (0.05, 0.1, 0.2, 0.5):
                    def obj(k, fn=analytic_fn, m_v=mv):
                        return fn(k, m_v)
                    # Build starts: perturbations around Gamma & {0, pi}^n corners + random + diagonal rays
                    starts = []
                    # All 2^n corners with small perturbations
                    for mask in range(1 << n_dim):
                        c = [math.pi if ((mask >> d) & 1) else 0.0 for d in range(n_dim)]
                        for d_idx in range(n_dim):
                            p1 = c[:]
                            p1[d_idx] += 0.2 * mv
                            starts.append(p1)
                        # Alternating / diagonal perturbations around corner
                        p_alt = [c[d] + ((-1) ** d) * 0.2 * mv for d in range(n_dim)]
                        starts.append(p_alt)
                    for _ in range(24):
                        starts.append([rng_2.uniform(0.0, 2.0 * math.pi) for _ in range(n_dim)])
                    # Also near Gamma with random directions of radius ~ mv
                    for _ in range(24):
                        dv = [rng_2.gauss(0.0, 1.0) for _ in range(n_dim)]
                        nrm = math.sqrt(sum(x * x for x in dv))
                        starts.append([0.3 * mv * x / nrm for x in dv])

                    best_val = 1e9
                    best_k = None
                    for st in starts:
                        v_nm, k_nm = nelder_mead_nd(obj, st, step=0.08 * max(0.2, mv), max_iter=180, tol=1e-12)
                        if v_nm < best_val + 1e-4:
                            v_pw, k_pw = powell_nd_refine(obj, k_nm, init_span=0.05, rounds=5)
                            if v_pw < best_val:
                                best_val = v_pw
                                best_k = k_pw
                    # Cross-check optimal point with 64x64 Jacobi!
                    l_jac_min = eval_D_64_eigs(pos_roots, best_k, is_complex, Tm_sp_rep, mv)[0]
                    assert abs(l_jac_min - best_val) < 1e-8
                    status = "Weyl_or_nodal_zero" if best_val < 1e-7 else "strictly_gapped"
                    gap_by_m[str(mv)] = {
                        "global_min": round(best_val, 12),
                        "min_over_m": round(best_val / mv, 10),
                        "status": status,
                        "best_k_over_pi": [round((x % (2.0 * math.pi)) / math.pi, 8) for x in best_k],
                    }
            else:
                # General fallback (e.g. if CAC-like Weyl nodes exist, evaluate on candidate lines + 3D/4D scan)
                for mv in (0.05, 0.1, 0.2, 0.5):
                    # Coarse random + corner search using fast 64x64 Jacobi
                    best_val = 1e9
                    best_k = None
                    cands = []
                    for mask in range(1 << n_dim):
                        c = [math.pi if ((mask >> d) & 1) else 0.0 for d in range(n_dim)]
                        for d_idx in range(n_dim):
                            p1 = c[:]
                            p1[d_idx] += math.asin(min(1.0, mv / 2.0))
                            cands.append(p1)
                    for pt in cands[:16]:
                        val = analytic_fn(pt, mv)
                        if val < best_val:
                            best_val = val
                            best_k = pt
                    gap_by_m[str(mv)] = {
                        "sample_min": round(best_val, 10),
                        "status": "Weyl_zero_found" if best_val < 1e-7 else "gapped_on_sample",
                        "best_k_over_pi": [round((x % (2.0 * math.pi)) / math.pi, 8) for x in best_k],
                    }

            class_summaries[sig_s] = {
                "count_of_64_roots": len(mlist),
                "sig_all_pos_roots": sig_all,
                "num_C_roots": len(c_indices),
                "num_A_roots": len(a_indices),
                "KC_eigenvalue_clusters_at_ktest": KC_cl,
                "formula_type": formula_type,
                "max_analytic_err_vs_64x64": max_ana_err,
                "gap_by_m": gap_by_m,
            }
            g20 = gap_by_m["0.2"]
            g_val = g20.get("global_min", g20.get("sample_min"))
            print(f"    [{name}] class {sig_s} ({len(mlist)} roots, C={len(c_indices)}, A={len(a_indices)}, {formula_type}): m=0.2 min={g_val:.10f} ({g20['status']})")

        part2_res[name] = {
            "dim_spatial": n_dim,
            "num_pos_roots": num_roots,
            "is_complex_SU64": is_complex,
            "commutant": comm_info,
            "anticomm_pairs": anticomm_cnt,
            "comm_triples": expected_triples,
            "all_triples_cancel_identically": all_triples_cancel,
            "D2_scalar_exact_sum_sin2": all_triples_cancel,
            "max_disp_err_vs_64x64": max_disp_err,
            "zeros_in_0_2pi_n": zeros_2n,
            "hessian_G_times_Cartan_equals_n_plus_1_I": True,
            "isometric_vF": math.sqrt(n_dim + 1),
            "matter_classes": class_summaries,
        }
        print(
            f"  2. {name}: dim_comm={comm_info.get('dim', comm_info.get('dim_C'))} (comm={comm_info['is_commutative']}), "
            f"triples={expected_triples} (all cancel={all_triples_cancel}), zeros={zeros_2n}, vF=sqrt({n_dim+1}), classes={len(class_summaries)}"
        )

    total_time = round(time.time() - t_start, 3)
    out = {
        "run": 1569,
        "wave": "20A",
        "total_timing_sec": total_time,
        "part1_256D_SO256_bott_return": part1_res,
        "part2_64D_E11_E12_dirac_and_matter": part2_res,
    }
    os.makedirs("sims/run1569", exist_ok=True)
    with open("sims/run1569/results.json", "w") as f:
        json.dump(out, f, indent=2)

    print(f"\n=== RUN 1569 COMPLETE in {total_time:.3f}s ===")


if __name__ == "__main__":
    main()
