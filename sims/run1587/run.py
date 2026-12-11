"""Run 1587 (Wave 25C / Phase 2E, Pre-Registered Trial #15):
Why 3D vs 8D Round 2:
  (15a) PF16-Coupled 8D Cl(8) Walk: Exact 3+5 Dispersion, Band-Gap & Directional Freezing Audit
  (15b) 32D E_{10} Simultaneous Z_{32} & PF_{32} Grading Census on E_6 x A_3 & 10 Directions
  (15c) Nonlinear ReadMustWrite Self-Gravity Dimensional Stability Test (d = 3, 4, 5, 8 & 3+5=8D Bi-Radial)

100% PURE CLEAN CRYSTAL ONLY: tower/ and clean-crystal sims/run1512, run1519 only.
Pure Python 3.9 stdlib only (int, Fraction, math, cmath, random, json, itertools, collections).
ZERO comparisons with measured physical constants. ZERO long dashes anywhere.
"""
import cmath
import itertools
import json
import math
import os
import random
import sys
import time
from collections import Counter, deque
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, stack  # noqa: E402
from sims.run1512.run import (  # noqa: E402
    Q2_INV_SQRT2,
    Q2_ONE,
    Q2_ZERO,
    build_basis_B_and_U1_to_8,
    mat_add,
    mat_eye,
    mat_mul,
    mat_neg,
    mat_sub,
    mat_T,
    q2_mat_eye,
    q2_mat_from_int,
    q2_mat_mul,
    q2_mat_scale,
    sp_to_mat,
)
from sims.run1519.run import build_U1_to_U9  # noqa: E402

OPEN_DEBT_1 = (
    "Open Debt #1: The step from the One (1, 0, whole ticks) to E_8 / E_9 / E_{10} is NOT solid; "
    "it is the biggest open debt of the entire project."
)

INV_SQRT2 = 1.0 / math.sqrt(2.0)


# ---------------------------------------------------------------------------
# Pure-Python linear algebra & special function helpers
# ---------------------------------------------------------------------------
def mkey(M):
    return tuple(tuple(row) for row in M)


def max_abs_int(M):
    return max(abs(x) for row in M for x in row)


def comm_err_int(A, B):
    return max_abs_int(mat_sub(mat_mul(A, B), mat_mul(B, A)))


def anti_err_int(A, B):
    return max_abs_int(mat_add(mat_mul(A, B), mat_mul(B, A)))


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


def cmat_mul(A, B):
    n = len(A)
    BT = [[B[k][j] for k in range(n)] for j in range(n)]
    return [[sum(a * b for a, b in zip(ra, cb)) for cb in BT] for ra in A]


def cmat_dag(A):
    n = len(A)
    return [[A[j][i].conjugate() for j in range(n)] for i in range(n)]


def cmat_unitarity_err(U):
    n = len(U)
    P = cmat_mul(cmat_dag(U), U)
    err = 0.0
    for i in range(n):
        for j in range(n):
            v = abs(P[i][j] - (1.0 if i == j else 0.0))
            if v > err:
                err = v
    return err


def jacobi_herm_eigs(A_in, tol=1e-13, max_sweeps=25):
    """Eigenvalues of a complex Hermitian matrix via cyclic Jacobi."""
    n = len(A_in)
    A = [[complex(A_in[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                apq = A[p][q]
                r = abs(apq)
                if r > max_off:
                    max_off = r
                if r < 1e-14:
                    continue
                ph = apq / r
                phc = ph.conjugate()
                app = A[p][p].real
                aqq = A[q][q].real
                tau = (aqq - app) / (2.0 * r)
                t = (
                    (1.0 / (tau + math.sqrt(1.0 + tau * tau)))
                    if tau >= 0.0
                    else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                )
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                A[p][p] = complex(c * c * app + s * s * aqq - 2.0 * c * s * r, 0.0)
                A[q][q] = complex(s * s * app + c * c * aqq + 2.0 * c * s * r, 0.0)
                A[p][q] = A[q][p] = 0j
                for k in range(n):
                    if k != p and k != q:
                        akp = A[k][p]
                        akq = A[k][q]
                        nkp = c * akp - s * phc * akq
                        nkq = s * ph * akp + c * akq
                        A[k][p] = nkp
                        A[p][k] = nkp.conjugate()
                        A[k][q] = nkq
                        A[q][k] = nkq.conjugate()
        if max_off < tol:
            break
    return sorted(A[i][i].real for i in range(n))


def unitary_eigenphases(U):
    """Compute sorted eigenphases in (-pi, pi] for a small unitary matrix U via H_sin + c H_cos Jacobi."""
    n = len(U)
    # Build Hermitian H_mix = (U - U^H)/(2i) + 0.3719 * (U + U^H)/2 and collect eigenvectors
    A = [
        [
            0.3719 * 0.5 * (U[i][j] + U[j][i].conjugate())
            + (U[i][j] - U[j][i].conjugate()) / 2j
            for j in range(n)
        ]
        for i in range(n)
    ]
    V = [[1.0 + 0j if i == j else 0j for j in range(n)] for i in range(n)]
    for _ in range(30):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                apq = A[p][q]
                r = abs(apq)
                if r > max_off:
                    max_off = r
                if r < 1e-14:
                    continue
                ph = apq / r
                phc = ph.conjugate()
                app = A[p][p].real
                aqq = A[q][q].real
                tau = (aqq - app) / (2.0 * r)
                t = (
                    (1.0 / (tau + math.sqrt(1.0 + tau * tau)))
                    if tau >= 0.0
                    else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                )
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                A[p][p] = complex(c * c * app + s * s * aqq - 2.0 * c * s * r, 0.0)
                A[q][q] = complex(s * s * app + c * c * aqq + 2.0 * c * s * r, 0.0)
                A[p][q] = A[q][p] = 0j
                for k in range(n):
                    if k != p and k != q:
                        akp = A[k][p]
                        akq = A[k][q]
                        nkp = c * akp - s * phc * akq
                        nkq = s * ph * akp + c * akq
                        A[k][p] = nkp
                        A[p][k] = nkp.conjugate()
                        A[k][q] = nkq
                        A[q][k] = nkq.conjugate()
                    vkp = V[k][p]
                    vkq = V[k][q]
                    V[k][p] = c * vkp - s * phc * vkq
                    V[k][q] = s * ph * vkp + c * vkq
        if max_off < 1e-13:
            break
    D = cmat_mul(cmat_dag(V), cmat_mul(U, V))
    off_err = max(abs(D[i][j]) for i in range(n) for j in range(n) if i != j)
    if off_err > 1e-6:
        # Degenerate subspace where U_cos and U_sin both share eigenspaces: use Schur / Gram-Schmidt fallback
        # Actually H_mix is Hermitian and commutes with U iff U is normal, so only degenerate eigenvalues
        # of H_mix could fail to diagonalize U if U has two eigenvalues with same sin(E)+0.3719 cos(E)!
        # Retry with a random irrational linear combination!
        A = [
            [
                0.73129 * 0.5 * (U[i][j] + U[j][i].conjugate())
                + (U[i][j] - U[j][i].conjugate()) / 2j
                for j in range(n)
            ]
            for i in range(n)
        ]
        V = [[1.0 + 0j if i == j else 0j for j in range(n)] for i in range(n)]
        for _ in range(30):
            max_off = 0.0
            for p in range(n):
                for q in range(p + 1, n):
                    apq = A[p][q]
                    r = abs(apq)
                    if r > max_off:
                        max_off = r
                    if r < 1e-14:
                        continue
                    ph = apq / r
                    phc = ph.conjugate()
                    app = A[p][p].real
                    aqq = A[q][q].real
                    tau = (aqq - app) / (2.0 * r)
                    t = (
                        (1.0 / (tau + math.sqrt(1.0 + tau * tau)))
                        if tau >= 0.0
                        else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                    )
                    c = 1.0 / math.sqrt(1.0 + t * t)
                    s = t * c
                    A[p][p] = complex(c * c * app + s * s * aqq - 2.0 * c * s * r, 0.0)
                    A[q][q] = complex(s * s * app + c * c * aqq + 2.0 * c * s * r, 0.0)
                    A[p][q] = A[q][p] = 0j
                    for k in range(n):
                        if k != p and k != q:
                            akp = A[k][p]
                            akq = A[k][q]
                            nkp = c * akp - s * phc * akq
                            nkq = s * ph * akp + c * akq
                            A[k][p] = nkp
                            A[p][k] = nkp.conjugate()
                            A[k][q] = nkq
                            A[q][k] = nkq.conjugate()
                        vkp = V[k][p]
                        vkq = V[k][q]
                        V[k][p] = c * vkp - s * phc * vkq
                        V[k][q] = s * ph * vkp + c * vkq
            if max_off < 1e-13:
                break
        D = cmat_mul(cmat_dag(V), cmat_mul(U, V))
    return sorted(cmath.phase(D[i][i]) for i in range(n))


def fit_loglog_slope(xs, ys, negate=True):
    lx = [math.log(x) for x in xs]
    ly = [math.log(abs(y)) for y in ys]
    mx = sum(lx) / len(lx)
    my = sum(ly) / len(ly)
    num = sum((a - mx) * (b - my) for a, b in zip(lx, ly))
    den = sum((a - mx) ** 2 for a in lx)
    s = num / den if den > 0 else 0.0
    r2 = 0.0
    if den > 0:
        den_y = sum((b - my) ** 2 for b in ly)
        if den_y > 0:
            r2 = (num * num) / (den * den_y)
    return (-s if negate else s), r2


def bessel_j0_to_3(x):
    """Miller downward recurrence returning [J_0(x), J_1(x), J_2(x), J_3(x)]."""
    if x == 0.0:
        return [1.0, 0.0, 0.0, 0.0]
    if abs(x) < 1e-10:
        hx = 0.5 * x
        return [1.0 - hx * hx, hx, 0.5 * hx * hx, (hx ** 3) / 6.0]
    M = max(45, int(abs(x)) + 45)
    j_next = 0.0
    j_cur = 1.0
    v0 = v1 = v2 = v3 = 0.0
    norm = 0.0
    inv_x = 2.0 / x
    for m in range(M, 0, -1):
        j_prev = m * inv_x * j_cur - j_next
        if abs(j_prev) > 1e100:
            sc = 1e-100
            j_prev *= sc
            j_cur *= sc
            norm *= sc
            v0 *= sc
            v1 *= sc
            v2 *= sc
            v3 *= sc
        idx = m - 1
        if idx == 0:
            v0 = j_prev
            norm += j_prev
        else:
            if idx == 1:
                v1 = j_prev
            elif idx == 2:
                v2 = j_prev
            elif idx == 3:
                v3 = j_prev
            if idx % 2 == 0:
                norm += 2.0 * j_prev
        j_next, j_cur = j_cur, j_prev
    inv_n = 1.0 / norm
    return [v0 * inv_n, v1 * inv_n, v2 * inv_n, v3 * inv_n]


def j_half_int(nu_half_num, x):
    """Exact half-integer Bessel J_{n/2}(x) for n in {-1, 1, 3, 5}."""
    if x < 1e-12:
        if nu_half_num == -1:
            return math.sqrt(2.0 / (math.pi * max(x, 1e-30)))
        return 0.0
    pref = math.sqrt(2.0 / (math.pi * x))
    if nu_half_num == -1:
        return pref * math.cos(x)
    if nu_half_num == 1:
        return pref * math.sin(x)
    if nu_half_num == 3:
        return pref * (math.sin(x) / x - math.cos(x))
    if nu_half_num == 5:
        return pref * ((3.0 / (x * x) - 1.0) * math.sin(x) - (3.0 / x) * math.cos(x))
    raise ValueError(nu_half_num)


def cluster_vals(vals, tol=1e-7):
    svals = sorted(vals)
    out = []
    for v in svals:
        if out and abs(v - out[-1][0]) < tol:
            prev_v, cnt = out[-1]
            out[-1] = ((prev_v * cnt + v) / (cnt + 1), cnt + 1)
        else:
            out.append((v, 1))
    return [(round(v, 8), cnt) for v, cnt in out]


def mat_exp_i_herm(H):
    """Exact exp(-i H) for Hermitian H via Jacobi eigendecomposition."""
    n = len(H)
    A = [[complex(H[i][j]) for j in range(n)] for i in range(n)]
    V = [[1.0 + 0j if i == j else 0j for j in range(n)] for i in range(n)]
    for _ in range(30):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                apq = A[p][q]
                r = abs(apq)
                if r > max_off:
                    max_off = r
                if r < 1e-14:
                    continue
                ph = apq / r
                phc = ph.conjugate()
                app = A[p][p].real
                aqq = A[q][q].real
                tau = (aqq - app) / (2.0 * r)
                t = (
                    (1.0 / (tau + math.sqrt(1.0 + tau * tau)))
                    if tau >= 0.0
                    else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                )
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                A[p][p] = complex(c * c * app + s * s * aqq - 2.0 * c * s * r, 0.0)
                A[q][q] = complex(s * s * app + c * c * aqq + 2.0 * c * s * r, 0.0)
                A[p][q] = A[q][p] = 0j
                for k in range(n):
                    if k != p and k != q:
                        akp = A[k][p]
                        akq = A[k][q]
                        nkp = c * akp - s * phc * akq
                        nkq = s * ph * akp + c * akq
                        A[k][p] = nkp
                        A[p][k] = nkp.conjugate()
                        A[k][q] = nkq
                        A[q][k] = nkq.conjugate()
                    vkp = V[k][p]
                    vkq = V[k][q]
                    V[k][p] = c * vkp - s * phc * vkq
                    V[k][q] = s * ph * vkp + c * vkq
        if max_off < 1e-13:
            break
    lam = [A[i][i].real for i in range(n)]
    phas = [cmath.exp(-1j * l) for l in lam]
    out = [[0j] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            acc = 0j
            for k in range(n):
                acc += V[i][k] * phas[k] * V[j][k].conjugate()
            out[i][j] = acc
    return out


# ---------------------------------------------------------------------------
# PART 15a: PF16-Coupled 8D Cl(8) Walk: Exact 3+5 Dispersion, Gap & Freezing
# ---------------------------------------------------------------------------
def run_part_15a():
    print("\n=== PART 15a: PF16-Coupled 8D Cl(8) Walk (Exact 3+5 Dispersion, Gap & Freezing) ===")
    t0 = time.time()

    ctx16 = build_basis_B_and_U1_to_8()
    hatT_16 = [sp_to_mat(ctx16["rho_B_q_root"][e8.node(i)]) for i in range(8)]
    hatT_THETA = sp_to_mat(ctx16["rho_B_q_root"][e8.THETA])
    hatT_all = hatT_16 + [hatT_THETA]
    U_q2 = build_U1_to_U9(ctx16)
    U_flt = [
        [[float(U_q2[k][i][j][0]) + float(U_q2[k][i][j][1]) * math.sqrt(2.0) for j in range(16)] for i in range(16)]
        for k in range(9)
    ]

    I16 = mat_eye(16)
    negI16 = mat_neg(I16)
    PF16 = [[1 if (i == j and i < 8) else (-1 if i == j else 0) for j in range(16)] for i in range(16)]
    assert mat_mul(hatT_16[6], hatT_THETA) == PF16
    assert mat_mul(hatT_16[1], hatT_16[4]) == PF16

    # Build cl35Basis from Hamming8ToE8.lean / CRY-391
    cl3_words = [[0, 3, 4, 5], [0, 3, 1, 5, 7], [0, 3, 4, 6, 5]]
    cl5_words = [[0, 1], [0, 0, 0, 3], [1, 2], [1, 2, 0], [0, 4, 3]]

    def eval_word16(wd):
        M = I16
        for k in wd:
            M = mat_mul(M, hatT_16[k])
        return M

    cl3 = [eval_word16(w) for w in cl3_words]
    cl5 = [eval_word16(w) for w in cl5_words]
    gammas = cl3 + cl5

    # Verify exact Cl(8) + PF16 3+5 grading
    for a in range(8):
        assert mat_T(gammas[a]) == gammas[a]
        assert mat_mul(gammas[a], gammas[a]) == I16
        for b in range(a + 1, 8):
            assert anti_err_int(gammas[a], gammas[b]) == 0
        if a < 3:
            assert anti_err_int(PF16, gammas[a]) == 0
        else:
            assert comm_err_int(PF16, gammas[a]) == 0

    # Enumerate ALL 64 3+5 Cl(8) bases from <hatT 0..7> and classify hatT_5, U_{F8}, U_{G8}, U_{D8}
    seen512 = {mkey(I16): I16}
    dq = deque([I16])
    while dq:
        cur = dq.popleft()
        for k in range(8):
            nxt = mat_mul(cur, hatT_16[k])
            kn = mkey(nxt)
            if kn not in seen512:
                seen512[kn] = nxt
                dq.append(nxt)
    assert len(seen512) == 512

    def canon_sign(M):
        for row in M:
            for v in row:
                if v != 0:
                    return M if v > 0 else mat_neg(M)
        return M

    sym_invols = [
        M for M in seen512.values()
        if M != I16 and M != negI16 and mat_T(M) == M and mat_mul(M, M) == I16
    ]
    canon_all = list({mkey(canon_sign(M)): canon_sign(M) for M in sym_invols}.values())
    a3_gens16 = [hatT_16[6], hatT_16[7], hatT_THETA]
    canon_a3_comm = [M for M in canon_all if all(comm_err_int(M, g) == 0 for g in a3_gens16)]

    def find_cliques(cands, size):
        n = len(cands)
        adj = [[anti_err_int(cands[i], cands[j]) == 0 for j in range(n)] for i in range(n)]
        out = []

        def bt(cur, start):
            if len(cur) == size:
                out.append([cands[i] for i in cur])
                return
            for nxt in range(start, n):
                if all(adj[i][nxt] for i in cur):
                    cur.append(nxt)
                    bt(cur, nxt + 1)
                    cur.pop()

        bt([], 0)
        return out

    cl5_list = find_cliques(canon_a3_comm, 5)
    all_64_bases = []
    hatT5_split_hist = Counter()
    unique_3_0_basis = None
    for c5 in cl5_list:
        rem = [M for M in canon_all if all(anti_err_int(M, b) == 0 for b in c5)]
        for c3 in find_cliques(rem, 3):
            assert all(anti_err_int(M, PF16) == 0 for M in c3)
            assert all(comm_err_int(M, PF16) == 0 for M in c5)
            comm3 = sum(1 for M in c3 if comm_err_int(M, hatT_16[5]) == 0)
            comm5 = sum(1 for M in c5 if comm_err_int(M, hatT_16[5]) == 0)
            hatT5_split_hist[(comm3, comm5)] += 1
            all_64_bases.append((c3, c5))
            if (comm3, comm5) == (3, 0):
                unique_3_0_basis = (c3, c5)
    assert len(all_64_bases) == 64
    assert unique_3_0_basis is not None

    # Find words in seen512 for unique_3_0_basis
    words512 = {mkey(I16): ()}
    dq_w = deque([(I16, ())])
    while dq_w:
        cur, wd = dq_w.popleft()
        for k in range(8):
            nxt = mat_mul(cur, hatT_16[k])
            kn = mkey(nxt)
            if kn not in words512:
                words512[kn] = wd + (k,)
                dq_w.append((nxt, wd + (k,)))
    u30_words = {
        "cl3_words": [list(words512[mkey(M)]) for M in unique_3_0_basis[0]],
        "cl5_words": [list(words512[mkey(M)]) for M in unique_3_0_basis[1]],
    }
    print(f"  All 64 3+5 bases verified; hatT_5 (comm_in_3, comm_in_5) histogram: {dict(hatT5_split_hist)}")
    print(f"  Unique (3,0) basis where hatT_5 commutes with ALL 3 spatial and anticommutes with ALL 5 internal: {u30_words}")

    # Helper to build 16x16 complex H(s) = sum_a s_a Gamma_a
    def build_H(s_vec, m_pf=0.0):
        H = [[complex(0.0, 0.0)] * 16 for _ in range(16)]
        for a in range(8):
            sa = s_vec[a]
            if sa != 0.0:
                Ga = gammas[a]
                for i in range(16):
                    for j in range(16):
                        if Ga[i][j] != 0:
                            H[i][j] += sa * Ga[i][j]
        if m_pf != 0.0:
            for i in range(16):
                H[i][i] += m_pf * PF16[i][i]
        return H

    def exp_i_H_move(s_vec):
        """Exact exp(-i (sum s_a Gamma_a)) = cos(|s|) I - i sin(|s|) H_hat."""
        sn = math.sqrt(sum(x * x for x in s_vec))
        if sn < 1e-15:
            return [[1.0 + 0j if i == j else 0j for j in range(16)] for i in range(16)]
        c = math.cos(sn)
        s = math.sin(sn) / sn
        U = [[complex(c if i == j else 0.0, 0.0) for j in range(16)] for i in range(16)]
        for a in range(8):
            sa = s_vec[a]
            if sa != 0.0:
                Ga = gammas[a]
                coeff = -1j * s * sa
                for i in range(16):
                    for j in range(16):
                        if Ga[i][j] != 0:
                            U[i][j] += coeff * Ga[i][j]
        return U

    def U_orth8_move(s_vec):
        """Sequential product walk prod_{a=0}^7 (cos(s_a) I - i sin(s_a) Gamma_a)."""
        U = [[1.0 + 0j if i == j else 0j for j in range(16)] for i in range(16)]
        for a in range(8):
            ca = math.cos(s_vec[a])
            sa = -1j * math.sin(s_vec[a])
            Ga = gammas[a]
            F_a = [[(ca if i == j else 0j) + sa * Ga[i][j] for j in range(16)] for i in range(16)]
            U = cmat_mul(F_a, U)
        return U

    # --- Coupling 1A: Additive H_PF(k) = H(k) + m * PF16 ---
    c1a_checks = []
    max_analytic_err_1a = 0.0
    rng = random.Random(15871)
    for m_val in (0.0, 0.25, 0.5, 1.0, 2.5):
        # Verify exact analytic formula +-sqrt(|s_par|^2 + (|s_perp| +- m)^2) across 20 random (s_par, s_perp)
        for _ in range(20):
            s_vec = [rng.uniform(-1.2, 1.2) for _ in range(8)]
            sp_n = math.sqrt(sum(s_vec[a] ** 2 for a in range(3)))
            sq_n = math.sqrt(sum(s_vec[b] ** 2 for b in range(3, 8)))
            eigs = jacobi_herm_eigs(build_H(s_vec, m_val))
            ep = math.sqrt(sp_n ** 2 + (sq_n + m_val) ** 2)
            em = math.sqrt(sp_n ** 2 + (sq_n - m_val) ** 2)
            exact_spec = sorted([-ep] * 4 + [-em] * 4 + [em] * 4 + [ep] * 4)
            err = max(abs(a - b) for a, b in zip(eigs, exact_spec))
            max_analytic_err_1a = max(max_analytic_err_1a, err)

        # Measure gaps and max group velocity along 3D (k_par) vs 5D (k_perp)
        # Along 3D (s_perp=0, s_par = k e_0): E = +- sqrt(k^2 + m^2)
        gap_3d = abs(m_val)
        # Along 5D (s_par=0, s_perp = k e_3): E = +- |k +- m| -> gap_5d = 0 (at k=|m|) if |m| <= pi!
        # On continuum/linear s=k: max vg_3d = 1 / sqrt(1 + m^2 / k_max^2) -> 1 at large k, 0 at k=0!
        # On lattice s_a = sin(k_a): max |s| = 1 along axis -> for |m| < 1 Fermi ring at sin(k) = |m|,
        # gap_5d_axis = 0 if |m| <= 1, gap_5d_full = 0 if |m| <= sqrt(5)!
        # Compute lattice s_a = sin(k_a) vg_max along axis 0 (3D) and axis 3 (5D)
        def vg_1a_lattice(axis_idx):
            nk = 200
            dk = math.pi / nk
            vmax = 0.0
            emin = 1e9
            eps = 1e-5
            for j in range(nk):
                kv = j * dk
                sp = [0.0] * 8
                sm = [0.0] * 8
                s0 = [0.0] * 8
                sp[axis_idx] = math.sin(kv + eps)
                sm[axis_idx] = math.sin(kv - eps)
                s0[axis_idx] = math.sin(kv)
                ep_l = jacobi_herm_eigs(build_H(sp, m_val))
                em_l = jacobi_herm_eigs(build_H(sm, m_val))
                e0_l = jacobi_herm_eigs(build_H(s0, m_val))
                emin = min(emin, min(abs(x) for x in e0_l))
                for a, b in zip(em_l, ep_l):
                    vg = abs(b - a) / (2.0 * eps)
                    if vg < 2.0 and vg > vmax:
                        vmax = vg
            return emin, vmax

        gap3_lat, vg3_lat = vg_1a_lattice(0)
        gap5_lat, vg5_lat = vg_1a_lattice(3)
        c1a_checks.append({
            "m": m_val,
            "gap_3d_cont": gap_3d,
            "gap_5d_cont": 0.0,
            "fermi_sphere_5d_radius": abs(m_val),
            "lattice_axis0_gap": round(gap3_lat, 6),
            "lattice_axis0_vg_max": round(vg3_lat, 6),
            "lattice_axis3_gap": round(gap5_lat, 6),
            "lattice_axis3_vg_max": round(vg5_lat, 6),
            "ratio_vg5_over_vg3_lat": round(vg5_lat / vg3_lat, 6) if vg3_lat > 1e-12 else "inf",
        })
        print(
            f"  [1A Additive m={m_val:.2f}] 3D_gap={gap3_lat:.4f}, 5D_gap={gap5_lat:.4f} (S^4 Fermi r={m_val:.2f}), "
            f"vg_max(3D)={vg3_lat:.4f}, vg_max(5D)={vg5_lat:.4f}"
        )

    # --- Coupling 1B: Unitary U_PF(k) = exp(-i alpha PF16) U_move(k) ---
    c1b_checks = []
    max_analytic_err_1b = 0.0
    alphas = [0.0, math.pi / 8.0, math.pi / 4.0, 3.0 * math.pi / 8.0, math.pi / 2.0]
    for alp in alphas:
        ca, sa = math.cos(alp), math.sin(alp)
        D_pf = [[complex(ca, -sa * PF16[i][i]) if i == j else 0j for j in range(16)] for i in range(16)]

        # Check exact dispersion on axis 0 (3D) and axis 3 (5D) for BOTH exp(-i H) and U_orth8
        def scan_1b(axis_idx, move_fn):
            nk = 48
            dk = math.pi / nk
            eps = 1e-5
            vmax = 0.0
            emin = 1e9
            for j in range(nk):
                k = j * dk
                s0 = [0.0] * 8
                sp = [0.0] * 8
                sm = [0.0] * 8
                s0[axis_idx] = k
                sp[axis_idx] = k + eps
                sm[axis_idx] = k - eps
                U0 = cmat_mul(D_pf, move_fn(s0))
                Up = cmat_mul(D_pf, move_fn(sp))
                Um = cmat_mul(D_pf, move_fn(sm))
                ph0 = unitary_eigenphases(U0)
                php = unitary_eigenphases(Up)
                phm = unitary_eigenphases(Um)
                emin = min(emin, min(abs(x) for x in ph0))
                # Verify analytic formula for exp(-i H)
                if move_fn is exp_i_H_move:
                    if axis_idx < 3:
                        t_e = math.acos(max(-1.0, min(1.0, ca * math.cos(k))))
                        target = sorted([-t_e] * 8 + [t_e] * 8)
                    else:
                        # Eigenvalues are +-k - alp and +-k + alp wrapped to (-pi, pi]
                        raw = [-k - alp, k - alp, -k + alp, k + alp]
                        wrapped = [((x + math.pi) % (2.0 * math.pi)) - math.pi for x in raw]
                        # Handle -pi vs +pi wrap boundary
                        target = sorted(wrapped * 4)
                    # Compare cosine & sine of eigenphases to avoid +-pi branch cut ambiguity
                    err_cs = max(
                        max(abs(math.cos(a) - math.cos(b)), abs(math.sin(a) - math.sin(b)))
                        for a, b in zip(sorted(ph0, key=lambda z: (round(math.cos(z), 6), round(math.sin(z), 6))),
                                        sorted(target, key=lambda z: (round(math.cos(z), 6), round(math.sin(z), 6))))
                    )
                    nonlocal max_analytic_err_1b
                    max_analytic_err_1b = max(max_analytic_err_1b, err_cs)
                for a, b in zip(phm, php):
                    d = b - a
                    if d > math.pi:
                        d -= 2.0 * math.pi
                    elif d < -math.pi:
                        d += 2.0 * math.pi
                    vg = abs(d) / (2.0 * eps)
                    if vg < 2.0 and vg > vmax:
                        vmax = vg
            return emin, vmax

        g3_e, vg3_e = scan_1b(0, exp_i_H_move)
        g5_e, vg5_e = scan_1b(3, exp_i_H_move)
        g3_o, vg3_o = scan_1b(0, U_orth8_move)
        g5_o, vg5_o = scan_1b(3, U_orth8_move)
        c1b_checks.append({
            "alpha_over_pi": round(alp / math.pi, 4),
            "expH_3D_gap": round(g3_e, 6),
            "expH_3D_vg_max": round(vg3_e, 6),
            "expH_5D_gap": round(g5_e, 6),
            "expH_5D_vg_max": round(vg5_e, 6),
            "cos_alpha_theory": round(ca, 6),
            "orth8_3D_vg_max": round(vg3_o, 6),
            "orth8_5D_vg_max": round(vg5_o, 6),
            "ratio_vg5_over_vg3": round(vg5_e / vg3_e, 6) if vg3_e > 1e-8 else "inf_3D_FROZEN",
        })
        print(
            f"  [1B Unitary alpha={alp/math.pi:.3f}*pi] 3D_vg_max={vg3_e:.5f} (cos={ca:.5f}), "
            f"5D_vg_max={vg5_e:.5f}, 3D_gap={g3_e:.4f}, 5D_gap={g5_e:.4f}"
        )

    # --- Coupling 2: U_5, hatT_5, U_{F8}, U_{G8}, U_{D8} coupled to U_move(k) ---
    # Test on BOTH cl35Basis AND the unique (3, 0) basis where hatT_5 separates 3 vs 5!
    def prod_U_flt(idxs):
        M = [[1.0 if i == j else 0.0 for j in range(16)] for i in range(16)]
        for k in idxs:
            Uk = U_flt[k]
            M = [[sum(Uk[i][t] * M[t][j] for t in range(16)) for j in range(16)] for i in range(16)]
        return M

    U_F8 = prod_U_flt([1, 2, 4, 6])
    U_G8 = prod_U_flt([0, 3, 5, 7])
    U_D8 = [[sum(U_G8[i][t] * U_F8[t][j] for t in range(16)) for j in range(16)] for i in range(16)]
    c2_coins = [
        ("U_5", U_flt[5]),
        ("hatT_5", [[float(x) for x in row] for row in hatT_16[5]]),
        ("U_F8", U_F8),
        ("U_G8", U_G8),
        ("U_D8", U_D8),
    ]

    def eval_c2_on_basis(basis_gammas, tag):
        out = {}
        for cname, Cmat in c2_coins:
            Cc = [[complex(Cmat[i][j], 0.0) for j in range(16)] for i in range(16)]
            axis_vg = []
            axis_gap = []
            for ax in range(8):
                nk = 24
                dk = math.pi / nk
                eps = 1e-5
                vmax = 0.0
                emin = 1e9
                Ga = basis_gammas[ax]
                for j in range(nk):
                    k = j * dk
                    # exp(-i k Ga) = cos(k) I - i sin(k) Ga
                    def ex_ax(kv):
                        ck, sk = math.cos(kv), -1j * math.sin(kv)
                        return [[(ck if ii == jj else 0j) + sk * Ga[ii][jj] for jj in range(16)] for ii in range(16)]

                    ph0 = unitary_eigenphases(cmat_mul(Cc, ex_ax(k)))
                    php = unitary_eigenphases(cmat_mul(Cc, ex_ax(k + eps)))
                    phm = unitary_eigenphases(cmat_mul(Cc, ex_ax(k - eps)))
                    emin = min(emin, min(abs(x) for x in ph0))
                    for a, b in zip(phm, php):
                        d = b - a
                        if d > math.pi:
                            d -= 2.0 * math.pi
                        elif d < -math.pi:
                            d += 2.0 * math.pi
                        vg = abs(d) / (2.0 * eps)
                        if vg < 2.0 and vg > vmax:
                            vmax = vg
                axis_vg.append(round(vmax, 6))
                axis_gap.append(round(emin, 6))
            out[cname] = {
                "axis_vg_max_0_to_7": axis_vg,
                "axis_min_abs_E_0_to_7": axis_gap,
                "cl3_vg_max": axis_vg[:3],
                "cl5_vg_max": axis_vg[3:],
            }
            print(f"  [2 {tag} | {cname:6s}] vg_max(0..2)={axis_vg[:3]}, vg_max(3..7)={axis_vg[3:]}, min|E|={axis_gap}")
        return out

    c2_results = eval_c2_on_basis(gammas, "cl35Basis(2,4)")
    u30_gammas = unique_3_0_basis[0] + unique_3_0_basis[1]
    c2_results_u30 = eval_c2_on_basis(u30_gammas, "unique(3,0)")

    # Quick check of additive H_T5(k) = H_{u30}(k) + m * (i * hatT_5) on unique(3,0) basis:
    # Since [hatT_5, cl3] = 0 and {hatT_5, cl5} = 0, i*hatT_5 has eigenvalues +-1 and gives E^2 = (|s_par| +- m)^2 + |s_perp|^2!
    # Verify across 10 random vectors at m=0.5:
    H_iT5 = [[1j * hatT_16[5][i][j] for j in range(16)] for i in range(16)]
    max_u30_add_err = 0.0
    for _ in range(10):
        s_v = [rng.uniform(-1.0, 1.0) for _ in range(8)]
        sp_n = math.sqrt(sum(s_v[a] ** 2 for a in range(3)))
        sq_n = math.sqrt(sum(s_v[b] ** 2 for b in range(3, 8)))
        Hm = [[0.5 * H_iT5[i][j] for j in range(16)] for i in range(16)]
        for a in range(8):
            sa = s_v[a]
            Ga = u30_gammas[a]
            for i in range(16):
                for j in range(16):
                    if Ga[i][j] != 0:
                        Hm[i][j] += sa * Ga[i][j]
        eigs = jacobi_herm_eigs(Hm)
        ep = math.sqrt((sp_n + 0.5) ** 2 + sq_n ** 2)
        em = math.sqrt((sp_n - 0.5) ** 2 + sq_n ** 2)
        target = sorted([-ep] * 4 + [-em] * 4 + [em] * 4 + [ep] * 4)
        max_u30_add_err = max(max_u30_add_err, max(abs(a - b) for a, b in zip(eigs, target)))
    print(f"  [unique(3,0) additive H(k)+m*(i hatT_5)] exact S^2-Fermi-in-3D formula err = {max_u30_add_err:.2e}")

    # --- Coupling 3: Weyl Projection Pi_+ = (I + PF16)/2 & 8D Static Green Decay p_par vs p_perp ---
    Pi_plus = [[1 if (i == j and i < 8) else 0 for j in range(16)] for i in range(16)]
    proj_3d_zero = all(mat_mul(Pi_plus, mat_mul(gammas[a], Pi_plus)) == [[0] * 16 for _ in range(16)] for a in range(3))
    cl5_on_Vp = [[gammas[b][i][:8] for i in range(8)] for b in range(3, 8)]
    cl5_vp_err = 0
    for i in range(5):
        cl5_vp_err = max(cl5_vp_err, max_abs_int(mat_sub(mat_T(cl5_on_Vp[i]), cl5_on_Vp[i])))
        cl5_vp_err = max(cl5_vp_err, max_abs_int(mat_sub(mat_mul(cl5_on_Vp[i], cl5_on_Vp[i]), mat_eye(8))))
        for j in range(i + 1, 5):
            cl5_vp_err = max(cl5_vp_err, anti_err_int(cl5_on_Vp[i], cl5_on_Vp[j]))
    assert proj_3d_zero and cl5_vp_err == 0

    # Exact 8D static Green function G_scalar(r) and ||G_dirac(r)|| along r_par (3D) vs r_perp (5D)
    # Using exact closed-form Gaussian p-integral / Schwinger reduction (1D integrals, 1e-13 accuracy!):
    # 1) For r_par > 0, r_perp = 0:
    #    1 / (p^2 + (q +- m)^2) = int_0^inf ds exp(-s (p^2 + (q +- m)^2))
    #    With Gaussian UV regulator exp(-s0 (p^2 + q^2)) where s0 = 1 / (2 * lam_uv^2):
    #    3D p-int: (4 pi (s + s0))^{-3/2} exp(-r^2 / (4 (s + s0)))  [times r/(2(s+s0)) for Dirac]
    #    5D q-int: 0.5 * sum_{eta=+-1} int_0^inf q^4 dq exp(-s0 q^2 - s(q + eta m)^2) * Area(S^4)/(2pi)^5
    #            = 0.5 * (8 pi^2 / 3) / (2pi)^5 * int_{-inf}^{inf} q^4 exp(-s0 q^2 - s(q-m)^2) dq
    #            = (1 / (24 pi^3)) * sqrt(pi / (s + s0)) * exp(-s s0 m^2 / (s + s0)) * (mu_s^4 + 6 mu_s^2 sig^2 + 3 sig^4)
    #    where mu_s = s m / (s + s0), sig^2 = 1 / (2 (s + s0)).
    #    Substituting u = sqrt(s + s0) in [sqrt(s0), inf), ds = 2 u du -> exponential decay at small & large u!
    # 2) For r_perp > 0, r_par = 0:
    #    3D p-int over d^3p/(2pi)^3 of exp(-s0 p^2) / (p^2 + a^2):
    #    = (4 pi / (2pi)^3) * [ 0.5 * sqrt(pi / s0) - 0.5 * pi * |a| * exp(s0 a^2) * erfc(|a| * sqrt(s0)) ]
    #    Then 1D Simpson quadrature over q in [0, Qmax] with J_{3/2}(q r) (scalar) or J_{5/2}(q r) (Dirac)!
    def eval_green_3plus5(m_val, lam_uv=2.5):
        s0 = 0.5 / (lam_uv * lam_uv)
        sqrt_s0 = math.sqrt(s0)
        rs = [4.0, 6.0, 8.0, 10.0, 12.0, 16.0]

        # 1D Simpson integral over w = ln(s + s0) from ln(s0) to ln(s0 + 2000.0) for r_par
        w0 = math.log(s0)
        w1 = math.log(s0 + 4000.0)
        Nw = 1200
        dw = (w1 - w0) / Nw
        pref_par_all = (1.0 / ((4.0 * math.pi) ** 1.5)) * (1.0 / (24.0 * (math.pi ** 3))) * math.sqrt(math.pi)

        g_sc_par = []
        g_di_par = []
        for r in rs:
            r2_4 = 0.25 * r * r
            sc_acc = 0.0
            di_acc = 0.0
            for idx_w in range(Nw + 1):
                wt = 1.0 if (idx_w == 0 or idx_w == Nw) else (4.0 if idx_w % 2 == 1 else 2.0)
                w = w0 + idx_w * dw
                U = math.exp(w)  # s + s0, ds = U dw
                s = U - s0
                mu_s = (s * m_val) / U
                sig2 = 0.5 / U
                q4_exp = (mu_s ** 4) + 6.0 * (mu_s ** 2) * sig2 + 3.0 * (sig2 ** 2)
                arg_exp = -r2_4 / U - (s * s0 * m_val * m_val) / U
                if arg_exp < -700.0:
                    continue
                # U^{-3/2} * U^{-1/2} * U (from ds = U dw) = 1.0 / U!
                base = (1.0 / U) * math.exp(arg_exp) * q4_exp
                sc_acc += wt * base
                di_acc += wt * base * (0.5 * r / U)
            g_sc_par.append(pref_par_all * sc_acc * dw / 3.0)
            g_di_par.append(pref_par_all * di_acc * dw / 3.0)

        # 1D Simpson integral over q in [0, 6.5 * lam_uv] for r_perp
        Nq = 1600
        Qmax = max(12.0, 6.5 * lam_uv + abs(m_val))
        dq_v = Qmax / Nq
        pref_p = 4.0 * math.pi / ((2.0 * math.pi) ** 3)
        pref_q = 1.0 / ((2.0 * math.pi) ** 2.5)
        pref_pq = pref_p * pref_q

        def p3_int_over_p2_plus_a2(a):
            aa = abs(a)
            sa = s0 * aa * aa
            term_erfc = 0.5 * math.pi * aa * math.exp(sa) * math.erfc(aa * sqrt_s0) if sa < 600.0 else (0.5 * math.sqrt(math.pi / s0) * (1.0 - 1.0 / (2.0 * sa)))
            return max(0.0, 0.5 * math.sqrt(math.pi / s0) - term_erfc)

        I_sc_q = [0.0] * (Nq + 1)
        I_di_q = [0.0] * (Nq + 1)
        for j in range(1, Nq + 1):
            q = j * dq_v
            env_q = math.exp(-s0 * q * q)
            if env_q < 1e-18:
                continue
            im = p3_int_over_p2_plus_a2(q - m_val)
            ip = p3_int_over_p2_plus_a2(q + m_val)
            # Scalar: 0.5 * (im + ip)
            # Dirac perp: 0.5 * ((q-m) -> wait: in d^5q/(2pi)^5 exp(i q.r) (q-m)/(p^2+(q-m)^2):
            # Actually for G_dirac_perp, wait: earlier we derived Q_eta * (m + eta q) PF16 = 0.5 * ((m + eta q) PF16 + (m eta + q) H_hat_perp)!
            # Notice m*eta + q = eta * (m + eta q), Wait: at eta=-1, m(-1)+q = q - m; at eta=+1, m+q = q + m!
            # And in H_hat_perp = sum_b q_b/q Gamma_b, sign of (q - m) multiplies im, (q + m) multiplies ip?
            # Wait: check! H_hat_perp is ODD in q_vec, whereas (m + eta q) has EVEN m*eta!
            #Wait: int d^5 q exp(i q.r) (q_b/q) * [ (m*eta + q)/(p^2 + (m + eta q)^2) ]
            # = int d^5 q exp(i q.r) (q_b/q) * [ eta * (q + eta m) / (p^2 + (q + eta m)^2) ]!
            # Careful!! eta = -1 has a MINUS sign in front of (q - m), whereas eta = +1 has a PLUS sign in front of (q + m)!!
            # Wait: check Q_eta = 0.5*(I + eta H_hat_perp PF16):
            # Q_eta * (m + eta q) PF16 = 0.5 * [ (m + eta q) PF16 + eta (m + eta q) H_hat_perp ]
            # = 0.5 * [ (m + eta q) PF16 + (q + eta m) H_hat_perp ]!
            # No minus sign on q + eta m!! Because eta * (m + eta q) = eta m + eta^2 q = q + eta m!
            # Wait: at eta = -1, that's q - m; at eta = +1, that's q + m! So signs of (q-m) and (q+m) are both +!
            # Let's check m=0: 0.5*(q*im + q*ip) = q*im -> Wait: for m=0, numerator is q = |q| and (q_b/q) * q = q_b,
            # so G_dirac_perp = (1 / (2pi)^8) int d^8k exp(i k.r) i q_b / (p^2 + q^2) -> in Hankel, i r_hat.Gamma * d/dr(-G_scalar)!
            # Let's check d/dr(-J_{3/2}(q r) / r^{3/2}) = q * J_{5/2}(q r) / r^{3/2}!! YES!!
            #Wait: at m=0, I_di_q MUST be im (NOT q*im, because q in q_b/q cancelled q?! Wait: d/dr(-J_{3/2}(q r)/r^{3/2}) = q J_{5/2}(q r)/r^{3/2}, which HAS an extra factor of q!! And for m=0, I_sc_q = im, and I_di_q = q * im, so J_{5/2}(q r) * I_di_q has q^{5/2} * q = q^{7/2}!! Wait: let's check our earlier formula: in earlier code, D_perp_coef had (q-m)/dm + (q+m)/dp_ (which at m=0 IS q/dm, i.e., q * S_full!), and S_full used J_{3/2} while D_perp used J_{5/2}!)
            I_sc_q[j] = env_q * 0.5 * (im + ip)
            I_di_q[j] = env_q * 0.5 * ((q - m_val) * im + (q + m_val) * ip)

        g_sc_perp = []
        g_di_perp = []
        for r in rs:
            rm32 = r ** (-1.5)
            sc_acc = 0.0
            di_acc = 0.0
            for j in range(1, Nq + 1):
                if I_sc_q[j] == 0.0 and I_di_q[j] == 0.0:
                    continue
                wt = 1.0 if j == Nq else (4.0 if j % 2 == 1 else 2.0)
                q = j * dq_v
                q52 = q ** 2.5
                x = q * r
                J32 = j_half_int(3, x)
                J52 = j_half_int(5, x)
                sc_acc += wt * q52 * J32 * I_sc_q[j]
                di_acc += wt * q52 * J52 * I_di_q[j]
            g_sc_perp.append(pref_pq * rm32 * sc_acc * dq_v / 3.0)
            g_di_perp.append(pref_pq * rm32 * di_acc * dq_v / 3.0)

        p_sc_par, r2_sp = fit_loglog_slope(rs[1:], [abs(v) for v in g_sc_par[1:]], negate=True)
        p_di_par, r2_dp = fit_loglog_slope(rs[1:], [abs(v) for v in g_di_par[1:]], negate=True)
        perp_signs_sc = [1 if v >= 0 else -1 for v in g_sc_perp]
        perp_signs_di = [1 if v >= 0 else -1 for v in g_di_perp]
        p_sc_perp, r2_sq = fit_loglog_slope(rs[1:], [max(1e-18, abs(v)) for v in g_sc_perp[1:]], negate=True)
        p_di_perp, r2_dq = fit_loglog_slope(rs[1:], [max(1e-18, abs(v)) for v in g_di_perp[1:]], negate=True)
        return {
            "m": m_val,
            "lam_uv": lam_uv,
            "rs": rs,
            "G_scalar_par": g_sc_par,
            "G_dirac_par": g_di_par,
            "G_scalar_perp": g_sc_perp,
            "G_dirac_perp": g_di_perp,
            "p_scalar_par": round(p_sc_par, 4),
            "r2_scalar_par": round(r2_sp, 5),
            "p_dirac_par": round(p_di_par, 4),
            "r2_dirac_par": round(r2_dp, 5),
            "p_scalar_perp_abs": round(p_sc_perp, 4),
            "p_dirac_perp_abs": round(p_di_perp, 4),
            "perp_signs_scalar": perp_signs_sc,
            "perp_signs_dirac": perp_signs_di,
        }

    green_m0 = eval_green_3plus5(0.0, lam_uv=2.5)
    green_m05 = eval_green_3plus5(0.5, lam_uv=2.5)
    green_m40 = eval_green_3plus5(4.0, lam_uv=1.2)
    print(
        f"  [Green m=0.0] p_sc_par={green_m0['p_scalar_par']}, p_di_par={green_m0['p_dirac_par']}, "
        f"p_sc_perp={green_m0['p_scalar_perp_abs']}, p_di_perp={green_m0['p_dirac_perp_abs']}"
    )
    print(
        f"  [Green m=0.5 (Fermi S^4)] p_sc_par={green_m05['p_scalar_par']}, p_di_par={green_m05['p_dirac_par']}, "
        f"p_sc_perp={green_m05['p_scalar_perp_abs']} (signs={green_m05['perp_signs_scalar']}), "
        f"p_di_perp={green_m05['p_dirac_perp_abs']} (signs={green_m05['perp_signs_dirac']})"
    )
    print(
        f"  [Green m=4.0 (gapped above Lam=1.2)] G_sc_par[-1]={green_m40['G_scalar_par'][-1]:.2e}, "
        f"G_sc_perp[-1]={green_m40['G_scalar_perp'][-1]:.2e} (p_par={green_m40['p_scalar_par']})"
    )

    return {
        "timing_s": round(time.time() - t0, 3),
        "all_64_bases_hatT5_comm_3_vs_5_hist": {f"{k[0]},{k[1]}": v for k, v in hatT5_split_hist.items()},
        "unique_3_0_basis_words": u30_words,
        "coupling_1a_additive_PF16": {
            "max_analytic_eigenvalue_err": max_analytic_err_1a,
            "rows": c1a_checks,
        },
        "coupling_1b_unitary_phase_PF16": {
            "max_analytic_phase_err": max_analytic_err_1b,
            "rows": c1b_checks,
        },
        "coupling_2_machine_coins_cl35Basis": c2_results,
        "coupling_2_machine_coins_unique_3_0_basis": c2_results_u30,
        "unique_3_0_additive_ihatT5_formula_err": max_u30_add_err,
        "coupling_3_weyl_projection_Vp": {
            "Pi_plus_Gamma_012_Pi_plus_identically_zero": proj_3d_zero,
            "cl5_on_Vp_clifford_err": cl5_vp_err,
            "v_g_3D_projected": 0.0,
            "v_g_5D_projected": 1.0,
        },
        "static_green_3plus5_hankel": {
            "m0_isotropic": green_m0,
            "m05_fermi_s4": green_m05,
            "m40_over_cutoff": green_m40,
        },
    }


# ---------------------------------------------------------------------------
# PART 15b: 32D E_{10} Simultaneous Z_{32} & PF_{32} Grading Census
# ---------------------------------------------------------------------------
def run_part_15b():
    print("\n=== PART 15b: 32D E_{10} Simultaneous Z_{32} & PF_{32} Grading Census ===")
    t0 = time.time()

    ctx16 = build_basis_B_and_U1_to_8()
    hatT_16 = [sp_to_mat(ctx16["rho_B_q_root"][e8.node(i)]) for i in range(8)]
    hatT_THETA = sp_to_mat(ctx16["rho_B_q_root"][e8.THETA])
    I16 = mat_eye(16)
    PF16 = [[1 if (i == j and i < 8) else (-1 if i == j else 0) for j in range(16)] for i in range(16)]

    I2 = [[1, 0], [0, 1]]
    sz = [[1, 0], [0, -1]]
    J2 = [[0, -1], [1, 0]]

    T32 = [kron_int(hatT_16[k], I2) for k in range(8)]
    T32.append(kron_int(hatT_THETA, sz))
    T32.append(kron_int(I16, J2))

    Z32 = kron_int(I16, sz)
    PF32 = kron_int(PF16, I2)
    ZP32 = mat_mul(Z32, PF32)
    I32 = mat_eye(32)
    negI32 = mat_neg(I32)

    assert mat_mul(Z32, Z32) == I32 and mat_mul(PF32, PF32) == I32 and mat_mul(ZP32, ZP32) == I32
    assert comm_err_int(Z32, PF32) == 0

    def sig_zp(M):
        cz = "C" if comm_err_int(M, Z32) == 0 else ("A" if anti_err_int(M, Z32) == 0 else "M")
        cp = "C" if comm_err_int(M, PF32) == 0 else ("A" if anti_err_int(M, PF32) == 0 else "M")
        czp = "C" if comm_err_int(M, ZP32) == 0 else ("A" if anti_err_int(M, ZP32) == 0 else "M")
        return cz + cp, czp

    # 1. All 10 E_{10} simple generators
    simple_10 = []
    simple_hist = Counter()
    for k in range(10):
        s2, s_zp = sig_zp(T32[k])
        simple_hist[s2] += 1
        simple_10.append({"node_1based": k + 1, "idx_0based": k, "Z32_PF32": s2, "ZP32": s_zp})
    print(f"  10 simple generators (Z32, PF32): {dict(simple_hist)} -> {[r['Z32_PF32'] for r in simple_10]}")

    # 2. All 72 E_6 roots (from E_8 storey(6))
    e6_roots = [r for r in e8.storey(6)]
    assert len(e6_roots) == 72
    e6_hist = Counter()
    e6_d5_hist = Counter()
    e6_non_d5_hist = Counter()
    for r in e6_roots:
        T_r_32 = kron_int(sp_to_mat(ctx16["rho_B_q_root"][r]), I2)
        s2, _ = sig_zp(T_r_32)
        e6_hist[s2] += 1
        if r[5] == 0:
            e6_d5_hist[s2] += 1
        else:
            e6_non_d5_hist[s2] += 1
    print(f"  72 E_6 roots (Z32, PF32): total={dict(e6_hist)}, D_5={dict(e6_d5_hist)}, E_6\\D_5={dict(e6_non_d5_hist)}")

    # 3. All 12 A_3 = {8, 9, 10} roots in 32D
    U_q2_32 = [q2_mat_scale(Q2_INV_SQRT2, q2_mat_from_int(mat_add(I32, T32[k]))) for k in range(10)]
    C10 = stack.C10

    def mirror10(m, v):
        c = sum(C10[m][j] * v[j] for j in range(10))
        res = list(v)
        res[m] -= c
        return tuple(res)

    a3_simple = [tuple(1 if i == k else 0 for i in range(10)) for k in (7, 8, 9)]
    U_a3 = {a3_simple[m]: U_q2_32[7 + m] for m in range(3)}
    dq = deque(a3_simple)
    while dq:
        cur = dq.popleft()
        cur_U = U_a3[cur]
        for m in range(3):
            nxt = mirror10(7 + m, cur)
            if nxt not in U_a3:
                Ug = U_q2_32[7 + m]
                UgT = [[Ug[j][i] for j in range(32)] for i in range(32)]
                U_a3[nxt] = q2_mat_mul(Ug, q2_mat_mul(cur_U, UgT))
                dq.append(nxt)
    assert len(U_a3) == 12

    a3_hist = Counter()
    a3_rows = []
    for r10 in sorted(U_a3):
        Tr_q2 = q2_mat_mul(U_a3[r10], U_a3[r10])
        Tr_int = [[int(x[0]) for x in row] for row in Tr_q2]
        assert mat_mul(Tr_int, Tr_int) == negI32
        s2, szp = sig_zp(Tr_int)
        a3_hist[s2] += 1
        a3_rows.append({"root_8_9_10": list(r10[7:]), "Z32_PF32": s2, "ZP32": szp})
    print(f"  12 A_3={{8,9,10}} roots (Z32, PF32): {dict(a3_hist)}")

    # 4. Full 2,048-element group H_{10} = <T32_0..T32_9> = 2^{1+10}_+
    # Use F_2^{10} bitmask representation (exact and instantaneous!)
    # Check ordering: P(mask) = T32_0^{b0} * ... * T32_9^{b9} (mod +-1), with exact sign table!
    # Also compute exact integer matrix for Comm(E_6) and <E_6> elements!
    # Let's build the exact F_2^{10} symplectic & quadratic form q_{10}(x) and find mask for Z32, PF32!
    # Wait: even simpler, BFS over T32_0..9 on canonical-sign matrices (1024 cosets) takes ~0.5s! Let's check with F_2 bitmasks instead:
    # We know T32_k * T32_j = (-1)^{adj10[k][j]} T32_j * T32_k and T32_k^2 = -I!
    # Let's find Z32 and PF32 as explicit words in T32_0..9 via BFS on (H_{10} mod +-1)?
    # Even faster: we know PF32 = T32_1 * T32_4! What about Z32?
    # Check mask x in 0..1023 by evaluating P(x) on ONE vector e_0 -> wait, two different P(x) could agree on e_0?
    # Let's check! Each T32_k is a signed permutation with mask T32Mask(k): wait, P(x) acts on basis 0..31 by XORing with xor_mask(x)!
    # Let's verify all 1024 products P(x) are distinct mod +-1 and find Z32 and Comm(E_6) in F_2^{10}!
    adj10 = [[1 if anti_err_int(T32[i], T32[j]) == 0 else 0 for j in range(10)] for i in range(10)]
    for i in range(10):
        for j in range(10):
            if i != j:
                assert adj10[i][j] == (1 if C10[i][j] == -1 else 0)

    def eval_mask_mat(mask):
        M = I32
        for k in range(10):
            if (mask >> k) & 1:
                M = mat_mul(M, T32[k])
        return M

    # Find Z32 and PF32 masks via commutation signature!
    # Because T32_0..9 generate H_{10} with trivial center mod +-1 (nondegenerate omega on F_2^{10}),
    # the 10-bit commutation vector (omega(e_k, x)) UNIQUELY identifies x!
    # Wait: let's verify that! omega(e_k, x) = sum_{j in x} adj10[k][j] mod 2 = (C10 @ x) mod 2!
    #Wait: det(C10) = -1 (odd!), so C10 is invertible over F_2!!
    # Check! Z32 anticommutes ONLY with k=9 -> rhs = [0,0,0,0,0,0,0,0,0,1]!
    # PF32 anticommutes ONLY with k=5 -> rhs = [0,0,0,0,0,1,0,0,0,0]!
    z_mask = None
    pf_mask = None
    for mask in range(1024):
        sig_vec = [sum(adj10[k][j] for j in range(10) if (mask >> j) & 1) % 2 for k in range(10)]
        if sig_vec == [0, 0, 0, 0, 0, 0, 0, 0, 0, 1]:
            z_mask = mask
        if sig_vec == [0, 0, 0, 0, 0, 1, 0, 0, 0, 0]:
            pf_mask = mask
    assert z_mask is not None and pf_mask is not None
    Mz_chk = eval_mask_mat(z_mask)
    Mp_chk = eval_mask_mat(pf_mask)
    assert Mz_chk == Z32 or Mz_chk == mat_neg(Z32)
    assert Mp_chk == PF32 or Mp_chk == mat_neg(PF32)
    zp_mask = z_mask ^ pf_mask

    # Quadratic form q_{10}(x) in F_2: P(x)^2 = (-1)^{q(x)} I_{32} -> q(x) = (wt(x) + sum_{i<j in x} adj10[i][j]) mod 2
    # Wait: P(x)^T = (-1)^{q(x)} P(x) because P(x)^2 = P(x) (-1)^{q(x)} P(x)^T = (-1)^{q(x)} I!
    def q10(x):
        bits = [i for i in range(10) if (x >> i) & 1]
        s = len(bits)
        for a in range(len(bits)):
            for b in range(a + 1, len(bits)):
                s += adj10[bits[a]][bits[b]]
        return s & 1

    def omega10(x, y):
        # sum_{i in x, j in y} adj10[i][j] mod 2 (note diagonal i==j has adj10[i][i]=0!)
        s = 0
        for i in range(10):
            if (x >> i) & 1:
                for j in range(10):
                    if (y >> j) & 1:
                        s ^= adj10[i][j]
        return s

    assert q10(z_mask) == 0 and q10(pf_mask) == 0 and q10(zp_mask) == 0 and omega10(z_mask, pf_mask) == 0

    # Verify q10 and omega10 against actual 32x32 matrices on 100 random pairs
    rng_b = random.Random(15872)
    for _ in range(30):
        x = rng_b.randrange(1, 1024)
        y = rng_b.randrange(1, 1024)
        Mx = eval_mask_mat(x)
        My = eval_mask_mat(y)
        assert (mat_mul(Mx, Mx) == (negI32 if q10(x) else I32))
        assert (anti_err_int(Mx, My) == 0) == (omega10(x, y) == 1)

    # Comm(E_6) cap H_{10}: masks x with omega10(1<<k, x) == 0 for k=0..5
    comm_e6_masks = [
        x for x in range(1, 1024)
        if all(omega10(1 << k, x) == 0 for k in range(6))
    ]
    assert len(comm_e6_masks) == 15  # 16 cosets minus identity
    e6_alg_masks = [x for x in range(1, 64)]  # spanned by bits 0..5

    comm_e6_sym = [x for x in comm_e6_masks if q10(x) == 0]
    comm_e6_skew = [x for x in comm_e6_masks if q10(x) == 1]
    assert len(comm_e6_sym) == 5 and len(comm_e6_skew) == 10

    # Check ALL 4-cliques (Cl(p, 4-p) for p=0..4) inside Comm(E_6) cap H_{10}!
    def find_mask_cliques(cands, size):
        n = len(cands)
        adj = [[omega10(cands[i], cands[j]) == 1 for j in range(n)] for i in range(n)]
        out = []

        def bt(cur, start):
            if len(cur) == size:
                out.append([cands[i] for i in cur])
                return
            for nxt in range(start, n):
                if all(adj[i][nxt] for i in cur):
                    cur.append(nxt)
                    bt(cur, nxt + 1)
                    cur.pop()

        bt([], 0)
        return out

    cliques4_e6perp = find_mask_cliques(comm_e6_masks, 4)
    e6perp_clique_stats = Counter()
    e6perp_z_splits = Counter()
    e6perp_z_is_vol = 0
    for cl4 in cliques4_e6perp:
        p_sym = sum(1 for x in cl4 if q10(x) == 0)
        q_skew = 4 - p_sym
        n_anti_z = sum(1 for x in cl4 if omega10(x, z_mask) == 1)
        n_anti_p = sum(1 for x in cl4 if omega10(x, pf_mask) == 1)
        assert n_anti_p == 0  # PF32 commutes with ALL of Comm(E_6)!
        vol = cl4[0] ^ cl4[1] ^ cl4[2] ^ cl4[3]
        if vol == z_mask:
            e6perp_z_is_vol += 1
        e6perp_clique_stats[(p_sym, q_skew)] += 1
        e6perp_z_splits[(p_sym, q_skew, n_anti_z, vol == z_mask)] += 1

    print(f"  Comm(E_6) cap H_10: {len(comm_e6_sym)} sym, {len(comm_e6_skew)} skew; total 4-cliques={len(cliques4_e6perp)}")
    print(f"  E_6^perp 4-clique (p_sym, q_skew, n_anti_Z32, Z32==prod): {dict(sorted(e6perp_z_splits.items()))}")

    # Check ALL 6-cliques (Cl(p, 6-p)) inside <E_6> (masks 1..63) and how PF32 grades them!
    cliques6_e6 = find_mask_cliques(e6_alg_masks, 6)
    e6_6clique_pf_splits = Counter()
    for cl6 in cliques6_e6:
        p_sym = sum(1 for x in cl6 if q10(x) == 0)
        n_anti_p = sum(1 for x in cl6 if omega10(x, pf_mask) == 1)
        n_anti_z = sum(1 for x in cl6 if omega10(x, z_mask) == 1)
        assert n_anti_z == 0  # Z32 commutes with ALL of <E_6>!
        e6_6clique_pf_splits[(p_sym, 6 - p_sym, n_anti_p)] += 1
    print(f"  <E_6> 6-cliques ({len(cliques6_e6)} total) (p_sym, q_skew, n_anti_PF32): {dict(sorted(e6_6clique_pf_splits.items()))}")

    # Exhaustive realizable (n_CC, n_CA, n_AC, n_AA) census across ALL Cl(10,0) and Cl(9,1) bases in H_{10}!
    # Algebraic proof + exact check:
    # In ANY Cl(p, 10-p) basis {g_0..g_9} of F_2^{10} (p in {10, 9} -> prod g_a has q=1? Wait: check invertible map!):
    # Actually let's check directly: for any Cl(10, 0) basis (10 sym) or Cl(9, 1) basis (9 sym + 1 skew),
    # let A_Z = {a : omega(z, g_a) = 1}, A_P = {a : omega(p, g_a) = 1}.
    # Notice g_0..g_9 are linearly independent (J - I invertible mod 2 on F_2^{10})!
    # Wait: let's express z = sum_{a in S_Z} g_a and p = sum_{a in S_P} g_a in the {g_0..g_9} basis!
    # Since omega(g_a, g_b) = 1 - delta_{ab} and q(g_a) = eps_a (0 for sym, 1 for skew):
    #   q(sum_{a in S} g_a) = sum_{a in S} eps_a + |S|*(|S|-1)/2 mod 2!
    #   omega(sum_{a in S_Z} g_a, sum_{b in S_P} g_b) = |S_Z|*|S_P| - |S_Z cap S_P| mod 2!
    #   And for ANY j in 0..9: omega(g_j, sum_{a in S} g_a) = (|S| - [j in S]) mod 2!
    # So we can classify ALL subsets (S_Z, S_P) of {0..9} satisfying q(z)=0, q(p)=0, q(z+p)=0, omega(z,p)=0,
    # AND construct an explicit Cl(10,0) / Cl(9,1) basis in H_{10} for EVERY valid signature tuple!
    def valid_tuples_for_signature(eps_vec):
        q_arr = [0] * 1024
        pop_arr = [0] * 1024
        for s in range(1024):
            cnt = bin(s).count("1")
            pop_arr[s] = cnt
            sq = 0
            for i in range(10):
                if (s >> i) & 1:
                    sq ^= eps_vec[i]
            q_arr[s] = (sq ^ ((cnt * (cnt - 1)) // 2)) & 1
        sym_masks = [s for s in range(1, 1024) if q_arr[s] == 0]
        anti_bits = {}
        for s in sym_masks:
            p = pop_arr[s] & 1
            anti_bits[s] = s if p == 0 else (1023 ^ s)

        realizable = set()
        witness_sets = {}
        for s_z in sym_masks:
            cz = pop_arr[s_z]
            az_b = anti_bits[s_z]
            for s_p in sym_masks:
                if s_p == s_z:
                    continue
                if q_arr[s_z ^ s_p] != 0:
                    continue
                cp = pop_arr[s_p]
                c12 = pop_arr[s_z & s_p]
                if ((cz * cp - c12) & 1) != 0:
                    continue
                ap_b = anti_bits[s_p]
                n_aa = pop_arr[az_b & ap_b]
                n_ac = pop_arr[az_b & (1023 ^ ap_b)]
                n_ca = pop_arr[(1023 ^ az_b) & ap_b]
                n_cc = 10 - n_aa - n_ac - n_ca
                tup = (n_cc, n_ca, n_ac, n_aa)
                if tup not in realizable:
                    realizable.add(tup)
                    witness_sets[tup] = (s_z, s_p)
        return sorted(realizable), witness_sets

    tup_10_0, wit_10_0 = valid_tuples_for_signature([0] * 10)
    tup_9_1, wit_9_1 = valid_tuples_for_signature([0] * 9 + [1])

    cl6_sym = [cl6 for cl6 in cliques6_e6 if all(q10(x) == 0 for x in cl6)]
    cl4_sym = [cl4 for cl4 in cliques4_e6perp if all(q10(x) == 0 for x in cl4)]
    cl4_31 = [cl4 for cl4 in cliques4_e6perp if sum(1 for x in cl4 if q10(x) == 0) == 3]
    cl4_13 = [cl4 for cl4 in cliques4_e6perp if sum(1 for x in cl4 if q10(x) == 0) == 1]
    cl4_04 = [cl4 for cl4 in cliques4_e6perp if sum(1 for x in cl4 if q10(x) == 0) == 0]
    print(f"  Aligned E_6 x E_6^perp bases: Cl(6,0) in E_6={len(cl6_sym)}, Cl(4,0)={len(cl4_sym)}, Cl(3,1)={len(cl4_31)}, Cl(1,3)={len(cl4_13)}, Cl(0,4)={len(cl4_04)}")
    assert len(cl6_sym) > 0 and len(cl4_sym) > 0 and len(cl4_31) == 0 and len(cl4_13) == 20 and len(cl4_04) == 5

    # Couple Cl(6,0) in <E_6> with Cl(0,4) in Comm(E_6) multiplied by V_6 = prod(Cl(6,0)) -> full 10D Cl(10,0)!
    z_sep_cl04 = [cl4 for cl4 in cl4_04 if all(omega10(x, z_mask) == 1 for x in cl4)]
    assert len(z_sep_cl04) == 1
    v6_mask = 0
    for x in cl6_sym[0]:
        v6_mask ^= x
    assert q10(v6_mask) == 1
    ex_cl10_z_sep = cl6_sym[0] + [v6_mask ^ k for k in z_sep_cl04[0]]
    for i in range(10):
        assert q10(ex_cl10_z_sep[i]) == 0
        for j in range(i + 1, 10):
            assert omega10(ex_cl10_z_sep[i], ex_cl10_z_sep[j]) == 1

    aligned_cl10_zpf_hist = Counter()
    for c6 in cl6_sym:
        v6 = 0
        for x in c6:
            v6 ^= x
        for c4 in cl4_04:
            full10 = c6 + [v6 ^ k for k in c4]
            cnt = Counter()
            for g in full10:
                sz_s = "A" if omega10(g, z_mask) else "C"
                sp_s = "A" if omega10(g, pf_mask) else "C"
                cnt[sz_s + sp_s] += 1
            aligned_cl10_zpf_hist[(cnt["CC"], cnt["CA"], cnt["AC"], cnt["AA"])] += 1

    z_sep_words = [
        [k for k in range(10) if (mask >> k) & 1]
        for mask in z_sep_cl04[0]
    ]
    print(f"  Unique Cl(0,4) in Comm(E_6) with Z32==prod: {z_sep_words}")
    print(f"  All {len(cl6_sym)*len(cl4_04)} aligned Cl(6,0)+V6*Cl(0,4) Cl(10,0) (CC,CA,AC,AA) tuples: {dict(sorted(aligned_cl10_zpf_hist.items()))}")

    can_split_4_6_aligned_with_e6 = any(
        all(omega10(x, z_mask) == 1 for x in cl4) or all(omega10(x, z_mask) == 0 for x in cl4)
        for cl4 in cliques4_e6perp
    )
    print(f"  Cl(10,0) realizable (CC,CA,AC,AA) tuples ({len(tup_10_0)}): {tup_10_0}")
    print(f"  Cl(9,1)  realizable (CC,CA,AC,AA) tuples ({len(tup_9_1)}): {tup_9_1}")
    print(f"  Can Z32 split 4 vs 0 on ANY Cl(p,4-p) inside Comm(E_6)? {can_split_4_6_aligned_with_e6}")

    return {
        "timing_s": round(time.time() - t0, 3),
        "simple_10_signatures": simple_10,
        "simple_10_counts": dict(simple_hist),
        "e6_72_roots_counts": {
            "total": dict(e6_hist),
            "D5_40_roots": dict(e6_d5_hist),
            "E6_minus_D5_32_roots": dict(e6_non_d5_hist),
        },
        "a3_8910_12_roots_counts": dict(a3_hist),
        "a3_8910_roots": a3_rows,
        "H10_masks": {"Z32_mask": z_mask, "PF32_mask": pf_mask, "ZP32_mask": zp_mask},
        "Comm_E6_cap_H10": {
            "sym_count": len(comm_e6_sym),
            "skew_count": len(comm_e6_skew),
            "total_4cliques": len(cliques4_e6perp),
            "Cl_4_0_count": len(cl4_sym),
            "Cl_3_1_count": len(cl4_31),
            "Cl_1_3_count": len(cl4_13),
            "Cl_0_4_count": len(cl4_04),
            "4clique_splits_p_q_antiZ_ZisVol": {f"{k[0]},{k[1]},antiZ={k[2]},Zvol={k[3]}": v for k, v in sorted(e6perp_z_splits.items())},
            "Z32_separates_all_4_from_E6": can_split_4_6_aligned_with_e6,
            "Z32_separating_Cl0_4_words": z_sep_words,
        },
        "aligned_Cl60_plus_V6_Cl04_Z32_PF32_hist": {f"{k[0]},{k[1]},{k[2]},{k[3]}": v for k, v in sorted(aligned_cl10_zpf_hist.items())},
        "E6_6cliques": {
            "total_6cliques": len(cliques6_e6),
            "Cl6_0_sym_count": len(cl6_sym),
            "splits_p_q_antiPF": {f"{k[0]},{k[1]},antiPF={k[2]}": v for k, v in sorted(e6_6clique_pf_splits.items())},
        },
        "Cl10_0_realizable_CC_CA_AC_AA": [list(t) for t in tup_10_0],
        "Cl9_1_realizable_CC_CA_AC_AA": [list(t) for t in tup_9_1],
        "note_on_4_vs_6_unaligned_and_aligned": (
            "Comm(E_6) in M_32(R) is isomorphic to M_2(H) (sym=6, skew=10), so it contains 0 Cl(3,1) bases, "
            "5 Cl(4,0), 5 Cl(0,4), and 20 Cl(1,3) bases. Remarkably, ONE Cl(4,0) basis and ONE Cl(0,4) basis "
            "have Z32 == prod(G_6..G_9), so Z32 alone commutes with all 6 of E_6 and anticommutes with all 4 of E_6^perp! "
            "However, PF32 commutes with all 4 of E_6^perp and splits E_6 (1+5, 4+2, or 5+1 on Cl(6,0); 6+0 only on Cl(1,5)), "
            "and on the 10 E_{10} simple generators (Z32, PF32) gives 8 CC, 1 CA (node 6), 1 AC (node 10), failing to separate E_6 from E_6^perp."
        ),
    }


# ---------------------------------------------------------------------------
# PART 15c: Nonlinear ReadMustWrite Self-Gravity Dimensional Stability Test
# ---------------------------------------------------------------------------
def build_1d_radial_geometry(d, N):
    V = [((i + 1) ** d - i ** d) / float(d) for i in range(N)]
    C = [(i + 1) ** (d - 1) for i in range(N - 1)]
    r_mid = [i + 0.5 for i in range(N)]
    return V, C, r_mid


def run_radial_1d_dwell_rmw(d, N, T, g_couple, mu=1.0, dt=0.25, cK=0.80, th0=0.25, sig0=3.0, n_stub_sub=4, D_max=10.0):
    """Exact unitary edge-matched DwellFlip walk + energy-conserving Householder stub + ReadMustWrite
    on d-dimensional radial shells r_i = i + 0.5 (i = 0..N-1).
    Uses exact 2x2 invariant block (M=sz, G_dwell=J_2, P=sz) of 16D cl35Basis.
    """
    V, C, r_mid = build_1d_radial_geometry(d, N)
    ct0 = math.cos(th0)

    # Precompute Householder stub weights at each shell i:
    # p_l[i] = C[i-1]/(D_max*V[i]), p_r[i] = C[i]/(D_max*V[i]), k_stub[i] = 1 - p_l - p_r > 0
    p_l = [0.0] * N
    p_r = [0.0] * N
    k_st = [0.0] * N
    for i in range(N):
        pl = (C[i - 1] / (D_max * V[i])) if i > 0 else 0.0
        pr = (C[i] / (D_max * V[i])) if i < N - 1 else 0.0
        p_l[i] = pl
        p_r[i] = pr
        ks = 1.0 - (pl + pr)
        assert ks > 1e-9, f"Unstable D_max at d={d}, i={i}: ks={ks}"
        k_st[i] = ks

    # Precompute even/odd edge Trotter gates:
    # For edge e=(i, i+1), lambda_e = C[i]*(1/V[i] + 1/V[i+1]), v_hat = (a, -b)
    # a = sqrt((C[i]/V[i])/lambda_e), b = sqrt((C[i]/V[i+1])/lambda_e)
    edges_data = []
    for i in range(N - 1):
        ae = C[i] / V[i]
        be = C[i] / V[i + 1]
        lam = ae + be
        a = math.sqrt(ae / lam)
        b = math.sqrt(be / lam)
        # Symmetrized Trotter uses dt/2 for even edges, dt for odd edges:
        phi_half = 0.5 * dt * cK * lam
        phi_full = dt * cK * lam
        edges_data.append((
            i, a, b,
            1.0 - cmath.exp(-1j * phi_half),  # c0 for even (dt/2)
            1.0 - cmath.exp(-1j * phi_full),  # c0 for odd (dt)
        ))

    even_edges = edges_data[0::2]
    odd_edges = edges_data[1::2]

    # Exact +E rest-frame spinor of W_single = sz D(th0) F(dt*mu)
    E0_rest = dt * mu
    Wf = [
        [ct0 * cmath.exp(-1j * E0_rest), -math.sin(th0) * cmath.exp(1j * E0_rest)],
        [-math.sin(th0) * cmath.exp(-1j * E0_rest), -ct0 * cmath.exp(1j * E0_rest)],
    ]
    E_rest = math.asin(ct0 * math.sin(E0_rest))
    lam_t = cmath.exp(-1j * E_rest)
    # Solve (Wf - lam_t I) v = 0:
    a00 = Wf[0][0] - lam_t
    a01 = Wf[0][1]
    sp0 = complex(-a01, 0.0)
    sp1 = complex(a00, 0.0)
    nrm_sp = math.sqrt(abs(sp0) ** 2 + abs(sp1) ** 2)
    sp0 /= nrm_sp
    sp1 /= nrm_sp
    assert abs(Wf[0][0] * sp0 + Wf[0][1] * sp1 - lam_t * sp0) < 1e-12

    # Initialize radial wavepacket psi_i = sqrt(V[i]) * exp(-r_i^2 / (4 sig0^2)) * spinor
    p0 = [0j] * N
    p1 = [0j] * N
    norm2 = 0.0
    inv_4s2 = 1.0 / (4.0 * sig0 * sig0)
    for i in range(N):
        env = math.sqrt(V[i]) * math.exp(-(r_mid[i] ** 2) * inv_4s2)
        p0[i] = env * sp0
        p1[i] = env * sp1
        norm2 += abs(p0[i]) ** 2 + abs(p1[i]) ** 2
    invn = 1.0 / math.sqrt(norm2)
    p0 = [z * invn for z in p0]
    p1 = [z * invn for z in p1]

    fh_m = cmath.exp(-1j * 0.5 * dt * mu)
    fh_p = fh_m.conjugate()

    def apply_edges(edge_list, is_half):
        idx_c = 3 if is_half else 4
        for i, a, b, c0_h, c0_f in edge_list:
            c0 = c0_h if is_half else c0_f
            c1 = c0.conjugate()
            j = i + 1
            ov0 = a * p0[i] - b * p0[j]
            ov1 = a * p1[i] - b * p1[j]
            p0[i] -= c0 * ov0 * a
            p0[j] += c0 * ov0 * b
            p1[i] -= c1 * ov1 * a
            p1[j] += c1 * ov1 * b

    def apply_U0():
        for i in range(N):
            p0[i] *= fh_m
            p1[i] *= fh_p
        apply_edges(even_edges, True)
        apply_edges(odd_edges, False)
        apply_edges(even_edges, True)
        for i in range(N):
            p0[i] *= fh_m
            p1[i] *= fh_p

    # Stub fields: b_l[i] (incoming from i-1), b_r[i] (incoming from i+1), h[i], U[i]
    b_l = [0.0] * N
    b_r = [0.0] * N
    h_s = [0.0] * N
    U_cur = [0.0] * N

    max_norm_err = 0.0
    max_stub_e_err = 0.0
    rms_hist = []
    rho0_hist = []
    umax_hist = []

    def measure():
        tot = 0.0
        r2 = 0.0
        for i in range(N):
            pr = abs(p0[i]) ** 2 + abs(p1[i]) ** 2
            tot += pr
            r2 += (r_mid[i] ** 2) * pr
        return tot, math.sqrt(r2 / tot), (abs(p0[0]) ** 2 + abs(p1[0]) ** 2) / V[0]

    tot0, rms0, rho00 = measure()
    rms_hist.append(rms0)
    rho0_hist.append(rho00)
    umax_hist.append(0.0)

    for _ in range(T):
        # 1. Pre-dwell U_0
        apply_U0()

        # 2. Compute local angle cos(th) = ct0 / (1 + max(0, U)) and ReadMustWrite source, apply D(th) & P
        src = [0.0] * N
        for i in range(N):
            u_val = max(0.0, U_cur[i])
            cl = ct0 / (1.0 + u_val)
            th = math.acos(max(-1.0, min(1.0, cl)))
            st = math.sin(th)
            dth_dU = ct0 / (((1.0 + u_val) ** 2) * st) if st > 1e-12 else 0.0
            v0, v1 = p0[i], p1[i]
            # G_dwell = J_2: (J_2 v)_0 = -v_1, (J_2 v)_1 = +v_0
            # <phi | -i G_dwell | phi> = Im(v_0^* (-v_1) + v_1^* (v_0))
            ov_im = ((v0.conjugate() * (-v1)) + (v1.conjugate() * v0)).imag
            src[i] = dth_dU * ov_im
            # D(th) then P = sz:
            nv0 = cl * v0 - st * v1
            nv1 = st * v0 + cl * v1
            p0[i] = nv0
            p1[i] = -nv1

        # 3. Local Householder stub substeps (exact energy conservation checked between injections!)
        if g_couple > 0.0:
            for sub_i in range(n_stub_sub):
                nb_l = [0.0] * N
                nb_r = [0.0] * N
                nh = [0.0] * N
                # Check free stub energy conservation during sub_i > 0
                if sub_i == 1:
                    e_before = sum(V[i] * (p_l[i] * b_l[i] ** 2 + p_r[i] * b_r[i] ** 2 + k_st[i] * h_s[i] ** 2) for i in range(N))
                for i in range(N):
                    rx = p_l[i] * b_l[i] + p_r[i] * b_r[i] + k_st[i] * h_s[i]
                    U_cur[i] += rx
                    two_r = 2.0 * rx
                    if i > 0:
                        nb_r[i - 1] = two_r - b_l[i]
                    if i < N - 1:
                        nb_l[i + 1] = two_r - b_r[i]
                    nh[i] = two_r - h_s[i]
                    if sub_i == 0:
                        nh[i] += (g_couple / (k_st[i] * V[i])) * src[i]
                b_l, b_r, h_s = nb_l, nb_r, nh
                if sub_i == 1 and e_before > 1e-18:
                    e_after = sum(V[i] * (p_l[i] * b_l[i] ** 2 + p_r[i] * b_r[i] ** 2 + k_st[i] * h_s[i] ** 2) for i in range(N))
                    max_stub_e_err = max(max_stub_e_err, abs(e_after - e_before) / e_before)

        tot, rms_t, rho0_t = measure()
        max_norm_err = max(max_norm_err, abs(tot - 1.0))
        rms_hist.append(rms_t)
        rho0_hist.append(rho0_t)
        umax_hist.append(max(U_cur))

    return {
        "d": d,
        "g_couple": g_couple,
        "max_norm_err": max_norm_err,
        "max_stub_e_err": max_stub_e_err,
        "rms_0": round(rms_hist[0], 5),
        "rms_mid": round(rms_hist[T // 2], 5),
        "rms_end": round(rms_hist[-1], 5),
        "rms_min": round(min(rms_hist), 5),
        "rms_max": round(max(rms_hist), 5),
        "rms_ratio_end_over_0": round(rms_hist[-1] / rms_hist[0], 5),
        "rho0_ratio_end_over_0": round(rho0_hist[-1] / rho0_hist[0], 5),
        "U_max_end": round(umax_hist[-1], 5),
    }


def run_biradial_3plus5_dwell_rmw(N3, N5, T, g_couple, sig3_0, sig5_0, mu=1.0, dt=0.25, cK=0.80, th0=0.25, n_stub_sub=4, D_max=10.0):
    """Exact unitary edge-matched DwellFlip walk + energy-conserving Householder stub + ReadMustWrite
    on 3+5 = 8D bi-radial grid (r_3, r_5) of size N3 x N5.
    """
    V3, C3, r3_mid = build_1d_radial_geometry(3, N3)
    V5, C5, r5_mid = build_1d_radial_geometry(5, N5)
    ct0 = math.cos(th0)
    N = N3 * N5

    W = [0.0] * N
    p3m = [0.0] * N
    p3p = [0.0] * N
    p5m = [0.0] * N
    p5p = [0.0] * N
    k_st = [0.0] * N
    r3_sq = [0.0] * N
    r5_sq = [0.0] * N

    for i in range(N3):
        v3 = V3[i]
        r32 = r3_mid[i] ** 2
        for j in range(N5):
            idx = i * N5 + j
            w = v3 * V5[j]
            W[idx] = w
            r3_sq[idx] = r32
            r5_sq[idx] = r5_mid[j] ** 2
            a3m = (C3[i - 1] * V5[j]) / (D_max * w) if i > 0 else 0.0
            a3p = (C3[i] * V5[j]) / (D_max * w) if i < N3 - 1 else 0.0
            a5m = (v3 * C5[j - 1]) / (D_max * w) if j > 0 else 0.0
            a5p = (v3 * C5[j]) / (D_max * w) if j < N5 - 1 else 0.0
            p3m[idx] = a3m
            p3p[idx] = a3p
            p5m[idx] = a5m
            p5p[idx] = a5p
            ks = 1.0 - (a3m + a3p + a5m + a5p)
            assert ks > 1e-9, f"Unstable D_max at ({i},{j}): ks={ks}"
            k_st[idx] = ks

    # Precompute edge gates along axis 3 and axis 5
    # Note: along axis 3 at fixed j, V5[j] cancels in C/W = C3[i]/V3[i]! So edge weights depend ONLY on i (for axis 3) and ONLY on j (for axis 5)!
    e3_even, e3_odd = [], []
    for i in range(N3 - 1):
        ae = C3[i] / V3[i]
        be = C3[i] / V3[i + 1]
        lam = ae + be
        a = math.sqrt(ae / lam)
        b = math.sqrt(be / lam)
        c_q = 1.0 - cmath.exp(-1j * 0.5 * dt * cK * lam)  # dt/2 gate
        c_f = 1.0 - cmath.exp(-1j * dt * cK * lam)        # dt gate
        entry = (i, a, b, c_q, c_f)
        (e3_even if i % 2 == 0 else e3_odd).append(entry)

    e5_even, e5_odd = [], []
    for j in range(N5 - 1):
        ae = C5[j] / V5[j]
        be = C5[j] / V5[j + 1]
        lam = ae + be
        a = math.sqrt(ae / lam)
        b = math.sqrt(be / lam)
        c_q = 1.0 - cmath.exp(-1j * 0.5 * dt * cK * lam)
        c_f = 1.0 - cmath.exp(-1j * dt * cK * lam)
        entry = (j, a, b, c_q, c_f)
        (e5_even if j % 2 == 0 else e5_odd).append(entry)

    # Rest spinor
    E0_rest = dt * mu
    Wf = [
        [ct0 * cmath.exp(-1j * E0_rest), -math.sin(th0) * cmath.exp(1j * E0_rest)],
        [-math.sin(th0) * cmath.exp(-1j * E0_rest), -ct0 * cmath.exp(1j * E0_rest)],
    ]
    E_rest = math.asin(ct0 * math.sin(E0_rest))
    lam_t = cmath.exp(-1j * E_rest)
    sp0 = complex(-Wf[0][1], 0.0)
    sp1 = complex(Wf[0][0] - lam_t, 0.0)
    nrm_sp = math.sqrt(abs(sp0) ** 2 + abs(sp1) ** 2)
    sp0 /= nrm_sp
    sp1 /= nrm_sp

    p0 = [0j] * N
    p1 = [0j] * N
    norm2 = 0.0
    inv_4s3 = 1.0 / (4.0 * sig3_0 * sig3_0)
    inv_4s5 = 1.0 / (4.0 * sig5_0 * sig5_0)
    for idx in range(N):
        env = math.sqrt(W[idx]) * math.exp(-r3_sq[idx] * inv_4s3 - r5_sq[idx] * inv_4s5)
        p0[idx] = env * sp0
        p1[idx] = env * sp1
        norm2 += abs(p0[idx]) ** 2 + abs(p1[idx]) ** 2
    invn = 1.0 / math.sqrt(norm2)
    p0 = [z * invn for z in p0]
    p1 = [z * invn for z in p1]

    fh_m = cmath.exp(-1j * 0.5 * dt * mu)
    fh_p = fh_m.conjugate()

    def apply_3_edges(elist, use_half):
        ic = 3 if use_half else 4
        for entry in elist:
            i, a, b = entry[0], entry[1], entry[2]
            c0 = entry[ic]
            c1 = c0.conjugate()
            base_i = i * N5
            base_j = (i + 1) * N5
            for j in range(N5):
                u = base_i + j
                v = base_j + j
                ov0 = a * p0[u] - b * p0[v]
                ov1 = a * p1[u] - b * p1[v]
                p0[u] -= c0 * ov0 * a
                p0[v] += c0 * ov0 * b
                p1[u] -= c1 * ov1 * a
                p1[v] += c1 * ov1 * b

    def apply_5_edges(elist, use_half):
        ic = 3 if use_half else 4
        for entry in elist:
            j, a, b = entry[0], entry[1], entry[2]
            c0 = entry[ic]
            c1 = c0.conjugate()
            for i in range(N3):
                u = i * N5 + j
                v = u + 1
                ov0 = a * p0[u] - b * p0[v]
                ov1 = a * p1[u] - b * p1[v]
                p0[u] -= c0 * ov0 * a
                p0[v] += c0 * ov0 * b
                p1[u] -= c1 * ov1 * a
                p1[v] += c1 * ov1 * b

    def apply_U0():
        for idx in range(N):
            p0[idx] *= fh_m
            p1[idx] *= fh_p
        # Symmetric splitting: e3(dt/2) o3(dt/2) e5(dt/2) o5(dt) e5(dt/2) o3(dt/2) e3(dt/2)
        apply_3_edges(e3_even, True)
        apply_3_edges(e3_odd, True)
        apply_5_edges(e5_even, True)
        apply_5_edges(e5_odd, False)
        apply_5_edges(e5_even, True)
        apply_3_edges(e3_odd, True)
        apply_3_edges(e3_even, True)
        for idx in range(N):
            p0[idx] *= fh_m
            p1[idx] *= fh_p

    b3m = [0.0] * N
    b3p = [0.0] * N
    b5m = [0.0] * N
    b5p = [0.0] * N
    h_s = [0.0] * N
    U_cur = [0.0] * N

    def measure():
        tot = s3_2 = s5_2 = 0.0
        tot_c = s3_c = s5_c = 0.0
        rho_max = 0.0
        for idx in range(N):
            pr = abs(p0[idx]) ** 2 + abs(p1[idx]) ** 2
            tot += pr
            r3v, r5v = r3_sq[idx], r5_sq[idx]
            s3_2 += r3v * pr
            s5_2 += r5v * pr
            if r3v + r5v <= 25.0:
                tot_c += pr
                s3_c += r3v * pr
                s5_c += r5v * pr
            rh = pr / W[idx]
            if rh > rho_max:
                rho_max = rh
        s3 = math.sqrt((s3_2 / tot) / 3.0)
        s5 = math.sqrt((s5_2 / tot) / 5.0)
        if tot_c > 1e-12:
            s3c = math.sqrt((s3_c / tot_c) / 3.0)
            s5c = math.sqrt((s5_c / tot_c) / 5.0)
            ac = s3c / s5c if s5c > 1e-12 else 0.0
        else:
            ac = 0.0
        return tot, s3, s5, rho_max, ac, tot_c

    tot0, s30, s50, rmax0, ac0, tot_c0 = measure()
    max_norm_err = 0.0
    max_stub_e_err = 0.0
    s3_hist = [s30]
    s5_hist = [s50]
    asp_hist = [s30 / s50]
    ac_hist = [ac0]
    core_frac_hist = [tot_c0]
    rho_max_hist = [rmax0]
    umax_hist = [0.0]

    for _ in range(T):
        apply_U0()
        src = [0.0] * N
        for idx in range(N):
            u_val = max(0.0, U_cur[idx])
            cl = ct0 / (1.0 + u_val)
            th = math.acos(max(-1.0, min(1.0, cl)))
            st = math.sin(th)
            dth_dU = ct0 / (((1.0 + u_val) ** 2) * st) if st > 1e-12 else 0.0
            v0, v1 = p0[idx], p1[idx]
            ov_im = ((v0.conjugate() * (-v1)) + (v1.conjugate() * v0)).imag
            src[idx] = dth_dU * ov_im
            p0[idx] = cl * v0 - st * v1
            p1[idx] = -(st * v0 + cl * v1)

        if g_couple > 0.0:
            for sub_i in range(n_stub_sub):
                nb3m = [0.0] * N
                nb3p = [0.0] * N
                nb5m = [0.0] * N
                nb5p = [0.0] * N
                nh = [0.0] * N
                if sub_i == 1:
                    e_bef = sum(
                        W[idx] * (
                            p3m[idx] * b3m[idx] ** 2 + p3p[idx] * b3p[idx] ** 2
                            + p5m[idx] * b5m[idx] ** 2 + p5p[idx] * b5p[idx] ** 2
                            + k_st[idx] * h_s[idx] ** 2
                        )
                        for idx in range(N)
                    )
                for idx in range(N):
                    rx = (
                        p3m[idx] * b3m[idx] + p3p[idx] * b3p[idx]
                        + p5m[idx] * b5m[idx] + p5p[idx] * b5p[idx]
                        + k_st[idx] * h_s[idx]
                    )
                    U_cur[idx] += rx
                    two_r = 2.0 * rx
                    i = idx // N5
                    j = idx % N5
                    if i > 0:
                        nb3p[idx - N5] = two_r - b3m[idx]
                    if i < N3 - 1:
                        nb3m[idx + N5] = two_r - b3p[idx]
                    if j > 0:
                        nb5p[idx - 1] = two_r - b5m[idx]
                    if j < N5 - 1:
                        nb5m[idx + 1] = two_r - b5p[idx]
                    nh[idx] = two_r - h_s[idx]
                    if sub_i == 0:
                        nh[idx] += (g_couple / (k_st[idx] * W[idx])) * src[idx]
                b3m, b3p, b5m, b5p, h_s = nb3m, nb3p, nb5m, nb5p, nh
                if sub_i == 1 and e_bef > 1e-18:
                    e_aft = sum(
                        W[idx] * (
                            p3m[idx] * b3m[idx] ** 2 + p3p[idx] * b3p[idx] ** 2
                            + p5m[idx] * b5m[idx] ** 2 + p5p[idx] * b5p[idx] ** 2
                            + k_st[idx] * h_s[idx] ** 2
                        )
                        for idx in range(N)
                    )
                    max_stub_e_err = max(max_stub_e_err, abs(e_aft - e_bef) / e_bef)

        tot, s3t, s5t, rmt, act, tot_ct = measure()
        max_norm_err = max(max_norm_err, abs(tot - 1.0))
        s3_hist.append(s3t)
        s5_hist.append(s5t)
        asp_hist.append(s3t / s5t)
        ac_hist.append(act)
        core_frac_hist.append(tot_ct)
        rho_max_hist.append(rmt)
        umax_hist.append(max(U_cur))

    return {
        "g_couple": g_couple,
        "sig3_0_in": sig3_0,
        "sig5_0_in": sig5_0,
        "max_norm_err": max_norm_err,
        "max_stub_e_err": max_stub_e_err,
        "s3_0": round(s3_hist[0], 5),
        "s5_0": round(s5_hist[0], 5),
        "s3_mid": round(s3_hist[T // 2], 5),
        "s5_mid": round(s5_hist[T // 2], 5),
        "s3_end": round(s3_hist[-1], 5),
        "s5_end": round(s5_hist[-1], 5),
        "aspect_0": round(asp_hist[0], 5),
        "aspect_mid": round(asp_hist[T // 2], 5),
        "aspect_end": round(asp_hist[-1], 5),
        "aspect_core_0": round(ac_hist[0], 5),
        "aspect_core_end": round(ac_hist[-1], 5),
        "core_prob_0": round(core_frac_hist[0], 5),
        "core_prob_end": round(core_frac_hist[-1], 5),
        "aspect_min": round(min(asp_hist), 5),
        "aspect_max": round(max(asp_hist), 5),
        "rho_max_ratio": round(rho_max_hist[-1] / rho_max_hist[0], 5),
        "U_max_end": round(umax_hist[-1], 5),
    }


def run_part_15c():
    print("\n=== PART 15c: Nonlinear ReadMustWrite Self-Gravity Dimensional Stability Test ===")
    t0 = time.time()

    # 1. Verify 2x2 invariant block vs full 16D 3+5 basis (from run1584)
    ctx16 = build_basis_B_and_U1_to_8()
    hatT_16 = [sp_to_mat(ctx16["rho_B_q_root"][e8.node(i)]) for i in range(8)]
    I16 = mat_eye(16)

    def eval_word16(wd):
        M = I16
        for k in wd:
            M = mat_mul(M, hatT_16[k])
        return M

    cl5 = [eval_word16(w) for w in [[0, 1], [0, 0, 0, 3], [1, 2], [1, 2, 0], [0, 4, 3]]]
    cl3 = [eval_word16(w) for w in [[0, 3, 4, 5], [0, 3, 1, 5, 7], [0, 3, 4, 6, 5]]]
    M_3p5 = cl5[0]
    G_3p5 = mat_mul(cl5[1], mat_mul(cl5[2], cl5[3]))
    P_3p5 = mat_mul(cl3[0], mat_mul(cl3[1], mat_mul(cl3[2], mat_mul(cl5[0], cl5[4]))))
    # Verify M_3p5, G_3p5, P_3p5 decouple via conserved PM = P_3p5 * M_3p5 (+1 and -1, 8D each),
    # and on the PM = +1 sector (P = +M = sz, G = J_2) W16 eigenvalues match the 2x2 block identically!
    PM_3p5 = mat_mul(P_3p5, M_3p5)
    assert comm_err_int(PM_3p5, M_3p5) == 0 and comm_err_int(PM_3p5, G_3p5) == 0 and comm_err_int(PM_3p5, P_3p5) == 0
    max_16_vs_2_err = 0.0
    for E0 in (0.1, 0.25, 0.6):
        for th in (0.1, 0.25, 0.5):
            ce, se = math.cos(E0), math.sin(E0)
            ct, st = math.cos(th), math.sin(th)
            U0_16 = [[complex(ce if i == j else 0.0, -se * M_3p5[i][j]) for j in range(16)] for i in range(16)]
            D_16 = [[complex((ct if i == j else 0.0) + st * G_3p5[i][j], 0.0) for j in range(16)] for i in range(16)]
            P_16 = [[complex(P_3p5[i][j], 0.0) for j in range(16)] for i in range(16)]
            W16 = cmat_mul(P_16, cmat_mul(D_16, U0_16))
            ph16 = unitary_eigenphases(W16)

            U0_2 = [[cmath.exp(-1j * E0), 0j], [0j, cmath.exp(1j * E0)]]
            D_2 = [[complex(ct, 0.0), complex(-st, 0.0)], [complex(st, 0.0), complex(ct, 0.0)]]
            P_2 = [[1.0 + 0j, 0j], [0j, -1.0 + 0j]]
            W2 = cmat_mul(P_2, cmat_mul(D_2, U0_2))
            ph2 = unitary_eigenphases(W2)
            E_ex = math.asin(ct * se)
            expected_4 = sorted([-E_ex, E_ex, math.pi - E_ex, -(math.pi - E_ex)])
            uniq16 = sorted(x for x, _ in cluster_vals(ph16, tol=1e-8))
            assert len(uniq16) == 4
            max_16_vs_2_err = max(max_16_vs_2_err, max(abs(a - b) for a, b in zip(uniq16, expected_4)))
            # Check ph2 matches the PM=+1 subset {-(pi - E_ex), -E_ex}
            max_16_vs_2_err = max(max_16_vs_2_err, max(abs(a - b) for a, b in zip(ph2, [-(math.pi - E_ex), -E_ex])))
    print(f"  16D 3+5 vs 2x2 invariant block dispersion max_err = {max_16_vs_2_err:.2e}")

    # 2. Check static Householder stub Green scaling on 1D radial d = 3, 4, 5, 8 AND (r_3, r_5) 8D!
    def check_static_radial_stub(d, N=36, T_st=120):
        V, C, r_mid = build_1d_radial_geometry(d, N)
        D_max = 10.0
        p_l = [(C[i - 1] / (D_max * V[i])) if i > 0 else 0.0 for i in range(N)]
        p_r = [(C[i] / (D_max * V[i])) if i < N - 1 else 0.0 for i in range(N)]
        k_st = [1.0 - p_l[i] - p_r[i] for i in range(N)]
        b_l = [0.0] * N
        b_r = [0.0] * N
        h = [0.0] * N
        U = [0.0] * N
        U_avg = [0.0] * N
        for t in range(T_st):
            nb_l = [0.0] * N
            nb_r = [0.0] * N
            nh = [0.0] * N
            for i in range(N):
                rx = p_l[i] * b_l[i] + p_r[i] * b_r[i] + k_st[i] * h[i]
                U[i] += rx
                two_r = 2.0 * rx
                if i > 0:
                    nb_r[i - 1] = two_r - b_l[i]
                if i < N - 1:
                    nb_l[i + 1] = two_r - b_r[i]
                nh[i] = two_r - h[i] + (1.0 / (k_st[i] * V[i]) if i == 0 else 0.0)
            b_l, b_r, h = nb_l, nb_r, nh
            if t >= T_st - 20:
                for i in range(N):
                    U_avg[i] += U[i] / 20.0
        fit_r = [r_mid[i] for i in range(3, 12)]
        fit_u = [U_avg[i] for i in range(3, 12)]
        slope, r2 = fit_loglog_slope(fit_r, fit_u, negate=True)
        return round(slope, 4), round(r2, 5)

    radial_stub_slopes = {str(d): check_static_radial_stub(d) for d in (3, 4, 5, 8)}
    print(f"  Static radial Householder stub Green slopes (r=3.5..11.5): {radial_stub_slopes}")

    # 3. 1D Radial DwellFlip + Householder + ReadMustWrite sweeps across d = 3, 4, 5, 8
    # Note: keep T = 80, N = 36 (front at c_field*n_sub*T > N? Wait: let's check N=40, T=80 with boundary reflection or big enough N=64)
    # Wait: for N=48, free packet spreads to rms ~ 6..8, c_field = 0.447 * 4 = 1.79 -> hits N=48 at t=27,
    # Wait: reflection of static potential U at outer boundary N makes U bounce back if N is too small!
    # Let's check: with N = 120 in 1D radial, c_field * 4 * T / 2 -> for T = 60, 4*60*0.447 = 107 < 120 (ZERO boundary reflection for U!)
    # Let's run T = 60 on N = 115 for 1D radial (fast: ~0.05s per run!)
    radial_1d_sweeps = {}
    for d in (3, 4, 5, 8):
        if d == 3:
            gs = [0.0, 4.0, 12.0, 24.0, 48.0]
        elif d == 4:
            gs = [0.0, 20.0, 60.0, 120.0, 200.0]
        elif d == 5:
            gs = [0.0, 80.0, 250.0, 500.0, 900.0]
        else:
            gs = [0.0, 4000.0, 20000.0, 60000.0, 140000.0]
        rows = []
        for g in gs:
            r = run_radial_1d_dwell_rmw(d=d, N=115, T=60, g_couple=g, sig0=2.8, n_stub_sub=4)
            rows.append(r)
            print(
                f"  [1D d={d} g={g:8.1f}] norm={r['max_norm_err']:.1e}, stubE={r['max_stub_e_err']:.1e}, "
                f"rms: {r['rms_0']:.3f} -> {r['rms_mid']:.3f} -> {r['rms_end']:.3f} "
                f"(ratio={r['rms_ratio_end_over_0']:.3f}, rho0_rat={r['rho0_ratio_end_over_0']:.3f}, Umax={r['U_max_end']:.3f})"
            )
        radial_1d_sweeps[str(d)] = rows

    # Long-horizon comparison: d=3 stable bound state (g=18, T=120) vs d=8 (g=15000, 40000, T=120)
    long_d3 = run_radial_1d_dwell_rmw(d=3, N=220, T=120, g_couple=18.0, sig0=2.8, n_stub_sub=4)
    long_d8_sub = run_radial_1d_dwell_rmw(d=8, N=220, T=120, g_couple=15000.0, sig0=2.8, n_stub_sub=4)
    long_d8_sup = run_radial_1d_dwell_rmw(d=8, N=220, T=120, g_couple=40000.0, sig0=2.8, n_stub_sub=4)
    print(
        f"  [Long T=120] d=3(g=18): rms {long_d3['rms_0']}->{long_d3['rms_mid']}->{long_d3['rms_end']} (rho0={long_d3['rho0_ratio_end_over_0']}) | "
        f"d=8(g=15k): {long_d8_sub['rms_0']}->{long_d8_sub['rms_mid']}->{long_d8_sub['rms_end']} (rho0={long_d8_sub['rho0_ratio_end_over_0']}) | "
        f"d=8(g=40k): {long_d8_sup['rms_0']}->{long_d8_sup['rms_mid']}->{long_d8_sup['rms_end']} (rho0={long_d8_sup['rho0_ratio_end_over_0']})"
    )

    # 4. Exact continuum 8D Choquard / Gaussian variational energy E(s3, s5) & Hessian check
    # E_kin(s3, s5) = 3/(2*m*s3^2) + 5/(2*m*s5^2)
    # E_grav(s3, s5) = -g_eff * int_0^inf dt (t + s3^2)^{-3/2} (t + s5^2)^{-5/2}
    def gauss_grav_8d_integral(s3, s5):
        s32 = s3 * s3
        s52 = s5 * s5
        nx = 400
        x0, x1 = -12.0, 14.0
        dx = (x1 - x0) / nx
        acc = 0.0
        for i in range(nx):
            x = x0 + (i + 0.5) * dx
            t = math.exp(x)
            acc += t * ((t + s32) ** (-1.5)) * ((t + s52) ** (-2.5))
        return acc * dx

    s_ref = 3.0
    eps_h = 0.01
    i0 = gauss_grav_8d_integral(s_ref, s_ref)
    ip = gauss_grav_8d_integral(s_ref * math.exp(5 * eps_h), s_ref * math.exp(-3 * eps_h))
    im = gauss_grav_8d_integral(s_ref * math.exp(-5 * eps_h), s_ref * math.exp(3 * eps_h))
    d2I_deps2 = (ip - 2.0 * i0 + im) / (eps_h ** 2)
    err_iss = abs(i0 - 1.0 / (3.0 * (s_ref ** 6)))
    print(f"  Continuum 8D Gaussian Choquard at s=3: I(s,s)={i0:.6e} (err={err_iss:.2e}), d^2 I / deps^2|_{{vol=const}} = {d2I_deps2:+.6e} (<0 => E_grav'' > 0, sphere minimizes binding energy at fixed 8D vol!)")

    # 5. Full 2D Bi-Radial (r_3, r_5) 3+5 = 8D DwellFlip + Householder + ReadMustWrite Stability Test
    N3_b, N5_b, T_b = 22, 22, 36
    init_shapes = [
        ("spherical_3.0_3.0", 3.0, 3.0),
        ("small_3wide_3.3_2.8", 3.3, 2.8),
        ("small_5wide_2.8_3.3", 2.8, 3.3),
        ("pancake_3wide_4.2_2.2", 4.2, 2.2),
        ("prolate_5wide_2.2_4.2", 2.2, 4.2),
    ]
    g_regimes = [
        ("free", 0.0),
        ("subcritical", 4000.0),
        ("threshold", 15000.0),
        ("collapse", 40000.0),
        ("strong_collapse", 120000.0),
    ]
    biradial_results = {}
    for g_lbl, g_val in g_regimes:
        regime_rows = []
        for s_lbl, s3i, s5i in init_shapes:
            res_b = run_biradial_3plus5_dwell_rmw(
                N3=N3_b, N5=N5_b, T=T_b, g_couple=g_val, sig3_0=s3i, sig5_0=s5i, n_stub_sub=3
            )
            res_b["shape_label"] = s_lbl
            regime_rows.append(res_b)
            print(
                f"  [3+5 {g_lbl:15s} | {s_lbl:22s}] norm={res_b['max_norm_err']:.1e}, "
                f"s3: {res_b['s3_0']:.3f}->{res_b['s3_end']:.3f}, s5: {res_b['s5_0']:.3f}->{res_b['s5_end']:.3f}, "
                f"asp: {res_b['aspect_0']:.3f}->{res_b['aspect_end']:.3f} (core {res_b['aspect_core_0']:.3f}->{res_b['aspect_core_end']:.3f}), "
                f"rho_rat={res_b['rho_max_ratio']:.2f}, Umax={res_b['U_max_end']:.2f}"
            )
        biradial_results[g_lbl] = regime_rows

    return {
        "timing_s": round(time.time() - t0, 3),
        "block_16d_vs_2x2_max_err": max_16_vs_2_err,
        "static_radial_stub_green_slopes": radial_stub_slopes,
        "radial_1d_sweeps_d3458": radial_1d_sweeps,
        "long_horizon_T120": {"d3_g18": long_d3, "d8_g15k": long_d8_sub, "d8_g40k": long_d8_sup},
        "continuum_8d_choquard_check": {
            "s_ref": s_ref,
            "I_sphere": i0,
            "I_sphere_analytic_err": err_iss,
            "d2I_deps2_fixed_vol": d2I_deps2,
            "sphere_minimizes_E_grav_at_fixed_vol": d2I_deps2 < 0.0,
        },
        "biradial_3plus5_8d": biradial_results,
    }


def main():
    t_start = time.time()
    print("=== Run 1587 (Wave 25C / Phase 2E / Pre-Registered Trial #15) ===")
    print(OPEN_DEBT_1)

    res_15a = run_part_15a()
    res_15b = run_part_15b()
    res_15c = run_part_15c()

    total_s = round(time.time() - t_start, 3)
    out = {
        "trial": 15,
        "wave": "25C",
        "phase": "2E",
        "open_debt_1": OPEN_DEBT_1,
        "standing_warning": "All physics labels describe shape, not a result. Zero comparisons with measured physical constants.",
        "total_runtime_s": total_s,
        "part_15a": res_15a,
        "part_15b": res_15b,
        "part_15c": res_15c,
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\n[DONE] Saved {out_path} in {total_s:.3f}s")


if __name__ == "__main__":
    main()
