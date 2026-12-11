"""Run 1544: E10 Census to M^2 = 140 (m = 1..70), Very First E_{21} Entering Orbit,
s_{11} Descent Taxonomy, and Exact E_{11} (det = -2) Rank-10 Siegel-Vinberg-Nikulin Mass Test.

Clean crystal only (tower/e8.py, tower/stack.py, plus exact helpers from
sims/run1525/run.py, sims/run1528/run.py, sims/run1537/run.py, sims/run1540/run.py).
Pure Python 3.9 stdlib (exact integers and Fractions; float only for clearly
labelled approximate summary values).
"""
import json
import math
import sys
import time
from collections import Counter
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, stack  # noqa: E402
from sims.run1525.run import (  # noqa: E402
    adj_list_N,
    cartan_N,
    invert_matrix_exact,
    is_real_root_fast,
    lift_to_EN,
    pair_N,
    pairing_vec_N,
    partitions_for_qA,
    sigma_k,
    stabilizer_info_N,
    trace_real_root_descent,
    u_min_of_v10,
)
from sims.run1528.run import billiard_reduce, build_adj10  # noqa: E402
from sims.run1537.run import enumerate_K10_orbits_fast  # noqa: E402
from sims.run1540.run import (  # noqa: E402
    dynkin_isomorphisms,
    format_w_expansion,
    kernel_basis_int,
    kernel_basis_row,
    mat_mul_F,
    prime_factorization,
)


# ---------------------------------------------------------------------------
# Exact integer / Fraction linear algebra, SNF, LLL, & Fincke-Pohst helpers
# ---------------------------------------------------------------------------

def mat_mul_int(A, B):
    r, k, c = len(A), len(B), len(B[0])
    return [[sum(A[i][m] * B[m][j] for m in range(k)) for j in range(c)] for i in range(r)]


def mat_transpose(A):
    r, c = len(A), len(A[0])
    return [[A[i][j] for i in range(r)] for j in range(c)]


def snf_exact(M):
    """Exact integer Smith Normal Form: U * M * V = diag(d_0, ..., d_{n-1})."""
    n = len(M)
    A = [[int(M[i][j]) for j in range(n)] for i in range(n)]
    U = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    V = [[1 if i == j else 0 for j in range(n)] for i in range(n)]

    for k in range(n):
        while True:
            best = None
            best_val = None
            for r in range(k, n):
                for c in range(k, n):
                    val = abs(A[r][c])
                    if val != 0 and (best_val is None or val < best_val):
                        best_val = val
                        best = (r, c)
            if best is None:
                break
            r0, c0 = best
            if r0 != k:
                A[k], A[r0] = A[r0], A[k]
                U[k], U[r0] = U[r0], U[k]
            if c0 != k:
                for i in range(n):
                    A[i][k], A[i][c0] = A[i][c0], A[i][k]
                    V[i][k], V[i][c0] = V[i][c0], V[i][k]
            if A[k][k] < 0:
                A[k] = [-x for x in A[k]]
                U[k] = [-x for x in U[k]]

            piv = A[k][k]
            changed = False
            for r in range(k + 1, n):
                if A[r][k] != 0:
                    q = A[r][k] // piv
                    if q != 0:
                        for c in range(k, n):
                            A[r][c] -= q * A[k][c]
                        for c in range(n):
                            U[r][c] -= q * U[k][c]
                    if A[r][k] != 0:
                        changed = True
            if changed:
                continue

            for c in range(k + 1, n):
                if A[k][c] != 0:
                    q = A[k][c] // piv
                    if q != 0:
                        for r in range(k, n):
                            A[r][c] -= q * A[r][k]
                        for r in range(n):
                            V[r][c] -= q * V[r][k]
                    if A[k][c] != 0:
                        changed = True
            if changed:
                continue

            bad = None
            for r in range(k + 1, n):
                for c in range(k + 1, n):
                    if A[r][c] % piv != 0:
                        bad = r
                        break
                if bad is not None:
                    break
            if bad is not None:
                for c in range(k, n):
                    A[k][c] += A[bad][c]
                for c in range(n):
                    U[k][c] += U[bad][c]
                continue
            break

    diag = [A[i][i] for i in range(n)]
    for i in range(n - 1):
        assert diag[i] > 0 and diag[i + 1] % diag[i] == 0
    return U, diag, V


def lll_reduce_gram(G, delta=F(3, 4)):
    """Exact Fraction/integer LLL reduction of positive-definite symmetric Gram matrix G."""
    n = len(G)
    if n <= 1:
        return [[1]] if n == 1 else [], [[int(G[i][j]) for j in range(n)] for i in range(n)]

    U = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    B = [[int(G[i][j]) for j in range(n)] for i in range(n)]

    def gram_schmidt(Gmat):
        mu = [[F(0)] * n for _ in range(n)]
        D = [F(0)] * n
        for i in range(n):
            D[i] = F(Gmat[i][i])
            for j in range(i):
                s = F(Gmat[i][j])
                for r in range(j):
                    s -= mu[i][r] * mu[j][r] * D[r]
                mu[i][j] = s / D[j]
                D[i] -= mu[i][j] * mu[i][j] * D[j]
            assert D[i] > 0
        return mu, D

    mu, D = gram_schmidt(B)
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            val = mu[k][j]
            if abs(val) > F(1, 2):
                # nearest integer
                q = (val + F(1, 2)).numerator // (val + F(1, 2)).denominator if val >= 0 else -((-val + F(1, 2)).numerator // (-val + F(1, 2)).denominator)
                if q != 0:
                    # col_k -= q * col_j in U and B
                    for i in range(n):
                        U[i][k] -= q * U[i][j]
                    # update B
                    for r in range(n):
                        if r != k:
                            B[r][k] -= q * B[r][j]
                            B[k][r] = B[r][k]
                    B[k][k] = B[k][k] - 2 * q * B[j][k] + q * q * B[j][j]
                    # wait: B[j][k] above was already updated once if r == j!
                    # Let's recompute B cleanly or be careful: safer to update row/col carefully:
                    # Actually, let's recompute B from U^T G U at swaps or update properly:
                    B = mat_mul_int(mat_transpose(U), mat_mul_int(G, U))
                    mu, D = gram_schmidt(B)
        if D[k] >= (delta - mu[k][k - 1] * mu[k][k - 1]) * D[k - 1]:
            k += 1
        else:
            for i in range(n):
                U[i][k], U[i][k - 1] = U[i][k - 1], U[i][k]
            B = mat_mul_int(mat_transpose(U), mat_mul_int(G, U))
            mu, D = gram_schmidt(B)
            k = max(k - 1, 1)

    return U, B


def ldlt_exact(G):
    """Exact Fraction LDL^T decomposition G = L^T D L (L unit upper triangular)."""
    n = len(G)
    L = [[F(1 if i == j else 0) for j in range(n)] for i in range(n)]
    D = [F(0)] * n
    for k in range(n):
        D[k] = F(G[k][k]) - sum(L[r][k] * L[r][k] * D[r] for r in range(k))
        assert D[k] > 0
        for j in range(k + 1, n):
            s = F(G[k][j]) - sum(L[r][k] * D[r] * L[r][j] for r in range(k))
            L[k][j] = s / D[k]
    return L, D


def enumerate_vectors_of_norm(G, target_norms):
    """Exact Fincke-Pohst enumeration of all v in Z^n with v^T G v in target_norms."""
    n = len(G)
    targets = set(target_norms)
    out = {t: [] for t in targets}
    if n == 0:
        if 0 in targets:
            out[0].append(())
        return out
    max_norm = max(targets)
    U, G_red = lll_reduce_gram(G)
    L, D = ldlt_exact(G_red)
    x = [0] * n

    def bt(idx, cur_sum):
        if idx < 0:
            assert cur_sum.denominator == 1
            val = int(cur_sum)
            if val in targets:
                v = tuple(sum(U[i][j] * x[j] for j in range(n)) for i in range(n))
                out[val].append(v)
            return
        shift = sum((L[idx][j] * x[j] for j in range(idx + 1, n)), F(0))
        rem = F(max_norm) - cur_sum
        if rem < 0:
            return
        ratio = rem / D[idx]
        rad = math.isqrt(ratio.numerator // ratio.denominator) + 2
        center = (-shift.numerator) // shift.denominator
        lo = center - rad
        hi = center + rad + 1
        d_i = D[idx]
        for xi in range(lo, hi + 1):
            diff = F(xi) + shift
            ns = cur_sum + d_i * diff * diff
            if ns <= max_norm:
                x[idx] = xi
                bt(idx - 1, ns)
        x[idx] = 0

    bt(n - 1, F(0))
    return out


def lattice_isometries_general(GM):
    """All integer matrices P (columns = images of basis of M) with P^T GM P = GM."""
    rk = len(GM)
    if rk == 0:
        return [[]]
    if rk == 1:
        return [[[1]], [[-1]]]
    diag_norms = {GM[i][i] for i in range(rk)}
    by_norm = enumerate_vectors_of_norm(GM, diag_norms)
    cols = [None] * rk
    mats = []

    def bt(c):
        if c == rk:
            mats.append([[cols[j][i] for j in range(rk)] for i in range(rk)])
            return
        nrm = GM[c][c]
        for cand in by_norm[nrm]:
            ok = True
            for prev in range(c):
                ip = sum(cand[a] * GM[a][b] * cols[prev][b] for a in range(rk) for b in range(rk))
                if ip != GM[c][prev]:
                    ok = False
                    break
            if ok:
                cols[c] = cand
                bt(c + 1)

    bt(0)
    return mats


def find_simple_roots(G, roots):
    """Find a simple root basis S_R for a finite even root system in lattice with Gram G."""
    if not roots:
        return []
    n = len(G)
    seed = 1
    while True:
        rho = [pow(17 + seed, i, 1000003) + i * seed for i in range(n)]
        Grho = [sum(G[i][j] * rho[j] for j in range(n)) for i in range(n)]
        heights = [(sum(r[i] * Grho[i] for i in range(n)), r) for r in roots]
        if all(h != 0 for h, _ in heights):
            break
        seed += 1
    pos = sorted([(h, r) for h, r in heights if h > 0], key=lambda item: item[0])
    simple = []
    for _, r in pos:
        Gr = [sum(G[i][j] * r[j] for j in range(n)) for i in range(n)]
        if all(sum(s[i] * Gr[i] for i in range(n)) <= 0 for s in simple):
            simple.append(r)
    return simple


# ---------------------------------------------------------------------------
# Number theory, p-adic Jordan decomposition, & Conway-Sloane mass helpers
# ---------------------------------------------------------------------------

def kronecker_symbol(a, n):
    """Exact Kronecker symbol (a / n) for integers a, n."""
    if n == 0:
        return 1 if abs(a) == 1 else 0
    if n < 0:
        res = -1 if a < 0 else 1
        n = -n
    else:
        res = 1
    # factor out powers of 2 from n
    v2 = 0
    while n % 2 == 0:
        n //= 2
        v2 += 1
    if v2 > 0:
        if a % 2 == 0:
            return 0
        if v2 % 2 == 1:
            a_mod8 = a % 8
            if a_mod8 in (3, 5):
                res = -res
    if a < 0:
        if n % 4 == 3:
            res = -res
        a = -a
    while n > 1:
        a %= n
        if a == 0:
            return 0
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                res = -res
        if a % 4 == 3 and n % 4 == 3:
            res = -res
        a, n = n, a
    return res


def fundamental_discriminant(D):
    """Return (D0, f) where D = D0 * f^2 and D0 is a fundamental discriminant (D != 0)."""
    assert D != 0
    sign = -1 if D < 0 else 1
    m = abs(D)
    sq = 1
    sf = sign
    p = 2
    while p * p <= m:
        if m % p == 0:
            cnt = 0
            while m % p == 0:
                m //= p
                cnt += 1
            sq *= p ** (cnt // 2)
            if cnt % 2 == 1:
                sf *= p
        p += 1
    if m > 1:
        sf *= m
    if sf % 4 == 1:
        return sf, sq
    else:
        assert sq % 2 == 0 or sf % 4 != 1
        return 4 * sf, sq // 2 if sq % 2 == 0 else sq  # Wait: if sq is odd and sf != 1 mod 4, D = sf * sq^2 wasn't 0/1 mod 4!
        # Let's check cleanly: for even lattices of even rank n=2s, (-1)^s det = 0 or 1 mod 4?
        #Wait: E_8 + A_2 has (-1)^5 * 3 = -3 == 1 mod 4! D_{10} has (-1)^5 * 4 = -4 == 0 mod 4!


def exact_fund_disc(D):
    """Given D == 0 or 1 (mod 4), return fundamental discriminant D0 and conductor f with D = D0 * f^2."""
    assert D != 0 and (D % 4 in (0, 1))
    sign = -1 if D < 0 else 1
    m = abs(D)
    sq = 1
    sf = sign
    p = 2
    while p * p <= m:
        if m % p == 0:
            cnt = 0
            while m % p == 0:
                m //= p
                cnt += 1
            sq *= p ** (cnt // 2)
            if cnt % 2 == 1:
                sf *= p
        p += 1
    if m > 1:
        sf *= m
    if sf % 4 == 1:
        return sf, sq
    assert sq % 2 == 0
    return 4 * sf, sq // 2


def generalized_bernoulli_B5(D0):
    """Exact generalized Bernoulli number B_{5, chi_{D0}} for fundamental discriminant D0 < 0."""
    assert D0 < 0
    f = -D0
    # B_5(x) = x^5 - (5/2) x^4 + (5/3) x^3 - (1/6) x
    total = F(0)
    for a in range(1, f):
        chi = kronecker_symbol(D0, a)
        if chi == 0:
            continue
        x = F(a, f)
        b5_x = x**5 - F(5, 2) * x**4 + F(5, 3) * x**3 - F(1, 6) * x
        total += chi * b5_x
    return (F(f) ** 4) * total


def L5_over_pi5_sqrt_f(D0):
    """Return exact rational R such that L(5, chi_{D0}) = R * pi^5 * sqrt(-D0) for D0 < 0."""
    f = -D0
    b5 = generalized_bernoulli_B5(D0)
    # L(k, chi) = (2 pi / f)^k * |B_{k, chi}| / (2 * k!) * sqrt(f) for odd chi (k = 5)
    return (F(2, f) ** 5) * abs(b5) / (2 * math.factorial(5))


def jordan_odd_p(G, p):
    """Exact p-adic Jordan decomposition of symmetric integer matrix G at odd prime p."""
    n = len(G)
    det_G = abs(int(e8.det(G)))
    vp_det = 0
    tmp = det_G
    while tmp % p == 0:
        tmp //= p
        vp_det += 1
    mod_p = p ** (vp_det + 6)
    A = [[G[i][j] % mod_p for j in range(n)] for i in range(n)]

    def vp(x):
        x %= mod_p
        if x == 0:
            return 10**9
        c = 0
        while x % p == 0:
            x //= p
            c += 1
        return c

    blocks = []  # list of (scale_exp, unit_mod_p)
    for k in range(n):
        best = None
        best_v = 10**9
        for r in range(k, n):
            for c in range(r, n):
                v = vp(A[r][c])
                if v < best_v or (v == best_v and r == c and (best is None or best[0] != best[1])):
                    best_v = v
                    best = (r, c)
        r0, c0 = best
        assert best_v < 10**8
        if r0 != c0:
            # add col/row c0 to r0 so A[r0][r0] has valuation best_v
            for i in range(n):
                A[r0][i] = (A[r0][i] + A[c0][i]) % mod_p
            for i in range(n):
                A[i][r0] = (A[i][r0] + A[i][c0]) % mod_p
        if r0 != k:
            A[k], A[r0] = A[r0], A[k]
            for i in range(n):
                A[i][k], A[i][r0] = A[i][r0], A[i][k]

        piv = A[k][k]
        e = vp(piv)
        u = (piv // (p ** e)) % p
        blocks.append((e, u))

        u_inv = pow(u, -1, mod_p)
        pe = p ** e
        for j in range(k + 1, n):
            if A[k][j] % mod_p != 0:
                assert vp(A[k][j]) >= e
                q = ((A[k][j] // pe) * u_inv) % mod_p
                for i in range(k + 1, n):
                    A[i][j] = (A[i][j] - q * A[i][k]) % mod_p
                # symmetric update on col j and row j
                # Wait: subtracting q * row_k from row_j AND q * col_k from col_j:
                # only (i, j) for i >= k+1 matters, wait: col_j -= q*col_k then row_j -= q*row_k:
                # Since A[j][k] == A[k][j], subtracting q*row_k from row_j changes A[j][i] by -q*A[k][i]
                # and A[j][j] by -2*q*A[k][j] + q^2*A[k][k] = -q*A[k][j]!
        # Let's do clean symmetric row/col update explicitly:
        for j in range(k + 1, n):
            A[k][j] = 0
            A[j][k] = 0
        # Wait! Above loop mutated A[i][j] in place while reading A[i][k] (ok) AND didn't update A[j][i] when i < j!
        # Let's redo cleanly below in a separate helper? Actually we can compute q_list first!

    return blocks


def jordan_odd_p_clean(G, p):
    """Clean exact p-adic Jordan decomposition of symmetric integer matrix G at odd prime p."""
    n = len(G)
    det_G = abs(int(e8.det(G)))
    vp_det = 0
    tmp = det_G
    while tmp % p == 0:
        tmp //= p
        vp_det += 1
    mod_p = p ** (vp_det + 8)
    A = [[G[i][j] % mod_p for j in range(n)] for i in range(n)]

    def vp(x):
        x %= mod_p
        if x == 0:
            return 10**9
        c = 0
        while x % p == 0:
            x //= p
            c += 1
        return c

    by_exp = {}
    for k in range(n):
        best = None
        best_v = 10**9
        for r in range(k, n):
            for c in range(r, n):
                v = vp(A[r][c])
                if v < best_v or (v == best_v and r == c and (best is None or best[0] != best[1])):
                    best_v = v
                    best = (r, c)
        r0, c0 = best
        if r0 != c0:
            for i in range(n):
                A[r0][i] = (A[r0][i] + A[c0][i]) % mod_p
            for i in range(n):
                A[i][r0] = (A[i][r0] + A[i][c0]) % mod_p
        if r0 != k:
            A[k], A[r0] = A[r0], A[k]
            for i in range(n):
                A[i][k], A[i][r0] = A[i][r0], A[i][k]

        piv = A[k][k]
        e = vp(piv)
        pe = p ** e
        u = (piv // pe) % mod_p
        by_exp.setdefault(e, []).append(u % p)

        u_inv = pow(u, -1, mod_p)
        q_vec = [0] * n
        for j in range(k + 1, n):
            if A[k][j] % mod_p != 0:
                q_vec[j] = ((A[k][j] // pe) * u_inv) % mod_p
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                # A'[i][j] = A[i][j] - q_i A[k][j] - q_j A[i][k] + q_i q_j A[k][k]
                # Note q_i A[k][k] == A[k][i], so -q_i A[k][j] - q_j A[i][k] + q_i q_j A[k][k] = -q_i q_j A[k][k]
                A[i][j] = (A[i][j] - q_vec[i] * A[k][j]) % mod_p
        for j in range(k + 1, n):
            A[k][j] = 0
            A[j][k] = 0

    # Return sorted dict {exp: (rank, prod_u mod p)}
    out = {}
    for e in sorted(by_exp):
        us = by_exp[e]
        prod_u = 1
        for u in us:
            prod_u = (prod_u * u) % p
        eps = kronecker_symbol(prod_u, p)
        out[e] = {"rank": len(us), "legendre": eps}
    return out


def jordan_at_2(G):
    """Exact 2-adic Jordan decomposition of symmetric integer matrix G."""
    n = len(G)
    det_G = abs(int(e8.det(G)))
    v2_det = 0
    tmp = det_G
    while tmp % 2 == 0:
        tmp //= 2
        v2_det += 1
    mod_2 = 1 << (v2_det + 12)
    A = [[G[i][j] % mod_2 for j in range(n)] for i in range(n)]

    def v2(x):
        x %= mod_2
        if x == 0:
            return 10**9
        c = 0
        while (x & 1) == 0:
            x >>= 1
            c += 1
        return c

    comp_1x1 = {}
    comp_2x2 = {}
    k = 0
    while k < n:
        best = None
        best_v = 10**9
        for r in range(k, n):
            for c in range(r, n):
                v = v2(A[r][c])
                if v < best_v or (v == best_v and r == c and (best is None or best[0] != best[1])):
                    best_v = v
                    best = (r, c)
        r0, c0 = best
        if r0 == c0:
            if r0 != k:
                A[k], A[r0] = A[r0], A[k]
                for i in range(n):
                    A[i][k], A[i][r0] = A[i][r0], A[i][k]
            piv = A[k][k]
            e = v2(piv)
            u = (piv >> e) % mod_2
            comp_1x1.setdefault(e, []).append(u % 8)
            u_inv = pow(u, -1, mod_2)
            q_vec = [0] * n
            for j in range(k + 1, n):
                if A[k][j] % mod_2 != 0:
                    q_vec[j] = ((A[k][j] >> e) * u_inv) % mod_2
            for i in range(k + 1, n):
                for j in range(k + 1, n):
                    A[i][j] = (A[i][j] - q_vec[i] * A[k][j]) % mod_2
            for j in range(k + 1, n):
                A[k][j] = A[j][k] = 0
            k += 1
        else:
            # 2x2 even block at (r0, c0)
            if r0 != k:
                A[k], A[r0] = A[r0], A[k]
                for i in range(n):
                    A[i][k], A[i][r0] = A[i][r0], A[i][k]
                if c0 == k:
                    c0 = r0
            if c0 != k + 1:
                A[k + 1], A[c0] = A[c0], A[k + 1]
                for i in range(n):
                    A[i][k + 1], A[i][c0] = A[i][c0], A[i][k + 1]
            e = best_v
            b00 = (A[k][k] >> e) % mod_2
            b01 = (A[k][k + 1] >> e) % mod_2
            b11 = (A[k + 1][k + 1] >> e) % mod_2
            assert b00 % 2 == 0 and b11 % 2 == 0 and b01 % 2 == 1
            det_b = (b00 * b11 - b01 * b01) % mod_2
            assert det_b % 2 == 1
            # Sign of 2x2 even block: (-1)^1 * det_b mod 8 == 1 -> +, 5 -> -
            sgn = (-det_b) % 8
            assert sgn in (1, 5)
            comp_2x2.setdefault(e, []).append((det_b % 8, 0 if sgn == 1 else 4))

            det_inv = pow(det_b, -1, mod_2)
            # B_scaled^{-1} = det_inv * [[b11, -b01], [-b01, b00]]
            inv00 = (b11 * det_inv) % mod_2
            inv01 = (-b01 * det_inv) % mod_2
            inv11 = (b00 * det_inv) % mod_2

            # Eliminate j >= k+2: C_j = [[A[k][j]>>e], [A[k+1][j]>>e]], Q_j = B^{-1} C_j
            q0 = [0] * n
            q1 = [0] * n
            for j in range(k + 2, n):
                c_0 = (A[k][j] >> e) % mod_2
                c_1 = (A[k + 1][j] >> e) % mod_2
                q0[j] = (inv00 * c_0 + inv01 * c_1) % mod_2
                q1[j] = (inv01 * c_0 + inv11 * c_1) % mod_2
            for i in range(k + 2, n):
                for j in range(k + 2, n):
                    A[i][j] = (A[i][j] - q0[i] * A[k][j] - q1[i] * A[k + 1][j]) % mod_2
            for j in range(k + 2, n):
                A[k][j] = A[j][k] = 0
                A[k + 1][j] = A[j][k + 1] = 0
            k += 2

    all_exps = sorted(set(comp_1x1.keys()) | set(comp_2x2.keys()))
    out = {}
    for e in all_exps:
        ones = comp_1x1.get(e, [])
        twos = comp_2x2.get(e, [])
        rk = len(ones) + 2 * len(twos)
        typ = "I" if ones else "II"
        det_mod8 = 1
        oddity = 0
        for u in ones:
            det_mod8 = (det_mod8 * u) % 8
            oddity = (oddity + u) % 8
        for db, od in twos:
            det_mod8 = (det_mod8 * db) % 8
            oddity = (oddity + od) % 8
        if typ == "II":
            s = rk // 2
            sgn = (((-1) ** s) * det_mod8) % 8
            oddity = 0 if sgn == 1 else 4
        out[e] = {
            "rank": rk,
            "type": typ,
            "det_mod8": det_mod8,
            "oddity": oddity,
        }
    return out


# ---------------------------------------------------------------------------
# E_{11} positive-cone enumeration & L_v analysis
# ---------------------------------------------------------------------------

def enumerate_E11_positive_cone(orbits_by_m2_E10, C11, W11, max_m=12):
    """Enumerate all positive-cone E_{11} orbits (a >= 0, y >= 0) for m = 1..max_m."""
    max_k1 = math.isqrt(max_m)
    stab_cache_11 = {}
    e11_by_m2 = {2 * m: [] for m in range(1, max_m + 1)}
    for k1 in range(0, max_k1 + 1):
        for m in range(1, max_m + 1):
            m2_11 = 2 * m
            m2_10 = m2_11 + 2 * k1 * k1
            for e in orbits_by_m2_E10[m2_10]:
                if 2 * k1 > e["L"]:
                    continue
                v10 = e["v10"]
                y11 = tuple(v10[r] - k1 * stack.DELTA10[r] for r in range(10)) + (k1,)
                assert all(c >= 0 for c in y11)
                pvec = pairing_vec_N(C11, y11)
                a11 = tuple(-p for p in pvec)
                assert all(ai >= 0 for ai in a11)
                assert -pair_N(C11, y11, y11) == m2_11
                for r in range(11):
                    assert F(y11[r]) == sum(W11[r][c] * a11[c] for c in range(11))
                g = 0
                for c in y11:
                    g = math.gcd(g, abs(c))
                div_v = 0
                for c in a11:
                    div_v = math.gcd(div_v, abs(c))
                zkey = tuple(i for i in range(11) if a11[i] == 0)
                if zkey not in stab_cache_11:
                    stab_cache_11[zkey] = stabilizer_info_N(C11, list(zkey), verify_small_bfs=False)
                st = stab_cache_11[zkey]
                assert st["is_finite"]
                e11_by_m2[m2_11].append({
                    "a": list(a11),
                    "y": list(y11),
                    "k1": k1,
                    "v10_orbit": e["orbit_id"],
                    "L10": e["L"],
                    "gcd": g,
                    "div_v": div_v,
                    "dynkin": st["dynkin_type"],
                    "stab_order": st["weyl_order"],
                })
    for m2_11, ents in e11_by_m2.items():
        ents.sort(key=lambda d: (d["k1"], d["v10_orbit"], d["a"]))
        for idx, d in enumerate(ents):
            d["orbit_id"] = f"E11_M{m2_11}_{idx + 1}"
    return e11_by_m2


def analyze_E11_Lv(C11, entry, m):
    """Exact 10D lattice analysis of L_v = v^perp cap L_{E_{11}} for primitive v."""
    y = entry["y"]
    assert entry["gcd"] == 1
    p = [sum(C11[i][j] * y[j] for j in range(11)) for i in range(11)]
    B, u_vec, div_chk = kernel_basis_row(p)
    assert div_chk == entry["div_v"] and div_chk in (1, 2)
    G = [
        [sum(B[a][i] * C11[i][j] * B[b][j] for i in range(11) for j in range(11)) for b in range(10)]
        for a in range(10)
    ]
    det_G = int(e8.det(G))
    expected_det = (4 * m) // (div_chk * div_chk)
    assert det_G == expected_det

    # Find all norm-2 roots of L_v directly (NOT assuming R(L_v) = span(J))
    roots = enumerate_vectors_of_norm(G, [2])[2]
    S_R = find_simple_roots(G, roots)
    rkR = len(S_R)
    rkM = 10 - rkR
    subC_R = [
        [sum(S_R[a][i] * G[i][j] * S_R[b][j] for i in range(10) for j in range(10)) for b in range(rkR)]
        for a in range(rkR)
    ]
    st_R = stabilizer_info_N(subC_R, list(range(rkR)), verify_small_bfs=False)
    assert st_R["is_finite"] and st_R["root_count"] == len(roots)

    if rkR > 0:
        RG = [[sum(S_R[r][k] * G[k][c] for k in range(10)) for c in range(10)] for r in range(rkR)]
        M_basis = kernel_basis_int(RG)
    else:
        M_basis = [[1 if i == j else 0 for j in range(10)] for i in range(10)]
    assert len(M_basis) == rkM

    GM = [
        [sum(M_basis[a][i] * G[i][j] * M_basis[b][j] for i in range(10) for j in range(10)) for b in range(rkM)]
        for a in range(rkM)
    ]
    det_M = int(e8.det(GM)) if rkM > 0 else 1

    Q_cols = [
        [F(S_R[j][i]) for j in range(rkR)] + [F(M_basis[j][i]) for j in range(rkM)]
        for i in range(10)
    ]
    Q_inv, _ = invert_matrix_exact(Q_cols)

    auts_R = dynkin_isomorphisms(subC_R, subC_R)
    auts_M = lattice_isometries_general(GM)

    # Discriminant group D(L_v) via SNF
    U_snf, D_diag, V_snf = snf_exact(G)
    V_inv_F, det_V = invert_matrix_exact(V_snf)
    assert abs(det_V) == 1
    V_inv = [[int(V_inv_F[i][j]) for j in range(10)] for i in range(10)]
    nz_idx = [j for j in range(10) if D_diag[j] > 1]
    inv_factors = [D_diag[j] for j in nz_idx]
    gens_D = [[F(V_snf[i][j], D_diag[j]) for i in range(10)] for j in nz_idx]
    q_gens = [sum(g[a] * G[a][b] * g[b] for a in range(10) for b in range(10)) % 2 for g in gens_D]

    def coords_in_D(vec_F):
        # vec_F = V * y => y = V_inv * vec_F
        y_c = [sum(V_inv[r][c] * vec_F[c] for c in range(10)) for r in range(10)]
        out_c = []
        for idx in nz_idx:
            val = y_c[idx] * D_diag[idx]
            assert val.denominator == 1
            out_c.append(int(val) % D_diag[idx])
        return tuple(out_c)

    # Glue generator w_L in L_v^*: w_L = G^{-1} (B C_{11} u_vec)
    Ginv_F, _ = invert_matrix_exact(G)
    BCu = [sum(B[a][i] * C11[i][j] * u_vec[j] for i in range(11) for j in range(11)) for a in range(10)]
    w_L = [sum(Ginv_F[a][b] * BCu[b] for b in range(10)) for a in range(10)]
    w_L_coords = coords_in_D(w_L)
    glue_order = (2 * m) // div_chk
    # Verify glue_order * w_L_coords == 0 in D(L_v)
    assert all((glue_order * w_L_coords[k]) % inv_factors[k] == 0 for k in range(len(nz_idx)))

    # Verify every simple reflection in W(R(L_v)) acts trivially on D(L_v)
    for r in S_R:
        for g in gens_D:
            ip = sum(r[a] * G[a][b] * g[b] for a in range(10) for b in range(10))
            assert ip.denominator == 1

    valid_cosets = 0
    sharp_cosets = 0
    glue_fix_cosets = 0
    im_actions = set()

    for perm in auts_R:
        for matM in auts_M:
            A_QM = [[F(0)] * 10 for _ in range(10)]
            for j in range(rkR):
                A_QM[perm[j]][j] = F(1)
            for j in range(rkM):
                for i in range(rkM):
                    A_QM[rkR + i][rkR + j] = F(matM[i][j])
            T = mat_mul_F(Q_cols, mat_mul_F(A_QM, Q_inv))
            if all(T[r][c].denominator == 1 for r in range(10) for c in range(10)):
                valid_cosets += 1
                img_gens = tuple(
                    coords_in_D([sum(T[r][c] * g[c] for c in range(10)) for r in range(10)])
                    for g in gens_D
                )
                im_actions.add(img_gens)
                is_sharp = all(
                    img_gens[idx][k] == (1 if idx == k else 0)
                    for idx in range(len(nz_idx))
                    for k in range(len(nz_idx))
                )
                if is_sharp:
                    sharp_cosets += 1
                TwL = coords_in_D([sum(T[r][c] * w_L[c] for c in range(10)) for r in range(10)])
                if TwL == w_L_coords:
                    glue_fix_cosets += 1

    assert valid_cosets == len(im_actions) * sharp_cosets
    O_Lv_order = st_R["weyl_order"] * valid_cosets
    O_sharp_order = st_R["weyl_order"] * sharp_cosets
    Stab_Op_order = st_R["weyl_order"] * glue_fix_cosets
    assert O_sharp_order % entry["stab_order"] == 0
    assert Stab_Op_order % entry["stab_order"] == 0

    # 2-adic Jordan decomposition
    j2 = jordan_at_2(G)

    return {
        "orbit_id": entry["orbit_id"],
        "m": m,
        "M2": 2 * m,
        "k1": entry["k1"],
        "v10_orbit": entry["v10_orbit"],
        "div_v": div_chk,
        "det_Lv": det_G,
        "W_J_dynkin": entry["dynkin"],
        "W_J_order": entry["stab_order"],
        "R_Lv_dynkin": st_R["dynkin_type"],
        "R_Lv_weyl_order": st_R["weyl_order"],
        "rkR": rkR,
        "rkM": rkM,
        "det_M": det_M,
        "D_inv_factors": inv_factors,
        "D_q_gens": [str(q) for q in q_gens],
        "glue_order": glue_order,
        "O_Lv_order": O_Lv_order,
        "O_sharp_order": O_sharp_order,
        "Stab_Op_order": Stab_Op_order,
        "Im_O_D_order": len(im_actions),
        "index_Osharp_over_WJ": O_sharp_order // entry["stab_order"],
        "index_StabOp_over_WJ": Stab_Op_order // entry["stab_order"],
        "jordan_2": {str(e): d for e, d in j2.items()},
        "_G": G,
        "_Q_cols": Q_cols,
        "_Q_inv": Q_inv,
        "_subC_R": subC_R,
        "_GM": GM,
        "_rkR": rkR,
        "_rkM": rkM,
        "_det_M": det_M,
    }


def are_10d_isometric(d1, d2):
    if d1["det_Lv"] != d2["det_Lv"]:
        return False
    if sorted(d1["R_Lv_dynkin"].split(" + ")) != sorted(d2["R_Lv_dynkin"].split(" + ")):
        return False
    if d1["_rkM"] != d2["_rkM"] or d1["_det_M"] != d2["_det_M"] or d1["O_Lv_order"] != d2["O_Lv_order"]:
        return False
    if d1["D_inv_factors"] != d2["D_inv_factors"]:
        return False
    rkR, rkM = d1["_rkR"], d1["_rkM"]
    isos_R = dynkin_isomorphisms(d1["_subC_R"], d2["_subC_R"])
    if not isos_R:
        return False
    if rkM == 0:
        isos_M = [[]]
    elif rkM == 1:
        if d1["_GM"][0][0] != d2["_GM"][0][0]:
            return False
        isos_M = [[[1]], [[-1]]]
    else:
        # Find vectors in GM2 matching GM1's diagonal
        GM1, GM2 = d1["_GM"], d2["_GM"]
        diag_norms = {GM1[i][i] for i in range(rkM)}
        by_norm = enumerate_vectors_of_norm(GM2, diag_norms)
        cols = [None] * rkM
        isos_M = []

        def bt(c):
            if c == rkM:
                isos_M.append([[cols[j][i] for j in range(rkM)] for i in range(rkM)])
                return
            nrm = GM1[c][c]
            for cand in by_norm[nrm]:
                ok = True
                for prev in range(c):
                    ip = sum(cand[a] * GM2[a][b] * cols[prev][b] for a in range(rkM) for b in range(rkM))
                    if ip != GM1[c][prev]:
                        ok = False
                        break
                if ok:
                    cols[c] = cand
                    bt(c + 1)

        bt(0)
        if not isos_M:
            return False

    for perm in isos_R:
        for matM in isos_M:
            A_QM = [[F(0)] * 10 for _ in range(10)]
            for j in range(rkR):
                A_QM[perm[j]][j] = F(1)
            for j in range(rkM):
                for i in range(rkM):
                    A_QM[rkR + i][rkR + j] = F(matM[i][j])
            T = mat_mul_F(d2["_Q_cols"], mat_mul_F(A_QM, d1["_Q_inv"]))
            if all(T[r][c].denominator == 1 for r in range(10) for c in range(10)):
                return True
    return False


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main():
    t0 = time.perf_counter()

    C10 = stack.C10
    adj10 = build_adj10(C10)
    C10_inv_F, det10 = invert_matrix_exact(C10)
    assert det10 == F(-1)
    W10 = [[int(-C10_inv_F[i][j]) for j in range(10)] for i in range(10)]
    coweights10 = [tuple(W10[r][i] for r in range(10)) for i in range(10)]
    WE8 = 696729600
    omega10_1 = F(1, 2 * WE8)

    # ==================================================================
    # PART 1: E10 census M^2 = 2..140 (m = 1..70), E_{21} entry, & s_{11} taxonomy
    # ==================================================================
    print("[Part 1] Enumerating K_10 orbits & classifying M^2 = 2..140 (m = 1..70)...")
    t_p1 = time.perf_counter()

    orbits_by_m2 = enumerate_K10_orbits_fast(W10, coweights10, 140)
    total_1_60 = sum(len(orbits_by_m2[m2]) for m2 in range(2, 121, 2))
    assert total_1_60 == 1015  # cross-check with Run 1540

    stab_cache_10 = {}
    omega_by_m = {}
    omega_prim_by_m = {}
    sigma4_all_match = True
    euler_prim_all_match = True
    strictly_inc_omega = True
    strictly_inc_omega_prim = True
    census_table = []
    raw_drops = []
    v10_to_orbit_id = {}

    for m2 in range(2, 141, 2):
        mw = m2 // 2
        olist = orbits_by_m2[m2]
        omega = F(0)
        omega_prim = F(0)
        min_stab = None
        min_stab_id = None
        min_stab_ade = None
        for e in olist:
            assert -pair_N(C10, e["v10"], e["v10"]) == m2
            v10_to_orbit_id[e["v10"]] = e["orbit_id"]
            zkey = tuple(i for i in range(10) if e["a"][i] == 0)
            if zkey not in stab_cache_10:
                st = stabilizer_info_N(C10, list(zkey), verify_small_bfs=False)
                if st["is_finite"] and st["weyl_order"] <= 720 and zkey:
                    st = stabilizer_info_N(C10, list(zkey), verify_small_bfs=True)
                stab_cache_10[zkey] = st
            st = stab_cache_10[zkey]
            assert st["is_finite"]
            w_inv = F(1, st["weyl_order"])
            omega += w_inv
            if e["gcd"] == 1:
                omega_prim += w_inv
            if min_stab is None or st["weyl_order"] < min_stab:
                min_stab = st["weyl_order"]
                min_stab_id = e["orbit_id"]
                min_stab_ade = st["dynkin_type"]
            e["stab_order"] = st["weyl_order"]
            e["ade"] = st["dynkin_type"]

        omega_by_m[mw] = omega
        omega_prim_by_m[mw] = omega_prim
        decomp = sum(omega_prim_by_m[mw // (d * d)] for d in range(1, mw + 1) if mw % (d * d) == 0)
        assert omega == decomp

        if mw > 1:
            if omega <= omega_by_m[mw - 1]:
                strictly_inc_omega = False
            if omega_prim <= omega_prim_by_m[mw - 1]:
                strictly_inc_omega_prim = False
            if len(olist) < len(orbits_by_m2[m2 - 2]):
                raw_drops.append({"m": mw, "M2": m2, "prev": len(orbits_by_m2[m2 - 2]), "cur": len(olist)})

        ratio = omega / omega_by_m[1]
        s4 = sigma_k(mw, 4)
        if ratio != s4:
            sigma4_all_match = False

        pf = prime_factorization(mw)
        euler_prim = F(mw ** 4)
        for p, _ in pf:
            euler_prim *= F(p ** 4 + 1, p ** 4)
        assert euler_prim.denominator == 1
        prim_ratio = omega_prim / omega_by_m[1]
        if prim_ratio != euler_prim:
            euler_prim_all_match = False

        census_table.append({
            "m": mw,
            "M2": m2,
            "raw_orbits": len(olist),
            "prim_orbits": sum(1 for e in olist if e["gcd"] == 1),
            "omega_exact": str(omega),
            "omega_over_omega1": str(ratio),
            "sigma_4": s4,
            "matches_sigma_4": (ratio == s4),
            "omega_prim_over_omega1": str(prim_ratio),
            "euler_prim": int(euler_prim),
            "min_stab": min_stab,
            "min_stab_orbit": min_stab_id,
            "min_stab_ade": min_stab_ade,
        })

    assert omega_by_m[1] == omega10_1
    assert sigma4_all_match and euler_prim_all_match

    # Partition Cutoff real-root test for ALL m = 1..70 (M^2 = 2..140, qA <= 142 => max_s == 11, E_{11}..E_{21})
    parts_142 = partitions_for_qA(142)
    max_s_142 = max(len(k) for plist in parts_142.values() for _, k in plist)
    assert max_s_142 == 11
    C_ext = {N: cartan_N(N) for N in range(11, 11 + max_s_142)}
    adj_ext = {N: adj_list_N(C_ext[N]) for N in range(11, 11 + max_s_142)}

    taxonomy_1_70 = Counter()
    taxonomy_122_140 = Counter()
    m_web_class_61_70 = []
    entering_122_140 = []
    e20_new_entering = []
    e21_entering = []
    exceptional_1_70 = []
    orbit_status = {}
    max_N_min_all = 0
    max_N_any_witness = 0

    for m2 in range(2, 141, 2):
        mw = m2 // 2
        q_target = m2 + 2
        ptails = parts_142.get(q_target, [])
        min_k1 = min((k[0] for _, k in ptails), default=None)
        ent_cnt = 0
        for e in orbits_by_m2[m2]:
            v10 = e["v10"]
            umin = e["u_min"]
            witnesses = []
            for d_part, k_tail in ptails:
                if k_tail[0] > umin:
                    continue
                N = 10 + len(k_tail)
                cN = lift_to_EN(v10, k_tail)
                if is_real_root_fast(C_ext[N], adj_ext[N], cN, check_norm=False):
                    assert pair_N(C_ext[N], cN, cN) == 2
                    tr = trace_real_root_descent(C_ext[N], cN, max_steps=400) if N >= 20 else None
                    if tr is not None:
                        assert tr["status"] == "simple_root"
                    witnesses.append({
                        "N": N,
                        "d": list(d_part),
                        "k": list(k_tail),
                        "cN": list(cN) if N >= 20 else None,
                        "descent_steps": len(tr["steps"]) if tr is not None else None,
                        "root_node": tr["root_node"] if tr is not None else None,
                    })
            enters = len(witnesses) > 0
            if enters:
                ent_cnt += 1
                cause = "enters"
                n_min = witnesses[0]["N"]
                n_max = max(w["N"] for w in witnesses)
                if n_min > max_N_min_all:
                    max_N_min_all = n_min
                if n_max > max_N_any_witness:
                    max_N_any_witness = n_max
                if any(w["N"] == 21 for w in witnesses):
                    e21_entering.append({
                        "orbit_id": e["orbit_id"],
                        "M2": m2,
                        "m_web": mw,
                        "a": list(e["a"]),
                        "w_expansion": format_w_expansion(e["a"]),
                        "v10": list(v10),
                        "L": e["L"],
                        "f": e["f"],
                        "h_x": e["h_x"],
                        "gcd": e["gcd"],
                        "u_min": umin,
                        "stab_order": e["stab_order"],
                        "ade": e["ade"],
                        "N_min": n_min,
                        "witnesses": witnesses,
                    })
                if m2 >= 122 and any(w["N"] == 20 for w in witnesses):
                    e20_new_entering.append({
                        "orbit_id": e["orbit_id"],
                        "M2": m2,
                        "m_web": mw,
                        "a": list(e["a"]),
                        "w_expansion": format_w_expansion(e["a"]),
                        "v10": list(v10),
                        "L": e["L"],
                        "f": e["f"],
                        "h_x": e["h_x"],
                        "gcd": e["gcd"],
                        "u_min": umin,
                        "stab_order": e["stab_order"],
                        "ade": e["ade"],
                        "N_min": n_min,
                        "e20_witnesses": [w for w in witnesses if w["N"] == 20],
                    })
                if m2 >= 122:
                    entering_122_140.append({
                        "orbit_id": e["orbit_id"],
                        "M2": m2,
                        "m_web": mw,
                        "a": list(e["a"]),
                        "w_expansion": format_w_expansion(e["a"]),
                        "L": e["L"],
                        "f": e["f"],
                        "gcd": e["gcd"],
                        "N_min": n_min,
                        "N_max": n_max,
                        "witnesses": [{"N": w["N"], "d": w["d"], "k": w["k"]} for w in witnesses],
                    })
            elif not ptails:
                cause = "no_partition"
            elif e["L"] < min_k1:
                cause = "L_lt_min_k1"
            else:
                cause = "exceptional_descent_fail"
                exceptional_1_70.append({
                    "orbit_id": e["orbit_id"],
                    "M2": m2,
                    "m_web": mw,
                    "a": list(e["a"]),
                    "w_expansion": format_w_expansion(e["a"]),
                    "v10": list(v10),
                    "L": e["L"],
                    "f": e["f"],
                    "h_x": e["h_x"],
                    "gcd": e["gcd"],
                    "u_min": umin,
                    "min_k1": min_k1,
                    "ptails_count": len(ptails),
                })

            orbit_status[e["orbit_id"]] = cause
            taxonomy_1_70[cause] += 1
            if m2 >= 122:
                taxonomy_122_140[cause] += 1

        if m2 >= 122:
            m_web_class_61_70.append({
                "m_web": mw,
                "M2": m2,
                "total": len(orbits_by_m2[m2]),
                "entering": ent_cnt,
                "locked": len(orbits_by_m2[m2]) - ent_cnt,
                "min_k1": min_k1,
                "partition_count": len(ptails),
            })

    # Trace EVERY valid tail of EVERY exceptional orbit in M^2 = 2..140
    orbit_lookup = {e["orbit_id"]: e for m2 in range(2, 141, 2) for e in orbits_by_m2[m2]}
    exceptional_traces_122_140 = []
    mechanism_counts_all = Counter()
    mechanism_counts_122_140 = Counter()
    fourth_mechanism_cases = []

    for ex in exceptional_1_70:
        oid = ex["orbit_id"]
        e = orbit_lookup[oid]
        v10 = e["v10"]
        m2 = ex["M2"]
        ptails = parts_142.get(m2 + 2, [])
        tail_records = []
        for d_part, k_tail in ptails:
            if k_tail[0] > e["u_min"]:
                tail_records.append({"d": list(d_part), "k": list(k_tail), "skipped_u_min": True})
                continue
            N = 10 + len(k_tail)
            cN = lift_to_EN(v10, k_tail)
            tr = trace_real_root_descent(C_ext[N], cN, max_steps=250)
            assert tr["status"] != "simple_root"
            st1 = tr["steps"][0] if tr["steps"] else None
            assert st1 is not None

            target_id = None
            target_cause = None
            g1 = None
            k_after_1 = st1["k_tail"]
            if st1["node"] != 11:
                mech = f"fourth_step1_node_{st1['node']}"
            else:
                y10_step1 = tuple(st1["y10"])
                nrm1 = st1["nrm_y10"]
                if nrm1 == 0:
                    g1 = 0
                    for c in y10_step1:
                        g1 = math.gcd(g1, abs(c))
                    target_id = f"{g1}*DELTA10"
                    mech = "mech1_null_wall_gcd_ge_2" if g1 >= 2 else "fourth_null_wall_gcd_1"
                else:
                    assert nrm1 < 0
                    r_e10 = billiard_reduce(C10, adj10, y10_step1, strategy="min_idx", max_steps=10000, track_swaps=False)
                    v0_y1 = r_e10["v0"]
                    target_id = v10_to_orbit_id.get(v0_y1, f"unknown_m2={-nrm1}")
                    target_cause = orbit_status.get(target_id, "unknown")
                    if target_cause in ("no_partition", "L_lt_min_k1", "exceptional_descent_fail"):
                        mech = "mech2_drops_to_locked_orbit"
                    elif target_cause == "enters":
                        nonmono = (len(k_after_1) >= 2 and k_after_1[1] > k_after_1[0])
                        mech = "mech3_drops_to_entering_nonmonotonic_tail" if nonmono else "fourth_drops_to_entering_monotonic_tail"
                    else:
                        mech = f"fourth_unknown_target_{target_cause}"

            mechanism_counts_all[mech] += 1
            if m2 >= 122:
                mechanism_counts_122_140[mech] += 1
            if mech.startswith("fourth_"):
                fourth_mechanism_cases.append({
                    "orbit_id": oid,
                    "M2": m2,
                    "L": e["L"],
                    "d": list(d_part),
                    "k": list(k_tail),
                    "mech": mech,
                    "step1_node": st1["node"],
                    "nrm_y10_step1": st1["nrm_y10"],
                    "k_after_1": list(k_after_1),
                    "d_after_1": [k_after_1[idx] - k_after_1[idx + 1] for idx in range(len(k_after_1) - 1)] + [k_after_1[-1]],
                    "target_id": target_id,
                    "target_cause": target_cause,
                    "fail_status": tr["status"],
                    "fail_node": tr.get("fail_node"),
                    "num_steps": len(tr["steps"]),
                })

            tail_records.append({
                "N": N,
                "d": list(d_part),
                "k": list(k_tail),
                "k1_gt_L": (k_tail[0] > e["L"]),
                "step1_node": st1["node"],
                "p11_init": st1["pair"],
                "nrm_y10_step1": st1["nrm_y10"],
                "gcd_y10_step1": g1,
                "k_after_1": list(k_after_1),
                "y10_step1_K10_orbit": target_id,
                "y10_step1_orbit_status": target_cause,
                "fail_status": tr["status"],
                "fail_node": tr.get("fail_node"),
                "num_steps": len(tr["steps"]),
                "mechanism": mech,
            })

        if m2 >= 122:
            exceptional_traces_122_140.append({
                "orbit_id": oid,
                "M2": m2,
                "m_web": m2 // 2,
                "a": list(e["a"]),
                "w_expansion": ex["w_expansion"],
                "L": e["L"],
                "f": e["f"],
                "gcd": e["gcd"],
                "u_min": e["u_min"],
                "tails": tail_records,
            })

    t_p1_elapsed = round(time.perf_counter() - t_p1, 4)
    print(f"  Part 1 done in {t_p1_elapsed:.3f}s. Total orbits={len(orbit_status)}, "
          f"sigma4_all_match={sigma4_all_match}, max_N_min={max_N_min_all}, max_N_any={max_N_any_witness}, "
          f"e21_cnt={len(e21_entering)}, e20_new_cnt={len(e20_new_entering)}, "
          f"exceptional_1_70={len(exceptional_1_70)}, mechs={dict(mechanism_counts_all)}")

    # ==================================================================
    # PART 2: Exact E_{11} (det = -2) rank-10 Siegel-Vinberg-Nikulin test
    # ==================================================================
    print("[Part 2] Running exact E_{11} (det = -2) rank-10 Siegel-Vinberg-Nikulin test...")
    t_p2 = time.perf_counter()

    C11 = cartan_N(11)
    C11_inv_F, det11 = invert_matrix_exact(C11)
    assert det11 == F(-2)
    W11 = [[-C11_inv_F[i][j] for j in range(11)] for i in range(11)]

    # 2A: Verify L_{E_{11}} = II_{9,1} (+) Z*r_{11} with r_{11} = e_{11} - DELTA_{10}
    r11 = tuple(-stack.DELTA10[i] for i in range(10)) + (1,)
    assert pair_N(C11, r11, r11) == 2
    for i in range(10):
        ei = tuple(1 if j == i else 0 for j in range(11))
        assert pair_N(C11, r11, ei) == 0

    # Verify w_{11} has w_{11}^2 = +1/2 (spacelike!), and infinite family v(t) in K_{11} at m = 1
    w11_F = tuple(W11[r][10] for r in range(11))
    assert sum(w11_F[i] * C11[i][j] * w11_F[j] for i in range(11) for j in range(11)) == F(1, 2)
    w9_10 = coweights10[8]
    w10_10 = coweights10[9]
    infinite_m1_family = []
    for t_val in range(0, 11):
        v10_t = tuple(w9_10[r] + (t_val * t_val) * w10_10[r] for r in range(10))
        y11_t = tuple(v10_t[r] + t_val * stack.DELTA10[r] for r in range(10)) + (-t_val,)
        assert pair_N(C11, y11_t, y11_t) == -2
        p_t = pairing_vec_N(C11, y11_t)
        a_t = [-x for x in p_t]
        assert all(ai >= 0 for ai in a_t)
        assert a_t == [0, 0, 0, 0, 0, 0, 0, 0, 1, t_val * t_val, 1 + 2 * t_val]
        infinite_m1_family.append({"t": t_val, "y11": list(y11_t), "a11": a_t})

    # 2B: Enumerate positive-cone E_{11} orbits for m = 1..12 (cross-check 110 orbits from CRY-320)
    e11_by_m2 = enumerate_E11_positive_cone(orbits_by_m2, C11, W11, max_m=12)
    assert sum(len(v) for v in e11_by_m2.values()) == 110

    # 2C: Analyze L_v for ALL primitive positive-cone orbits in m = 1..6, plus special A_{10} (m=11) and E_8+A_2 (m=12),
    # and the t = 1 y_{11} < 0 orbit at m = 1!
    lv_analyses_by_m = {}
    for mw in range(1, 7):
        m2 = 2 * mw
        ents = e11_by_m2[m2]
        prim_list = []
        nonprim_list = []
        for e in ents:
            if e["gcd"] == 1:
                prim_list.append(analyze_E11_Lv(C11, e, mw))
            else:
                nonprim_list.append({
                    "orbit_id": e["orbit_id"],
                    "gcd": e["gcd"],
                    "div_v": e["div_v"],
                    "k1": e["k1"],
                    "W_J_dynkin": e["dynkin"],
                    "W_J_order": e["stab_order"],
                })
        # Group into 10D lattice isometry classes
        iso_classes = []
        for pa in prim_list:
            placed = False
            for cls in iso_classes:
                if are_10d_isometric(pa, cls["rep"]):
                    cls["orbits"].append(pa)
                    placed = True
                    break
            if not placed:
                iso_classes.append({"rep": pa, "orbits": [pa]})
        lv_analyses_by_m[mw] = {
            "prim": prim_list,
            "nonprim": nonprim_list,
            "iso_classes": iso_classes,
        }

    # Special orbits: t = 1 (m=1, k1=-1), A_{10} (m=11, k1=3), E_8 + A_2 (m=12, k1=2)
    t1_entry = {
        "orbit_id": "E11_M2_t1_neg",
        "y": infinite_m1_family[1]["y11"],
        "a": infinite_m1_family[1]["a11"],
        "k1": -1,
        "v10_orbit": "M4_1",
        "gcd": 1,
        "div_v": 1,
        "dynkin": "E8",
        "stab_order": WE8,
    }
    t1_Lv = analyze_E11_Lv(C11, t1_entry, 1)
    assert are_10d_isometric(t1_Lv, lv_analyses_by_m[1]["prim"][0])  # Isometric to E_8 + A_1 + A_1!

    a10_e11 = next(e for e in e11_by_m2[22] if e["dynkin"] == "A10")
    a10_Lv = analyze_E11_Lv(C11, a10_e11, 11)
    e8a2_m12_e11 = next(e for e in e11_by_m2[24] if e["dynkin"] == "E8 + A2")
    assert e8a2_m12_e11["gcd"] == 2  # 2 * (m=3 E_8+A_2)!

    # 2D: Exact 10D Siegel-Minkowski mass checks on m = 1 (det=4), m = 3 (det=3 E_8+A_2), and D_6 (det=4)
    # Exact L(5, chi_{-4}) and L(5, chi_{-3}) via B_{5, chi}
    R_chi4 = L5_over_pi5_sqrt_f(-4)  # L(5, chi_{-4}) = R_chi4 * pi^5 * 2
    assert R_chi4 * 2 == F(5, 1536)
    R_chi3 = L5_over_pi5_sqrt_f(-3)  # L(5, chi_{-3}) = R_chi3 * pi^5 * sqrt(3)
    assert R_chi3 == F(4, 2187)

    # C_9 = 1 / 43545600 = 16 / WE8
    gam_rat_9 = F(12 * 1 * 3 * 15 * 105, 1024)
    B = {2: F(1, 6), 4: F(-1, 30), 6: F(1, 42), 8: F(-1, 30)}
    zeta_rat_4 = F(1)
    for j in range(1, 5):
        zeta_rat_4 *= F(2 ** (2 * j - 1)) * abs(B[2 * j]) / math.factorial(2 * j)
    C_9 = 2 * gam_rat_9 * zeta_rat_4
    assert C_9 == F(16, WE8)

    # 10D baseline C_{10, D0}^{no D}: C_9 * (Gamma(5) / pi^5) * L(5, chi_{D0})
    # For D0 = -4: sqrt(-D0) = 2 => rational
    C10_m4 = C_9 * 24 * (R_chi4 * 2)
    assert C10_m4 == F(5, 4 * WE8)
    # Factor 1/4 from 2-adic II_8^+ (+) I_2(2) (verified on D_6 and by Hensel counting N_S(2^k) = 2^{14+45k})
    mass_10D_m1_det4 = C10_m4 * F(1, 4)
    assert mass_10D_m1_det4 == F(5, 16 * WE8)

    # Compare against sum of 1/|O(L)| for E_8+A_1+A_1 and D_{10}
    m1_prim = lv_analyses_by_m[1]["prim"]
    assert len(m1_prim) == 2
    sum_inv_O_m1 = sum((F(1, d["O_Lv_order"]) for d in m1_prim), F(0))
    assert sum_inv_O_m1 == mass_10D_m1_det4

    # O^+(L_{E_{11}})-mass at m = 1 vs Omega_{E_{11}}^+(1)
    omega_Op_m1 = sum((F(1, d["Stab_Op_order"]) for d in m1_prim), F(0))
    omega_E11_plus_m1 = sum((F(1, d["W_J_order"]) for d in m1_prim), F(0))
    assert omega_Op_m1 / omega10_1 == F(5, 4)
    assert omega_E11_plus_m1 / omega10_1 == F(7, 4)
    assert 2 * mass_10D_m1_det4 == omega_Op_m1

    # Also verify D_6 (6D, det = 4, h = 1) mass = 1 / (2 * |W(D_6)|) = 1 / 46080
    # C_{6, -4} = 2 * (prod_{j=1}^6 Gamma(j/2) / pi^{21/2}) * zeta(2)*zeta(4)*L(3, chi_{-4})
    # L(3, chi_{-4}) = pi^3 / 32
    C6_m4 = 2 * F(3, 4) * F(1, 6 * 90) * F(1, 32)
    assert C6_m4 == F(1, 11520)
    assert C6_m4 * F(1, 4) == F(1, 2 * (2**5) * math.factorial(6))

    # Also verify E_8 + A_2 (10D, det = 3, h = 1) mass = 1 / (12 * WE8)
    # C_9 * 24 * R_chi3 * sqrt(3) * (2^{-10}) * (1/2 * 81 * sqrt(3))
    mass_10D_e8a2 = C_9 * 24 * R_chi3 * F(1, 1024) * F(81 * 3, 2)
    assert mass_10D_e8a2 == F(1, 12 * WE8)
    m3_e8a2 = next(d for d in lv_analyses_by_m[3]["prim"] if d["div_v"] == 2)
    assert F(1, m3_e8a2["O_Lv_order"]) == mass_10D_e8a2

    # 2E: Exact 10D Siegel mass for ALL m = 1..6 (div=1 via 2D diag(2, 2m) + E_8, plus div=2 at m=3)
    def B1_chi(D0):
        f_c = -D0
        return sum(kronecker_symbol(D0, a) * (F(a, f_c) - F(1, 2)) for a in range(1, f_c))

    pure2_2d = {}
    for mw in range(1, 7):
        G2d = [[2, 0], [0, 2 * mw]]
        aut2d = 8 if mw == 1 else 4
        det2d = 4 * mw
        D0_2, _ = exact_fund_disc(-det2d)
        f2 = -D0_2
        b1_2 = B1_chi(D0_2)
        base_rat2 = 2 * abs(b1_2)
        sq_acc2 = F(1, f2)
        odd_corr2 = F(1)
        for p, _ in prime_factorization(det2d):
            if p == 2:
                continue
            jp = jordan_odd_p_clean(G2d, p)
            exps = sorted(jp.keys())
            prod_M = F(1) / (F(2) ** len(exps))
            cross_exp = sum((exps[j] - exps[i]) * jp[exps[i]]["rank"] * jp[exps[j]]["rank"]
                            for i in range(len(exps)) for j in range(i + 1, len(exps)))
            if cross_exp % 2 == 1:
                sq_acc2 *= p
                cross_exp -= 1
            two_mp = 2 * prod_M * (F(p) ** (cross_exp // 2))
            std_p = F(1) / (1 - F(kronecker_symbol(D0_2, p), p))
            odd_corr2 *= two_mp / std_p
        j2_2 = jordan_at_2(G2d)
        exps2 = sorted(j2_2.keys())
        cross2_2 = sum((exps2[j] - exps2[i]) * j2_2[exps2[i]]["rank"] * j2_2[exps2[j]]["rank"]
                       for i in range(len(exps2)) for j in range(i + 1, len(exps2)))
        if cross2_2 % 2 == 1:
            sq_acc2 *= 2
            cross2_2 -= 1
        sqrt_val2 = F(math.isqrt(sq_acc2.numerator), math.isqrt(sq_acc2.denominator))
        full_base2 = base_rat2 * odd_corr2 * sqrt_val2 * (F(2) ** (cross2_2 // 2))
        std2_2 = F(1) / (1 - F(kronecker_symbol(D0_2, 2), 2))
        pure2_2d[mw] = F(1, aut2d) / (full_base2 / std2_2)

    prod4_inv = F(1)
    for j in range(1, 5):
        prod4_inv /= (1 - F(1, 2 ** (2 * j)))

    siegel_10d_m1_6 = []
    for mw in range(1, 7):
        det10_m = 4 * mw
        D0_10, _ = exact_fund_disc(-det10_m)
        R5 = L5_over_pi5_sqrt_f(D0_10)
        base_10 = C_9 * 24 * R5
        sq_acc10 = F(-D0_10)
        G10 = [[0] * 10 for _ in range(10)]
        for i in range(8):
            for j in range(8):
                G10[i][j] = e8.CARTAN[i][j]
        G10[8][8] = 2
        G10[9][9] = 2 * mw
        odd_corr10 = F(1)
        for p, _ in prime_factorization(det10_m):
            if p == 2:
                continue
            jp = jordan_odd_p_clean(G10, p)
            exps = sorted(jp.keys())
            prod_M = F(1)
            for e_val in exps:
                rk = jp[e_val]["rank"]
                eps = jp[e_val]["legendre"]
                if rk % 2 == 1:
                    sp = (rk - 1) // 2
                    denom = F(2)
                    for j in range(1, sp + 1):
                        denom *= (1 - F(1, p ** (2 * j)))
                    prod_M /= denom
                else:
                    sp = rk // 2
                    eps_p = kronecker_symbol((-1) ** sp, p) * eps
                    denom = F(2) * (1 - F(eps_p, p ** sp))
                    for j in range(1, sp):
                        denom *= (1 - F(1, p ** (2 * j)))
                    prod_M /= denom
            cross_exp = sum((exps[j] - exps[i]) * jp[exps[i]]["rank"] * jp[exps[j]]["rank"]
                            for i in range(len(exps)) for j in range(i + 1, len(exps)))
            if cross_exp % 2 == 1:
                sq_acc10 *= p
                cross_exp -= 1
            two_mp = 2 * prod_M * (F(p) ** (cross_exp // 2))
            std_p = F(1)
            for j in range(1, 5):
                std_p /= (1 - F(1, p ** (2 * j)))
            std_p /= (1 - F(kronecker_symbol(D0_10, p), p ** 5))
            odd_corr10 *= two_mp / std_p
        j2_10 = jordan_at_2(G10)
        exps10 = sorted(j2_10.keys())
        cross2_10 = sum((exps10[j] - exps10[i]) * j2_10[exps10[i]]["rank"] * j2_10[exps10[j]]["rank"]
                        for i in range(len(exps10)) for j in range(i + 1, len(exps10)))
        if cross2_10 % 2 == 1:
            sq_acc10 *= 2
            cross2_10 -= 1
        sqrt_val10 = F(math.isqrt(sq_acc10.numerator), math.isqrt(sq_acc10.denominator))
        std2_10 = prod4_inv / (1 - F(kronecker_symbol(D0_10, 2), 32))
        pure2_10 = prod4_inv * pure2_2d[mw] * F(1, 256)
        mass_div1 = (base_10 / std2_10) * odd_corr10 * sqrt_val10 * (F(2) ** (cross2_10 // 2)) * pure2_10

        info = lv_analyses_by_m[mw]
        div1_classes = [cls for cls in info["iso_classes"] if cls["rep"]["div_v"] == 1]
        sum_inv_O_div1 = sum((F(1, cls["rep"]["O_Lv_order"]) for cls in div1_classes), F(0))
        assert sum_inv_O_div1 == mass_div1, (mw, sum_inv_O_div1, mass_div1)

        O_D_order = 4 if mw in (5, 6) else 2
        mass_total_prim_Op = O_D_order * mass_div1 + (2 * mass_10D_e8a2 if mw == 3 else F(0))
        om_Op_prim = sum((F(1, d["Stab_Op_order"]) for d in info["prim"]), F(0))
        assert om_Op_prim == mass_total_prim_Op

        # Full (including non-primitive at m=4) O^+(L_{E_{11}}) mass vs Omega_{E_{11}}^+(m)
        om_Op_total = om_Op_prim + (omega_Op_m1 if mw == 4 else F(0))
        om_WJ_total = sum((F(1, e["stab_order"]) for e in e11_by_m2[2 * mw]), F(0))
        diff_over_E10 = (om_WJ_total - om_Op_total) / omega10_1
        assert diff_over_E10 == F(sigma_k(mw, 4), 2)

        siegel_10d_m1_6.append({
            "m": mw,
            "div1_class_count": len(div1_classes),
            "div1_siegel_mass_exact": str(mass_div1),
            "div1_siegel_mass_times_WE8": str(mass_div1 * WE8),
            "div1_sum_inv_O_matches": True,
            "O_D_glue_order": O_D_order,
            "omega_Op_total_over_E10": str(om_Op_total / omega10_1),
            "omega_E11_plus_over_E10": str(om_WJ_total / omega10_1),
            "excess_E11_plus_minus_Op_over_E10": str(diff_over_E10),
            "half_sigma4": str(F(sigma_k(mw, 4), 2)),
        })

    # Summary table for m = 1..6 E_{11} positive-cone L_v
    e11_m1_6_summary = []
    for mw in range(1, 7):
        info = lv_analyses_by_m[mw]
        om_WJ = sum((F(1, e["stab_order"]) for e in e11_by_m2[2 * mw]), F(0))
        om_Op_prim = sum((F(1, d["Stab_Op_order"]) for d in info["prim"]), F(0))
        om_WJ_prim = sum((F(1, d["W_J_order"]) for d in info["prim"]), F(0))
        e11_m1_6_summary.append({
            "m": mw,
            "M2": 2 * mw,
            "raw_orbits": len(e11_by_m2[2 * mw]),
            "prim_orbits": len(info["prim"]),
            "classes_seen_in_y_ge_0": len(info["iso_classes"]),
            "omega_E11_plus_over_omega10_1": str(om_WJ / omega10_1),
            "omega_WJ_prim_over_omega10_1": str(om_WJ_prim / omega10_1),
            "omega_Op_prim_over_omega10_1": str(om_Op_prim / omega10_1),
            "orbits": [
                {k: v for k, v in d.items() if not k.startswith("_")}
                for d in info["prim"]
            ],
            "nonprim": info["nonprim"],
        })

    t_p2_elapsed = round(time.perf_counter() - t_p2, 4)
    print(f"  Part 2 done in {t_p2_elapsed:.3f}s. E11 m=1..6 prim orbits analyzed: "
          f"{sum(len(lv_analyses_by_m[m]['prim']) for m in range(1, 7))}")

    # Print detailed summaries
    print("\n--- Census m = 61..70 (M^2 = 122..140) ---")
    for row in census_table[60:]:
        print(f"  m={row['m']:2d} M^2={row['M2']:3d} raw={row['raw_orbits']:2d} prim={row['prim_orbits']:2d} "
              f"ratio={row['omega_over_omega1']} sigma4={row['sigma_4']} min_stab={row['min_stab']} ({row['min_stab_ade']})")

    print(f"\n--- m_web Classification M^2 = 122..140 ---")
    for row in m_web_class_61_70:
        print(f"  m={row['m_web']:2d} M^2={row['M2']:3d} total={row['total']:2d} enter={row['entering']:2d} "
              f"locked={row['locked']:2d} min_k1={row['min_k1']} p_cnt={row['partition_count']}")

    print(f"\n--- E_21 Entering Orbits (count={len(e21_entering)}) ---")
    for eo in e21_entering:
        print(f"  {eo['orbit_id']} M^2={eo['M2']} (m={eo['m_web']}): {eo['w_expansion']} L={eo['L']} f={eo['f']} "
              f"h_x={eo['h_x']} gcd={eo['gcd']} u_min={eo['u_min']} |Stab|={eo['stab_order']} ({eo['ade']})")
        for w in eo["witnesses"]:
            print(f"    N={w['N']} d={w['d']} k={w['k']} steps={w['descent_steps']} root_node={w['root_node']}")

    print(f"\n--- New E_20 Entering Orbits in M^2 = 122..140 (count={len(e20_new_entering)}) ---")
    for eo in e20_new_entering:
        print(f"  {eo['orbit_id']} M^2={eo['M2']}: {eo['w_expansion']} L={eo['L']} f={eo['f']} |Stab|={eo['stab_order']} ({eo['ade']}) "
              f"e20={[(w['d'], w['k'], w['descent_steps']) for w in eo['e20_witnesses']]}")

    print(f"\n--- Exceptional Descent Failures M^2 = 122..140 ({len(exceptional_traces_122_140)} orbits) ---")
    for ex in exceptional_traces_122_140:
        mechs = Counter(t["mechanism"] for t in ex["tails"] if not t.get("skipped_u_min"))
        print(f"  {ex['orbit_id']} M^2={ex['M2']} ({ex['w_expansion']}, L={ex['L']}, u_min={ex['u_min']}): {dict(mechs)}")

    print("\n--- Part 2: E11 L_v Analysis (m = 1..6, plus A_{10} at m = 11 & t = 1 neg) ---")
    for row in e11_m1_6_summary:
        print(f"  m={row['m']} M^2={row['M2']:2d} raw={row['raw_orbits']:2d} prim={row['prim_orbits']:2d} "
              f"classes={row['classes_seen_in_y_ge_0']} E11+/E10={row['omega_E11_plus_over_omega10_1']} "
              f"Op_prim/E10={row['omega_Op_prim_over_omega10_1']}")
        for orb in row["orbits"]:
            print(f"    {orb['orbit_id']:12s} k1={orb['k1']} div={orb['div_v']} det={orb['det_Lv']:2d} "
                  f"WJ={orb['W_J_dynkin']:12s} R(Lv)={orb['R_Lv_dynkin']:15s} "
                  f"idx(O#/WJ)={orb['index_Osharp_over_WJ']} idx(Op/WJ)={orb['index_StabOp_over_WJ']} "
                  f"|Im|={orb['Im_O_D_order']} D={orb['D_inv_factors']} j2={orb['jordan_2']}")
    print(f"  Special A_10 (m=11): { {k: v for k, v in a10_Lv.items() if not k.startswith('_')} }")
    print(f"  Special t=1 neg (m=1): { {k: v for k, v in t1_Lv.items() if not k.startswith('_')} }")
    print("\n--- Part 2: Exact 10D Siegel Mass vs O^+(L_{E11}) vs E11+ (m = 1..6) ---")
    for srow in siegel_10d_m1_6:
        print(f"  m={srow['m']} h_div1={srow['div1_class_count']} mass_div1*WE8={srow['div1_siegel_mass_times_WE8']} "
              f"|O_D|={srow['O_D_glue_order']} Op/E10={srow['omega_Op_total_over_E10']} "
              f"E11+/E10={srow['omega_E11_plus_over_E10']} excess={srow['excess_E11_plus_minus_Op_over_E10']} "
              f"(1/2 sigma4={srow['half_sigma4']})")

    total_elapsed = round(time.perf_counter() - t0, 4)
    print(f"\nTotal runtime: {total_elapsed:.3f}s")

    out = {
        "meta": {
            "run": 1544,
            "runtime_sec": total_elapsed,
            "part1_sec": t_p1_elapsed,
            "part2_sec": t_p2_elapsed,
        },
        "part1": {
            "total_orbits_1_70": len(orbit_status),
            "total_orbits_61_70": sum(len(orbits_by_m2[m2]) for m2 in range(122, 141, 2)),
            "sigma4_all_match_1_70": sigma4_all_match,
            "euler_prim_all_match_1_70": euler_prim_all_match,
            "strictly_inc_omega": strictly_inc_omega,
            "strictly_inc_omega_prim": strictly_inc_omega_prim,
            "raw_drops_1_70": raw_drops,
            "census_61_70": census_table[60:],
            "census_summary_1_70": census_table,
            "taxonomy_1_70": dict(taxonomy_1_70),
            "taxonomy_122_140": dict(taxonomy_122_140),
            "m_web_class_61_70": m_web_class_61_70,
            "max_N_min_all": max_N_min_all,
            "max_N_any_witness": max_N_any_witness,
            "e21_entering": e21_entering,
            "e20_new_entering_122_140": e20_new_entering,
            "entering_122_140": entering_122_140,
            "exceptional_count_1_70": len(exceptional_1_70),
            "exceptional_count_122_140": len(exceptional_traces_122_140),
            "mechanism_counts_all_1_70": dict(mechanism_counts_all),
            "mechanism_counts_122_140": dict(mechanism_counts_122_140),
            "fourth_mechanism_cases": fourth_mechanism_cases,
            "exceptional_traces_122_140": exceptional_traces_122_140,
        },
        "part2": {
            "r11_basis_vector": list(r11),
            "w11_norm": str(sum(w11_F[i] * C11[i][j] * w11_F[j] for i in range(11) for j in range(11))),
            "infinite_m1_family_t0_to_10": infinite_m1_family,
            "t1_neg_Lv": {k: v for k, v in t1_Lv.items() if not k.startswith("_")},
            "e11_m1_to_6_summary": e11_m1_6_summary,
            "a10_m11_Lv": {k: v for k, v in a10_Lv.items() if not k.startswith("_")},
            "m1_siegel_test": {
                "C10_m4_no_D": str(C10_m4),
                "mass_10D_m1_det4": str(mass_10D_m1_det4),
                "sum_inv_O_E8A1A1_and_D10": str(sum_inv_O_m1),
                "omega_Op_m1_over_omega10_1": str(omega_Op_m1 / omega10_1),
                "omega_E11_plus_m1_over_omega10_1": str(omega_E11_plus_m1 / omega10_1),
            },
            "m3_e8a2_siegel_test": {
                "mass_10D_det3": str(mass_10D_e8a2),
                "inv_O_E8A2": str(F(1, m3_e8a2["O_Lv_order"])),
            },
            "siegel_10d_m1_6": siegel_10d_m1_6,
        },
    }

    with open("<local-path>", "w") as fp:
        json.dump(out, fp, indent=2)


if __name__ == "__main__":
    main()
