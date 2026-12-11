"""Run 1565 (Wave 19A):
1. Exact Arf-invariant / Bott-periodicity ladder across E_N for N = 8..40:
   - exact det(C_N) = -(N - 9), F_2 symplectic form omega_N, quadratic form q_N,
   - radical dim (0 for even N, 1 for odd N),
   - for even N = 2k (8..40): exact Arf(E_{2k}) via symplectic Gram-Schmidt,
     explicit orthogonal hyperbolic pairs, extraspecial group 2^{1+2k}_{+-},
     Frobenius-Schur indicator, minimal complex vs real dim, O^{+-}(2k, 2),
   - for odd N = 2k+1 (9..39): unique nonzero radical vector r_N, q_N(r_N),
     quotient group classification O^{+-}(2k, 2) vs Sp(2k, 2),
   - direct F_2 orbit verification for N = 8..17.
2. Exact F_2 Coxeter order ladder ord(M_{W_N}) across N = 8..24:
   - exact F_2 charpoly, irreducible factorization over F_2[x], and exact
     multiplicative order on F_2^N (and on F_2^N / rad for odd N),
   - comparison against Mersenne/Fermat numbers 2^m +- 1.
3. Exact 128D SO(128) real spinor lift of E_{12}, E_{13} and 128D test of E_{14}, E_{15}:
   - realification SU(64) -> SO(128) for E_{12} and E_{13}, braid & commuting
     relations on U_k = (I_{128} + T_k)/sqrt(2), exact orders in SO(128),
   - H_{14}^+ = 2^{1+14}_+ on R^{128} vs H_{14}^- = 2^{1+14}_- on C^{128} (16384 cosets),
     proof of E_{14} obstruction in SO(128)/GL(128, R) via Arf(E_{14})=1 and FS=-1,
   - genuine E_{14} (O^-(14, 2)) and E_{15} (Sp(14, 2)) in SU(128), all 14 edges &
     91 non-edges, exact orders ord_{SU(128)}(U_{W14}) and ord_{SU(128)}(U_{W15}).

Clean crystal only: tower/e8.py, tower/stack.py, sims/run1512/run.py,
sims/run1556/run.py, sims/run1558/run.py, sims/run1561/script.py.
Pure Python 3.9 stdlib only. Zero long dashes.
"""
import json
import math
import os
import random
import sys
import time
from collections import Counter, deque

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
from sims.run1556.run import kron_int  # noqa: E402
from sims.run1558.run import mat_to_signed_perm  # noqa: E402
from sims.run1561.script import (  # noqa: E402
    cartan_en,
    gi_mat_mul_nz,
    int_det,
    mat_mul_nz,
)


# ---------------------------------------------------------------------------
# Fast F_2 bitmask linear algebra, quadratic form, Arf invariant, charpoly
# ---------------------------------------------------------------------------

def popcount(x):
    return bin(x).count("1")


def f2_dot(x, y):
    return popcount(x & y) & 1


def build_omega_upper(C, n):
    """Return omega_rows (adjacency mod 2) and upper_nbrs (j > i)."""
    omega_rows = [0] * n
    upper_nbrs = [0] * n
    for i in range(n):
        row = 0
        up = 0
        for j in range(n):
            if i != j and (C[i][j] & 1):
                row |= (1 << j)
                if j > i:
                    up |= (1 << j)
        omega_rows[i] = row
        upper_nbrs[i] = up
    return omega_rows, upper_nbrs


def f2_omega(u, v, omega_rows, n):
    acc = 0
    for i in range(n):
        if (u >> i) & 1:
            acc ^= f2_dot(omega_rows[i], v)
    return acc


def f2_q_eval(x, upper_nbrs, n):
    """Evaluate q(x) = (sum x_i + sum_{i<j, adj} x_i x_j) mod 2."""
    lin = popcount(x) & 1
    quad = 0
    tmp = x
    while tmp:
        lsb = tmp & -tmp
        i = lsb.bit_length() - 1
        quad ^= popcount(x & upper_nbrs[i]) & 1
        tmp ^= lsb
    return lin ^ quad


def f2_nullspace(omega_rows, n):
    """Return a basis of rad(omega) = {v : omega(v, e_i) == 0 for all i}."""
    rows = omega_rows[:]
    comb = [1 << i for i in range(n)]
    piv_row = 0
    for col in range(n):
        piv = next((r for r in range(piv_row, n) if (rows[r] >> col) & 1), None)
        if piv is None:
            continue
        if piv != piv_row:
            rows[piv_row], rows[piv] = rows[piv], rows[piv_row]
            comb[piv_row], comb[piv] = comb[piv], comb[piv_row]
        for r in range(n):
            if r != piv_row and ((rows[r] >> col) & 1):
                rows[r] ^= rows[piv_row]
                comb[r] ^= comb[piv_row]
        piv_row += 1
    return [comb[r] for r in range(piv_row, n)]


def compute_arf_gram_schmidt(n, omega_rows, upper_nbrs):
    """Symplectic Gram-Schmidt over F_2 in O(n^3) without enumerating 2^n vectors."""
    assert n % 2 == 0
    basis = [1 << i for i in range(n)]
    pairs = []
    while basis:
        a = basis[0]
        b_idx = next((idx for idx in range(1, len(basis)) if f2_omega(a, basis[idx], omega_rows, n) == 1), None)
        assert b_idx is not None, "Symplectic form is degenerate!"
        b = basis[b_idx]
        pairs.append((a, b))
        rest = [basis[idx] for idx in range(1, len(basis)) if idx != b_idx]
        new_basis = []
        for v in rest:
            wb = f2_omega(v, b, omega_rows, n)
            wa = f2_omega(v, a, omega_rows, n)
            nv = v
            if wb:
                nv ^= a
            if wa:
                nv ^= b
            new_basis.append(nv)
        basis = new_basis
    arf = sum(f2_q_eval(a, upper_nbrs, n) * f2_q_eval(b, upper_nbrs, n) for a, b in pairs) % 2
    return arf, pairs


def f2_mat_eye(n):
    return tuple(1 << i for i in range(n))


def f2_mat_vec(M, x, n):
    out = 0
    for i in range(n):
        if f2_dot(M[i], x):
            out |= (1 << i)
    return out


def f2_mat_mul(A, B, n):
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


def f2_mat_pow(M, exp, n):
    res = f2_mat_eye(n)
    base = M
    e = exp
    while e > 0:
        if e & 1:
            res = f2_mat_mul(res, base, n)
        e >>= 1
        if e > 0:
            base = f2_mat_mul(base, base, n)
    return res


def f2_transvection_rows(v, omega_rows, n):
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


def f2_transvection_vec_apply(v_list, omega_v_list, start_vecs):
    """Fast BFS orbit using direct transvection formula t_v(x) = x ^ (omega(v, x) * v)."""
    seen = set(start_vecs)
    q_o = deque(start_vecs)
    pairs = list(zip(v_list, omega_v_list))
    while q_o:
        x = q_o.popleft()
        for v, om_v in pairs:
            if popcount(om_v & x) & 1:
                nx = x ^ v
                if nx not in seen:
                    seen.add(nx)
                    q_o.append(nx)
    return seen


# ---------------------------------------------------------------------------
# F_2[x] polynomial arithmetic, Bareiss charpoly, Cantor-Zassenhaus factoring
# ---------------------------------------------------------------------------

def poly_mul(a, b):
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        b >>= 1
    return res


def poly_divmod(a, b):
    assert b != 0
    db = b.bit_length() - 1
    q = 0
    while a != 0 and (a.bit_length() - 1) >= db:
        shift = (a.bit_length() - 1) - db
        q ^= (1 << shift)
        a ^= (b << shift)
    return q, a


def poly_mod(a, b):
    _, r = poly_divmod(a, b)
    return r


def poly_gcd(a, b):
    while b:
        _, r = poly_divmod(a, b)
        a, b = b, r
    return a


def poly_powmod(base, exp, mod):
    res = 1
    b = poly_mod(base, mod)
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mod(poly_mul(res, b), mod)
        e >>= 1
        if e > 0:
            b = poly_mod(poly_mul(b, b), mod)
    return res


def poly_deriv(p):
    """Formal derivative over F_2: keep odd-degree terms shifted right by 1."""
    # Even bits vanish, odd bit 2k+1 moves to 2k
    return (p & 0xAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA) >> 1


def poly_to_str(p):
    if p == 0:
        return "0"
    deg = p.bit_length() - 1
    terms = []
    for d in range(deg, -1, -1):
        if (p >> d) & 1:
            if d == 0:
                terms.append("1")
            elif d == 1:
                terms.append("x")
            else:
                terms.append(f"x^{d}")
    return " + ".join(terms)


def poly_is_self_reciprocal(p):
    deg = p.bit_length() - 1
    for d in range(deg + 1):
        if ((p >> d) & 1) != ((p >> (deg - d)) & 1):
            return False
    return True


def f2_charpoly_int(M, n):
    """Exact charpoly in F_2[x] encoded as bitmask integer (bit d = coeff of x^d)."""
    A = [[(2 if i == j else 0) ^ ((M[i] >> j) & 1) for j in range(n)] for i in range(n)]
    prev_piv = 1
    for k in range(n - 1):
        piv_r = next((r for r in range(k, n) if A[r][k] != 0), None)
        if piv_r is None:
            return 0
        if piv_r != k:
            A[k], A[piv_r] = A[piv_r], A[k]
        piv = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = poly_mul(A[i][j], piv) ^ poly_mul(A[i][k], A[k][j])
                q, rem = poly_divmod(num, prev_piv)
                assert rem == 0
                A[i][j] = q
        prev_piv = piv
    return A[n - 1][n - 1]


def f2_eval_poly_mat(p, M, n):
    res = tuple(0 for _ in range(n))
    cur = f2_mat_eye(n)
    deg = p.bit_length() - 1
    for d in range(deg + 1):
        if (p >> d) & 1:
            res = tuple(res[i] ^ cur[i] for i in range(n))
        if d < deg:
            cur = f2_mat_mul(cur, M, n)
    return res


def factor_f2_poly(f, rng):
    """Exact complete factorization of f in F_2[x] into (irreducible, multiplicity) pairs."""
    factors = Counter()

    def sqf_decompose(p):
        """Yun's / char-2 squarefree decomposition."""
        out = []
        mult = 1
        while p != 1:
            dp = poly_deriv(p)
            g = poly_gcd(p, dp)
            w = poly_divmod(p, g)[0]
            # w has all factors with multiplicity not divisible by 2
            # Split w into squarefree parts
            i = 1
            while w != 1:
                y = poly_gcd(w, g)
                z = poly_divmod(w, y)[0]
                if z != 1:
                    out.append((z, i * mult))
                w = y
                g = poly_divmod(g, y)[0]
                i += 1
            # Now g is a square in F_2[x]; take square root
            if g != 1:
                sqrt_g = 0
                bit = 0
                while g:
                    if g & 1:
                        sqrt_g |= (1 << bit)
                    g >>= 2
                    bit += 1
                p = sqrt_g
                mult *= 2
            else:
                p = 1
        return out

    def edf(g, d):
        """Cantor-Zassenhaus equal-degree factorization of squarefree g (all irreds of degree d)."""
        if g.bit_length() - 1 == d:
            return [g]
        res = []
        todo = [g]
        while todo:
            cur = todo.pop()
            deg_c = cur.bit_length() - 1
            if deg_c == d:
                res.append(cur)
                continue
            while True:
                a = rng.randrange(2, 1 << deg_c)
                # Trace a + a^2 + ... + a^{2^{d-1}} mod cur
                tr = a
                sq = a
                for _ in range(d - 1):
                    sq = poly_mod(poly_mul(sq, sq), cur)
                    tr ^= sq
                h = poly_gcd(cur, tr)
                if h != 1 and h != cur:
                    todo.append(h)
                    todo.append(poly_divmod(cur, h)[0])
                    break
        return res

    for sqf_part, mult in sqf_decompose(f):
        # Distinct-degree factorization
        cur = sqf_part
        xp = 2  # x mod cur
        d = 1
        while cur != 1:
            xp = poly_mod(poly_mul(xp, xp), cur)  # x^{2^d} mod cur
            # Wait: at d=1 we want x^2 mod cur, so initialize xp=2 (x) and square each step
            g = poly_gcd(cur, xp ^ 2)  # gcd(cur, x^{2^d} - x)
            if g != 1:
                for ir in edf(g, d):
                    factors[ir] += mult
                cur = poly_divmod(cur, g)[0]
                xp = poly_mod(xp, cur) if cur != 1 else 0
            d += 1
            if 2 * d > (cur.bit_length() - 1) and cur != 1:
                factors[cur] += mult
                break
    return sorted(factors.items(), key=lambda kv: (kv[0].bit_length(), kv[0]))


def prime_factors(n):
    facs = Counter()
    d = 2
    while d * d <= n:
        while n % d == 0:
            facs[d] += 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        facs[n] += 1
    return facs


def f2_irred_order(ir):
    """Exact multiplicative order of x mod ir in F_2[x]/(ir), ir != x."""
    if ir == 3:  # x + 1
        return 1
    deg = ir.bit_length() - 1
    ord_bound = (1 << deg) - 1
    for p in prime_factors(ord_bound):
        while ord_bound % p == 0 and poly_powmod(2, ord_bound // p, ir) == 1:
            ord_bound //= p
    return ord_bound


def f2_matrix_exact_order_from_factors(M, n, fac_list):
    """Exact multiplicative order of M in GL(n, F_2) given charpoly factors."""
    # Order divides lcm_i(ord(ir_i)) * 2^ceil(log2(max_mult))
    lcm_odd = 1
    max_mult = 1
    for ir, mult in fac_list:
        o = f2_irred_order(ir)
        lcm_odd = (lcm_odd * o) // math.gcd(lcm_odd, o)
        if mult > max_mult:
            max_mult = mult
    p2 = 1
    while p2 < max_mult:
        p2 <<= 1
    bound = lcm_odd * p2
    I_n = f2_mat_eye(n)
    assert f2_mat_pow(M, bound, n) == I_n, "Bound does not annihilate M!"
    ord_val = bound
    for p in prime_factors(bound):
        while ord_val % p == 0 and f2_mat_pow(M, ord_val // p, n) == I_n:
            ord_val //= p
    # Final verification
    assert f2_mat_pow(M, ord_val, n) == I_n
    for p in prime_factors(ord_val):
        assert f2_mat_pow(M, ord_val // p, n) != I_n
    return ord_val


# ---------------------------------------------------------------------------
# Compact 128-index signed permutations & i-phased 128-index permutations
# ---------------------------------------------------------------------------

def sp128_mul(a, b):
    pa, sa = a
    pb, sb = b
    return (
        tuple(pb[pa[i]] for i in range(128)),
        tuple(sa[i] * sb[pa[i]] for i in range(128)),
    )


def sp128_canon(a):
    pa, sa = a
    if sa[0] == 1:
        return a
    return (pa, tuple(-x for x in sa))


def sp128_is_I(a):
    pa, sa = a
    return all(pa[i] == i and sa[i] == 1 for i in range(128))


def spc128_mul(a, b):
    pa, sa = a
    pb, sb = b
    return (
        tuple(pb[pa[i]] for i in range(128)),
        tuple((sa[i] + sb[pa[i]]) & 3 for i in range(128)),
    )


def spc128_canon(a):
    pa, sa = a
    s0 = sa[0]
    if s0 == 0:
        return a
    return (pa, tuple((x - s0) & 3 for x in sa))


def spc128_is_I(a):
    pa, sa = a
    return all(pa[i] == i and sa[i] == 0 for i in range(128))


def spc128_is_negI(a):
    pa, sa = a
    return all(pa[i] == i and sa[i] == 2 for i in range(128))


def spc128_from_mat_gi(M_re, M_im):
    perm = []
    ph = []
    for i in range(128):
        nz = []
        for j in range(128):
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


def int_mat_pow_scaled(A, L_sqrt2_pow, exp):
    """Compute A^exp factored by powers of 2 to keep entries minimal.
    Returns (M_int, rem_sqrt2_pow) representing M_int / (sqrt(2))^rem_sqrt2_pow.
    """
    n = len(A)

    def normalize(M, p):
        g = 0
        for row in M:
            for v in row:
                if v:
                    # count trailing zeros of v
                    tz = (v & -v).bit_length() - 1
                    g = tz if g == 0 else min(g, tz)
                    if g == 0:
                        return M, p
        if g > 0 and p >= 2:
            take = min(g, p // 2)
            if take > 0:
                M = [[v >> take for v in row] for row in M]
                p -= 2 * take
        return M, p

    res = mat_eye(n)
    res_p = 0
    base, base_p = normalize(A, L_sqrt2_pow)
    e = exp
    while e > 0:
        if e & 1:
            res = mat_mul_nz(res, base)
            res_p += base_p
            res, res_p = normalize(res, res_p)
        e >>= 1
        if e > 0:
            base = mat_mul_nz(base, base)
            base_p *= 2
            base, base_p = normalize(base, base_p)
    return res, res_p


def gi_mat_pow_scaled(A_re, A_im, L_sqrt2_pow, exp):
    """Compute (A_re + i A_im)^exp / (sqrt(2))^(L*exp) keeping powers of 2 factored out."""
    n = len(A_re)

    def normalize(Mr, Mi, p):
        g = None
        for i in range(n):
            rr = Mr[i]
            ri = Mi[i]
            for j in range(n):
                v = rr[j]
                if v:
                    tz = (v & -v).bit_length() - 1
                    g = tz if g is None else min(g, tz)
                    if g == 0:
                        return Mr, Mi, p
                v = ri[j]
                if v:
                    tz = (v & -v).bit_length() - 1
                    g = tz if g is None else min(g, tz)
                    if g == 0:
                        return Mr, Mi, p
        if g and p >= 2:
            take = min(g, p // 2)
            if take > 0:
                Mr = [[v >> take for v in row] for row in Mr]
                Mi = [[v >> take for v in row] for row in Mi]
                p -= 2 * take
        return Mr, Mi, p

    res_re = mat_eye(n)
    res_im = [[0] * n for _ in range(n)]
    res_p = 0
    base_re, base_im, base_p = normalize(A_re, A_im, L_sqrt2_pow)
    e = exp
    while e > 0:
        if e & 1:
            res_re, res_im = gi_mat_mul_nz(res_re, res_im, base_re, base_im)
            res_p += base_p
            res_re, res_im, res_p = normalize(res_re, res_im, res_p)
        e >>= 1
        if e > 0:
            base_re, base_im = gi_mat_mul_nz(base_re, base_im, base_re, base_im)
            base_p *= 2
            base_re, base_im, base_p = normalize(base_re, base_im, base_p)
    return res_re, res_im, res_p


def is_scaled_I_real(M, p):
    if p % 2 != 0:
        return False
    sc = 1 << (p // 2)
    n = len(M)
    for i in range(n):
        row = M[i]
        for j in range(n):
            if row[j] != (sc if i == j else 0):
                return False
    return True


def is_scaled_scalar_gi(Mr, Mi, p):
    """Check if (Mr + i Mi) / sqrt(2)^p is a scalar multiple of I_n, returning label or None."""
    n = len(Mr)
    r0, i0 = Mr[0][0], Mi[0][0]
    for i in range(n):
        for j in range(n):
            if i == j:
                if Mr[i][j] != r0 or Mi[i][j] != i0:
                    return None
            else:
                if Mr[i][j] != 0 or Mi[i][j] != 0:
                    return None
    return (r0, i0, p)


def is_scaled_I_gi(Mr, Mi, p):
    if p % 2 != 0:
        return False
    sc = 1 << (p // 2)
    n = len(Mr)
    for i in range(n):
        for j in range(n):
            if Mr[i][j] != (sc if i == j else 0) or Mi[i][j] != 0:
                return False
    return True


def tree_bipartite_order(C, n):
    """Return (G_indices_0based, F_indices_0based) 2-coloring of tree C."""
    color = [-1] * n
    color[0] = 0
    q = deque([0])
    while q:
        u = q.popleft()
        for v in range(n):
            if v != u and C[u][v] == -1 and color[v] == -1:
                color[v] = 1 - color[u]
                q.append(v)
    F_set = [i for i in range(n) if color[i] == 0]
    G_set = [i for i in range(n) if color[i] == 1]
    return G_set, F_set


# ---------------------------------------------------------------------------
# Main Wave 19A Experiment
# ---------------------------------------------------------------------------

def main():
    t_start = time.time()
    rng = random.Random(1565)
    print("=== RUN 1565 (WAVE 19A): Arf/Bott Ladder (E8..E40), F2 Coxeter Ladder (E8..E24), and 128D Spinors (E12..E15) ===")

    # Check clean crystal agreement
    assert cartan_en(8) == e8.CARTAN
    assert cartan_en(9) == stack.C9
    assert cartan_en(10) == stack.C10

    # =======================================================================
    # PART 1: Exact Arf-invariant / Bott-periodicity ladder across E_8..E_40
    # =======================================================================
    print("\n--- PART 1: Arf-Invariant & Bott-Periodicity Ladder (E_8..E_40) ---")
    t1 = time.time()

    part1_rows = []
    even_arf_list = []
    odd_qrad_list = []

    for N in range(8, 41):
        C = cartan_en(N)
        det_val = int_det(C)
        assert det_val == -(N - 9), f"det(C_{N}) = {det_val} != {-(N - 9)}"
        omega_rows, upper_nbrs = build_omega_upper(C, N)
        rad_basis = f2_nullspace(omega_rows, N)

        if N % 2 == 0:
            k = N // 2
            assert (det_val & 1) == 1
            assert len(rad_basis) == 0
            arf_gs, symp_pairs = compute_arf_gram_schmidt(N, omega_rows, upper_nbrs)

            # Cross-check with explicit E_8 + orthogonal hyperbolic pairs (a_m, b_m) for m = 5..k
            # a_m = e_2 + e_5 + e_7 + ... + e_{2m-1}, b_m = e_{2m}
            arf_e8, _ = compute_arf_gram_schmidt(8, [r & 255 for r in omega_rows[:8]], [u & 255 for u in upper_nbrs[:8]])
            assert arf_e8 == 0
            pairs_tail = []
            for m in range(5, k + 1):
                am = (1 << 1)
                for j in range(5, 2 * m, 2):
                    am |= (1 << (j - 1))
                bm = 1 << (2 * m - 1)
                # Verify orthogonal to E_8 and all earlier pairs
                for j in range(8):
                    assert f2_omega(am, 1 << j, omega_rows, N) == 0
                    assert f2_omega(bm, 1 << j, omega_rows, N) == 0
                for prev_a, prev_b in pairs_tail:
                    assert f2_omega(am, prev_a, omega_rows, N) == 0
                    assert f2_omega(am, prev_b, omega_rows, N) == 0
                    assert f2_omega(bm, prev_a, omega_rows, N) == 0
                    assert f2_omega(bm, prev_b, omega_rows, N) == 0
                assert f2_omega(am, bm, omega_rows, N) == 1
                qa = f2_q_eval(am, upper_nbrs, N)
                qb = f2_q_eval(bm, upper_nbrs, N)
                assert qa == (m - 1) % 2 and qb == 1
                pairs_tail.append((am, bm))
            arf_formula = sum(f2_q_eval(a, upper_nbrs, N) * f2_q_eval(b, upper_nbrs, N) for a, b in pairs_tail) % 2
            assert arf_gs == arf_formula
            # Verify Bott periodicity formula: Arf(E_{2k}) = 1 iff (N mod 8) in (4, 6)
            expected_arf = 1 if (N % 8 in (4, 6)) else 0
            assert arf_gs == expected_arf

            # Direct brute-force count & orbit check for N <= 16
            brute_counts = None
            orbit_sizes = None
            if N <= 16:
                q0_cnt = sum(1 for x in range(1 << N) if f2_q_eval(x, upper_nbrs, N) == 0)
                q1_cnt = (1 << N) - q0_cnt
                sign_arf = 1 if arf_gs == 0 else -1
                assert q0_cnt == (1 << (N - 1)) + sign_arf * (1 << (k - 1))
                assert q1_cnt == (1 << (N - 1)) - sign_arf * (1 << (k - 1))
                v_list = [1 << i for i in range(N)]
                om_v_list = [omega_rows[i] for i in range(N)]
                orb_q1 = f2_transvection_vec_apply(v_list, om_v_list, [1])
                z_seed = next(x for x in range(1, 1 << N) if f2_q_eval(x, upper_nbrs, N) == 0)
                orb_q0 = f2_transvection_vec_apply(v_list, om_v_list, [z_seed])
                assert len(orb_q1) == q1_cnt and len(orb_q0) == q0_cnt - 1
                brute_counts = {"q0": q0_cnt, "q1": q1_cnt}
                orbit_sizes = {"zero": 1, "q0_nz": len(orb_q0), "q1": len(orb_q1)}

            eps = "+" if arf_gs == 0 else "-"
            fs = 1 if arf_gs == 0 else -1
            c_dim = 1 << k
            r_dim = (1 << k) if fs == 1 else (1 << (k + 1))
            row_info = {
                "N": N,
                "parity": "even",
                "k": k,
                "det_C": det_val,
                "rad_dim": 0,
                "arf": arf_gs,
                "extraspecial": f"2^{{1+{N}}}_{eps}",
                "FS": fs,
                "min_complex_dim": c_dim,
                "min_real_dim": r_dim,
                "group": f"O^{eps}({N}, 2)",
                "brute_q_counts": brute_counts,
                "direct_orbits": orbit_sizes,
            }
            even_arf_list.append((N, arf_gs))
            print(f"  N={N:2d} (even, k={k:2d}): det={det_val:3d}, rad=0, Arf={arf_gs}, {row_info['extraspecial']}, FS={fs:+d}, dimC=2^{k}, dimR=2^{k if fs==1 else k+1}, grp={row_info['group']}" + (f", orbits={orbit_sizes}" if orbit_sizes else ""))
        else:
            k = (N - 1) // 2
            assert (det_val & 1) == 0
            assert len(rad_basis) == 1
            r_vec = rad_basis[0]
            expected_r = (1 << 1)
            for j in range(5, N + 1, 2):
                expected_r |= (1 << (j - 1))
            assert r_vec == expected_r
            for j in range(N):
                assert f2_omega(r_vec, 1 << j, omega_rows, N) == 0
            qr = f2_q_eval(r_vec, upper_nbrs, N)
            assert qr == k % 2

            # Quotient F_2^{2k} = F_2^N / <r_N>, identified with nodes 1..2k
            # e_N projects to a_k = r_vec ^ (1 << (N-1)) in F_2^{2k}
            ak = r_vec ^ (1 << (N - 1))
            q_ak_in_quot = f2_q_eval(ak, [u & ((1 << (2 * k)) - 1) for u in upper_nbrs[:2 * k]], 2 * k)
            assert q_ak_in_quot == (1 - qr)
            arf_2k = 1 if ((2 * k) % 8 in (4, 6)) else 0
            eps_2k = "+" if arf_2k == 0 else "-"
            if qr == 0:
                quot_grp = f"O^{eps_2k}({2*k}, 2)"
            else:
                quot_grp = f"Sp({2*k}, 2) (widening O^{eps_2k}({2*k}, 2))"

            orbit_sizes = None
            if 2 * k <= 16:
                om_2k = [r & ((1 << (2 * k)) - 1) for r in omega_rows[:2 * k]]
                up_2k = [u & ((1 << (2 * k)) - 1) for u in upper_nbrs[:2 * k]]
                v_list = [1 << i for i in range(2 * k)] + [ak]
                om_v_list = [om_2k[i] for i in range(2 * k)] + [0]
                # compute omega(ak, e_j) for j < 2k
                om_ak = 0
                for j in range(2 * k):
                    if f2_omega(ak, 1 << j, om_2k, 2 * k):
                        om_ak |= (1 << j)
                om_v_list[-1] = om_ak
                orb1 = f2_transvection_vec_apply(v_list, om_v_list, [1])
                if qr == 1:
                    assert len(orb1) == (1 << (2 * k)) - 1
                    orbit_sizes = {"zero": 1, "nonzero": len(orb1)}
                else:
                    q0_cnt = sum(1 for x in range(1 << (2 * k)) if f2_q_eval(x, up_2k, 2 * k) == 0)
                    q1_cnt = (1 << (2 * k)) - q0_cnt
                    z_seed = next(x for x in range(1, 1 << (2 * k)) if f2_q_eval(x, up_2k, 2 * k) == 0)
                    orb0 = f2_transvection_vec_apply(v_list, om_v_list, [z_seed])
                    assert len(orb1) == q1_cnt and len(orb0) == q0_cnt - 1
                    orbit_sizes = {"zero": 1, "q0_nz": len(orb0), "q1": len(orb1)}

            r_nodes = [j + 1 for j in range(N) if (r_vec >> j) & 1]
            row_info = {
                "N": N,
                "parity": "odd",
                "k": k,
                "det_C": det_val,
                "rad_dim": 1,
                "r_N_nodes_1based": r_nodes,
                "q_rN": qr,
                "q_2k_of_eN_proj": q_ak_in_quot,
                "quotient_group": quot_grp,
                "direct_quot_orbits": orbit_sizes,
            }
            odd_qrad_list.append((N, qr))
            print(f"  N={N:2d} (odd,  k={k:2d}): det={det_val:3d}, rad=1, q(r_N)={qr}, q_2k(e_N')={q_ak_in_quot}, quot_grp={quot_grp}" + (f", quot_orbits={orbit_sizes}" if orbit_sizes else ""))
        part1_rows.append(row_info)

    assert [a for _, a in even_arf_list] == [0, 0, 1, 1] * 4 + [0]  # N=8..40 (17 even values)
    assert [q for _, q in odd_qrad_list] == [0, 1] * 8  # N=9..39 (16 odd values)
    print(f"  Part 1 complete in {time.time() - t1:.3f}s: Bott period-8 Arf = [0,0,1,1,...] and odd q(r_N) = [0,1,0,1,...] verified for ALL N=8..40!")

    # =======================================================================
    # PART 2: Exact F_2 Coxeter order ladder across N = 8..24
    # =======================================================================
    print("\n--- PART 2: F_2 Coxeter Order Ladder (N = 8..24) ---")
    t2 = time.time()

    part2_rows = []
    coxeter_orders_quot = {}
    coxeter_orders_full = {}

    for N in range(8, 25):
        C = cartan_en(N)
        omega_rows, upper_nbrs = build_omega_upper(C, N)
        M_gens = [f2_transvection_rows(1 << i, omega_rows, N) for i in range(N)]

        # Sequential M_W = M_N ... M_1
        MW = f2_mat_eye(N)
        for m in M_gens:
            MW = f2_mat_mul(m, MW, N)

        # Bipartite M_W_bip = M_{G} M_{F}
        G_idx, F_idx = tree_bipartite_order(C, N)
        MW_bip = f2_mat_eye(N)
        for idx in F_idx + G_idx:
            MW_bip = f2_mat_mul(M_gens[idx], MW_bip, N)

        cp_seq = f2_charpoly_int(MW, N)
        cp_bip = f2_charpoly_int(MW_bip, N)
        assert cp_seq == cp_bip
        assert f2_eval_poly_mat(cp_seq, MW, N) == tuple(0 for _ in range(N))

        facs_seq = factor_f2_poly(cp_seq, rng)
        # Verify product of factors reconstructs cp_seq
        prod_check = 1
        for ir, mult in facs_seq:
            for _ in range(mult):
                prod_check = poly_mul(prod_check, ir)
        assert prod_check == cp_seq

        ord_seq = f2_matrix_exact_order_from_factors(MW, N, facs_seq)
        ord_bip = f2_matrix_exact_order_from_factors(MW_bip, N, facs_seq)
        assert ord_seq == ord_bip
        coxeter_orders_full[N] = ord_seq

        # Quotient matrix for odd N
        quot_info = None
        if N % 2 == 1:
            n_q = N - 1
            om_q = [r & ((1 << n_q) - 1) for r in omega_rows[:n_q]]
            rad = f2_nullspace(omega_rows, N)[0]
            ak = rad ^ (1 << (N - 1))
            M_q_gens = [f2_transvection_rows(1 << i, om_q, n_q) for i in range(n_q)] + [
                f2_transvection_rows(ak, om_q, n_q)
            ]
            # Verify projection compatibility pi(M_i(e_j)) == M_q_i(pi(e_j))
            def pi_vec(v):
                return (v ^ rad) if ((v >> (N - 1)) & 1) else v
            for i in range(N):
                for j in range(N):
                    assert pi_vec(f2_mat_vec(M_gens[i], 1 << j, N)) == f2_mat_vec(M_q_gens[i], pi_vec(1 << j), n_q)

            MW_q = f2_mat_eye(n_q)
            for m in M_q_gens:
                MW_q = f2_mat_mul(m, MW_q, n_q)
            cp_q = f2_charpoly_int(MW_q, n_q)
            assert poly_mul(cp_q, 3) == cp_seq  # (x + 1) * cp_q == cp_seq!
            facs_q = factor_f2_poly(cp_q, rng)
            ord_q = f2_matrix_exact_order_from_factors(MW_q, n_q, facs_q)
            coxeter_orders_quot[N] = ord_q
            quot_info = {
                "quot_dim": n_q,
                "ord_quot": ord_q,
                "ord_ratio_full_over_quot": ord_seq // ord_q,
                "cp_quot_hex": hex(cp_q),
                "factors_quot": [
                    {
                        "deg": ir.bit_length() - 1,
                        "mult": mult,
                        "poly": poly_to_str(ir),
                        "self_recip": poly_is_self_reciprocal(ir),
                        "irred_ord": f2_irred_order(ir),
                    }
                    for ir, mult in facs_q
                ],
            }
        else:
            coxeter_orders_quot[N] = ord_seq

        fac_summary = [
            {
                "deg": ir.bit_length() - 1,
                "mult": mult,
                "poly": poly_to_str(ir),
                "self_recip": poly_is_self_reciprocal(ir),
                "irred_ord": f2_irred_order(ir),
            }
            for ir, mult in facs_seq
        ]
        # Check proximity / divisibility with Mersenne/Fermat 2^m +- 1 for m = 1..14
        mf_hits = []
        for m in range(2, 15):
            if (1 << m) - 1 == ord_seq:
                mf_hits.append(f"== 2^{m}-1")
            if (1 << m) + 1 == ord_seq:
                mf_hits.append(f"== 2^{m}+1")

        row2 = {
            "N": N,
            "ord_full_F2N": ord_seq,
            "prime_factors_ord_full": dict(prime_factors(ord_seq)),
            "cp_full_is_self_recip": poly_is_self_reciprocal(cp_seq),
            "factors_full": fac_summary,
            "mersenne_fermat_exact": mf_hits,
            "quotient": quot_info,
        }
        part2_rows.append(row2)
        f_desc = " * ".join(
            f"(deg{f['deg']}, ord={f['irred_ord']}, sr={int(f['self_recip'])})^{f['mult']}"
            for f in fac_summary
        )
        q_str = f", quot_ord={quot_info['ord_quot']}" if quot_info else ""
        print(f"  N={N:2d}: ord_F2N={ord_seq:6d}{q_str}, facs=[{f_desc}]")

    print(f"  Part 2 complete in {time.time() - t2:.3f}s")

    # =======================================================================
    # PART 3: Exact 128D SO(128) (E_{12}, E_{13}) & SU(128) (E_{14}, E_{15})
    # =======================================================================
    print("\n--- PART 3: 128D SO(128) Realification (E12, E13) & 128D Test (E14, E15) ---")
    t3 = time.time()

    # Build 32D E_{10} generators from clean crystal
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
    I128 = mat_eye(128)
    negI128 = mat_neg(I128)
    zero64 = [[0] * 64 for _ in range(64)]
    zero128 = [[0] * 128 for _ in range(128)]
    neg4I128 = [[-4 if i == j else 0 for j in range(128)] for i in range(128)]
    neg8I128 = [[-8 if i == j else 0 for j in range(128)] for i in range(128)]

    T32 = [kron_int(hatT_16[k], I2) for k in range(8)]
    T32.append(kron_int(hatT_16[8], sigma_z))
    T32.append(kron_int(I16, J2))
    Z32 = kron_int(I16, sigma_z)

    # Build 64D SU(64) E_{12} & E_{13} generators as in Run 1561
    T64_gi = [(kron_int(I2, T32[k]), zero64) for k in range(10)]
    T64_gi.append((zero64, kron_int(sigma_z, Z32)))
    T64_gi.append((zero64, kron_int(sigma_x, I32)))
    prod_2579_32 = mat_mul_nz(mat_mul_nz(T32[1], T32[4]), mat_mul_nz(T32[6], T32[8]))
    A6_64_re, A6_64_im = gi_mat_mul_nz(kron_int(I2, prod_2579_32), zero64, T64_gi[10][0], T64_gi[10][1])
    T64_gi.append((A6_64_re, A6_64_im))  # T_13 = T_2 T_5 T_7 T_9 T_11 = A6

    # -----------------------------------------------------------------------
    # 3A: 128D Realification SU(64) -> SO(128) for E_{12} and E_{13}
    # -----------------------------------------------------------------------
    t3a = time.time()
    T128_real = [
        mat_add(kron_int(I2, r), kron_int(J2, im))
        for r, im in T64_gi
    ]
    S128_real = [mat_add(I128, Tk) for Tk in T128_real]

    C13 = cartan_en(13)
    for k in range(13):
        assert T128_real[k] == mat_neg(mat_T(T128_real[k]))
        assert mat_mul_nz(T128_real[k], T128_real[k]) == negI128
        assert mat_mul_nz(mat_mul_nz(S128_real[k], S128_real[k]), mat_mul_nz(S128_real[k], S128_real[k])) == neg4I128
        # U_k U_k^T = I_128 <=> S_k S_k^T = 2 I_128
        assert mat_mul_nz(S128_real[k], mat_T(S128_real[k])) == [[2 if i == j else 0 for j in range(128)] for i in range(128)]

    edges_13_real = []
    nonedges_13_real = []
    for i in range(13):
        for j in range(i + 1, 13):
            tij = mat_mul_nz(T128_real[i], T128_real[j])
            tji = mat_mul_nz(T128_real[j], T128_real[i])
            sij = mat_mul_nz(S128_real[i], S128_real[j])
            sji = mat_mul_nz(S128_real[j], S128_real[i])
            if C13[i][j] == -1:
                assert tij == mat_neg(tji)
                assert mat_mul_nz(sij, S128_real[i]) == mat_mul_nz(sji, S128_real[j])
                sij3 = mat_mul_nz(mat_mul_nz(sij, sij), sij)
                assert sij3 == neg8I128
                edges_13_real.append((i + 1, j + 1))
            else:
                assert tij == tji
                assert sij == sji
                nonedges_13_real.append((i + 1, j + 1))
    assert len(edges_13_real) == 12 and len(nonedges_13_real) == 66

    def check_real128_coxeter(seq_1based, expected_ord, tag):
        L = len(seq_1based)
        Sw = I128
        for idx1 in seq_1based:
            Sw = mat_mul_nz(S128_real[idx1 - 1], Sw)
        sc_u = 1 << L
        assert mat_mul_nz(Sw, mat_T(Sw)) == [[sc_u if i == j else 0 for j in range(128)] for i in range(128)]
        M_exp, p_exp = int_mat_pow_scaled(Sw, L, expected_ord)
        assert is_scaled_I_real(M_exp, p_exp)
        for p in prime_factors(expected_ord):
            Mp, pp = int_mat_pow_scaled(Sw, L, expected_ord // p)
            assert not is_scaled_I_real(Mp, pp)
        print(f"  [{tag}] verified exact order in SO(128) = {expected_ord}")
        return {"tag": tag, "seq_1based": seq_1based, "exact_ord_SO128": expected_ord}

    uw12_r128_seq = check_real128_coxeter(list(range(1, 13)), 102, "UW12_SO128_seq")
    uw12_r128_bip = check_real128_coxeter([3, 2, 5, 7, 9, 11, 1, 4, 6, 8, 10, 12], 102, "UW12_SO128_bip")
    uw13_r128_seq = check_real128_coxeter(list(range(1, 14)), 68, "UW13_SO128_seq")
    uw13_r128_bip = check_real128_coxeter([3, 2, 5, 7, 9, 11, 13, 1, 4, 6, 8, 10, 12], 68, "UW13_SO128_bip")

    part3a_res = {
        "timing_sec": round(time.time() - t3a, 3),
        "E12_E13_12_edges_verified": len(edges_13_real),
        "E12_E13_66_nonedges_verified": len(nonedges_13_real),
        "U_W12_SO128": {"sequential": uw12_r128_seq, "bipartite": uw12_r128_bip},
        "U_W13_SO128": {"sequential": uw13_r128_seq, "bipartite": uw13_r128_bip},
    }

    # -----------------------------------------------------------------------
    # 3B: H_14^+ on R^{128} obstruction vs genuine E_{14} & E_{15} in SU(128)
    # -----------------------------------------------------------------------
    t3b = time.time()

    # Build H_14^+ = 2^{1+14}_+ on R^{128}
    I4 = mat_eye(4)
    H14p_gens = (
        [kron_int(I4, T32[k]) for k in range(10)]
        + [kron_int(I2, kron_int(sigma_z, I32)), kron_int(I2, kron_int(sigma_x, I32))]
        + [kron_int(sigma_z, I64), kron_int(sigma_x, I64)]
    )
    H14p_gens_sp = [mat_to_signed_perm(G) for G in H14p_gens]
    I128_sp = (tuple(range(128)), (0,) * 128)  # unused placeholder; real sp128 uses signs +-1
    I128_sp_real = (tuple(range(128)), (1,) * 128)
    P14p_of_x = [None] * 16384
    canon14p_to_x = {}
    q14_plus = [0] * 16384
    P14p_of_x[0] = I128_sp_real
    canon14p_to_x[sp128_canon(I128_sp_real)] = 0
    for x in range(1, 16384):
        low = (x & -x).bit_length() - 1
        rest = x ^ (1 << low)
        px = sp128_mul(H14p_gens_sp[low], P14p_of_x[rest])
        P14p_of_x[x] = px
        cpx = sp128_canon(px)
        assert cpx not in canon14p_to_x
        canon14p_to_x[cpx] = x
        px2 = sp128_mul(px, px)
        q14_plus[x] = 0 if sp128_is_I(px2) else 1
    q14p_counts = Counter(q14_plus)
    assert q14p_counts[0] == 8256 and q14p_counts[1] == 8128
    FS_14p = (2 * 128 * (q14p_counts[0] - q14p_counts[1])) // 32768
    assert FS_14p == 1

    # Embed E_{12} inside H_14^+ (using k=1..10, T11' = Z (x) Z_32 in 64 -> bit 10^bit11?, wait:
    # We have real skew T1..10, and two commuting (Z,X) pairs: (bit 10,11) and (bit 12,13).
    # In H_14^+:
    #   bit 10 (I2 x Z x I32) commutes with k=1..10;
    #   let T11' = (I2 x J2 x Z32) -> (bit10 ^ bit11) ^ z32_x (q_+=1, anticommutes with T10);
    #   let T12' = (Z x X x I32) -> (bit12 ^ bit11) (q_+=0? Wait: Z x X is symmetric! J2 x X is skew: (bit12 ^ bit13 ^ bit11)!).
    # Let's verify an explicit E_{12} and E_{13} embedding inside H_{14}^+ and check ALL 16384 cosets for E_{14} completions!
    omega14p_mat = [[0] * 14 for _ in range(14)]
    for i in range(14):
        for j in range(14):
            if i != j and sp128_mul(H14p_gens_sp[i], H14p_gens_sp[j]) != sp128_mul(H14p_gens_sp[j], H14p_gens_sp[i]):
                omega14p_mat[i][j] = 1
    omega14p_rows = [sum((1 << j) for j in range(14) if omega14p_mat[i][j]) for i in range(14)]
    z32_x = canon14p_to_x[sp128_canon(mat_to_signed_perm(kron_int(I4, Z32)))]
    assert q14_plus[z32_x] == 0
    # T11' = (I2 x J2 x Z32): J2 = Z*X -> bit10 ^ bit11 ^ z32_x
    v11 = ((1 << 10) ^ (1 << 11)) ^ z32_x
    # T12' = (J2 x X x I32): J2 (bit12^13) x X (bit11) -> q_+(v12) = 1, commutes with k=1..10, anticommutes with v11!
    v12 = (1 << 12) ^ (1 << 13) ^ (1 << 11)
    # T13' = a6 = e2+e5+e7+e9+v11 (dependent in F_2^{14}, embedding E_{13} with r_{13}=0)
    a6_in_14p = ((1 << 1) ^ (1 << 4) ^ (1 << 6) ^ (1 << 8)) ^ v11
    e12_in_14p = [1 << k for k in range(10)] + [v11, v12]
    for i in range(12):
        for j in range(i + 1, 12):
            assert f2_omega(e12_in_14p[i], e12_in_14p[j], omega14p_rows, 14) == (1 if C13[i][j] == -1 else 0)
    # Search ALL 16384 cosets of H_14^+ for any E_13 completion (v13) and E_14 completion (v13, v14):
    v13_cands_14p = [
        x for x in range(16384)
        if all(f2_omega(x, e12_in_14p[k], omega14p_rows, 14) == (1 if k == 11 else 0) for k in range(12))
    ]
    assert len(v13_cands_14p) == 4 and a6_in_14p in v13_cands_14p
    # Only a6_in_14p has q_+=1 (all 3 independent v13 have q_+=0); and a6 commutes with E_12^perp so gives 0 v14s!
    e14_pairs_14p = []
    for x13 in v13_cands_14p:
        for x14 in range(16384):
            if (
                f2_omega(x14, x13, omega14p_rows, 14) == 1
                and all(f2_omega(x14, e12_in_14p[k], omega14p_rows, 14) == 0 for k in range(12))
            ):
                e14_pairs_14p.append((x13, x14))
    assert len(e14_pairs_14p) == 6
    assert all(q14_plus[x13] == 0 and q14_plus[x14] == 1 for x13, x14 in e14_pairs_14p)
    print(f"  3b-i. H_14^+ = 2^{{1+14}}_+ on R^{{128}}: q_+=0 ({q14p_counts[0]}), q_+=1 ({q14p_counts[1]}), FS=+1; E12 embeds with {len(e14_pairs_14p)} E14 completions, ALL having q_+(v13)=0 (OBSTRUCTED in so(128))!")

    # Genuine E_{14} and E_{15} in SU(128)!
    # T_k = I_2 (x) T64_k (k=1..12)
    # T_{13} = sigma_z (x) A_6^(64)  (where A_6 = T_2 T_5 T_7 T_9 T_{11} in SU(64))
    # T_{14} = sigma_x (x) (i I_{64})
    # T_{15} = -i (sigma_z (x) I_{64}) = i * (T_2 T_5 T_7 T_9 T_{11} T_{13})
    T15_gi = [(kron_int(I2, r), kron_int(I2, im)) for r, im in T64_gi[:12]]
    T15_gi.append((kron_int(sigma_z, A6_64_re), kron_int(sigma_z, A6_64_im)))
    T15_gi.append((zero128, kron_int(sigma_x, I64)))
    T15_gi.append((zero128, mat_neg(kron_int(sigma_z, I64))))

    S15_gi = [(mat_add(I128, r), im) for r, im in T15_gi]
    C15 = cartan_en(15)

    for k in range(15):
        tr, ti = T15_gi[k]
        assert tr == mat_neg(mat_T(tr)) and ti == mat_T(ti)
        tr2, ti2 = gi_mat_mul_nz(tr, ti, tr, ti)
        assert tr2 == negI128 and ti2 == zero128
        sr, si = S15_gi[k]
        sr4, si4, _ = gi_mat_pow_scaled(sr, si, 0, 4)
        # gi_mat_pow_scaled with L=0 never divides
        assert sr4 == neg4I128 and si4 == zero128

    edges_15 = []
    nonedges_15 = []
    for i in range(15):
        for j in range(i + 1, 15):
            tri, tii = T15_gi[i]
            trj, tij = T15_gi[j]
            ij_r, ij_i = gi_mat_mul_nz(tri, tii, trj, tij)
            ji_r, ji_i = gi_mat_mul_nz(trj, tij, tri, tii)
            sri, sii = S15_gi[i]
            srj, sij = S15_gi[j]
            sij_r, sij_i = gi_mat_mul_nz(sri, sii, srj, sij)
            sji_r, sji_i = gi_mat_mul_nz(srj, sij, sri, sii)
            if C15[i][j] == -1:
                assert ij_r == mat_neg(ji_r) and ij_i == mat_neg(ji_i)
                aba_r, aba_i = gi_mat_mul_nz(sij_r, sij_i, sri, sii)
                bab_r, bab_i = gi_mat_mul_nz(sji_r, sji_i, srj, sij)
                assert aba_r == bab_r and aba_i == bab_i
                ab2_r, ab2_i = gi_mat_mul_nz(sij_r, sij_i, sij_r, sij_i)
                ab3_r, ab3_i = gi_mat_mul_nz(ab2_r, ab2_i, sij_r, sij_i)
                assert ab3_r == neg8I128 and ab3_i == zero128
                edges_15.append((i + 1, j + 1))
            else:
                assert ij_r == ji_r and ij_i == ji_i
                assert sij_r == sji_r and sij_i == sji_i
                nonedges_15.append((i + 1, j + 1))
    assert len(edges_15) == 14 and len(nonedges_15) == 91

    # Enumerate all 16,384 cosets of H_{14}^- = <T_1..T_{14}> using spc128
    T14_spc = [spc128_from_mat_gi(r, im) for r, im in T15_gi[:14]]
    I128_spc = (tuple(range(128)), (0,) * 128)
    P14m_of_x = [None] * 16384
    canon14m_to_x = {}
    q14_minus = [0] * 16384
    P14m_of_x[0] = I128_spc
    canon14m_to_x[spc128_canon(I128_spc)] = 0
    for x in range(1, 16384):
        low = (x & -x).bit_length() - 1
        rest = x ^ (1 << low)
        px = spc128_mul(T14_spc[low], P14m_of_x[rest])
        P14m_of_x[x] = px
        cpx = spc128_canon(px)
        assert cpx not in canon14m_to_x
        canon14m_to_x[cpx] = x
        px2 = spc128_mul(px, px)
        q14_minus[x] = 0 if spc128_is_I(px2) else 1
        assert spc128_is_I(px2) or spc128_is_negI(px2)
    q14m_counts = Counter(q14_minus)
    assert q14m_counts[0] == 8128 and q14m_counts[1] == 8256
    FS_14m = (2 * 128 * (q14m_counts[0] - q14m_counts[1])) // 32768
    assert FS_14m == -1

    # Verify T_{15} projects to a_7 = e2+e5+e7+e9+e11+e13 with q_minus(a_7) == 0
    T15_spc = spc128_from_mat_gi(T15_gi[14][0], T15_gi[14][1])
    t15_x = canon14m_to_x[spc128_canon(T15_spc)]
    a7 = (1 << 1) | (1 << 4) | (1 << 6) | (1 << 8) | (1 << 10) | (1 << 12)
    assert t15_x == a7 and q14_minus[t15_x] == 0

    print(f"  3b-ii. H_14^- = 2^{{1+14}}_- in SU(128): 16384 cosets (|H_14^-|=32768), q_-=0 ({q14m_counts[0]}), q_-=1 ({q14m_counts[1]}) -> FS={FS_14m} (no GL(128,R) rep!). E15 verified (14 edges, 91 non-edges); T_15 -> a_7 (q_-=0) widening O^-(14,2) -> Sp(14,2).")

    # Compute exact SU(128) orders of U_{W14} and U_{W15} (sequential & bipartite)
    def analyze_su128_coxeter(seq_1based, d_f2_quot, tag):
        L = len(seq_1based)
        cur_re, cur_im = I128, zero128
        for idx1 in seq_1based:
            sr, si = S15_gi[idx1 - 1]
            cur_re, cur_im = gi_mat_mul_nz(sr, si, cur_re, cur_im)
        # Verify unitarity: cur * cur^dag == 2^L * I_128
        cur_dag_re = mat_T(cur_re)
        cur_dag_im = mat_neg(mat_T(cur_im))
        uud_re, uud_im = gi_mat_mul_nz(cur_re, cur_im, cur_dag_re, cur_dag_im)
        sc_u = 1 << L
        assert uud_re == [[sc_u if i == j else 0 for j in range(128)] for i in range(128)] and uud_im == zero128

        # Compute U^{d_f2_quot}
        ud_re, ud_im, ud_p = gi_mat_pow_scaled(cur_re, cur_im, L, d_f2_quot)
        sc_info = is_scaled_scalar_gi(ud_re, ud_im, ud_p)
        if sc_info is not None:
            r0, i0, p = sc_info
            m_ud = 1
            cr, ci, cp = r0, i0, p
            while True:
                if cp % 2 == 0 and ci == 0 and cr == (1 << (cp // 2)):
                    break
                cr, ci = cr * r0 - ci * i0, cr * i0 + ci * r0
                cp += p
                while cp >= 2 and (cr & 1) == 0 and (ci & 1) == 0:
                    cr >>= 1
                    ci >>= 1
                    cp -= 2
                m_ud += 1
                assert m_ud <= 16
            ud_desc = f"scalar ({r0} + {i0}*i) / 2^({p}/2)"
        else:
            # General case: raise Ud to small powers m = 1..16
            m_ud = None
            cur_ud_re, cur_ud_im, cur_ud_p = ud_re, ud_im, ud_p
            for m in range(1, 17):
                if is_scaled_I_gi(cur_ud_re, cur_ud_im, cur_ud_p):
                    m_ud = m
                    break
                cur_ud_re, cur_ud_im = gi_mat_mul_nz(cur_ud_re, cur_ud_im, ud_re, ud_im)
                cur_ud_p += ud_p
                # factor out powers of 2
                while cur_ud_p >= 2 and all((cur_ud_re[i][j] & 1) == 0 and (cur_ud_im[i][j] & 1) == 0 for i in range(128) for j in range(128)):
                    cur_ud_re = [[v >> 1 for v in row] for row in cur_ud_re]
                    cur_ud_im = [[v >> 1 for v in row] for row in cur_ud_im]
                    cur_ud_p -= 2
            assert m_ud is not None, f"{tag}: U^{d_f2_quot} did not reach I_128 in 16 steps!"
            ud_desc = "non-scalar Pauli/Clifford element"
        exact_ord = d_f2_quot * m_ud

        # Independent full order check: U^exact_ord == I and U^(exact_ord/p) != I for all primes p | exact_ord
        full_re, full_im, full_p = gi_mat_pow_scaled(cur_re, cur_im, L, exact_ord)
        assert is_scaled_I_gi(full_re, full_im, full_p)
        for pr in prime_factors(exact_ord):
            sub_re, sub_im, sub_p = gi_mat_pow_scaled(cur_re, cur_im, L, exact_ord // pr)
            assert not is_scaled_I_gi(sub_re, sub_im, sub_p)

        print(f"  [{tag}] ord_F2_quot={d_f2_quot}, U^d={ud_desc} (order {m_ud}), exact_ord_SU(128)={exact_ord}")
        return {
            "tag": tag,
            "seq_1based": seq_1based,
            "ord_F2_quot": d_f2_quot,
            "U_pow_d": ud_desc,
            "m_Ud": m_ud,
            "exact_ord_SU128": exact_ord,
        }

    d_14 = coxeter_orders_quot[14]
    d_15 = coxeter_orders_quot[15]
    G14, F14 = tree_bipartite_order(cartan_en(14), 14)
    G15, F15 = tree_bipartite_order(C15, 15)

    uw14_seq = analyze_su128_coxeter(list(range(1, 15)), d_14, "UW14_SU128_seq")
    uw14_bip = analyze_su128_coxeter([i + 1 for i in F14 + G14], d_14, "UW14_SU128_bip")
    uw15_seq = analyze_su128_coxeter(list(range(1, 16)), d_15, "UW15_SU128_seq")
    uw15_bip = analyze_su128_coxeter([i + 1 for i in F15 + G15], d_15, "UW15_SU128_bip")

    part3b_res = {
        "timing_sec": round(time.time() - t3b, 3),
        "H14_plus_R128": {
            "order": 32768,
            "cosets": 16384,
            "q_plus_0": q14p_counts[0],
            "q_plus_1_skew_spanning_so128": q14p_counts[1],
            "FS": FS_14p,
            "E12_E13_embed": True,
            "E14_completions_all_q_plus_0": True,
        },
        "H14_minus_SU128": {
            "order": 32768,
            "cosets": 16384,
            "q_minus_0": q14m_counts[0],
            "q_minus_1": q14m_counts[1],
            "FS": FS_14m,
            "realizable_in_GL128R_or_SO128": False,
        },
        "E14_and_E15_SU128": {
            "E15_14_edges_verified": len(edges_15),
            "E15_91_nonedges_verified": len(nonedges_15),
            "T15_projects_to_a7_with_q_minus_0": True,
            "E14_group_on_F2_14": "O^-(14, 2)",
            "E15_group_on_F2_14": "Sp(14, 2)",
            "U_W14_SU128": {"sequential": uw14_seq, "bipartite": uw14_bip},
            "U_W15_SU128": {"sequential": uw15_seq, "bipartite": uw15_bip},
        },
    }

    total_time = round(time.time() - t_start, 3)
    out = {
        "run": 1565,
        "wave": "19A",
        "total_timing_sec": total_time,
        "part1_arf_bott_E8_to_E40": part1_rows,
        "part2_f2_coxeter_orders_E8_to_E24": part2_rows,
        "part3a_128D_SO128_realification_E12_E13": part3a_res,
        "part3b_128D_E14_obstruction_and_E14_E15_SU128": part3b_res,
    }
    os.makedirs("sims/run1565", exist_ok=True)
    with open("sims/run1565/results.json", "w") as f:
        json.dump(out, f, indent=2)

    print(f"\n=== RUN 1565 COMPLETE in {total_time:.3f}s ===")


if __name__ == "__main__":
    main()
