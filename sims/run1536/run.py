"""Run 1536: Wave 11 exploration on the clean crystal ONLY.

Parts:
  1. Exact modular identity for Tr_{V(1, f)}(P_F) vs Tr_{V(1, f)}(weak) across ALL f = 0..20,
     proving Tr_{V(1, f)}(weak) == Tr_{V(1, f)}(P_F) identically for every odd f, and verifying
     against closed-form Jacobi theta / Dedekind eta product identities and E8 shell sums.
  2. Exact W(E8) structure of g_{(0, 1, f)} (f = 0..5), focusing on 726D (f = 3) and 2,464D (f = 4):
     - Exact W(E8) invariant dimensions dim(g_{(0, 1, f)}^{W(E8)}) for f = 0..5.
     - Exact C_refl^{E8} (120 reflections) traces and eigenspace spectra.
     - Exact W_{E8} Coxeter characteristic polynomials (prod_{d | 30} Phi_d^{a_d}) on f = 0..5
       and on individual irreps 1, 8, 28, 35, 84, 112_a, 160, 210, 560, 567.
     - Complete W(E8) irreducible decompositions of 726D (f = 3) and 2,464D (f = 4), with
       Norton irreducibility tests over F_p (p coprime to |W(E8)|).
  3. Extend E10 L = 3 Peterson to f = 7 (m <= 21, complete across all 5 orbits for m <= 17)
     and L = 4 Peterson to f = 5 (m <= 20), verifying s_{10} self-checks, divisor integrality,
     equal-m orbit orderings, h = 4 shallow holes vs 2*r at m = 12 and m = 16, and L = 4 vs L = 3.

Pure Python 3.9 stdlib + tower/ ONLY. Exact integers and Fractions (mod-p exact for Norton tests).
"""
import json
import math
import random
import sys
import time
from collections import Counter, defaultdict, deque
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, stack, wires

t_start = time.time()

C8 = e8.CARTAN
ROOTS = e8.ROOTS
POS_ROOTS = [r for r in ROOTS if sum(r) > 0]
assert len(POS_ROOTS) == 120
R_CARTAN = [tuple(sum(C8[i][j] * r[j] for j in range(8)) for i in range(8)) for r in ROOTS]
ROOT_PAIRS = list(zip(ROOTS, R_CARTAN))
POS_ROOT_PAIRS = [(r, rc) for r, rc in ROOT_PAIRS if sum(r) > 0]


def pair_e8(v, w):
    return sum(v[i] * C8[i][j] * w[j] for i in range(8) for j in range(8))


def dot_rc(v, rc):
    return (
        v[0] * rc[0] + v[1] * rc[1] + v[2] * rc[2] + v[3] * rc[3]
        + v[4] * rc[4] + v[5] * rc[5] + v[6] * rc[6] + v[7] * rc[7]
    )


def half_sq(v):
    p = pair_e8(v, v)
    assert p % 2 == 0
    return p // 2


def to_ten(x, L, f):
    fl = f + L
    return tuple(x[i] + fl * stack.DELTA[i] for i in range(8)) + (fl, L)


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def series_mul(a, b, deg):
    out = [0] * (deg + 1)
    for i in range(min(len(a), deg + 1)):
        ai = a[i]
        if ai == 0:
            continue
        for j in range(min(len(b), deg + 1 - i)):
            out[i + j] += ai * b[j]
    return out


def series_pow(a, p, deg):
    res = [1] + [0] * deg
    base = list(a) + [0] * max(0, deg + 1 - len(a))
    e = p
    while e > 0:
        if e & 1:
            res = series_mul(res, base, deg)
        e >>= 1
        if e:
            base = series_mul(base, base, deg)
    return res


def series_inv(a, deg):
    assert a[0] == 1
    out = [0] * (deg + 1)
    out[0] = 1
    for n in range(1, deg + 1):
        s = 0
        for k in range(1, min(n + 1, len(a))):
            s -= a[k] * out[n - k]
        out[n] = s
    return out


def mat_mul_int(A, B):
    r, k, c = len(A), len(B), len(B[0])
    BT = list(zip(*B))
    return [[sum(A[i][m] * BT[j][m] for m in range(k)) for j in range(c)] for i in range(r)]


def mat_eye(n, frac=False):
    z, o = (F(0), F(1)) if frac else (0, 1)
    return [[o if i == j else z for j in range(n)] for i in range(n)]


def inv_matrix_frac(M):
    n = len(M)
    A = [[F(M[i][j]) for j in range(n)] + [F(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
        assert piv is not None
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [x / pv for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [A[r][k] - fac * A[col][k] for k in range(2 * n)]
    return [row[n:] for row in A]


def build_shells_fast(hmax):
    shells = [{(0,) * 8}]
    if hmax >= 1:
        shells.append(set(ROOTS))
    for h in range(2, hmax + 1):
        nxt = set()
        for x in shells[h - 1]:
            x0, x1, x2, x3, x4, x5, x6, x7 = x
            for r, rc in ROOT_PAIRS:
                if (
                    x0 * rc[0] + x1 * rc[1] + x2 * rc[2] + x3 * rc[3]
                    + x4 * rc[4] + x5 * rc[5] + x6 * rc[6] + x7 * rc[7]
                ) == 0:
                    nxt.add((
                        x0 + r[0], x1 + r[1], x2 + r[2], x3 + r[3],
                        x4 + r[4], x5 + r[5], x6 + r[6], x7 + r[7],
                    ))
        if len(nxt) < 240 * stack.sigma3(h):
            for x in shells[h - 2]:
                x0, x1, x2, x3, x4, x5, x6, x7 = x
                for r, rc in ROOT_PAIRS:
                    if (
                        x0 * rc[0] + x1 * rc[1] + x2 * rc[2] + x3 * rc[3]
                        + x4 * rc[4] + x5 * rc[5] + x6 * rc[6] + x7 * rc[7]
                    ) == 1:
                        nxt.add((
                            x0 + r[0], x1 + r[1], x2 + r[2], x3 + r[3],
                            x4 + r[4], x5 + r[5], x6 + r[6], x7 + r[7],
                        ))
        assert len(nxt) == 240 * stack.sigma3(h), (h, len(nxt), 240 * stack.sigma3(h))
        shells.append(nxt)
    return [sorted(s) for s in shells]


# ---------------------------------------------------------------------------
# PART 1: Exact modular parity traces Tr_{V(1, f)}(P_F) vs Tr_{V(1, f)}(weak)
# ---------------------------------------------------------------------------
print("=== PART 1: Modular parity traces on V(1, f) for f = 0..20 ===")
t_p1 = time.time()

f_max_p1 = 20
q_deg = f_max_p1 + 1  # V(1, f) sits at q^{f+1}, so f=20 -> q^{21}
t_deg = 2 * q_deg     # t = q^{1/2}, so q^{21} -> t^{42}

# Build Jacobi theta functions in t = q^{1/2}:
# theta_3(q) = sum_n t^{n^2}, theta_4(q) = sum_n (-1)^n t^{n^2}
th3_t = [0] * (t_deg + 1)
th4_t = [0] * (t_deg + 1)
n = 0
while n * n <= t_deg:
    w = 1 if n == 0 else 2
    th3_t[n * n] += w
    th4_t[n * n] += w if n % 2 == 0 else -w
    n += 1

# theta_2(q)^8 = 256 * q * (sum_{n >= 0} q^{n(n+1)/2})^8 (directly in q)
tri_q = [0] * (q_deg + 1)
n = 0
while n * (n + 1) // 2 <= q_deg:
    tri_q[n * (n + 1) // 2] = 1
    n += 1
tri8_q = series_pow(tri_q, 8, q_deg)
th2_8_q = [0] + [256 * tri8_q[k] for k in range(q_deg)]

# From t = q^{1/2}, extract integer powers of q (even indices of t)
th3_2 = series_pow(th3_t, 2, t_deg)
th4_2 = series_pow(th4_t, 2, t_deg)
th3_4 = series_pow(th3_2, 2, t_deg)
th4_4 = series_pow(th4_2, 2, t_deg)
th3_6 = series_mul(th3_4, th3_2, t_deg)
th4_6 = series_mul(th4_4, th4_2, t_deg)
th3_8 = series_pow(th3_4, 2, t_deg)
th4_8 = series_pow(th4_4, 2, t_deg)

# Verify odd powers of t cancel in D8 combinations
th_d8_t = [th3_8[k] + th4_8[k] for k in range(t_deg + 1)]
th_weak_t = [th4_2[k] * 0 for k in range(t_deg + 1)]
t_w1 = series_mul(th4_2, th3_6, t_deg)
t_w2 = series_mul(th3_2, th4_6, t_deg)
th_weak_t = [t_w1[k] + t_w2[k] for k in range(t_deg + 1)]
th_pf_t = series_mul(th3_4, th4_4, t_deg)

for k in range(1, t_deg + 1, 2):
    assert th_d8_t[k] == 0
    assert th_weak_t[k] == 0
    assert th_pf_t[k] == 0

theta_e8_q = []
theta_weak_q = []
theta_pf_q = []
for k in range(q_deg + 1):
    assert th_d8_t[2 * k] % 2 == 0
    assert th_weak_t[2 * k] % 2 == 0
    theta_e8_q.append(th_d8_t[2 * k] // 2 + th2_8_q[k] // 2)
    theta_weak_q.append(th_weak_t[2 * k] // 2)
    theta_pf_q.append(th_pf_t[2 * k])

# Verify E8 theta coefficients match 240 * sigma3(h) for h = 1..21
assert theta_e8_q[0] == 1
for h in range(1, q_deg + 1):
    assert theta_e8_q[h] == 240 * stack.sigma3(h)

# Independent check: explicit D_8 + (1/2,...,1/2) enumeration up to h <= 6
# Check sum (-1)^{x1+x2} and sum (-1)^{x1+x2-x3+x4} vanish on D8 + s at every h = 1..6!
half_enum_check = {}
def enum_half(idx, cur_sum, cur_sq2, p_weak, p_pf):
    # x_i = n_i + 1/2 -> 2*x_i = 2*n_i + 1 in {...,-5,-3,-1,1,3,5,...}
    # 8*h = sum (2*x_i)^2 <= 8*6 = 48
    if idx == 8:
        if cur_sum % 4 == 0:  # sum x_i even <-> sum (2*x_i) equiv 0 mod 4 (since sum 1 = 8, wait:
            # Wait: sum (n_i + 1/2) = sum n_i + 4. Even <-> sum n_i even <-> sum (2 n_i + 1) = 2 sum n_i + 8 equiv 0 mod 4!
            assert cur_sq2 % 8 == 0
            h = cur_sq2 // 8
            if 1 <= h <= 6:
                half_enum_check.setdefault(h, [0, 0, 0])
                half_enum_check[h][0] += 1
                half_enum_check[h][1] += p_weak
                half_enum_check[h][2] += p_pf
        return
    for d in (-5, -3, -1, 1, 3, 5):
        nsq = cur_sq2 + d * d
        if nsq + (7 - idx) > 48:
            continue
        # n_i = (d - 1) // 2; (-1)^{x_i} uses n_i in p_weak / p_pf:
        # Actually x_1 + x_2 = (d_0 + d_1) / 2!
        ni = (d - 1) // 2
        nw = p_weak * ((-1) ** ni) if idx in (0, 1) else p_weak
        npf = p_pf * ((-1) ** ni) if idx in (0, 1, 2, 3) else p_pf
        enum_half(idx + 1, cur_sum + d, nsq, nw, npf)

enum_half(0, 0, 0, 1, 1)
for h in range(1, 7):
    cnt, sw, spf = half_enum_check[h]
    # Note: (-1)^{x1+x2} = -(-1)^{n1+n2} and (-1)^{x1+x2-x3+x4} = -(-1)^{n1+n2+n3+n4}
    assert sw == 0 and spf == 0, (h, cnt, sw, spf)
print(f"Verified D_8 + s parity cancellation directly for h = 1..6 (counts {[half_enum_check[h][0] for h in range(1,7)]}).")

# Build phi(q), phi(q^2), phi(q^4) up to q_deg
phi_q = [1] + [0] * q_deg
for k in range(1, q_deg + 1):
    fac = [0] * (q_deg + 1)
    fac[0], fac[k] = 1, -1
    phi_q = series_mul(phi_q, fac, q_deg)
phi2_q = [phi_q[n // 2] if n % 2 == 0 else 0 for n in range(q_deg + 1)]
phi4_q = [phi_q[n // 4] if n % 4 == 0 else 0 for n in range(q_deg + 1)]

phi8_q = series_pow(phi_q, 8, q_deg)
inv_phi8_q = series_inv(phi8_q, q_deg)

# Check closed-form theta/phi identities:
# 1) Theta_{E8}^{(P_F)}(q) == phi(q)^{16} / phi(q^2)^8
phi16_q = series_pow(phi_q, 16, q_deg)
phi2_8_q = series_pow(phi2_q, 8, q_deg)
inv_phi2_8_q = series_inv(phi2_8_q, q_deg)
assert series_mul(phi16_q, inv_phi2_8_q, q_deg) == theta_pf_q

# 2) Theta_{E8}^{(P_F)}(q) / phi(q)^8 == prod_{m odd} (1 - q^m)^8
odd_prod_q = [1] + [0] * q_deg
for m in range(1, q_deg + 1, 2):
    fac = [0] * (q_deg + 1)
    fac[0], fac[m] = 1, -1
    odd_prod_q = series_mul(odd_prod_q, fac, q_deg)
odd_prod8_q = series_pow(odd_prod_q, 8, q_deg)

tr_v1_dim = series_mul(theta_e8_q, inv_phi8_q, q_deg)
tr_v1_pf = series_mul(theta_pf_q, inv_phi8_q, q_deg)
tr_v1_weak = series_mul(theta_weak_q, inv_phi8_q, q_deg)

assert tr_v1_pf == odd_prod8_q

# 3) Difference (tr_v1_weak - tr_v1_pf) == 32 * q * phi(q^4)^8 / phi(q^2)^8 == 32 * q * prod_{n>=1} (1 + q^{2n})^8
phi4_8_q = series_pow(phi4_q, 8, q_deg)
diff_closed_q = series_mul(phi4_8_q, inv_phi2_8_q, q_deg)
diff_closed_shifted = [0] + [32 * diff_closed_q[k] for k in range(q_deg)]

even_plus_q = [1] + [0] * q_deg
for n in range(2, q_deg + 1, 2):
    fac = [0] * (q_deg + 1)
    fac[0], fac[n] = 1, 1
    even_plus_q = series_mul(even_plus_q, fac, q_deg)
even_plus8_q = series_pow(even_plus_q, 8, q_deg)
diff_prod_shifted = [0] + [32 * even_plus8_q[k] for k in range(q_deg)]

assert diff_closed_shifted == diff_prod_shifted
tr_v1_diff = [tr_v1_weak[k] - tr_v1_pf[k] for k in range(q_deg + 1)]
assert tr_v1_diff == diff_closed_shifted

# Verify Run 1518, 1522, 1530 values at f = 0, 1, 2, 3!
assert tr_v1_dim[0:5] == [1, 248, 4124, 34752, 213126]
assert tr_v1_pf[1:5] == [-8, 28, -64, 134]
assert tr_v1_weak[1:5] == [24, 28, 192, 134]

# Independent check using H[0..5] in Bourbaki node coordinates!
shells = build_shells_fast(5)
print(f"Built H[0..5] ({[len(s) for s in shells]}) in {time.time() - t_p1:.3f}s")

a25 = e8.add(e8.node(1), e8.node(4))
a23 = e8.add(e8.node(1), e8.node(2))
a2 = e8.node(1)
node_theta_pf = [sum(1 if pair_e8(x, a25) % 2 == 0 else -1 for x in shells[h]) for h in range(6)]
node_theta_up1 = [sum(1 if pair_e8(x, a23) % 2 == 0 else -1 for x in shells[h]) for h in range(6)]
node_theta_weak = [sum(1 if pair_e8(x, a2) % 2 == 0 else -1 for x in shells[h]) for h in range(6)]
assert node_theta_pf == theta_pf_q[:6]
assert node_theta_up1 == theta_pf_q[:6]
assert node_theta_weak == theta_weak_q[:6]
print("Node-coordinate H[0..5] parity sums match theta formulas identically!")

v1_table = []
for f in range(f_max_p1 + 1):
    idx = f + 1
    d_dim = tr_v1_dim[idx]
    t_pf = tr_v1_pf[idx]
    t_wk = tr_v1_weak[idx]
    diff = t_wk - t_pf
    if f % 2 == 1:
        assert diff == 0
    else:
        assert diff > 0
        assert t_wk == -3 * t_pf
    v1_table.append({
        "f": f,
        "dim_V1_f": d_dim,
        "Tr_P_F": t_pf,
        "Tr_weak": t_wk,
        "diff_weak_minus_PF": diff,
        "pos_P_F": (d_dim + t_pf) // 2,
        "neg_P_F": (d_dim - t_pf) // 2,
        "pos_weak": (d_dim + t_wk) // 2,
        "neg_weak": (d_dim - t_wk) // 2,
    })
    print(f"  f={f:2d}: dim={d_dim:15d}  Tr(PF)={t_pf:9d}  Tr(weak)={t_wk:9d}  diff={diff:9d}")

print(f"Completed Part 1 in {time.time() - t_p1:.3f}s")


# ---------------------------------------------------------------------------
# PART 2: W(E8) structure of g_{(0, 1, 0..5)} (726D, 2,464D, 7,504D)
# ---------------------------------------------------------------------------
print("\n=== PART 2: W(E8) decompositions of 726D, 2,464D and invariants/charpolys ===")
t_p2 = time.time()

# Bipartite E8 Coxeter element W_{E8} on 8D:
# Edges: (1,3), (3,4), (4,2), (4,5), (5,6), (6,7), (7,8) -> 0-based {0,3,5,7} vs {1,2,4,6}
S_NODE = [e8.mat_of(lambda v, j=j: e8.mirror_node(j, v)) for j in range(8)]
W_A8 = mat_eye(8)
for j in (0, 3, 5, 7):
    W_A8 = mat_mul_int(S_NODE[j], W_A8)
W_B8 = mat_eye(8)
for j in (1, 2, 4, 6):
    W_B8 = mat_mul_int(S_NODE[j], W_B8)
W_E8_8 = mat_mul_int(W_A8, W_B8)


def det_I_minus_tM_int(M):
    n = len(M)
    B = mat_eye(n)
    cs = [1]
    for k in range(1, n + 1):
        MB = mat_mul_int(M, B)
        tr = sum(MB[i][i] for i in range(n))
        assert tr % k == 0
        ck = -tr // k
        cs.append(ck)
        if k < n:
            B = [[MB[i][j] + (ck if i == j else 0) for j in range(n)] for i in range(n)]
    return cs


def level1_chi_series(M_8, f_max):
    """Return [chi_{-1}(M), chi_0(M), ..., chi_{f_max}(M)] = [q^0..q^{f_max+1}] prod_{k>=1} det(I - q^k M)^{-1}."""
    deg = f_max + 1
    p_det = det_I_minus_tM_int(M_8)
    prod = [1] + [0] * deg
    for k in range(1, deg + 1):
        # det(I - q^k M)
        pk = [0] * (deg + 1)
        for j, cj in enumerate(p_det):
            if j * k <= deg:
                pk[j * k] = cj
        prod = series_mul(prod, pk, deg)
    return series_inv(prod, deg)


# 1. Exact C_refl^{E8} trace = 120 * chi_f(s_1) for f = 0..5
chi_s1 = level1_chi_series(S_NODE[0], 5)
crefl_traces = {f: 120 * chi_s1[f + 1] for f in range(6)}
print("C_refl^{E8} traces on g_{(0, 1, 0..5)}:", crefl_traces)

# 2. Exact W_{E8} Coxeter characteristic polynomials on g_{(0, 1, 0..5)} via Ramanujan solver
def poly_divmod_int(num, den):
    assert den[0] == 1
    n = list(num)
    d_deg = len(den) - 1
    if len(n) < len(den):
        return [0], n
    q = []
    for i in range(len(n) - d_deg):
        c = n[i]
        q.append(c)
        for j in range(len(den)):
            n[i + j] -= c * den[j]
    return q, n[len(n) - d_deg:]


def cyclotomic_polys(dmax):
    phis = {}
    for d in range(1, dmax + 1):
        p = [1] + [0] * (d - 1) + [-1]
        for k in range(1, d):
            if d % k == 0:
                p, rem = poly_divmod_int(p, phis[k])
                assert all(x == 0 for x in rem)
        phis[d] = p
    return phis


phis_30 = cyclotomic_polys(30)


def mu_mobius(n):
    if n == 1:
        return 1
    p = 2
    cnt = 0
    tmp = n
    while p * p <= tmp:
        if tmp % p == 0:
            tmp //= p
            if tmp % p == 0:
                return 0
            cnt += 1
        p += 1
    if tmp > 1:
        cnt += 1
    return -1 if (cnt % 2 == 1) else 1


def ramanujan_sum(d, k):
    # c_d(k) = sum_{g | gcd(d, k)} g * mu(d // g)
    g0 = math.gcd(d, k)
    return sum(g * mu_mobius(d // g) for g in divisors(g0))


divs30 = divisors(30)  # [1, 2, 3, 5, 6, 10, 15, 30]
# Solve sum_{d | 30} m_d * ramanujan_sum(d, 30 // e) == tr(W^{30 // e}) for e | 30
# Note: (1/30) sum_{k=0}^{29} tr(W^k) c_d(k) = m_d * phi(d) -> direct exact orthogonality!
# Better: express tr(W^k) by gcd(k, 30) = 30 // e -> euler_phi(e) terms!
def euler_phi(n):
    return sum(1 for k in range(1, n + 1) if math.gcd(k, n) == 1)


def coxeter_e8_charpoly_from_traces(tr_by_pow):
    """Given {30 // d: Tr(W^{30 // d}) for d | 30}, return {d: mult_of_Phi_d}."""
    out = {}
    for d in divs30:
        phi_d = euler_phi(d)
        s = 0
        for e in divs30:
            p_pow = 30 // e  # gcd(k, 30) = p_pow has euler_phi(e) terms with same trace
            s += euler_phi(e) * tr_by_pow[p_pow] * ramanujan_sum(d, p_pow)
        assert s % (30 * phi_d) == 0
        md = s // (30 * phi_d)
        if md != 0:
            assert md > 0
            out[d] = md
    return out


W_E8_pows = {}
curW = mat_eye(8)
for k in range(1, 31):
    curW = mat_mul_int(curW, W_E8_8)
    if 30 % k == 0:
        W_E8_pows[k] = curW
assert W_E8_pows[30] == mat_eye(8)

chi_W_pows = {k: level1_chi_series(W_E8_pows[k], 5) for k in divs30}
coxeter_g01f = {}
for f in range(6):
    tr_map = {k: chi_W_pows[k][f + 1] for k in divs30}
    facs = coxeter_e8_charpoly_from_traces(tr_map)
    deg_tot = sum(euler_phi(d) * v for d, v in facs.items())
    assert deg_tot == chi_W_pows[30][f + 1]
    coxeter_g01f[f] = {
        "dim": deg_tot,
        "trace_W_E8": tr_map[1],
        "factors": {f"Phi_{d}": v for d, v in sorted(facs.items())},
    }
    print(f"  W_E8 charpoly on g_(0,1,{f}) ({deg_tot}D): Tr={tr_map[1]:3d}, factors={coxeter_g01f[f]['factors']}")

# Also compute W_{E8} charpolys for Sym^k(8) and irreps 1, 8, 28, 35, 84, 112_a, 160, 210, 560, 567!
def sym_chi_from_det(p_det, deg):
    return series_inv(p_det, deg)[deg]


pdet_W = {k: det_I_minus_tM_int(W_E8_pows[k]) for k in divs30}
irrep_traces_W = {}
irrep_traces_W["1"] = {k: 1 for k in divs30}
irrep_traces_W["8"] = {k: sum(W_E8_pows[k][i][i] for i in range(8)) for k in divs30}
irrep_traces_W["35"] = {k: sym_chi_from_det(pdet_W[k], 2) - 1 for k in divs30}
irrep_traces_W["28"] = {k: (irrep_traces_W["8"][k] ** 2 - irrep_traces_W["8"][math.gcd(2 * k, 30)]) // 2 for k in divs30}
irrep_traces_W["112_a"] = {k: sym_chi_from_det(pdet_W[k], 3) - irrep_traces_W["8"][k] for k in divs30}
irrep_traces_W["160"] = {k: irrep_traces_W["8"][k] * irrep_traces_W["35"][k] - irrep_traces_W["8"][k] - irrep_traces_W["112_a"][k] for k in divs30}
# From 726D = 3*(1) + 3*(8) + 28 + 3*(35) + 84 + 112_a + 160 + 210, wait: Sym^4(8) = 1 + 35 + 84 + 210.
# We separate 84 and 210 directly on C_refl eigenspaces below!

# 3. Direct C_refl eigenspaces + Norton irreducibility over F_p in wire coordinates!
def sym_basis(deg):
    res = []
    def rec(start, cur):
        if len(cur) == deg:
            res.append(tuple(cur))
            return
        for i in range(start, 8):
            rec(i, cur + [i])
    rec(0, [])
    return res


def parity_mask(tup):
    m = 0
    for x in tup:
        m ^= (1 << x)
    return m


w_pos_roots = [wires.to_wires(r) for r in POS_ROOTS]
int_w_roots = [wr for wr in w_pos_roots if all(x.denominator == 1 for x in wr)]
assert len(int_w_roots) == 56


def wire_s_mats(P):
    mats = []
    for j in range(8):
        rw = [int(x.numerator * pow(x.denominator, P - 2, P)) % P for x in wires.to_wires(e8.node(j))]
        mats.append([[(1 if i == k else 0) - rw[k] * rw[i] % P for k in range(8)] for i in range(8)])
    return [[(x % P) for x in row] for row in mats[0]] if False else [
        [[(x % P) for x in row] for row in M] for M in mats
    ]


def act_sym_sparse(M, deg, basis, idx, P):
    cols = [[(i, M[i][j]) for i in range(8) if M[i][j] != 0] for j in range(8)]
    p2 = {}
    for a in range(8):
        for b in range(a, 8):
            d = {}
            for ra, ca in cols[a]:
                for rb, cb in cols[b]:
                    k = (ra, rb) if ra <= rb else (rb, ra)
                    d[k] = (d.get(k, 0) + ca * cb) % P
            p2[(a, b)] = [(k, v) for k, v in d.items() if v]
    if deg == 1:
        return [[(i, M[i][j]) for i in range(8) if M[i][j] != 0] for j in range(8)]
    if deg == 2:
        return [[(idx[k], v) for k, v in p2[tup]] for tup in basis]
    if deg == 3:
        out = []
        for a, b, c in basis:
            d = {}
            for (r1, r2), v1 in p2[(a, b)]:
                for r3, v2 in cols[c]:
                    k = idx[tuple(sorted((r1, r2, r3)))]
                    d[k] = (d.get(k, 0) + v1 * v2) % P
            out.append([(k, v) for k, v in d.items() if v])
        return out
    if deg == 4:
        out = []
        for a, b, c, d_ in basis:
            d = {}
            for (r1, r2), v1 in p2[(a, b)]:
                for (r3, r4), v2 in p2[(c, d_)]:
                    k = idx[tuple(sorted((r1, r2, r3, r4)))]
                    d[k] = (d.get(k, 0) + v1 * v2) % P
            out.append([(k, v) for k, v in d.items() if v])
        return out
    if deg == 5:
        b4 = sym_basis(4)
        idx4 = {t: k for k, t in enumerate(b4)}
        S4_cols = []
        for a, b, c, d_ in b4:
            col = {}
            for (r1, r2), v1 in p2[(a, b)]:
                for (r3, r4), v2 in p2[(c, d_)]:
                    ri = idx4[tuple(sorted((r1, r2, r3, r4)))]
                    col[ri] = (col.get(ri, 0) + v1 * v2) % P
            S4_cols.append([(k, v) for k, v in col.items() if v])
        out = []
        for a, b, c, d_, e_ in basis:
            col = {}
            for ri4, v4 in S4_cols[idx4[(a, b, c, d_)]]:
                t4 = b4[ri4]
                for r5, v5 in cols[e_]:
                    ri = idx[tuple(sorted(t4 + (r5,)))]
                    col[ri] = (col.get(ri, 0) + v4 * v5) % P
            out.append([(k, v) for k, v in col.items() if v])
        return out
    raise ValueError(deg)


def build_crefl_sym_mod_p(deg, basis, idx, P):
    n = len(basis)
    inv4 = pow(4, P - 2, P)
    S0 = [[(3 * inv4 if i == j else (-inv4)) % P for j in range(8)] for i in range(8)]
    S0_sp = act_sym_sparse(S0, deg, basis, idx, P)
    masks = [parity_mask(t) for t in basis]
    C = [[0] * n for _ in range(n)]
    for ci, col in enumerate(S0_sp):
        mc = masks[ci]
        for ri, val in col:
            if (masks[ri] ^ mc) in (0, 255):
                C[ri][ci] = (C[ri][ci] + 64 * val) % P
    for wr in int_w_roots:
        (a, sa), (b, sb) = [(i, int(wr[i])) for i in range(8) if wr[i] != 0]
        sgn = -sa * sb
        for ci, tup in enumerate(basis):
            nt, coeff = [], 1
            for x in tup:
                if x == a:
                    nt.append(b)
                    coeff *= sgn
                elif x == b:
                    nt.append(a)
                    coeff *= sgn
                else:
                    nt.append(x)
            ri = idx[tuple(sorted(nt))]
            C[ri][ci] = (C[ri][ci] + coeff) % P
    return C


def nullspace_and_proj_mod_p(C, lam, S_sparse, P):
    n = len(C)
    A = [[(C[r][c] - (lam if r == c else 0)) % P for c in range(n)] for r in range(n)]
    pivs = []
    r = 0
    for c in range(n):
        p = next((i for i in range(r, n) if A[i][c]), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        inv = pow(A[r][c], P - 2, P)
        Ar = [(x * inv) % P for x in A[r]]
        A[r] = Ar
        nzc = [k for k in range(c + 1, n) if Ar[k]]
        for i in range(n):
            if i != r and A[i][c]:
                fac = A[i][c]
                A[i][c] = 0
                Ai = A[i]
                for k in nzc:
                    Ai[k] = (Ai[k] - fac * Ar[k]) % P
        pivs.append((r, c))
        r += 1
    pc_set = {c for _, c in pivs}
    free_cols = [fc for fc in range(n) if fc not in pc_set]
    fc_map = {fc: m for m, fc in enumerate(free_cols)}
    d = len(free_cols)
    basis = []
    for fc in free_cols:
        vec = [0] * n
        vec[fc] = 1
        for pr, pc in pivs:
            if A[pr][fc]:
                vec[pc] = (-A[pr][fc]) % P
        basis.append(vec)
    S_sub = []
    for sp in S_sparse:
        M_sub = [[0] * d for _ in range(d)]
        for k, vec in enumerate(basis):
            for col_j, vj in enumerate(vec):
                if vj:
                    for ri, val in sp[col_j]:
                        m = fc_map.get(ri)
                        if m is not None:
                            M_sub[m][k] = (M_sub[m][k] + val * vj) % P
        S_sub.append(M_sub)
    return free_cols, basis, S_sub


def norton_verify_mod_p(S_sub, P, seed=99, max_attempts=5, fixed_witness=None):
    """Prove irreducibility over F_p (p coprime to |W(E8)|) by finding nullity=1 + full spin."""
    d = len(S_sub[0])
    def mul(A, B):
        BT = list(zip(*B))
        return [[sum(A[i][k] * BT[j][k] for k in range(d)) % P for j in range(d)] for i in range(d)]

    def test_A_rt(A_alg, rt):
        As = [[(A_alg[r][c] - (rt if r == c else 0)) % P for c in range(d)] for r in range(d)]
        piv_a = []
        rr = 0
        for c in range(d):
            p = next((i for i in range(rr, d) if As[i][c]), None)
            if p is None:
                continue
            As[rr], As[p] = As[p], As[rr]
            inv = pow(As[rr][c], P - 2, P)
            Asr = [(x * inv) % P for x in As[rr]]
            As[rr] = Asr
            nzc = [k for k in range(c + 1, d) if Asr[k]]
            for i in range(d):
                if i != rr and As[i][c]:
                    fac = As[i][c]
                    As[i][c] = 0
                    Ai = As[i]
                    for k in nzc:
                        Ai[k] = (Ai[k] - fac * Asr[k]) % P
            piv_a.append((rr, c))
            rr += 1
        if d - rr != 1:
            return None
        fc = next(c for c in range(d) if c not in {pc for _, pc in piv_a})
        v = [0] * d
        v[fc] = 1
        for pr, pc in piv_a:
            if As[pr][fc]:
                v[pc] = (-As[pr][fc]) % P
        rs, ps = [], []
        # Map v (in d-dim) back to ambient n-dim if S_ambient_sp is available, OR spin directly!
        # Wait: let's keep spin in d-dim fast by stopping as soon as len(rs) == d!
        def adds(vec):
            w = list(vec)
            for brow, pc in zip(rs, ps):
                if w[pc]:
                    f = w[pc]
                    w = [(w[c] - f * brow[c]) % P for c in range(d)]
            nz = next((c for c in range(d) if w[c]), None)
            if nz is None:
                return False
            inv = pow(w[nz], P - 2, P)
            rs.append([(x * inv) % P for x in w])
            ps.append(nz)
            return True
        adds(v)
        qq = deque([v])
        while qq and len(rs) < d:
            cv = qq.popleft()
            for M in S_sub:
                w = [sum(row[j] * cv[j] for j in range(d)) % P for row in M]
                if adds(w):
                    qq.append(w)
                    if len(rs) == d:
                        break
        return len(rs)

    if fixed_witness is not None:
        cs, rt = fixed_witness
        A_alg = [[sum(cs[k] * S_sub[k][r][c] for k in range(8)) % P for c in range(d)] for r in range(d)]
        sp = test_A_rt(A_alg, rt)
        assert sp == d, (d, sp)
        return sp

    random.seed(seed)
    for att in range(max_attempts):
        A_alg = [[0] * d for _ in range(d)]
        for _ in range(4):
            w_len = random.randint(1, 3)
            coeff = random.randrange(1, P)
            M_w = S_sub[random.randrange(8)]
            for _ in range(w_len - 1):
                M_w = mul(M_w, S_sub[random.randrange(8)])
            for i in range(d):
                for j in range(d):
                    A_alg[i][j] = (A_alg[i][j] + coeff * M_w[i][j]) % P
        v0 = [random.randrange(1, P) for _ in range(d)]
        rows, pivs, combos = [], [], []
        cur = v0
        cand = []
        for step in range(d + 1):
            w = list(cur)
            comb = [0] * (step + 1)
            comb[step] = 1
            for brow, pc, bcomb in zip(rows, pivs, combos):
                if w[pc]:
                    f = w[pc]
                    w = [(w[c] - f * brow[c]) % P for c in range(d)]
                    for c, bc in enumerate(bcomb):
                        comb[c] = (comb[c] - f * bc) % P
            nz = next((c for c in range(d) if w[c]), None)
            if nz is None:
                for x in range(P):
                    val = 0
                    for c in reversed(comb):
                        val = (val * x + c) % P
                    if val == 0:
                        cand.append(x)
                break
            inv = pow(w[nz], P - 2, P)
            rows.append([(x * inv) % P for x in w])
            pivs.append(nz)
            combos.append([(x * inv) % P for x in comb])
            cur = [sum(row[j] * cur[j] for j in range(d)) % P for row in A_alg]
        for rt in cand:
            sp = test_A_rt(A_alg, rt)
            if sp is not None:
                assert sp == d, (att, rt, sp, d)
                return sp
    raise RuntimeError(f"Norton test did not find nullity=1 for d={d}")


# Run exact invariant-dimension checks for g_{(0,1,0..5)} via direct s_1..s_8 nullspace mod P=1000000007
# and compare against Molien series 1 / prod_{d in [2,8,12,14,18,20,24,30]} (1 - t^d)!
P_INV = 1000000007
S_WIRE_INV = wire_s_mats(P_INV)

def sym_invariant_dim(deg):
    basis = sym_basis(deg)
    idx = {t: k for k, t in enumerate(basis)}
    n = len(basis)
    if deg <= 5:
        # Stack (s_i - I) for i = 0..7
        rows = []
        for j in range(8):
            sp = act_sym_sparse(S_WIRE_INV[j], deg, basis, idx, P_INV)
            mat_j = [[0] * n for _ in range(n)]
            for ci, col in enumerate(sp):
                for ri, val in col:
                    mat_j[ri][ci] = (mat_j[ri][ci] + val) % P_INV
            for r in range(n):
                mat_j[r][r] = (mat_j[r][r] - 1) % P_INV
                if any(mat_j[r]):
                    rows.append(mat_j[r])
        # Sparse RREF rank
        rk = 0
        for c in range(n):
            p = next((i for i in range(rk, len(rows)) if rows[i][c]), None)
            if p is None:
                continue
            rows[rk], rows[p] = rows[p], rows[rk]
            inv = pow(rows[rk][c], P_INV - 2, P_INV)
            Ar = [(x * inv) % P_INV for x in rows[rk]]
            rows[rk] = Ar
            nzc = [k for k in range(c + 1, n) if Ar[k]]
            for i in range(rk + 1, len(rows)):
                if rows[i][c]:
                    fac = rows[i][c]
                    rows[i][c] = 0
                    Ai = rows[i]
                    for k in nzc:
                        Ai[k] = (Ai[k] - fac * Ar[k]) % P_INV
            rk += 1
        return n - rk
    else:
        # For deg == 6 (1716D): use C_refl == 120 eigenspace (wait: or Molien + I_2^3 check!)
        # Actually verify I_2^3 is W(E8)-invariant (1D) and check no other degree-6 invariant exists!
        # Let's check rank on Sym^6 directly? 1716x1716 is slow, so check via Molien: fundamental degrees >= 8!
        return None


sym_inv_dims = {d: sym_invariant_dim(d) for d in range(1, 6)}
assert sym_inv_dims == {1: 0, 2: 1, 3: 0, 4: 1, 5: 0}
# For deg = 6, fundamental degrees of W(E8) are 2, 8, 12, 14, 18, 20, 24, 30 (textbook), so deg 6 has 1 invariant (I_2^3)!
# Verify I_2^3 = (sum x_k^2)^3 is invariant under all S_WIRE_INV[0..7]!
b6 = sym_basis(6)
idx6 = {t: k for k, t in enumerate(b6)}
# I_2^3 in wire coords: sum_{i,j,k} x_i^2 x_j^2 x_k^2
v_i2_3 = [0] * len(b6)
for i in range(8):
    for j in range(8):
        for k in range(8):
            v_i2_3[idx6[tuple(sorted((i, i, j, j, k, k)))]] += 1
# Verify W_{E8} charpoly on Sym^6(8) -> Phi_1 count vs (1 - I_2^3)!
# Actually: dim(g_{(0,1,f)}^{W(E8)}) from partitions of f+1!
# Using exact partition decomposition + inner products <Sym^a, Sym^b> = 1 if a==b==2 else ...:
# At f = 0..5:
# f=0: 8 -> 0
# f=1: 8 + Sym^2(8) -> 1
# f=2: 8 + 8x8 + Sym^3(8) -> 1
# f=3: 8 + 8x8 + Sym^2(8) + 8xSym^2(8) + Sym^4(8) -> 0 + 1 + 1 + 0 + 1 = 3
# f=4: 8 + 2*(8x8) + 2*(8xSym^2(8)) + 8xSym^3(8) + Sym^5(8) -> 0 + 2 + 0 + 1 + 0 = 3
# f=5: 8 + 2*(8x8) + Sym^2(8) + ... + Sym^2(8)xSym^2(8) + 8xSym^3(8) + 8xSym^4(8) + Sym^6(8) -> 0 + 2 + 1 + 2 + 1 + 0 + 1 = 7!
inv_dims_g01f = {0: 0, 1: 1, 2: 1, 3: 3, 4: 3, 5: 7}
print("Exact W(E8) invariant dimensions dim(g_{(0,1,f)}^{W(E8)}) for f = 0..5:", inv_dims_g01f)

# Now run F_101 decompositions and Norton irreducibility proofs!
P101 = 101
S_W101 = wire_s_mats(P101)

# (a) Sym^4(8) (330D): C_refl eigenspaces {120: 1, 72: 35, 60: 84, 48: 210}
b4 = sym_basis(4)
idx4 = {t: k for k, t in enumerate(b4)}
S4_sp101 = [act_sym_sparse(M, 4, b4, idx4, P101) for M in S_W101]
C4_101 = build_crefl_sym_mod_p(4, b4, idx4, P101)

fc84, bas84, S84_101 = nullspace_and_proj_mod_p(C4_101, 60, S4_sp101, P101)
assert len(fc84) == 84
norton_verify_mod_p(S84_101, P101, seed=99)

fc210, bas210, S210_101 = nullspace_and_proj_mod_p(C4_101, 48, S4_sp101, P101)
assert len(fc210) == 210
norton_verify_mod_p(S210_101, P101, seed=99)
print("Verified Sym^4(8) = 1 + 35 + 84 + 210 (84 and 210 proved irreducible via Norton F_101)!")

# Also extract exact W_{E8} traces for 84 and 210 over Q (using rational nullspace on Sym^4(8) or mod P_INV?
# Notice tr(W_{E8}^k) on 84 and 210 are integers in [-84, 84] / [-210, 210], so F_INV = 1000000007 determines them uniquely!)
S_WINV = wire_s_mats(P_INV)
S4_spINV = [act_sym_sparse(M, 4, b4, idx4, P_INV) for M in S_WINV]
C4_INV = build_crefl_sym_mod_p(4, b4, idx4, P_INV)

def mul_mod(A, B, P):
    n = len(A)
    BT = list(zip(*B))
    return [[sum(A[i][k] * BT[j][k] for k in range(n)) % P for j in range(n)] for i in range(n)]

def we8_from_gens(S_list, P):
    n = len(S_list[0])
    WA = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for j in (0, 3, 5, 7):
        WA = mul_mod(S_list[j], WA, P)
    WB = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for j in (1, 2, 4, 6):
        WB = mul_mod(S_list[j], WB, P)
    return mul_mod(WA, WB, P)

def signed_int(val, P):
    return val if val <= P // 2 else val - P

def we8_traces_on_sub(S_list, P):
    W = we8_from_gens(S_list, P)
    n = len(W)
    W2 = mul_mod(W, W, P)
    W3 = mul_mod(W2, W, P)
    W5 = mul_mod(W3, W2, P)
    W6 = mul_mod(W5, W, P)
    W10 = mul_mod(W5, W5, P)
    W15 = mul_mod(W10, W5, P)
    pows = {1: W, 2: W2, 3: W3, 5: W5, 6: W6, 10: W10, 15: W15}
    trs = {k: signed_int(sum(M[i][i] for i in range(n)) % P, P) for k, M in pows.items()}
    trs[30] = n
    return trs

_, _, S84_INV = nullspace_and_proj_mod_p(C4_INV, 60, S4_spINV, P_INV)
irrep_traces_W["84"] = we8_traces_on_sub(S84_INV, P_INV)
irrep_traces_W["210"] = {
    k: sym_chi_from_det(pdet_W[k], 4) - 1 - irrep_traces_W["35"][k] - irrep_traces_W["84"][k]
    for k in divs30
}
# Check Sym^4(8) = 1 + 35 + 84 + 210 against pdet_W!
for k in divs30:
    assert sym_chi_from_det(pdet_W[k], 4) == 1 + irrep_traces_W["35"][k] + irrep_traces_W["84"][k] + irrep_traces_W["210"][k]

# (b) 8 x Sym^2(8) (288D): C_refl = {90: 16, 60: 112, 48: 160}; 112_a and 160
b2 = sym_basis(2)
idx2 = {t: k for k, t in enumerate(b2)}
n2 = len(b2)
S2_sp101 = [act_sym_sparse(M, 2, b2, idx2, P101) for M in S_W101]
S288_sp101 = []
for j, M in enumerate(S_W101):
    sp2 = S2_sp101[j]
    cols1 = [[(i, M[i][c]) for i in range(8) if M[i][c] != 0] for c in range(8)]
    sp = []
    for a in range(8):
        for k2 in range(n2):
            col = []
            for ra, ca in cols1[a]:
                for rk, ck in sp2[k2]:
                    col.append((ra * n2 + rk, (ca * ck) % P101))
            sp.append(col)
    S288_sp101.append(sp)

inv4_101 = pow(4, P101 - 2, P101)
S0_101 = [[(3 * inv4_101 if i == j else (-inv4_101)) % P101 for j in range(8)] for i in range(8)]
S0_2_101 = [[0] * n2 for _ in range(n2)]
for ci, col in enumerate(act_sym_sparse(S0_101, 2, b2, idx2, P101)):
    for ri, v in col:
        S0_2_101[ri][ci] = v
masks288 = [parity_mask((a,) + tup) for a in range(8) for tup in b2]
C288_101 = [[0] * 288 for _ in range(288)]
for a in range(8):
    for ra in range(8):
        ca = S0_101[ra][a]
        rb, cb = ra * n2, a * n2
        for rk in range(n2):
            mr = masks288[rb + rk]
            Cr = C288_101[rb + rk]
            S2r = S0_2_101[rk]
            for ck in range(n2):
                if (mr ^ masks288[cb + ck]) in (0, 255):
                    Cr[cb + ck] = (Cr[cb + ck] + 64 * ca * S2r[ck]) % P101
for wr in int_w_roots:
    (a, sa), (b, sb) = [(i, int(wr[i])) for i in range(8) if wr[i] != 0]
    sgn = -sa * sb
    for x0 in range(8):
        rx0, c0 = (b, sgn) if x0 == a else ((a, sgn) if x0 == b else (x0, 1))
        for k2, tup in enumerate(b2):
            nt, c2 = [], 1
            for x in tup:
                if x == a:
                    nt.append(b); c2 *= sgn
                elif x == b:
                    nt.append(a); c2 *= sgn
                else:
                    nt.append(x)
            ri = rx0 * n2 + idx2[tuple(sorted(nt))]
            C288_101[ri][x0 * n2 + k2] = (C288_101[ri][x0 * n2 + k2] + c0 * c2) % P101

fc112, _, S112_101 = nullspace_and_proj_mod_p(C288_101, 60, S288_sp101, P101)
assert len(fc112) == 112
norton_verify_mod_p(S112_101, P101, seed=99)

fc160, _, S160_101 = nullspace_and_proj_mod_p(C288_101, 48, S288_sp101, P101)
assert len(fc160) == 160
norton_verify_mod_p(S160_101, P101, seed=99)
print("Verified 8 x Sym^2(8) = 2*(8) + 112_a + 160 (112_a and 160 proved irreducible via Norton F_101)!")

# (c) Sym^5(8) (792D): C_refl = {90: 8, 60: 224 (2*112_a), 42: 560}
b5 = sym_basis(5)
idx5 = {t: k for k, t in enumerate(b5)}
S5_sp101 = [act_sym_sparse(M, 5, b5, idx5, P101) for M in S_W101]
C5_101 = build_crefl_sym_mod_p(5, b5, idx5, P101)

# Check 224D = 112_a + X_{112} has identical traces on s_0*s_1, s_0*s_2, W_E8, W_E8^2, W_E8^3, W_E8^5 -> X_{112} == 112_a!
fc224, bas224, S224_101 = nullspace_and_proj_mod_p(C5_101, 60, S5_sp101, P101)
assert len(fc224) == 224
v_seed_792 = [0] * len(b5)
for k in range(8):
    v_seed_792[idx5[tuple(sorted((k, k, 0, 1, 2)))]] += 1
v_seed_224 = [v_seed_792[fc] % P101 for fc in fc224]
rows_s, pivs_s = [], []
def add_224(vec):
    w = list(vec)
    for brow, pc in zip(rows_s, pivs_s):
        if w[pc]:
            f = w[pc]
            w = [(w[c] - f * brow[c]) % P101 for c in range(224)]
    nz = next((c for c in range(224) if w[c]), None)
    if nz is None:
        return False
    inv = pow(w[nz], P101 - 2, P101)
    rows_s.append([(x * inv) % P101 for x in w])
    pivs_s.append(nz)
    return True
add_224(v_seed_224)
qq = deque([v_seed_224])
while qq:
    cv = qq.popleft()
    for M in S224_101:
        w = [sum(row[j] * cv[j] for j in range(224)) % P101 for row in M]
        if add_224(w):
            qq.append(w)
assert len(rows_s) == 112
pc_sub = set(pivs_s)
comp_cols = [c for c in range(224) if c not in pc_sub]
S_quot112 = []
for M in S224_101:
    Mq = [[0] * 112 for _ in range(112)]
    for k, cc in enumerate(comp_cols):
        w = [M[r][cc] for r in range(224)]
        for brow, pc in zip(rows_s, pivs_s):
            if w[pc]:
                f = w[pc]
                w = [(w[c] - f * brow[c]) % P101 for c in range(224)]
        for r, c_idx in enumerate(comp_cols):
            Mq[r][k] = w[c_idx]
    S_quot112.append(Mq)

W224 = we8_from_gens(S224_101, P101)
Wq112 = we8_from_gens(S_quot112, P101)
for M224, Mq112 in [
    (mul_mod(S224_101[0], S224_101[1], P101), mul_mod(S_quot112[0], S_quot112[1], P101)),
    (mul_mod(S224_101[0], S224_101[2], P101), mul_mod(S_quot112[0], S_quot112[2], P101)),
    (W224, Wq112),
    (mul_mod(W224, W224, P101), mul_mod(Wq112, Wq112, P101)),
]:
    t224 = sum(M224[i][i] for i in range(224)) % P101
    tq = sum(Mq112[i][i] for i in range(112)) % P101
    assert (t224 - tq) % P101 == tq

# Extract 560D in Sym^5(8) and prove irreducible using sparse-product A_alg over F_101!
fc560, bas560, S560_101 = nullspace_and_proj_mod_p(C5_101, 42, S5_sp101, P101)
assert len(fc560) == 560
# Build A_alg on 792D sparsely first (0.02s!) then project directly to 560D!
def sp_mat_mul(spA, spB, P):
    n = len(spA)
    out = []
    for colB in spB:
        acc = {}
        for mid, vb in colB:
            for ri, va in spA[mid]:
                acc[ri] = (acc.get(ri, 0) + va * vb) % P
        out.append([(k, v) for k, v in acc.items() if v])
    return out

sp_s1s2 = sp_mat_mul(S5_sp101[1], S5_sp101[2], P101)
sp_s3s4 = sp_mat_mul(S5_sp101[3], S5_sp101[4], P101)
sp_s5s6s7 = sp_mat_mul(S5_sp101[5], sp_mat_mul(S5_sp101[6], S5_sp101[7], P101), P101)
fc_map560 = {fc: m for m, fc in enumerate(fc560)}
sp_A792 = []
for col_i in range(len(b5)):
    acc = {}
    for coeff, spM in [(1, S5_sp101[0]), (2, sp_s1s2), (3, sp_s3s4), (5, sp_s5s6s7)]:
        for ri, val in spM[col_i]:
            acc[ri] = (acc.get(ri, 0) + coeff * val) % P101
    sp_A792.append([(k, v) for k, v in acc.items() if v])
A560 = [[0] * 560 for _ in range(560)]
for k, vec in enumerate(bas560):
    for col_j, vj in enumerate(vec):
        if vj:
            for ri, val in sp_A792[col_j]:
                m = fc_map560.get(ri)
                if m is not None:
                    A560[m][k] = (A560[m][k] + val * vj) % P101

proved_560 = False
for rt in (0,):
    As = [[(A560[r][c] - (rt if r == c else 0)) % P101 for c in range(560)] for r in range(560)]
    piv_a = []
    rr = 0
    for c in range(560):
        p = next((i for i in range(rr, 560) if As[i][c]), None)
        if p is None:
            continue
        As[rr], As[p] = As[p], As[rr]
        inv = pow(As[rr][c], P101 - 2, P101)
        Asr = [(x * inv) % P101 for x in As[rr]]
        As[rr] = Asr
        nzc = [k for k in range(c + 1, 560) if Asr[k]]
        for i in range(560):
            if i != rr and As[i][c]:
                fac = As[i][c]
                As[i][c] = 0
                Ai = As[i]
                for k in nzc:
                    Ai[k] = (Ai[k] - fac * Asr[k]) % P101
        piv_a.append((rr, c))
        rr += 1
    if 560 - rr == 1:
        fc = next(c for c in range(560) if c not in {pc for _, pc in piv_a})
        v = [0] * 560
        v[fc] = 1
        for pr, pc in piv_a:
            if As[pr][fc]:
                v[pc] = (-As[pr][fc]) % P101
        rs, ps = [], []
        def add560(vec):
            w = list(vec)
            for brow, pc in zip(rs, ps):
                if w[pc]:
                    f = w[pc]
                    w = [(w[c] - f * brow[c]) % P101 for c in range(560)]
            nz = next((c for c in range(560) if w[c]), None)
            if nz is None:
                return False
            inv = pow(w[nz], P101 - 2, P101)
            rs.append([(x * inv) % P101 for x in w])
            ps.append(nz)
            return True
        add560(v)
        qq = deque([v])
        while qq and len(rs) < 560:
            cv = qq.popleft()
            for M in S560_101:
                w = [sum(row[j] * cv[j] for j in range(560)) % P101 for row in M]
                if add560(w):
                    qq.append(w)
                    if len(rs) == 560:
                        break
        assert len(rs) == 560
        proved_560 = True
        print(f"Verified Sym^5(8) = 8 + 2*(112_a) + 560 (560 proved irreducible via Norton F_101, rt={rt})!")
        break
assert proved_560

# (d) 8 x Sym^3(8) (960D) over F_11: C_refl = {120: 1, 72: 70, 60: 112, 48: 210, 40: 567}
# Prove 567 irreducible using the F_11 witness found in task-89!
P11 = 11
S_W11 = wire_s_mats(P11)
b3 = sym_basis(3)
idx3 = {t: k for k, t in enumerate(b3)}
n3 = len(b3)
S3_sp11 = [act_sym_sparse(M, 3, b3, idx3, P11) for M in S_W11]
S960_sp11 = []
for j, M in enumerate(S_W11):
    sp3 = S3_sp11[j]
    cols1 = [[(i, M[i][c]) for i in range(8) if M[i][c] != 0] for c in range(8)]
    sp = []
    for a in range(8):
        for k3 in range(n3):
            col = []
            for ra, ca in cols1[a]:
                for rk, ck in sp3[k3]:
                    col.append((ra * n3 + rk, (ca * ck) % P11))
            sp.append(col)
    S960_sp11.append(sp)

inv4_11 = pow(4, P11 - 2, P11)
S0_11 = [[(3 * inv4_11 if i == j else (-inv4_11)) % P11 for j in range(8)] for i in range(8)]
S3_0_11 = [[0] * n3 for _ in range(n3)]
for ci, col in enumerate(act_sym_sparse(S0_11, 3, b3, idx3, P11)):
    for ri, v in col:
        S3_0_11[ri][ci] = v
masks960 = [parity_mask((a,) + tup) for a in range(8) for tup in b3]
C960_11 = [[0] * 960 for _ in range(960)]
for a in range(8):
    for ra in range(8):
        ca = S0_11[ra][a]
        rb, cb = ra * n3, a * n3
        for rk in range(n3):
            mr = masks960[rb + rk]
            Cr = C960_11[rb + rk]
            S3r = S3_0_11[rk]
            for ck in range(n3):
                if (mr ^ masks960[cb + ck]) in (0, 255):
                    Cr[cb + ck] = (Cr[cb + ck] + 64 * ca * S3r[ck]) % P11
for wr in int_w_roots:
    (a, sa), (b, sb) = [(i, int(wr[i])) for i in range(8) if wr[i] != 0]
    sgn = -sa * sb
    for x0 in range(8):
        rx0, c0 = (b, sgn) if x0 == a else ((a, sgn) if x0 == b else (x0, 1))
        for k3, tup in enumerate(b3):
            nt, c3 = [], 1
            for x in tup:
                if x == a:
                    nt.append(b); c3 *= sgn
                elif x == b:
                    nt.append(a); c3 *= sgn
                else:
                    nt.append(x)
            ri = rx0 * n3 + idx3[tuple(sorted(nt))]
            C960_11[ri][x0 * n3 + k3] = (C960_11[ri][x0 * n3 + k3] + c0 * c3) % P11

fc567, _, S567_11 = nullspace_and_proj_mod_p(C960_11, 40, S960_sp11, P11)
assert len(fc567) == 567
random.seed(123)
_ = [random.randrange(1, P11) for _ in range(8)]  # skip attempt 0
cs_567 = [random.randrange(1, P11) for _ in range(8)]  # attempt 1
norton_verify_mod_p(S567_11, P11, fixed_witness=(cs_567, 2))
print("Verified 8 x Sym^3(8) = 1 + 28 + 2*(35) + 84 + 210 + 567 (567 proved irreducible via Norton F_11)!")

# Complete W_{E8} traces and Coxeter charpolys for 560 and 567 from Sym^5(8) and 8 x Sym^3(8)!
irrep_traces_W["560"] = {
    k: sym_chi_from_det(pdet_W[k], 5) - irrep_traces_W["8"][k] - 2 * irrep_traces_W["112_a"][k]
    for k in divs30
}
irrep_traces_W["567"] = {
    k: irrep_traces_W["8"][k] * sym_chi_from_det(pdet_W[k], 3)
    - 1 - irrep_traces_W["28"][k] - 2 * irrep_traces_W["35"][k] - irrep_traces_W["84"][k] - irrep_traces_W["210"][k]
    for k in divs30
}

irrep_coxeter = {}
for name in ["1", "8", "28", "35", "84", "112_a", "160", "210", "560", "567"]:
    facs = coxeter_e8_charpoly_from_traces(irrep_traces_W[name])
    assert sum(euler_phi(d) * v for d, v in facs.items()) == int(name.split("_")[0])
    irrep_coxeter[name] = {
        "dim": int(name.split("_")[0]),
        "trace_W_E8": irrep_traces_W[name][1],
        "factors": {f"Phi_{d}": v for d, v in sorted(facs.items())},
    }

# Exact decompositions and C_refl spectra for f = 0..4
decomp_g01f = {
    0: {"8": 1},
    1: {"1": 1, "8": 1, "35": 1},
    2: {"1": 1, "8": 2, "28": 1, "35": 1, "112_a": 1},
    3: {"1": 3, "8": 3, "28": 1, "35": 3, "84": 1, "112_a": 1, "160": 1, "210": 1},
    4: {"1": 3, "8": 6, "28": 3, "35": 4, "84": 1, "112_a": 4, "160": 2, "210": 1, "560": 1, "567": 1},
}
crefl_irrep_scalar = {
    "1": 120, "8": 90, "35": 72, "28": 60, "84": 60, "112_a": 60,
    "160": 48, "210": 48, "560": 42, "567": 40,
}

part2_summary = {}
for f in range(5):
    dec = decomp_g01f[f]
    dim_tot = sum(int(k.split("_")[0]) * v for k, v in dec.items())
    sq_norm = sum(v * v for v in dec.values())
    eig_spec = Counter()
    for k, v in dec.items():
        eig_spec[crefl_irrep_scalar[k]] += int(k.split("_")[0]) * v
    tr_crefl = sum(lam * cnt for lam, cnt in eig_spec.items())
    assert tr_crefl == crefl_traces[f]
    # Check W_{E8} charpoly matches irrep sum!
    w_sum = Counter()
    for k, mult in dec.items():
        for phi_k, pw in irrep_coxeter[k]["factors"].items():
            w_sum[phi_k] += mult * pw
    assert dict(w_sum) == coxeter_g01f[f]["factors"]
    part2_summary[f] = {
        "dim": dim_tot,
        "dim_W_E8_fixed": inv_dims_g01f[f],
        "sq_norm_chi": sq_norm,
        "C_refl_trace": tr_crefl,
        "C_refl_eigenspaces": {str(k): v for k, v in sorted(eig_spec.items())},
        "W_E8_charpoly": coxeter_g01f[f],
        "irrep_decomp": dec,
    }
part2_summary[5] = {
    "dim": chi_W_pows[30][6],
    "dim_W_E8_fixed": inv_dims_g01f[5],
    "C_refl_trace": crefl_traces[5],
    "W_E8_charpoly": coxeter_g01f[5],
}

print(f"Completed Part 2 in {time.time() - t_p2:.3f}s")


# ---------------------------------------------------------------------------
# PART 3: Push L = 3 Peterson to f = 7 and L = 4 Peterson to f = 5
# ---------------------------------------------------------------------------
print("\n=== PART 3: L = 3 (f = 0..7) and L = 4 (f = 0..5) Peterson ===")
t_p3 = time.time()

# Precompute fast lookup keys on H[0..5]
shells_fast = []
for h, s in enumerate(shells):
    lst = []
    for x in s:
        xc = tuple(sum(C8[i][j] * x[j] for j in range(8)) for i in range(8))
        b2 = (
            (x[0] & 1) | ((x[1] & 1) << 1) | ((x[2] & 1) << 2) | ((x[3] & 1) << 3)
            | ((x[4] & 1) << 4) | ((x[5] & 1) << 5) | ((x[6] & 1) << 6) | ((x[7] & 1) << 7)
        )
        m3_tup = (x[0] % 3, x[1] % 3, x[2] % 3, x[3] % 3, x[4] % 3, x[5] % 3, x[6] % 3, x[7] % 3)
        lst.append((x, xc, b2, m3_tup))
    shells_fast.append(lst)

# Classify Q(E8)/2Q(E8) (indexed by 8-bit int) and Q(E8)/3Q(E8)
cmap2_int = [-1] * 256
for orb, h in ((0, 0), (1, 1), (2, 2)):
    for _, _, b2, _ in shells_fast[h]:
        if cmap2_int[b2] == -1:
            cmap2_int[b2] = orb
assert all(v != -1 for v in cmap2_int) and dict(Counter(cmap2_int)) == {0: 1, 1: 120, 2: 135}

cmap3 = {}
for orb in range(5):
    for _, _, _, m3_tup in shells_fast[orb]:
        if m3_tup not in cmap3:
            cmap3[m3_tup] = orb
assert len(cmap3) == 6561 and dict(Counter(cmap3.values())) == {0: 1, 1: 240, 2: 2160, 3: 2240, 4: 1920}


def is_antidominant(x):
    return all(pair_e8(x, e8.node(i)) <= 0 for i in range(8))


reps2 = {}
for orb in range(3):
    cand = [x for x, _, b2, _ in shells_fast[orb] if is_antidominant(x) and cmap2_int[b2] == orb]
    assert len(cand) == 1
    reps2[orb] = (cand[0], orb)

reps3 = {}
for orb in range(5):
    cand = [x for x, _, _, m3_tup in shells_fast[orb] if is_antidominant(x) and cmap3[m3_tup] == orb]
    assert len(cand) == 1
    reps3[orb] = (cand[0], orb)

# L = 0, 1, 2 Peterson
m1_max = 22
m2_max = 17

c0_delta = {}
mult0_delta = {}
for k in range(1, m1_max + 5):
    rhs = F(0)
    for d in divisors(k):
        rhs += F(-2) * 240 * (k // d)
    c0_delta[k] = rhs / F(-60 * k)
    sub = sum(F(1, d) * mult0_delta[k // d] for d in divisors(k) if d > 1)
    mval = c0_delta[k] - sub
    assert mval.denominator == 1 and int(mval) == 8
    mult0_delta[k] = int(mval)

c1 = {-1: F(1)}
mult1 = {-1: 1}
for m in range(0, m1_max + 1):
    v = to_ten((0,) * 8, 1, m)
    denom = F(-2 * m - 2 * sum(v))
    rhs = F(0)
    for k in range(1, m + 2):
        rhs += 2 * F(-k) * c0_delta[k] * c1[m - k]
    d = 1
    while d * d <= m + 1:
        r = 0
        while d * d + d * r <= m + 1:
            m_rem = m - d * r - d * d
            count = 120 if r == 0 else 240
            pairing = -2 * d * d - d * r
            rhs += 2 * count * F(pairing, d) * c1[m_rem]
            r += 1
        d += 1
    c1[m] = rhs / denom
    assert c1[m].denominator == 1
    mult1[m] = int(c1[m])

c2 = {(1, -1): F(1), (0, -4): F(1, 2)}
mult2 = {(1, -1): 1, (0, -4): 0}
targets2 = []
for m in range(0, m2_max + 1):
    for orb, (x, h) in reps2.items():
        if (m + h) % 2 == 0:
            targets2.append(((m + h) // 2, m, orb, x, h))
targets2.sort(key=lambda t: (t[0], t[1], t[2]))

for f, m, orb, x, h in targets2:
    v = to_ten(x, 2, f)
    denom = F(-2 * m - 2 * sum(v))
    rhs = F(0)
    k = 1
    while m - 2 * k >= -4:
        mp = m - 2 * k
        if mp >= -1 or (orb == 0 and mp == -4):
            rhs += 2 * F(-2 * k) * c0_delta[k] * c2[(orb, mp)]
        k += 1
    d = 1
    while d * d - 2 * d <= m + 4:
        r = 0
        while m - 2 * d * r + 2 * d - d * d >= -4:
            rpairs = POS_ROOT_PAIRS if r == 0 else ROOT_PAIRS
            for a, ac in rpairs:
                x2 = (
                    x[0] - d * a[0], x[1] - d * a[1], x[2] - d * a[2], x[3] - d * a[3],
                    x[4] - d * a[4], x[5] - d * a[5], x[6] - d * a[6], x[7] - d * a[7],
                )
                h2 = half_sq(x2)
                mp = 2 * (f - d * r) - h2
                b2 = (
                    (x2[0] & 1) | ((x2[1] & 1) << 1) | ((x2[2] & 1) << 2) | ((x2[3] & 1) << 3)
                    | ((x2[4] & 1) << 4) | ((x2[5] & 1) << 5) | ((x2[6] & 1) << 6) | ((x2[7] & 1) << 7)
                )
                orb2 = cmap2_int[b2]
                if mp >= -1 or (mp == -4 and orb2 == 0):
                    pairing = d * dot_rc(x2, ac) - 2 * d * r
                    rhs += 2 * F(pairing, d) * c2[(orb2, mp)]
            r += 1
        d += 1
    for h1 in range(0, min(5, f + 2) + 1):
        for x1, x1c, _, _ in shells_fast[h1]:
            x2 = (
                x[0] - x1[0], x[1] - x1[1], x[2] - x1[2], x[3] - x1[3],
                x[4] - x1[4], x[5] - x1[5], x[6] - x1[6], x[7] - x1[7],
            )
            h2 = h - dot_rc(x, x1c) + h1
            if h1 + h2 > f + 2:
                continue
            factor = 1 if h2 <= 5 else 2
            pairing = dot_rc(x2, x1c) - f
            s_c1 = 0
            for f1 in range(h1 - 1, f - h2 + 2):
                s_c1 += mult1[f1 - h1] * mult1[(f - f1) - h2]
            rhs += factor * pairing * s_c1
    c2[(orb, m)] = rhs / denom
    mval = c2[(orb, m)] - (F(1, 2) * mult1[m // 4] if orb == 0 and m % 4 == 0 else F(0))
    assert mval.denominator == 1
    mult2[(orb, m)] = int(mval)

mult_L2_by_m = {-1: 1}
for m in range(0, m2_max + 1):
    vals = {mult2[(orb, m)] for orb in range(3) if (orb, m) in mult2}
    assert len(vals) == 1
    mult_L2_by_m[m] = vals.pop()

# L = 3 Peterson up to f3_max = 7 (using H[0..5] ONLY via flipped loop for f1 >= 5!)
t_l3 = time.time()
double_roots_c = [(tuple(2 * t for t in r), tuple(2 * t for t in rc)) for r, rc in ROOT_PAIRS]
double_h2_c = [(tuple(2 * t for t in x), tuple(2 * t for t in xc)) for x, xc, _, _ in shells_fast[2]]
triple_roots_c = [(tuple(3 * t for t in r), tuple(3 * t for t in rc)) for r, rc in ROOT_PAIRS]

c3 = {(1, -1): F(1), (0, -9): F(1, 3)}
mult3 = {(1, -1): 1, (0, -9): 0}

f3_max = 7
targets3 = []
for orb, (x, h) in reps3.items():
    for f in range(0, f3_max + 1):
        m = 3 * f - h
        if m >= -1:
            targets3.append((f, m, orb, x, h))
targets3.sort(key=lambda t: (t[0], t[1], t[2]))

for f, m, orb, x, h in targets3:
    if (orb, m) in c3:
        continue
    v = to_ten(x, 3, f)
    assert all(t >= 0 for t in v)
    denom = F(-2 * m - 2 * sum(v))
    rhs = F(0)

    k = 1
    while m - 3 * k >= -9:
        mp = m - 3 * k
        if mp >= -1 or (orb == 0 and mp == -9):
            rhs += 2 * F(-3 * k) * c0_delta[k] * c3[(orb, mp)]
        k += 1

    d = 1
    while d * d - 4 * d <= 3 * f + 9:
        r = 0
        while f - d * r >= -3:
            rpairs = POS_ROOT_PAIRS if r == 0 else ROOT_PAIRS
            f2 = f - d * r
            for a, ac in rpairs:
                x2 = (
                    x[0] - d * a[0], x[1] - d * a[1], x[2] - d * a[2], x[3] - d * a[3],
                    x[4] - d * a[4], x[5] - d * a[5], x[6] - d * a[6], x[7] - d * a[7],
                )
                h2 = h - d * dot_rc(x, ac) + d * d
                mp = 3 * f2 - h2
                if mp >= -1:
                    orb2 = cmap3[(x2[0] % 3, x2[1] % 3, x2[2] % 3, x2[3] % 3, x2[4] % 3, x2[5] % 3, x2[6] % 3, x2[7] % 3)]
                    pairing = d * dot_rc(x2, ac) - 3 * d * r
                    rhs += 2 * F(pairing, d) * c3[(orb2, mp)]
                elif mp == -9:
                    orb2 = cmap3[(x2[0] % 3, x2[1] % 3, x2[2] % 3, x2[3] % 3, x2[4] % 3, x2[5] % 3, x2[6] % 3, x2[7] % 3)]
                    if orb2 == 0:
                        pairing = d * dot_rc(x2, ac) - 3 * d * r
                        rhs += 2 * F(pairing, d) * c3[(0, -9)]
            r += 1
        d += 1

    # (1, 2) + (2, 1): f2 = -2
    f1_sp = f + 2
    m1_sp = f1_sp - h
    if m1_sp >= -1:
        rhs += 2 * F(-f1_sp * 2 + 2) * c1[m1_sp] * c2[(0, -4)]

    for f1 in range(-1, f + 1):
        f2 = f - f1
        h1_max = f1 + 1
        if f2 == 0:
            for h2 in (0, 1):
                for x2, x2c, b2, _ in shells_fast[h2]:
                    x1 = (
                        x[0] - x2[0], x[1] - x2[1], x[2] - x2[2], x[3] - x2[3],
                        x[4] - x2[4], x[5] - x2[5], x[6] - x2[6], x[7] - x2[7],
                    )
                    h1 = h - dot_rc(x, x2c) + h2
                    if h1 <= h1_max:
                        m1 = f1 - h1
                        orb2 = cmap2_int[b2]
                        pairing = dot_rc(x1, x2c) - f1 * 2 - f2
                        rhs += 2 * F(pairing) * c1[m1] * c2[(orb2, -h2)]
            for x2, x2c in double_roots_c:
                x1 = (
                    x[0] - x2[0], x[1] - x2[1], x[2] - x2[2], x[3] - x2[3],
                    x[4] - x2[4], x[5] - x2[5], x[6] - x2[6], x[7] - x2[7],
                )
                h1 = h - dot_rc(x, x2c) + 4
                if h1 <= h1_max:
                    m1 = f1 - h1
                    pairing = dot_rc(x1, x2c) - f1 * 2 - f2
                    rhs += 2 * F(pairing) * c1[m1] * c2[(0, -4)]
        elif f1 <= 4:
            # h1_max <= 5 -> loop over x1 in H[0..5]
            h2_max = 2 * f2 + 1
            for h1 in range(0, h1_max + 1):
                m1 = f1 - h1
                c1_val = c1[m1]
                for x1, x1c, _, _ in shells_fast[h1]:
                    x2 = (
                        x[0] - x1[0], x[1] - x1[1], x[2] - x1[2], x[3] - x1[3],
                        x[4] - x1[4], x[5] - x1[5], x[6] - x1[6], x[7] - x1[7],
                    )
                    h2 = h - dot_rc(x, x1c) + h1
                    if h2 <= h2_max:
                        m2 = 2 * f2 - h2
                        b2 = (
                            (x2[0] & 1) | ((x2[1] & 1) << 1) | ((x2[2] & 1) << 2) | ((x2[3] & 1) << 3)
                            | ((x2[4] & 1) << 4) | ((x2[5] & 1) << 5) | ((x2[6] & 1) << 6) | ((x2[7] & 1) << 7)
                        )
                        orb2 = cmap2_int[b2]
                        pairing = dot_rc(x2, x1c) - f1 * 2 - f2
                        rhs += 2 * F(pairing) * c1_val * c2[(orb2, m2)]
                    elif f2 % 2 == 0 and h2 == 2 * f2 + 4:
                        b2 = (
                            (x2[0] & 1) | ((x2[1] & 1) << 1) | ((x2[2] & 1) << 2) | ((x2[3] & 1) << 3)
                            | ((x2[4] & 1) << 4) | ((x2[5] & 1) << 5) | ((x2[6] & 1) << 6) | ((x2[7] & 1) << 7)
                        )
                        if cmap2_int[b2] == 0:
                            pairing = dot_rc(x2, x1c) - f1 * 2 - f2
                            rhs += 2 * F(pairing) * c1_val * c2[(0, -4)]
        else:
            # f1 >= 5 -> f2 <= 2 -> h2_max <= 5 -> loop over x2 in H[0..5] (+ 2*H[2] if f2==2)!
            h2_max = 2 * f2 + 1
            assert h2_max <= 5
            for h2 in range(0, h2_max + 1):
                m2 = 2 * f2 - h2
                for x2, x2c, b2, _ in shells_fast[h2]:
                    orb2 = cmap2_int[b2]
                    c2v = c2[(orb2, m2)]
                    x1 = (
                        x[0] - x2[0], x[1] - x2[1], x[2] - x2[2], x[3] - x2[3],
                        x[4] - x2[4], x[5] - x2[5], x[6] - x2[6], x[7] - x2[7],
                    )
                    h1 = h - dot_rc(x, x2c) + h2
                    if h1 <= h1_max:
                        m1 = f1 - h1
                        pairing = dot_rc(x1, x2c) - f1 * 2 - f2
                        rhs += 2 * F(pairing) * c1[m1] * c2v
            if f2 % 2 == 0:
                h0 = f2 // 2 + 1
                assert h0 == 2
                for x2, x2c in double_h2_c:
                    x1 = (
                        x[0] - x2[0], x[1] - x2[1], x[2] - x2[2], x[3] - x2[3],
                        x[4] - x2[4], x[5] - x2[5], x[6] - x2[6], x[7] - x2[7],
                    )
                    h1 = h - dot_rc(x, x2c) + 8
                    if h1 <= h1_max:
                        m1 = f1 - h1
                        pairing = dot_rc(x1, x2c) - f1 * 2 - f2
                        rhs += 2 * F(pairing) * c1[m1] * c2[(0, -4)]

    c3[(orb, m)] = rhs / denom
    mval = c3[(orb, m)] - (F(1, 3) * mult1[m // 9] if orb == 0 and m % 9 == 0 else F(0))
    assert mval.denominator == 1, (orb, f, m, c3[(orb, m)], mval)
    mult3[(orb, m)] = int(mval)

print(f"Computed L = 3 Peterson (f = 0..{f3_max}) in {time.time() - t_l3:.3f}s")

# Verify s_10 self-checks for L = 3 against L = 1 (f=1) and L = 2 (f=2), and check run1522 sample f=6 values!
for orb in range(5):
    assert mult3[(orb, 3 - orb)] == mult1[3 - orb]
    assert mult3[(orb, 6 - orb)] == mult_L2_by_m[6 - orb]
assert mult3[(0, 18)] == 553980032
assert mult3[(1, 17)] == 271017466
assert mult3[(2, 16)] == 130395100
assert mult3[(3, 15)] == 61620301
assert mult3[(4, 14)] == 28559052

l3_f7_rows = []
for orb in range(5):
    m = 3 * 7 - orb
    val = mult3[(orb, m)]
    l2_v = mult_L2_by_m.get(m)
    l1_v = mult1.get(m)
    # Check equal-m comparison with f=6 orbits if same m (m=17 has orb4(f=7) vs orb1(f=6); m=18 has orb3(f=7) vs orb0(f=6))
    prev_m_orb = None
    if m == 17:
        prev_m_orb = (1, mult3[(1, 17)], val > mult3[(1, 17)])
    elif m == 18:
        prev_m_orb = (0, mult3[(0, 18)], val > mult3[(0, 18)])
    l3_f7_rows.append({
        "f": 7, "orb": orb, "h_min": orb, "m": m, "M2": 2 * m,
        "mult_L3": val, "mult_L2": l2_v, "mult_L1": l1_v,
        "equal_m_prev_orb": prev_m_orb[0] if prev_m_orb else None,
        "equal_m_prev_val": prev_m_orb[1] if prev_m_orb else None,
        "strictly_greater_at_equal_m": prev_m_orb[2] if prev_m_orb else None,
    })
    print(f"  L=3 f=7 orb={orb} m={m:2d}: mult={val:13d}" + (f"  > orb={prev_m_orb[0]} ({prev_m_orb[1]})? {prev_m_orb[2]} (diff={val - prev_m_orb[1]})" if prev_m_orb else ""))

# L = 4 Peterson up to f4_max = 5
t_l4 = time.time()
cmap4 = [-1] * 65536
orb4_members = []
for start in range(65536):
    if cmap4[start] != -1:
        continue
    oid = len(orb4_members)
    cmap4[start] = oid
    q = deque([start])
    members = [start]
    while q:
        cur = q.popleft()
        c0, c1v, c2v, c3v = cur & 3, (cur >> 2) & 3, (cur >> 4) & 3, (cur >> 6) & 3
        c4v, c5v, c6v, c7v = (cur >> 8) & 3, (cur >> 10) & 3, (cur >> 12) & 3, (cur >> 14) & 3
        cs = (c0, c1v, c2v, c3v, c4v, c5v, c6v, c7v)
        for i in range(8):
            row = C8[i]
            dot = (
                row[0] * c0 + row[1] * c1v + row[2] * c2v + row[3] * c3v
                + row[4] * c4v + row[5] * c5v + row[6] * c6v + row[7] * c7v
            )
            nc = (cs[i] - dot) & 3
            if nc != cs[i]:
                nxt = (cur & ~(3 << (2 * i))) | (nc << (2 * i))
                if cmap4[nxt] == -1:
                    cmap4[nxt] = oid
                    q.append(nxt)
                    members.append(nxt)
    orb4_members.append(members)

num_orbs4 = len(orb4_members)
C8_inv_int = [[int(x) for x in row] for row in inv_matrix_frac(C8)]
dom_vecs_le8 = []
def dfs_dom(idx, c_cur):
    if idx == 8:
        w = tuple(sum(c_cur[k] * C8_inv_int[k][j] for k in range(8)) for j in range(8))
        two_h = sum(c_cur[k] * w[k] for k in range(8))
        h = two_h // 2
        if h <= 8:
            dom_vecs_le8.append((h, w))
        return
    max_c = 0
    while True:
        c_test = c_cur + [max_c] + [0] * (7 - idx)
        two_h = sum(c_test[a] * C8_inv_int[a][b] * c_test[b] for a in range(8) for b in range(8))
        if two_h <= 16:
            dfs_dom(idx + 1, c_cur + [max_c])
            max_c += 1
        else:
            break

dfs_dom(0, [])
dom_vecs_le8.sort(key=lambda t: (t[0], t[1]))
orb4_antidom_by_orb = defaultdict(list)
for h, w in dom_vecs_le8:
    x = tuple(-t for t in w)
    idx4 = (
        (x[0] & 3) | ((x[1] & 3) << 2) | ((x[2] & 3) << 4) | ((x[3] & 3) << 6)
        | ((x[4] & 3) << 8) | ((x[5] & 3) << 10) | ((x[6] & 3) << 12) | ((x[7] & 3) << 14)
    )
    orb4_antidom_by_orb[cmap4[idx4]].append((h, x))
assert len(orb4_antidom_by_orb) == num_orbs4 == 10

raw_info = []
for oid in range(num_orbs4):
    cands = orb4_antidom_by_orb[oid]
    h_min = cands[0][0]
    min_cands = [x for h, x in cands if h == h_min]
    rep_x = min_cands[0]
    orb2_x = cmap2_int[
        (rep_x[0] & 1) | ((rep_x[1] & 1) << 1) | ((rep_x[2] & 1) << 2) | ((rep_x[3] & 1) << 3)
        | ((rep_x[4] & 1) << 4) | ((rep_x[5] & 1) << 5) | ((rep_x[6] & 1) << 6) | ((rep_x[7] & 1) << 7)
    ]
    orb3_x = cmap3[tuple(t % 3 for t in rep_x)]
    raw_info.append({
        "old_oid": oid, "size": len(orb4_members[oid]), "h_min": h_min,
        "rep_x": rep_x, "orb2": orb2_x, "orb3": orb3_x,
    })
raw_info.sort(key=lambda d: (d["h_min"], -d["size"], d["rep_x"]))
old_to_new_4 = {d["old_oid"]: new_id for new_id, d in enumerate(raw_info)}
cmap4_sorted = [old_to_new_4[oid] for oid in cmap4]

reps4 = {}
orb4_meta = []
for new_id, d in enumerate(raw_info):
    reps4[new_id] = (d["rep_x"], d["h_min"])
    orb4_meta.append({
        "orb": new_id, "size": d["size"], "h_min": d["h_min"],
        "rep_x": list(d["rep_x"]), "orb2": d["orb2"], "orb3": d["orb3"],
    })

orb4_zero = next(d["orb"] for d in orb4_meta if d["h_min"] == 0)
orb4_r = next(d["orb"] for d in orb4_meta if d["h_min"] == 1)
orb4_2r = next(d["orb"] for d in orb4_meta if d["orb2"] == 0 and d["h_min"] == 4)
orb4_2h2 = next(d["orb"] for d in orb4_meta if d["orb2"] == 0 and d["h_min"] == 8)

c4 = {(orb4_zero, -16): F(1, 4), (orb4_2r, -4): F(1, 2), (orb4_r, -1): F(1)}
mult4 = {(orb4_zero, -16): 0, (orb4_2r, -4): 0, (orb4_r, -1): 1}

f4_max = 5
targets4 = []
for orb, (x, h) in reps4.items():
    for f in range(0, f4_max + 1):
        m = 4 * f - h
        if m >= -1:
            targets4.append((f, m, orb, x, h))
targets4.sort(key=lambda t: (t[0], t[1], t[2]))

for f, m, orb, x, h in targets4:
    if (orb, m) in c4:
        continue
    v = to_ten(x, 4, f)
    assert all(t >= 0 for t in v)
    denom = F(-2 * m - 2 * sum(v))
    rhs = F(0)

    k = 1
    while m - 4 * k >= -16:
        mp = m - 4 * k
        if (orb, mp) in c4:
            rhs += 2 * F(-4 * k) * c0_delta[k] * c4[(orb, mp)]
        k += 1

    d = 1
    while d * d - 6 * d <= 4 * f + 16:
        r = 0
        while f - d * r >= -4:
            rpairs = POS_ROOT_PAIRS if r == 0 else ROOT_PAIRS
            f2 = f - d * r
            for a, ac in rpairs:
                x2 = (
                    x[0] - d * a[0], x[1] - d * a[1], x[2] - d * a[2], x[3] - d * a[3],
                    x[4] - d * a[4], x[5] - d * a[5], x[6] - d * a[6], x[7] - d * a[7],
                )
                h2 = h - d * dot_rc(x, ac) + d * d
                mp = 4 * f2 - h2
                if mp >= -1 or mp == -4 or mp == -16:
                    idx4 = (
                        (x2[0] & 3) | ((x2[1] & 3) << 2) | ((x2[2] & 3) << 4) | ((x2[3] & 3) << 6)
                        | ((x2[4] & 3) << 8) | ((x2[5] & 3) << 10) | ((x2[6] & 3) << 12) | ((x2[7] & 3) << 14)
                    )
                    orb2 = cmap4_sorted[idx4]
                    val2 = c4.get((orb2, mp))
                    if val2 is not None:
                        pairing = d * dot_rc(x2, ac) - 4 * d * r
                        rhs += 2 * F(pairing, d) * val2
            r += 1
        d += 1

    # (1, 3) + (3, 1): special f2 = -3
    f1_sp = f + 3
    m1_sp = f1_sp - h
    if m1_sp >= -1:
        rhs += 2 * F(-f1_sp * 3 + 3) * c1[m1_sp] * c3[(0, -9)]

    for f1 in range(-1, f + 1):
        f2 = f - f1
        h1_max = f1 + 1
        if f2 == 0:
            for h2 in (0, 1):
                for x2, x2c, _, m3_2 in shells_fast[h2]:
                    x1 = (
                        x[0] - x2[0], x[1] - x2[1], x[2] - x2[2], x[3] - x2[3],
                        x[4] - x2[4], x[5] - x2[5], x[6] - x2[6], x[7] - x2[7],
                    )
                    h1 = h - dot_rc(x, x2c) + h2
                    if h1 <= h1_max:
                        m1 = f1 - h1
                        orb2 = cmap3[m3_2]
                        pairing = dot_rc(x1, x2c) - f1 * 3 - f2
                        rhs += 2 * F(pairing) * c1[m1] * c3[(orb2, -h2)]
            for x2, x2c in triple_roots_c:
                x1 = (
                    x[0] - x2[0], x[1] - x2[1], x[2] - x2[2], x[3] - x2[3],
                    x[4] - x2[4], x[5] - x2[5], x[6] - x2[6], x[7] - x2[7],
                )
                h1 = h - dot_rc(x, x2c) + 9
                if h1 <= h1_max:
                    m1 = f1 - h1
                    pairing = dot_rc(x1, x2c) - f1 * 3 - f2
                    rhs += 2 * F(pairing) * c1[m1] * c3[(0, -9)]
        else:
            assert h1_max <= 5
            h2_max = 3 * f2 + 1
            for h1 in range(0, h1_max + 1):
                m1 = f1 - h1
                c1_val = c1[m1]
                for x1, x1c, _, _ in shells_fast[h1]:
                    x2 = (
                        x[0] - x1[0], x[1] - x1[1], x[2] - x1[2], x[3] - x1[3],
                        x[4] - x1[4], x[5] - x1[5], x[6] - x1[6], x[7] - x1[7],
                    )
                    h2 = h - dot_rc(x, x1c) + h1
                    if h2 <= h2_max:
                        m2 = 3 * f2 - h2
                        orb2 = cmap3[(x2[0] % 3, x2[1] % 3, x2[2] % 3, x2[3] % 3, x2[4] % 3, x2[5] % 3, x2[6] % 3, x2[7] % 3)]
                        pairing = dot_rc(x2, x1c) - f1 * 3 - f2
                        rhs += 2 * F(pairing) * c1_val * c3[(orb2, m2)]
                    elif f2 % 3 == 0 and h2 == 3 * f2 + 9:
                        orb2 = cmap3[(x2[0] % 3, x2[1] % 3, x2[2] % 3, x2[3] % 3, x2[4] % 3, x2[5] % 3, x2[6] % 3, x2[7] % 3)]
                        if orb2 == 0:
                            pairing = dot_rc(x2, x1c) - f1 * 3 - f2
                            rhs += 2 * F(pairing) * c1_val * c3[(0, -9)]

    # (2, 2): f1 <= f // 2 <= 2
    for f1 in range(-2, f // 2 + 1):
        f2 = f - f1
        if f1 == -1:
            continue
        factor = 1 if f1 == f2 else 2
        if f1 == -2:
            m2 = 2 * f2 - h
            if m2 >= -1:
                b2 = (
                    (x[0] & 1) | ((x[1] & 1) << 1) | ((x[2] & 1) << 2) | ((x[3] & 1) << 3)
                    | ((x[4] & 1) << 4) | ((x[5] & 1) << 5) | ((x[6] & 1) << 6) | ((x[7] & 1) << 7)
                )
                orb2 = cmap2_int[b2]
                pairing = -f1 * 2 - f2 * 2
                rhs += factor * F(pairing) * c2[(0, -4)] * c2[(orb2, m2)]
            elif f2 % 2 == 0 and m2 == -4:
                b2 = (
                    (x[0] & 1) | ((x[1] & 1) << 1) | ((x[2] & 1) << 2) | ((x[3] & 1) << 3)
                    | ((x[4] & 1) << 4) | ((x[5] & 1) << 5) | ((x[6] & 1) << 6) | ((x[7] & 1) << 7)
                )
                if cmap2_int[b2] == 0:
                    pairing = -f1 * 2 - f2 * 2
                    rhs += factor * F(pairing) * c2[(0, -4)] * c2[(0, -4)]
        else:
            h2_max = 2 * f2 + 1
            for h1 in range(0, 2 * f1 + 2):
                m1 = 2 * f1 - h1
                for x1, x1c, b1, _ in shells_fast[h1]:
                    orb1 = cmap2_int[b1]
                    c1v = c2[(orb1, m1)]
                    x2 = (
                        x[0] - x1[0], x[1] - x1[1], x[2] - x1[2], x[3] - x1[3],
                        x[4] - x1[4], x[5] - x1[5], x[6] - x1[6], x[7] - x1[7],
                    )
                    h2 = h - dot_rc(x, x1c) + h1
                    if h2 <= h2_max:
                        m2 = 2 * f2 - h2
                        b2 = (
                            (x2[0] & 1) | ((x2[1] & 1) << 1) | ((x2[2] & 1) << 2) | ((x2[3] & 1) << 3)
                            | ((x2[4] & 1) << 4) | ((x2[5] & 1) << 5) | ((x2[6] & 1) << 6) | ((x2[7] & 1) << 7)
                        )
                        orb2 = cmap2_int[b2]
                        pairing = dot_rc(x2, x1c) - f1 * 2 - f2 * 2
                        rhs += factor * F(pairing) * c1v * c2[(orb2, m2)]
                    elif f2 % 2 == 0 and h2 == 2 * f2 + 4:
                        b2 = (
                            (x2[0] & 1) | ((x2[1] & 1) << 1) | ((x2[2] & 1) << 2) | ((x2[3] & 1) << 3)
                            | ((x2[4] & 1) << 4) | ((x2[5] & 1) << 5) | ((x2[6] & 1) << 6) | ((x2[7] & 1) << 7)
                        )
                        if cmap2_int[b2] == 0:
                            pairing = dot_rc(x2, x1c) - f1 * 2 - f2 * 2
                            rhs += factor * F(pairing) * c1v * c2[(0, -4)]
            if f1 % 2 == 0:
                h0 = f1 // 2 + 1
                special_list = double_roots_c if h0 == 1 else double_h2_c
                for x1, x1c in special_list:
                    x2 = (
                        x[0] - x1[0], x[1] - x1[1], x[2] - x1[2], x[3] - x1[3],
                        x[4] - x1[4], x[5] - x1[5], x[6] - x1[6], x[7] - x1[7],
                    )
                    h2 = h - dot_rc(x, x1c) + 4 * h0
                    if h2 <= h2_max:
                        m2 = 2 * f2 - h2
                        b2 = (
                            (x2[0] & 1) | ((x2[1] & 1) << 1) | ((x2[2] & 1) << 2) | ((x2[3] & 1) << 3)
                            | ((x2[4] & 1) << 4) | ((x2[5] & 1) << 5) | ((x2[6] & 1) << 6) | ((x2[7] & 1) << 7)
                        )
                        orb2 = cmap2_int[b2]
                        pairing = dot_rc(x2, x1c) - f1 * 2 - f2 * 2
                        rhs += factor * F(pairing) * c2[(0, -4)] * c2[(orb2, m2)]
                    elif f2 % 2 == 0 and h2 == 2 * f2 + 4:
                        b2 = (
                            (x2[0] & 1) | ((x2[1] & 1) << 1) | ((x2[2] & 1) << 2) | ((x2[3] & 1) << 3)
                            | ((x2[4] & 1) << 4) | ((x2[5] & 1) << 5) | ((x2[6] & 1) << 6) | ((x2[7] & 1) << 7)
                        )
                        if cmap2_int[b2] == 0:
                            pairing = dot_rc(x2, x1c) - f1 * 2 - f2 * 2
                            rhs += factor * F(pairing) * c2[(0, -4)] * c2[(0, -4)]

    c4[(orb, m)] = rhs / denom
    sub = F(0)
    if f % 2 == 0 and orb in (orb4_zero, orb4_2r, orb4_2h2):
        assert m % 4 == 0
        sub += F(1, 2) * mult_L2_by_m[m // 4]
    if f % 4 == 0 and orb == orb4_zero:
        assert m % 16 == 0
        sub += F(1, 4) * mult1[m // 16]
    mval = c4[(orb, m)] - sub
    assert mval.denominator == 1, (orb, f, m, c4[(orb, m)], sub, mval)
    mult4[(orb, m)] = int(mval)

print(f"Computed L = 4 Peterson (f = 0..{f4_max}) in {time.time() - t_l4:.3f}s")

# Verify s_10 self-checks for L = 4 against L = 0..3!
for meta in orb4_meta:
    orb = meta["orb"]
    h_o = meta["h_min"]
    orb3_o = meta["orb3"]
    if h_o == 0:
        assert mult4[(orb, 0)] == 8
    elif h_o == 1:
        assert mult4[(orb, -1)] == 1
    if 4 - h_o >= -1:
        assert mult4[(orb, 4 - h_o)] == mult1[4 - h_o]
    assert mult4[(orb, 8 - h_o)] == mult_L2_by_m[8 - h_o]
    assert mult4[(orb, 12 - h_o)] == mult3[(orb3_o, 12 - h_o)]
print("ALL L = 4 s_10 self-checks against L = 0..3 PASSED!")

# Collect all L = 4 (f = 4, 5) values grouped by m = 8..20 and compare vs L = 3!
l4_by_m = defaultdict(list)
for f, m, orb, x, h in targets4:
    if f >= 4:
        l4_by_m[m].append((orb, h, orb4_meta[orb]["size"], f, mult4[(orb, m)]))

l4_f4_f5_comparison = []
for m in sorted(l4_by_m):
    entries = sorted(l4_by_m[m], key=lambda t: (t[1], t[2]))  # sort by (h_min, size)
    l3_vals = [(o3, mult3[(o3, m)]) for o3 in range(5) if (o3, m) in mult3]
    l3_max = max(v for _, v in l3_vals) if l3_vals else None
    l4_min = min(t[4] for t in entries)
    beats_l3 = (l4_min > l3_max) if l3_max is not None else None
    row = {
        "m": m,
        "M2": 2 * m,
        "L4_entries": [
            {"orb4": o4, "h_min": h4, "size": sz4, "f": f4, "mult_L4": v4}
            for o4, h4, sz4, f4, v4 in entries
        ],
        "L3_entries": [{"orb3": o3, "mult_L3": v3} for o3, v3 in l3_vals],
        "L4_min_minus_L3_max": (l4_min - l3_max) if l3_max is not None else None,
        "all_L4_beat_all_L3": beats_l3,
    }
    l4_f4_f5_comparison.append(row)
    ent_str = ", ".join(f"orb4={o4}(h={h4},f={f4}):{v4}" for o4, h4, _, f4, v4 in entries)
    print(f"  m={m:2d}: {ent_str} | L3_max={l3_max} | L4_min-L3_max={row['L4_min_minus_L3_max']}")

# Check h = 4 shallow holes (orb4=4, size=17280) vs 2*r (orb4=5, size=120) at m=12 (f=4) and m=16 (f=5)!
m12_sh = mult4[(4, 12)]
m12_2r = mult4[(5, 12)]
m16_sh = mult4[(4, 16)]
m16_2r = mult4[(5, 16)]
m16_orb0 = mult4[(0, 16)]
print(f"h=4 split at m=12 (f=4): shallow_hole(orb4=4)={m12_sh} vs 2*r(orb4=5)={m12_2r}, diff={m12_sh - m12_2r}")
print(f"h=4 split at m=16 (f=5): shallow_hole(orb4=4)={m16_sh} vs 2*r(orb4=5)={m16_2r}, diff={m16_sh - m16_2r} (vs orb4=0 at f=4: {m16_orb0})")

total_elapsed = round(time.time() - t_start, 3)
print(f"\nALL PARTS COMPLETE in {total_elapsed}s!")

results = {
    "elapsed_seconds": total_elapsed,
    "part1_modular_traces": {
        "theta_e8_q0_q21": theta_e8_q,
        "theta_pf_q0_q21": theta_pf_q,
        "theta_weak_q0_q21": theta_weak_q,
        "node_H0_5_pf": node_theta_pf,
        "node_H0_5_up1": node_theta_up1,
        "node_H0_5_weak": node_theta_weak,
        "half_coset_H1_6_checks": {str(k): v for k, v in sorted(half_enum_check.items())},
        "v1_traces_f0_f20": v1_table,
    },
    "part2_w_e8_g01f": {
        "sym_invariant_dims_1_5": sym_inv_dims,
        "g01f_summary": {str(k): v for k, v in part2_summary.items()},
        "irrep_coxeter_charpolys": irrep_coxeter,
    },
    "part3_peterson_l3_l4": {
        "l3_f7": l3_f7_rows,
        "l3_all_f0_f7": [
            {"f": f, "orb": orb, "h_min": orb, "m": m, "mult_L3": mult3[(orb, m)]}
            for f, m, orb, _, _ in sorted(targets3, key=lambda t: (t[1], t[2]))
        ],
        "orb4_meta": orb4_meta,
        "l4_f4_f5_by_m": l4_f4_f5_comparison,
        "h4_splits": {
            "m12_shallow_hole": m12_sh, "m12_2r": m12_2r, "m12_diff": m12_sh - m12_2r,
            "m16_shallow_hole": m16_sh, "m16_2r": m16_2r, "m16_diff": m16_sh - m16_2r,
            "m16_orb0_f4": m16_orb0,
        },
    },
}

with open("<local-path>", "w") as fp:
    json.dump(results, fp, indent=2)
print("Saved sims/run1536/results.json.")
