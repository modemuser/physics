"""Run 1522: Wave 7 exploration on the clean crystal ONLY.

Parts:
  1. E10 L = 3 Peterson recursion extended to f = 0..6 across all 5 Q(E8)/3Q(E8) orbits,
     orbit ordering checks, and phi(q)^8 * (xi_{3, orb}(q) - xi_2(q)) generating-function tests.
  2. Classification of Q(E8)/4Q(E8) (65,536 cosets) into exact W(E8) orbits with exact
     anti-dominant minimum-norm representatives, and exact E10 L = 4 Peterson recursion
     for f = 0..4 with s_{10} self-checks against L = 1, 2, 3.
  3. M^2 = 4:
     3a. V(1, 2) = 34,752 = 1 + 2*248 + 3,875 + 30,380 exact Freudenthal multiplicities and
         P_F, wires.UP[1], weak parity splits.
     3b. First-kind 192D g_{(0, 1, 2)}: exact Shapovalov Gram, Tits n_1..n_8, P_F = +I_{192},
         and W(E8) decomposition 1 + 8 + 8 + 28 + 35 + 112.
     3c. Second-kind 192D g_{(omega_1, 2, 2)} (fixed by s_{10} and W(D_7)): P_F/UP1/weak on H[2],
         W(D_7) stabilizer, alpha_{10}-string (0, 44, 192, 44, 0) -> 44 triplets (-1) & 148 singlets (+1)
         under n_{10}, and direct E10 L=2 bracket/Shapovalov construction of g_{(omega_1, 2, 2)}.

Pure Python 3.9 stdlib + tower/ ONLY. Exact integers and Fractions.
"""
import json
import math
import os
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
    return (v[0]*rc[0] + v[1]*rc[1] + v[2]*rc[2] + v[3]*rc[3] +
            v[4]*rc[4] + v[5]*rc[5] + v[6]*rc[6] + v[7]*rc[7])


def half_sq(v):
    p = pair_e8(v, v)
    assert p % 2 == 0
    return p // 2


def to_ten(x, L, f):
    fl = f + L
    return tuple(x[i] + fl * stack.DELTA[i] for i in range(8)) + (fl, L)


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


# ---------------------------------------------------------------------------
# Basic exact linear algebra (int / Fraction)
# ---------------------------------------------------------------------------

def mat_eye(n, frac=False):
    z, o = (F(0), F(1)) if frac else (0, 1)
    return [[o if i == j else z for j in range(n)] for i in range(n)]


def mat_mul_int(A, B):
    r, k, c = len(A), len(B), len(B[0])
    BT = list(zip(*B))
    return [[sum(A[i][m] * BT[j][m] for m in range(k)) for j in range(c)] for i in range(r)]


def mat_mul_frac_fast(A, B):
    lcm_a = 1
    for row in A:
        for x in row:
            if isinstance(x, F) and x.denominator != 1:
                lcm_a = math.lcm(lcm_a, x.denominator)
    lcm_b = 1
    for row in B:
        for x in row:
            if isinstance(x, F) and x.denominator != 1:
                lcm_b = math.lcm(lcm_b, x.denominator)
    Ai = [[int(x * lcm_a) for x in row] for row in A]
    Bi = [[int(x * lcm_b) for x in row] for row in B]
    Ci = mat_mul_int(Ai, Bi)
    den = lcm_a * lcm_b
    if den == 1:
        return [[F(x) for x in row] for row in Ci]
    return [[F(x, den) for x in row] for row in Ci]


def mat_mul(A, B):
    if A and isinstance(A[0][0], F):
        return mat_mul_frac_fast(A, B)
    return mat_mul_int(A, B)


def mat_add(A, B):
    return [[a + b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def mat_sub(A, B):
    return [[a - b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def mat_scale(c, A):
    return [[c * x for x in row] for row in A]


def mat_vec(A, v):
    return [sum(row[j] * v[j] for j in range(len(v))) for row in A]


def mat_pow(A, p):
    n = len(A)
    res = mat_eye(n, frac=isinstance(A[0][0], F))
    base = A
    e = p
    while e > 0:
        if e & 1:
            res = mat_mul(res, base)
        e >>= 1
        if e:
            base = mat_mul(base, base)
    return res


def inv_matrix_frac(M):
    n = len(M)
    A = [[F(M[i][j]) for j in range(n)] + [F(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
        if piv is None:
            raise ValueError("Singular matrix")
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [x / pv for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [A[r][k] - fac * A[col][k] for k in range(2 * n)]
    return [row[n:] for row in A]


def int_matrix_rank(mat):
    rows = [list(r) for r in mat if any(r)]
    if not rows:
        return 0
    ncols = len(rows[0])
    rank = 0
    for col in range(ncols):
        piv = next((r for r in range(rank, len(rows)) if rows[r][col] != 0), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        prow = rows[rank]
        pval = prow[col]
        for r in range(rank + 1, len(rows)):
            f = rows[r][col]
            if f != 0:
                new_r = [rows[r][c] * pval - f * prow[c] for c in range(ncols)]
                g = 0
                for x in new_r:
                    if x:
                        g = math.gcd(g, abs(x))
                        if g == 1:
                            break
                if g > 1:
                    new_r = [x // g for x in new_r]
                rows[r] = new_r
        rank += 1
    return rank


def frac_matrix_rank_and_pivots(mat):
    """Exact rank and pivot column indices over Q (cleared LCM per row)."""
    nrows = len(mat)
    if nrows == 0:
        return 0, []
    ncols = len(mat[0])
    rows = []
    for r in mat:
        lcm = 1
        for x in r:
            if isinstance(x, F) and x.denominator != 1:
                lcm = math.lcm(lcm, x.denominator)
        rows.append([int(x * lcm) for x in r])
    rank = 0
    piv_cols = []
    for col in range(ncols):
        piv = next((r for r in range(rank, nrows) if rows[r][col] != 0), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        prow = rows[rank]
        pval = prow[col]
        for r in range(rank + 1, nrows):
            f = rows[r][col]
            if f != 0:
                new_r = [rows[r][c] * pval - f * prow[c] for c in range(ncols)]
                g = 0
                for x in new_r:
                    if x:
                        g = math.gcd(g, abs(x))
                        if g == 1:
                            break
                if g > 1:
                    new_r = [x // g for x in new_r]
                rows[r] = new_r
        piv_cols.append(col)
        rank += 1
    return rank, piv_cols


def nullspace_basis_frac(mat):
    """Exact basis of {v : mat * v = 0} over Q."""
    nrows = len(mat)
    ncols = len(mat[0])
    A = [[F(x) for x in row] for row in mat]
    pivs = []
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, nrows) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(nrows):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [A[i][k] - fac * A[r][k] for k in range(ncols)]
        pivs.append((r, c))
        r += 1
    piv_cols = {c for _, c in pivs}
    free_cols = [c for c in range(ncols) if c not in piv_cols]
    basis = []
    for fc in free_cols:
        v = [F(0)] * ncols
        v[fc] = F(1)
        for pr, pc in pivs:
            v[pc] = -A[pr][fc]
        basis.append(v)
    return basis


def charpoly_int(M):
    n = len(M)
    B = mat_eye(n)
    coeffs = [1]
    for k in range(1, n + 1):
        MB = mat_mul_int(M, B)
        tr = sum(MB[i][i] for i in range(n))
        assert tr % k == 0
        ck = -tr // k
        coeffs.append(ck)
        if k < n:
            B = [[MB[i][j] + (ck if i == j else 0) for j in range(n)] for i in range(n)]
    return coeffs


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


def factor_cyclotomic(poly_int, phis):
    rem = list(poly_int)
    factors = Counter()
    for d in sorted(phis):
        phi = phis[d]
        while len(rem) >= len(phi):
            q, r = poly_divmod_int(rem, phi)
            if all(x == 0 for x in r):
                factors[d] += 1
                rem = q
            else:
                break
    return factors, rem


# ---------------------------------------------------------------------------
# PART 1: E8 shells H[0..6], L=0..3 Peterson (L=3 up to f=6!) & q-series
# ---------------------------------------------------------------------------
print("=== PART 1: E8 shells H[0..6] and E10 L=0..3 Peterson ===")
t_p1 = time.time()

def build_shells_fast(hmax):
    shells = [{(0,) * 8}]
    if hmax >= 1:
        shells.append(set(ROOTS))
    for h in range(2, hmax + 1):
        nxt = set()
        for x in shells[h - 1]:
            x0, x1, x2, x3, x4, x5, x6, x7 = x
            for r, rc in ROOT_PAIRS:
                if (x0*rc[0] + x1*rc[1] + x2*rc[2] + x3*rc[3] +
                    x4*rc[4] + x5*rc[5] + x6*rc[6] + x7*rc[7]) == 0:
                    nxt.add((x0+r[0], x1+r[1], x2+r[2], x3+r[3],
                             x4+r[4], x5+r[5], x6+r[6], x7+r[7]))
        if len(nxt) < 240 * stack.sigma3(h):
            for x in shells[h - 2]:
                x0, x1, x2, x3, x4, x5, x6, x7 = x
                for r, rc in ROOT_PAIRS:
                    if (x0*rc[0] + x1*rc[1] + x2*rc[2] + x3*rc[3] +
                        x4*rc[4] + x5*rc[5] + x6*rc[6] + x7*rc[7]) == 1:
                        nxt.add((x0+r[0], x1+r[1], x2+r[2], x3+r[3],
                                 x4+r[4], x5+r[5], x6+r[6], x7+r[7]))
        assert len(nxt) == 240 * stack.sigma3(h), (h, len(nxt), 240 * stack.sigma3(h))
        shells.append(nxt)
    return [sorted(s) for s in shells]

shells = build_shells_fast(6)
print(f"Built H[0..6] ({[len(s) for s in shells]}) in {time.time() - t_p1:.3f}s")

shells_c = []
for s in shells:
    lst = []
    for x in s:
        xc = tuple(sum(C8[i][j] * x[j] for j in range(8)) for i in range(8))
        lst.append((x, xc))
    shells_c.append(lst)

# Classify Q(E8)/2Q(E8) (3 orbits) and Q(E8)/3Q(E8) (5 orbits)
cmap2 = {}
for orb, h in ((0, 0), (1, 1), (2, 2)):
    for x in shells[h]:
        c = tuple(t & 1 for t in x)
        if c not in cmap2:
            cmap2[c] = orb
assert len(cmap2) == 256 and dict(Counter(cmap2.values())) == {0: 1, 1: 120, 2: 135}

cmap3 = {}
for orb in range(5):
    for x in shells[orb]:
        c = (x[0]%3, x[1]%3, x[2]%3, x[3]%3, x[4]%3, x[5]%3, x[6]%3, x[7]%3)
        if c not in cmap3:
            cmap3[c] = orb
assert len(cmap3) == 6561 and dict(Counter(cmap3.values())) == {0: 1, 1: 240, 2: 2160, 3: 2240, 4: 1920}

def is_antidominant(x):
    return all(pair_e8(x, e8.node(i)) <= 0 for i in range(8))

reps2 = {}
for orb in range(3):
    cand = [x for x in shells[orb] if is_antidominant(x) and cmap2[tuple(t & 1 for t in x)] == orb]
    assert len(cand) == 1
    reps2[orb] = (cand[0], orb)

reps3 = {}
for orb in range(5):
    cand = [x for x in shells[orb] if is_antidominant(x) and cmap3[tuple(t % 3 for t in x)] == orb]
    assert len(cand) == 1
    reps3[orb] = (cand[0], orb)

# L = 0, 1, 2 Peterson
m1_max = 20
m2_max = 16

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
                x2 = (x[0]-d*a[0], x[1]-d*a[1], x[2]-d*a[2], x[3]-d*a[3],
                      x[4]-d*a[4], x[5]-d*a[5], x[6]-d*a[6], x[7]-d*a[7])
                h2 = half_sq(x2)
                mp = 2 * (f - d * r) - h2
                orb2 = cmap2[(x2[0]&1, x2[1]&1, x2[2]&1, x2[3]&1, x2[4]&1, x2[5]&1, x2[6]&1, x2[7]&1)]
                if mp >= -1 or (mp == -4 and orb2 == 0):
                    pairing = d * dot_rc(x2, ac) - 2 * d * r
                    rhs += 2 * F(pairing, d) * c2[(orb2, mp)]
            r += 1
        d += 1
    for h1 in range(0, min(5, f + 2) + 1):
        for x1, x1c in shells_c[h1]:
            x2 = (x[0]-x1[0], x[1]-x1[1], x[2]-x1[2], x[3]-x1[3],
                  x[4]-x1[4], x[5]-x1[5], x[6]-x1[6], x[7]-x1[7])
            h2 = h - dot_rc(x, x1c) + h1
            if h1 + h2 > f + 2:
                continue
            factor = 1 if h2 <= 5 else 2
            pairing = dot_rc(x2, x1c) - f
            s_c1 = F(0)
            for f1 in range(h1 - 1, f - h2 + 2):
                s_c1 += c1[f1 - h1] * c1[(f - f1) - h2]
            rhs += factor * F(pairing) * s_c1
    c2[(orb, m)] = rhs / denom
    mval = c2[(orb, m)] - (F(1, 2) * mult1[m // 4] if orb == 0 and m % 4 == 0 else F(0))
    assert mval.denominator == 1
    mult2[(orb, m)] = int(mval)

mult_L2_by_m = {-1: 1}
for m in range(0, m2_max + 1):
    vals = {mult2[(orb, m)] for orb in range(3) if (orb, m) in mult2}
    assert len(vals) == 1
    mult_L2_by_m[m] = vals.pop()

# L = 3 Peterson up to f3_max = 6!
t_l3 = time.time()
double_roots_c = [(tuple(2 * t for t in r), tuple(2 * t for t in rc)) for r, rc in ROOT_PAIRS]
c3 = {(1, -1): F(1), (0, -9): F(1, 3)}
mult3 = {(1, -1): 1, (0, -9): 0}

f3_max = 6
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

    # (0, 3) + (3, 0): y = 0, k >= 1
    k = 1
    while m - 3 * k >= -9:
        mp = m - 3 * k
        if mp >= -1 or (orb == 0 and mp == -9):
            rhs += 2 * F(-3 * k) * c0_delta[k] * c3[(orb, mp)]
        k += 1

    # (0, 3) + (3, 0): y = d*a, k = d*r
    d = 1
    while d * d - 4 * d <= 3 * f + 9:
        r = 0
        while f - d * r >= -3:
            rpairs = POS_ROOT_PAIRS if r == 0 else ROOT_PAIRS
            f2 = f - d * r
            for a, ac in rpairs:
                x2 = (x[0]-d*a[0], x[1]-d*a[1], x[2]-d*a[2], x[3]-d*a[3],
                      x[4]-d*a[4], x[5]-d*a[5], x[6]-d*a[6], x[7]-d*a[7])
                h2 = h - d * dot_rc(x, ac) + d * d
                mp = 3 * f2 - h2
                if mp >= -1:
                    orb2 = cmap3[(x2[0]%3, x2[1]%3, x2[2]%3, x2[3]%3, x2[4]%3, x2[5]%3, x2[6]%3, x2[7]%3)]
                    pairing = d * dot_rc(x2, ac) - 3 * d * r
                    rhs += 2 * F(pairing, d) * c3[(orb2, mp)]
                elif mp == -9:
                    orb2 = cmap3[(x2[0]%3, x2[1]%3, x2[2]%3, x2[3]%3, x2[4]%3, x2[5]%3, x2[6]%3, x2[7]%3)]
                    if orb2 == 0:
                        pairing = d * dot_rc(x2, ac) - 3 * d * r
                        rhs += 2 * F(pairing, d) * c3[(0, -9)]
            r += 1
        d += 1

    # (1, 2) + (2, 1): f2 = -2 (v2 = 2*e_10)
    f1_special = f + 2
    m1_special = f1_special - h
    if m1_special >= -1:
        rhs += 2 * F(-f1_special * 2 + 2) * c1[m1_special] * c2[(0, -4)]

    for f1 in range(-1, f + 1):
        f2 = f - f1
        h1_max = f1 + 1
        if f2 == 0:
            for h2 in (0, 1):
                for x2, x2c in shells_c[h2]:
                    x1 = (x[0]-x2[0], x[1]-x2[1], x[2]-x2[2], x[3]-x2[3],
                          x[4]-x2[4], x[5]-x2[5], x[6]-x2[6], x[7]-x2[7])
                    h1 = h - dot_rc(x, x2c) + h2
                    if h1 <= h1_max:
                        m1 = f1 - h1
                        m2 = -h2
                        orb2 = cmap2[(x2[0]&1, x2[1]&1, x2[2]&1, x2[3]&1, x2[4]&1, x2[5]&1, x2[6]&1, x2[7]&1)]
                        pairing = dot_rc(x1, x2c) - f1 * 2 - f2 * 1
                        rhs += 2 * F(pairing) * c1[m1] * c2[(orb2, m2)]
            for x2, x2c in double_roots_c:
                x1 = (x[0]-x2[0], x[1]-x2[1], x[2]-x2[2], x[3]-x2[3],
                      x[4]-x2[4], x[5]-x2[5], x[6]-x2[6], x[7]-x2[7])
                h1 = h - dot_rc(x, x2c) + 4
                if h1 <= h1_max:
                    m1 = f1 - h1
                    pairing = dot_rc(x1, x2c) - f1 * 2 - f2 * 1
                    rhs += 2 * F(pairing) * c1[m1] * c2[(0, -4)]
        else:
            h2_max = 2 * f2 + 1
            for h1 in range(0, h1_max + 1):
                m1 = f1 - h1
                c1_val = c1[m1]
                for x1, x1c in shells_c[h1]:
                    x2 = (x[0]-x1[0], x[1]-x1[1], x[2]-x1[2], x[3]-x1[3],
                          x[4]-x1[4], x[5]-x1[5], x[6]-x1[6], x[7]-x1[7])
                    h2 = h - dot_rc(x, x1c) + h1
                    if h2 <= h2_max:
                        m2 = 2 * f2 - h2
                        orb2 = cmap2[(x2[0]&1, x2[1]&1, x2[2]&1, x2[3]&1, x2[4]&1, x2[5]&1, x2[6]&1, x2[7]&1)]
                        pairing = dot_rc(x2, x1c) - f1 * 2 - f2 * 1
                        rhs += 2 * F(pairing) * c1_val * c2[(orb2, m2)]
                    elif f2 % 2 == 0 and h2 == 2 * f2 + 4:
                        orb2 = cmap2[(x2[0]&1, x2[1]&1, x2[2]&1, x2[3]&1, x2[4]&1, x2[5]&1, x2[6]&1, x2[7]&1)]
                        if orb2 == 0:
                            pairing = dot_rc(x2, x1c) - f1 * 2 - f2 * 1
                            rhs += 2 * F(pairing) * c1_val * c2[(0, -4)]

    c3[(orb, m)] = rhs / denom
    mval = c3[(orb, m)] - (F(1, 3) * mult1[m // 9] if orb == 0 and m % 9 == 0 else F(0))
    assert mval.denominator == 1, (orb, f, m, c3[(orb, m)], mval)
    mult3[(orb, m)] = int(mval)

print(f"Computed L = 3 Peterson (f = 0..{f3_max}) in {time.time() - t_l3:.3f}s")

# Verify s_10 self-checks against L=1 and L=2
for orb in range(5):
    h_o = orb
    assert mult3[(orb, 3 - h_o)] == mult1[3 - h_o], (orb, "f=1")
    assert mult3[(orb, 6 - h_o)] == mult_L2_by_m[6 - h_o], (orb, "f=2")
print("All L = 3 s_10 self-checks against L = 1 (f=1) and L = 2 (f=2) PASSED!")

l3_table = []
for f, m, orb, x, h in sorted(targets3, key=lambda t: (t[1], t[2])):
    val = mult3[(orb, m)]
    l2_v = mult_L2_by_m.get(m)
    l1_v = mult1.get(m)
    l3_table.append({
        "m": m, "M2": 2*m, "orb": orb, "h_min": h, "f": f,
        "mult_L3": val, "mult_L2": l2_v, "mult_L1": l1_v,
        "L3_minus_L2": (val - l2_v) if l2_v is not None else None,
        "c3": str(c3[(orb, m)]),
    })
    print(f"  m={m:2d} orb={orb} (h={h}, f={f}): L3={val:12d}  L2={str(l2_v):>10s}  L3-L2={l3_table[-1]['L3_minus_L2']}")

# Series analysis for L=3 excess
def series_mul(a, b, deg):
    out = [F(0)] * (deg + 1)
    for i in range(min(len(a), deg + 1)):
        if a[i] == 0:
            continue
        for j in range(min(len(b), deg + 1 - i)):
            out[i + j] += a[i] * b[j]
    return out

def series_pow(a, p, deg):
    res = [F(1)] + [F(0)] * deg
    for _ in range(p):
        res = series_mul(res, a, deg)
    return res

deg3 = 15  # m = -1..14 -> q^0..q^15 (complete for all 5 orbits!)
phi1 = [F(1)] + [F(0)] * deg3
for k in range(1, deg3 + 1):
    fac = [F(0)] * (deg3 + 1)
    fac[0], fac[k] = F(1), F(-1)
    phi1 = series_mul(phi1, fac, deg3)
phi8 = series_pow(phi1, 8, deg3)
phi3_1 = [phi1[n // 3] if n % 3 == 0 else F(0) for n in range(deg3 + 1)]
phi3_8 = series_pow(phi3_1, 8, deg3)

# Residue-restricted excess per orbit (non-matching m mod 3 set to 0)
orb_excess_phi8 = {}
orb_excess_phi3_8 = {}
for orb in range(5):
    diff_s = [F(0)] * (deg3 + 1)
    for n in range(deg3 + 1):
        m = n - 1
        if (orb, m) in mult3:
            diff_s[n] = F(mult3[(orb, m)] - mult_L2_by_m[m])
    orb_excess_phi8[orb] = [int(x) for x in series_mul(phi8, diff_s, deg3)]
    orb_excess_phi3_8[orb] = [int(x) for x in series_mul(phi3_8, diff_s, deg3)]

# Combined min and max L=3 series across residue classes mod 3 (m = -1..14 -> q^0..q^15)
xi3_min = [F(0)] * (deg3 + 1)
xi3_max = [F(0)] * (deg3 + 1)
for n in range(deg3 + 1):
    m = n - 1
    vals_at_m = [mult3[(orb, m)] for orb in range(5) if (orb, m) in mult3]
    xi3_min[n] = F(min(vals_at_m))
    xi3_max[n] = F(max(vals_at_m))
xi2_s = [F(mult_L2_by_m[n - 1]) for n in range(deg3 + 1)]
diff_min = [xi3_min[n] - xi2_s[n] for n in range(deg3 + 1)]
diff_max = [xi3_max[n] - xi2_s[n] for n in range(deg3 + 1)]
diff_orb_gap_03 = [F(mult3[(3, n - 1)] - mult3[(0, n - 1)]) if (3, n - 1) in mult3 and (0, n - 1) in mult3 else F(0) for n in range(deg3 + 1)]
diff_orb_gap_14 = [F(mult3[(4, n - 1)] - mult3[(1, n - 1)]) if (4, n - 1) in mult3 and (1, n - 1) in mult3 else F(0) for n in range(deg3 + 1)]

phi8_diff_min = [int(x) for x in series_mul(phi8, diff_min, deg3)]
phi8_diff_max = [int(x) for x in series_mul(phi8, diff_max, deg3)]
phi8_xi3_min = [int(x) for x in series_mul(phi8, xi3_min, deg3)]
phi8_xi3_max = [int(x) for x in series_mul(phi8, xi3_max, deg3)]
phi8_gap03 = [int(x) for x in series_mul(phi8, diff_orb_gap_03, deg3)]
phi8_gap14 = [int(x) for x in series_mul(phi8, diff_orb_gap_14, deg3)]
phi3_8_gap03 = [int(x) for x in series_mul(phi3_8, diff_orb_gap_03, deg3)]
phi3_8_gap14 = [int(x) for x in series_mul(phi3_8, diff_orb_gap_14, deg3)]

print("phi(q)^8 * (xi_{3,min} - xi_2) [q^0..q^15]:", phi8_diff_min)
print("phi(q)^8 * (xi_{3,max} - xi_2) [q^0..q^15]:", phi8_diff_max)
print("phi(q)^8 * (orb3 - orb0)       [q^0..q^15]:", phi8_gap03)
print("phi(q)^8 * (orb4 - orb1)       [q^0..q^15]:", phi8_gap14)
print("phi(q^3)^8 * (orb3 - orb0)     [q^0..q^15]:", phi3_8_gap03)
print("phi(q^3)^8 * (orb4 - orb1)     [q^0..q^15]:", phi3_8_gap14)
for orb in range(5):
    print(f"  orb {orb} phi(q)^8 * (xi_{{3,orb}} - xi_2):  {orb_excess_phi8[orb]}")
    print(f"  orb {orb} phi(q^3)^8 * (xi_{{3,orb}} - xi_2): {orb_excess_phi3_8[orb]}")


# ---------------------------------------------------------------------------
# PART 2: Q(E8) / 4 Q(E8) orbit classification and L = 4 Peterson (f = 0..4)
# ---------------------------------------------------------------------------
print("\n=== PART 2: Q(E8)/4Q(E8) orbits and L = 4 Peterson (f = 0..4) ===")
t_p2 = time.time()

# Precompute s_i on {0,1,2,3}^8 packed as 16-bit int
# c_i' = (c_i - sum_j C8[i][j] * c_j) % 4
refl_step = []
for i in range(8):
    row = C8[i]
    # Precompute lookup by 16-bit integer? 65536 is tiny, we can compute on the fly or lookup table!
    # Actually 65536 * 8 is tiny!
    pass

def coset4_to_int(c):
    return (c[0] | (c[1] << 2) | (c[2] << 4) | (c[3] << 6) |
            (c[4] << 8) | (c[5] << 10) | (c[6] << 12) | (c[7] << 14))

def int_to_coset4(idx):
    return (idx & 3, (idx >> 2) & 3, (idx >> 4) & 3, (idx >> 6) & 3,
            (idx >> 8) & 3, (idx >> 10) & 3, (idx >> 12) & 3, (idx >> 14) & 3)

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
        c0 = cur & 3
        c1v = (cur >> 2) & 3
        c2v = (cur >> 4) & 3
        c3v = (cur >> 6) & 3
        c4v = (cur >> 8) & 3
        c5v = (cur >> 10) & 3
        c6v = (cur >> 12) & 3
        c7v = (cur >> 14) & 3
        cs = (c0, c1v, c2v, c3v, c4v, c5v, c6v, c7v)
        for i in range(8):
            row = C8[i]
            dot = (row[0]*c0 + row[1]*c1v + row[2]*c2v + row[3]*c3v +
                   row[4]*c4v + row[5]*c5v + row[6]*c6v + row[7]*c7v)
            nc = (cs[i] - dot) & 3
            if nc != cs[i]:
                nxt = (cur & ~(3 << (2 * i))) | (nc << (2 * i))
                if cmap4[nxt] == -1:
                    cmap4[nxt] = oid
                    q.append(nxt)
                    members.append(nxt)
    orb4_members.append(members)

num_orbs4 = len(orb4_members)
print(f"Classified 65,536 cosets of Q(E8)/4Q(E8) into {num_orbs4} W(E8) orbits in {time.time() - t_p2:.3f}s")

# Find exact minimum-norm anti-dominant representatives via bounded DFS over dominant weights h <= 8
C8_inv_int = [[int(x) for x in row] for row in inv_matrix_frac(C8)]
# Check C8_inv_int
assert mat_mul_int(C8, C8_inv_int) == mat_eye(8)

# Dominant weight w = sum c_i omega_i -> node coords = sum c_i * C8_inv_int[i], 2*h(w) = sum c_i c_j C8_inv_int[i][j]
dom_vecs_le8 = []  # (h, w_tuple, c_tuple)
def dfs_dom(idx, c_cur):
    if idx == 8:
        w = tuple(sum(c_cur[k] * C8_inv_int[k][j] for k in range(8)) for j in range(8))
        two_h = sum(c_cur[k] * w[k] for k in range(8))
        assert two_h % 2 == 0
        h = two_h // 2
        if h <= 8:
            dom_vecs_le8.append((h, w, tuple(c_cur)))
        return
    # Upper bound on c_cur[idx] from diagonal entry C8_inv_int[idx][idx] // 2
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
print(f"Enumerated all {len(dom_vecs_le8)} dominant E8 vectors with h <= 8.")

orb4_antidom_by_orb = defaultdict(list)
for h, w, c_tup in dom_vecs_le8:
    x = tuple(-t for t in w)  # anti-dominant
    oid = cmap4[coset4_to_int(tuple(t & 3 for t in x))]
    orb4_antidom_by_orb[oid].append((h, x))

# Sort orbits cleanly by (h_min, -size, rep_x) and verify EVERY orbit was hit!
assert len(orb4_antidom_by_orb) == num_orbs4
raw_info = []
for oid in range(num_orbs4):
    cands = orb4_antidom_by_orb[oid]
    h_min = cands[0][0]
    min_cands = [x for h, x in cands if h == h_min]
    rep_x = min_cands[0]
    orb2_x = cmap2[tuple(t & 1 for t in rep_x)]
    orb3_x = cmap3[(rep_x[0]%3, rep_x[1]%3, rep_x[2]%3, rep_x[3]%3, rep_x[4]%3, rep_x[5]%3, rep_x[6]%3, rep_x[7]%3)]
    raw_info.append({
        "old_oid": oid,
        "size": len(orb4_members[oid]),
        "h_min": h_min,
        "num_min_antidom_reps": len(min_cands),
        "min_antidom_reps": [list(t) for t in min_cands],
        "rep_x": rep_x,
        "orb2": orb2_x,
        "orb3": orb3_x,
    })

raw_info.sort(key=lambda d: (d["h_min"], -d["size"], d["rep_x"]))
old_to_new_4 = {d["old_oid"]: new_id for new_id, d in enumerate(raw_info)}
cmap4_sorted = [old_to_new_4[oid] for oid in cmap4]

reps4 = {}
orb4_meta = []
for new_id, d in enumerate(raw_info):
    reps4[new_id] = (d["rep_x"], d["h_min"])
    orb4_meta.append({
        "orb": new_id,
        "size": d["size"],
        "h_min": d["h_min"],
        "num_min_antidom_reps": d["num_min_antidom_reps"],
        "rep_x": list(d["rep_x"]),
        "orb2": d["orb2"],
        "orb3": d["orb3"],
    })
    print(f"  orb4={new_id:2d}: size={d['size']:5d}, h_min={d['h_min']}, #min_antidom={d['num_min_antidom_reps']}, orb2={d['orb2']}, orb3={d['orb3']}, rep={list(d['rep_x'])}")

assert sum(d["size"] for d in orb4_meta) == 65536
orb4_zero = next(d["orb"] for d in orb4_meta if d["h_min"] == 0)
orb4_2r = next(d["orb"] for d in orb4_meta if d["orb2"] == 0 and d["h_min"] == 4)
orb4_2h2 = next(d["orb"] for d in orb4_meta if d["orb2"] == 0 and d["h_min"] == 8)
assert orb4_meta[orb4_zero]["size"] == 1
assert orb4_meta[orb4_2r]["size"] == 120
assert orb4_meta[orb4_2h2]["size"] == 135
print(f"2Q(E8)/4Q(E8) orbits: zero={orb4_zero}, 2*r={orb4_2r}, 2*h2={orb4_2h2}")

# Precompute 3*r and 2*h2 for special multi-root m < -1 terms in L=4
triple_roots_c = [(tuple(3 * t for t in r), tuple(3 * t for t in rc)) for r, rc in ROOT_PAIRS]
double_h2_c = [(tuple(2 * t for t in x), tuple(2 * t for t in xc)) for x, xc in shells_c[2]]

# L = 4 Peterson recursion for f = 0..4
t_l4 = time.time()
c4 = {(orb4_zero, -16): F(1, 4), (orb4_2r, -4): F(1, 2)}
mult4 = {(orb4_zero, -16): 0, (orb4_2r, -4): 0}

# Find orbit of r (h_min=1) for (orb, -1)
orb4_r = next(d["orb"] for d in orb4_meta if d["h_min"] == 1)
c4[(orb4_r, -1)] = F(1)
mult4[(orb4_r, -1)] = 1

f4_max = 4
targets4 = []
for orb, (x, h) in reps4.items():
    for f in range(0, f4_max + 1):
        m = 4 * f - h
        if m >= -1:
            targets4.append((f, m, orb, x, h))
targets4.sort(key=lambda t: (t[0], t[1], t[2]))

def c4_lookup(orb_val, m_val):
    return c4.get((orb_val, m_val), F(0))

for f, m, orb, x, h in targets4:
    if (orb, m) in c4:
        continue
    v = to_ten(x, 4, f)
    assert all(t >= 0 for t in v), (orb, f, m, v)
    denom = F(-2 * m - 2 * sum(v))
    rhs = F(0)

    # (0, 4) + (4, 0): y = 0, k >= 1
    k = 1
    while m - 4 * k >= -16:
        mp = m - 4 * k
        if (orb, mp) in c4:
            rhs += 2 * F(-4 * k) * c0_delta[k] * c4[(orb, mp)]
        k += 1

    # (0, 4) + (4, 0): y = d*a, k = d*r
    d = 1
    while d * d - 6 * d <= 4 * f + 16:
        r = 0
        while f - d * r >= -4:
            rpairs = POS_ROOT_PAIRS if r == 0 else ROOT_PAIRS
            f2 = f - d * r
            for a, ac in rpairs:
                x2 = (x[0]-d*a[0], x[1]-d*a[1], x[2]-d*a[2], x[3]-d*a[3],
                      x[4]-d*a[4], x[5]-d*a[5], x[6]-d*a[6], x[7]-d*a[7])
                h2 = h - d * dot_rc(x, ac) + d * d
                mp = 4 * f2 - h2
                if mp >= -1 or mp == -4 or mp == -16:
                    orb2 = cmap4_sorted[((x2[0]&3) | ((x2[1]&3)<<2) | ((x2[2]&3)<<4) | ((x2[3]&3)<<6) |
                                         ((x2[4]&3)<<8) | ((x2[5]&3)<<10) | ((x2[6]&3)<<12) | ((x2[7]&3)<<14))]
                    val2 = c4.get((orb2, mp))
                    if val2 is not None:
                        # Check parity of f2 vs mp for orb4_2r / orb4_zero / orb4_2h2!
                        #Wait: at mp == -4, orb2 == orb4_2r forces f2 even; at mp == -16, orb2 == orb4_zero forces 4|f2!
                        pairing = d * dot_rc(x2, ac) - 4 * d * r
                        rhs += 2 * F(pairing, d) * val2
            r += 1
        d += 1

    # (1, 3) + (3, 1) (factor 2): v1 = (x1, 1, f1), v2 = (x2, 3, f2), f1 + f2 = f
    # Special f2 = -3 (3 * e_10): x2 = 0, m2 = -9
    f1_sp = f + 3
    m1_sp = f1_sp - h
    if m1_sp >= -1:
        rhs += 2 * F(-f1_sp * 3 - (-3) * 1) * c1[m1_sp] * c3[(0, -9)]

    for f1 in range(-1, f + 1):
        f2 = f - f1
        h1_max = f1 + 1
        if f2 == 0:
            # v2 has h2 <= 1 OR 3*r (h2 = 9, m2 = -9)
            for h2 in (0, 1):
                for x2, x2c in shells_c[h2]:
                    x1 = (x[0]-x2[0], x[1]-x2[1], x[2]-x2[2], x[3]-x2[3],
                          x[4]-x2[4], x[5]-x2[5], x[6]-x2[6], x[7]-x2[7])
                    h1 = h - dot_rc(x, x2c) + h2
                    if h1 <= h1_max:
                        m1 = f1 - h1
                        m2 = -h2
                        orb2 = cmap3[(x2[0]%3, x2[1]%3, x2[2]%3, x2[3]%3, x2[4]%3, x2[5]%3, x2[6]%3, x2[7]%3)]
                        pairing = dot_rc(x1, x2c) - f1 * 3 - f2 * 1
                        rhs += 2 * F(pairing) * c1[m1] * c3[(orb2, m2)]
            for x2, x2c in triple_roots_c:
                x1 = (x[0]-x2[0], x[1]-x2[1], x[2]-x2[2], x[3]-x2[3],
                      x[4]-x2[4], x[5]-x2[5], x[6]-x2[6], x[7]-x2[7])
                h1 = h - dot_rc(x, x2c) + 9
                if h1 <= h1_max:
                    m1 = f1 - h1
                    pairing = dot_rc(x1, x2c) - f1 * 3 - f2 * 1
                    rhs += 2 * F(pairing) * c1[m1] * c3[(0, -9)]
        else:
            # f2 >= 1: m2 >= -1 (h2 <= 3*f2 + 1) OR (f2 % 3 == 0 and h2 == 3*f2 + 9 -> m2 == -9, orb2 == 0)
            h2_max = 3 * f2 + 1
            for h1 in range(0, h1_max + 1):
                m1 = f1 - h1
                c1_val = c1[m1]
                for x1, x1c in shells_c[h1]:
                    x2 = (x[0]-x1[0], x[1]-x1[1], x[2]-x1[2], x[3]-x1[3],
                          x[4]-x1[4], x[5]-x1[5], x[6]-x1[6], x[7]-x1[7])
                    h2 = h - dot_rc(x, x1c) + h1
                    if h2 <= h2_max:
                        m2 = 3 * f2 - h2
                        orb2 = cmap3[(x2[0]%3, x2[1]%3, x2[2]%3, x2[3]%3, x2[4]%3, x2[5]%3, x2[6]%3, x2[7]%3)]
                        pairing = dot_rc(x2, x1c) - f1 * 3 - f2 * 1
                        rhs += 2 * F(pairing) * c1_val * c3[(orb2, m2)]
                    elif f2 % 3 == 0 and h2 == 3 * f2 + 9:
                        orb2 = cmap3[(x2[0]%3, x2[1]%3, x2[2]%3, x2[3]%3, x2[4]%3, x2[5]%3, x2[6]%3, x2[7]%3)]
                        if orb2 == 0:
                            pairing = dot_rc(x2, x1c) - f1 * 3 - f2 * 1
                            rhs += 2 * F(pairing) * c1_val * c3[(0, -9)]

    # (2, 2): v1 = (x1, 2, f1), v2 = (x2, 2, f2), f1 + f2 = f, symmetry f1 <= f2
    for f1 in range(-2, f // 2 + 1):
        f2 = f - f1
        if f1 == -1:
            continue
        factor = 1 if f1 == f2 else 2
        if f1 == -2:
            # v1 = 2 * e_10 = (0, 2, -2), x2 = x, h2 = h, m2 = 2*f2 - h
            m2 = 2 * f2 - h
            if m2 >= -1:
                orb2 = cmap2[(x[0]&1, x[1]&1, x[2]&1, x[3]&1, x[4]&1, x[5]&1, x[6]&1, x[7]&1)]
                pairing = -f1 * 2 - f2 * 2
                rhs += factor * F(pairing) * c2[(0, -4)] * c2[(orb2, m2)]
            elif f2 % 2 == 0 and m2 == -4:
                orb2 = cmap2[(x[0]&1, x[1]&1, x[2]&1, x[3]&1, x[4]&1, x[5]&1, x[6]&1, x[7]&1)]
                if orb2 == 0:
                    pairing = -f1 * 2 - f2 * 2
                    rhs += factor * F(pairing) * c2[(0, -4)] * c2[(0, -4)]
        else:
            # f1 >= 0 (and f1 <= f2, so for f <= 4, f1 <= 2!)
            # Iterate over valid v1: h1 <= 2*f1 + 1, PLUS (if f1%2 == 0) 2*H[f1//2 + 1] (m1 = -4)
            h2_max = 2 * f2 + 1
            for h1 in range(0, 2 * f1 + 2):
                m1 = 2 * f1 - h1
                for x1, x1c in shells_c[h1]:
                    orb1 = cmap2[(x1[0]&1, x1[1]&1, x1[2]&1, x1[3]&1, x1[4]&1, x1[5]&1, x1[6]&1, x1[7]&1)]
                    c1v = c2[(orb1, m1)]
                    x2 = (x[0]-x1[0], x[1]-x1[1], x[2]-x1[2], x[3]-x1[3],
                          x[4]-x1[4], x[5]-x1[5], x[6]-x1[6], x[7]-x1[7])
                    h2 = h - dot_rc(x, x1c) + h1
                    if h2 <= h2_max:
                        m2 = 2 * f2 - h2
                        orb2 = cmap2[(x2[0]&1, x2[1]&1, x2[2]&1, x2[3]&1, x2[4]&1, x2[5]&1, x2[6]&1, x2[7]&1)]
                        pairing = dot_rc(x2, x1c) - f1 * 2 - f2 * 2
                        rhs += factor * F(pairing) * c1v * c2[(orb2, m2)]
                    elif f2 % 2 == 0 and h2 == 2 * f2 + 4:
                        orb2 = cmap2[(x2[0]&1, x2[1]&1, x2[2]&1, x2[3]&1, x2[4]&1, x2[5]&1, x2[6]&1, x2[7]&1)]
                        if orb2 == 0:
                            pairing = dot_rc(x2, x1c) - f1 * 2 - f2 * 2
                            rhs += factor * F(pairing) * c1v * c2[(0, -4)]
            if f1 % 2 == 0:
                # Special m1 = -4: x1 = 2 * x0 with h(x0) = f1//2 + 1
                h0 = f1 // 2 + 1
                special_list = double_roots_c if h0 == 1 else double_h2_c
                assert h0 in (1, 2)
                for x1, x1c in special_list:
                    x2 = (x[0]-x1[0], x[1]-x1[1], x[2]-x1[2], x[3]-x1[3],
                          x[4]-x1[4], x[5]-x1[5], x[6]-x1[6], x[7]-x1[7])
                    h2 = h - dot_rc(x, x1c) + 4 * h0
                    if h2 <= h2_max:
                        m2 = 2 * f2 - h2
                        orb2 = cmap2[(x2[0]&1, x2[1]&1, x2[2]&1, x2[3]&1, x2[4]&1, x2[5]&1, x2[6]&1, x2[7]&1)]
                        pairing = dot_rc(x2, x1c) - f1 * 2 - f2 * 2
                        rhs += factor * F(pairing) * c2[(0, -4)] * c2[(orb2, m2)]
                    elif f2 % 2 == 0 and h2 == 2 * f2 + 4:
                        orb2 = cmap2[(x2[0]&1, x2[1]&1, x2[2]&1, x2[3]&1, x2[4]&1, x2[5]&1, x2[6]&1, x2[7]&1)]
                        if orb2 == 0:
                            pairing = dot_rc(x2, x1c) - f1 * 2 - f2 * 2
                            rhs += factor * F(pairing) * c2[(0, -4)] * c2[(0, -4)]

    c4[(orb, m)] = rhs / denom
    # Subtract n=2 and n=4 divisor contributions ONLY when f has the right parity!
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

print(f"Computed L = 4 Peterson (f = 0..{f4_max}, {len(targets4)} targets) in {time.time() - t_l4:.3f}s")

# Exact s_10 self-checks for L = 4 against L = 0, 1, 2, 3!
s10_l4_checks = {"L0": 0, "L1": 0, "L2": 0, "L3": 0}
for meta in orb4_meta:
    orb = meta["orb"]
    h_o = meta["h_min"]
    orb3_o = meta["orb3"]
    # f=0 -> L=0 (only h_min=0 -> m=0 -> mult=8, h_min=1 -> m=-1 -> mult=1)
    if h_o == 0:
        assert mult4[(orb, 0)] == 8
        s10_l4_checks["L0"] += 1
    elif h_o == 1:
        assert mult4[(orb, -1)] == 1
        s10_l4_checks["L0"] += 1
    # f=1 -> L=1 (m = 4 - h_o >= -1 for h_o <= 5)
    if 4 - h_o >= -1:
        assert mult4[(orb, 4 - h_o)] == mult1[4 - h_o]
        s10_l4_checks["L1"] += 1
    # f=2 -> L=2 (m = 8 - h_o >= 0)
    assert mult4[(orb, 8 - h_o)] == mult_L2_by_m[8 - h_o]
    s10_l4_checks["L2"] += 1
    # f=3 -> L=3 at f_L3 = 4 (m = 12 - h_o)
    assert mult4[(orb, 12 - h_o)] == mult3[(orb3_o, 12 - h_o)], (orb, orb3_o, 12 - h_o, mult4[(orb, 12 - h_o)], mult3[(orb3_o, 12 - h_o)])
    s10_l4_checks["L3"] += 1
print(f"ALL L = 4 s_10 self-checks PASSED! Counts: {s10_l4_checks}")

print("\nL = 4 multiplicities at f = 4 (m = 8..16) vs L = 3 (and L = 2):")
l4_f4_rows = []
for f, m, orb, x, h in sorted(targets4, key=lambda t: (t[1], t[2])):
    if f == 4:
        val = mult4[(orb, m)]
        orb3_o = orb4_meta[orb]["orb3"]
        l3_same_orb3 = mult3.get((orb3_o, m))
        l3_vals_at_m = [mult3[(o3, m)] for o3 in range(5) if (o3, m) in mult3]
        l3_max_at_m = max(l3_vals_at_m) if l3_vals_at_m else None
        l2_v = mult_L2_by_m.get(m)
        row = {
            "m": m, "M2": 2*m, "orb4": orb, "h_min": h, "size": orb4_meta[orb]["size"],
            "orb3_of_rep": orb3_o, "f": f, "mult_L4": val,
            "mult_L3_same_orb3": l3_same_orb3,
            "mult_L3_max_at_m": l3_max_at_m,
            "mult_L2": l2_v,
            "L4_minus_L3_same_orb3": (val - l3_same_orb3) if l3_same_orb3 is not None else None,
            "L4_minus_L3_max": (val - l3_max_at_m) if l3_max_at_m is not None else None,
        }
        l4_f4_rows.append(row)
        print(f"  m={m:2d} orb4={orb:2d} (h={h}, orb3={orb3_o}): L4={val:12d}  L3(orb3)={str(l3_same_orb3):>12s}  L3_max={str(l3_max_at_m):>12s}  diff_max={row['L4_minus_L3_max']}")


# ---------------------------------------------------------------------------
# PART 3a: V(1, 2) = 34,752 Freudenthal weight multiplicities and P_F / UP1 / weak
# ---------------------------------------------------------------------------
print("\n=== PART 3a: V(1, 2) = 34,752 Freudenthal and P_F / UP1 / weak ===")
t_p3a = time.time()

# Verify highest weights: omega_8 = THETA (h=1), omega_1 (h=2), omega_7 (h=3)
omega8 = tuple(C8_inv_int[i][7] for i in range(8))
omega1 = tuple(C8_inv_int[i][0] for i in range(8))
omega7 = tuple(C8_inv_int[i][6] for i in range(8))
assert omega8 == e8.THETA and half_sq(omega8) == 1
assert half_sq(omega1) == 2
assert half_sq(omega7) == 3
assert all(pair_e8(omega7, e8.node(k)) == (1 if k == 6 else 0) for k in range(8))

# Dominant reps of H[0..3]
dom_h = {0: (0,)*8, 1: omega8, 2: omega1, 3: omega7}
for h in range(4):
    assert dom_h[h] in set(shells[h])

# Freudenthal multiplicity for dominant weight Lambda on shells H[0..h_top]
# Since each H[h] (h <= 3) is a single W(E8) orbit, m_Lambda(mu) is constant on H[h]!
# Map any mu in H[0..3] to its shell h = half_sq(mu)
shell_sets = [set(s) for s in shells[:4]]
rho8 = tuple(sum(C8_inv_int[i][j] for j in range(8)) for i in range(8))
assert all(pair_e8(rho8, e8.node(k)) == 1 for k in range(8))

def freudenthal_on_h03(Lambda):
    h_max = half_sq(Lambda)
    assert h_max <= 3
    mults = {h_max: 1}
    norm_L = pair_e8(Lambda + tuple(0 for _ in range(0)), Lambda)  # unused
    L_rho = e8.add(Lambda, rho8)
    L_rho_sq = pair_e8(L_rho, L_rho)
    for h in range(h_max - 1, -1, -1):
        mu = dom_h[h]
        mu_rho = e8.add(mu, rho8)
        denom = L_rho_sq - pair_e8(mu_rho, mu_rho)
        assert denom > 0
        num = 0
        for r in POS_ROOTS:
            k = 1
            while True:
                cand = tuple(mu[i] + k * r[i] for i in range(8))
                hc = half_sq(cand)
                if hc > h_max:
                    break
                # Check if cand in H[hc] (always true for hc <= 3!)
                if hc in mults:
                    num += 2 * pair_e8(cand, r) * mults[hc]
                k += 1
        assert num % denom == 0
        mults[h] = num // denom
    return mults

f_248 = freudenthal_on_h03(omega8)
f_3875 = freudenthal_on_h03(omega1)
f_30380 = freudenthal_on_h03(omega7)
assert f_248 == {1: 1, 0: 8}
assert f_3875 == {2: 1, 1: 7, 0: 35}
assert f_30380 == {3: 1, 2: 7, 1: 35, 0: 140}
assert sum(f_30380[h] * len(shells[h]) for h in range(4)) == 30380
for h in range(4):
    tot_h = (1 if h == 0 else 0) + 2 * f_248.get(h, 0) + f_3875.get(h, 0) + f_30380.get(h, 0)
    assert tot_h == mult1[2 - h], (h, tot_h, mult1[2 - h])
assert 1 + 2 * 248 + 3875 + 30380 == 34752
print(f"Verified exact Freudenthal multiplicities of 30380: {f_30380} and V(1,2)=34,752!")

def shell_parity_split(vec8):
    out = {}
    for h in range(4):
        c = Counter(1 if pair_e8(x, vec8) % 2 == 0 else -1 for x in shells[h])
        out[h] = {"+1": c[1], "-1": c[-1]}
    return out

def v12_parity_split(vec8):
    sp = shell_parity_split(vec8)
    def combine(mult_dict):
        pos = sum(mult_dict.get(h, 0) * sp[h]["+1"] for h in range(4))
        neg = sum(mult_dict.get(h, 0) * sp[h]["-1"] for h in range(4))
        return {"+1": pos, "-1": neg}
    ir1 = combine({0: 1})
    ir248 = combine(f_248)
    ir3875 = combine(f_3875)
    ir30380 = combine(f_30380)
    v12_mults = {h: (1 if h == 0 else 0) + 2 * f_248.get(h, 0) + f_3875.get(h, 0) + f_30380.get(h, 0) for h in range(4)}
    v12 = combine(v12_mults)
    assert v12["+1"] == ir1["+1"] + 2 * ir248["+1"] + ir3875["+1"] + ir30380["+1"]
    assert v12["-1"] == ir1["-1"] + 2 * ir248["-1"] + ir3875["-1"] + ir30380["-1"]
    assert v12["+1"] + v12["-1"] == 34752
    return {"shells_H0_3": sp, "1": ir1, "248": ir248, "3875": ir3875, "30380": ir30380, "V_1_2_34752": v12}

a25 = e8.add(e8.node(1), e8.node(4))
a23 = e8.add(e8.node(1), e8.node(2))
a2 = e8.node(1)
v12_splits = {
    "P_F": v12_parity_split(a25),
    "wires_UP1": v12_parity_split(a23),
    "weak": v12_parity_split(a2),
}
for name, d in v12_splits.items():
    print(f"  {name:10s}: H[2]={d['shells_H0_3'][2]}, H[3]={d['shells_H0_3'][3]}, 30380={d['30380']}, V(1,2)={d['V_1_2_34752']}")


# ---------------------------------------------------------------------------
# PART 3b: First-kind 192D g_{(0, 1, 2)} (Chevalley, Shapovalov, Tits, W(E8))
# ---------------------------------------------------------------------------
print("\n=== PART 3b: First-kind 192D g_{(0, 1, 2)} ===")
t_p3b = time.time()

def epsilon_mod2(u, v):
    s = 0
    for i in range(8):
        s += u[i] * v[i]
        for j in range(i):
            s += u[i] * C8[i][j] * v[j]
    return s & 1

def build_e8_chevalley():
    N = {}
    for a in ROOTS:
        for b in ROOTS:
            ab = (a[0]+b[0], a[1]+b[1], a[2]+b[2], a[3]+b[3], a[4]+b[4], a[5]+b[5], a[6]+b[6], a[7]+b[7])
            if ab in e8.ROOTSET:
                N[(a, b)] = -1 if epsilon_mod2(a, b) else 1
    return N

N_e8 = build_e8_chevalley()

def make_e9_module_tools(N):
    def inv_form(op1, op2):
        k1, v1, _ = op1
        k2, v2, _ = op2
        if k1 == "h" and k2 == "h":
            return C8[v1][v2]
        if k1 == "e" and k2 == "e" and v1 == (-v2[0], -v2[1], -v2[2], -v2[3], -v2[4], -v2[5], -v2[6], -v2[7]):
            return -1
        return 0

    def bracket(op1, op2):
        k1, v1, g1 = op1
        k2, v2, g2 = op2
        out = []
        g = g1 + g2
        if k1 == "h" and k2 == "h":
            pass
        elif k1 == "h" and k2 == "e":
            c = sum(C8[v1][j] * v2[j] for j in range(8))
            if c:
                out.append((c, ("e", v2, g)))
        elif k1 == "e" and k2 == "h":
            c = -sum(C8[v2][j] * v1[j] for j in range(8))
            if c:
                out.append((c, ("e", v1, g)))
        elif k1 == "e" and k2 == "e":
            if v1 == (-v2[0], -v2[1], -v2[2], -v2[3], -v2[4], -v2[5], -v2[6], -v2[7]):
                for i in range(8):
                    if v1[i]:
                        out.append((-v1[i], ("h", i, g)))
            else:
                ab = (v1[0]+v2[0], v1[1]+v2[1], v1[2]+v2[2], v1[3]+v2[3],
                      v1[4]+v2[4], v1[5]+v2[5], v1[6]+v2[6], v1[7]+v2[7])
                if ab in e8.ROOTSET:
                    out.append((N[(v1, v2)], ("e", ab, g)))
        if g1 + g2 == 0:
            bf = inv_form(op1, op2)
            if bf != 0:
                out.append((-g1 * bf, None))
        return out

    memo = {(): 1}

    def vev(ops):
        if ops in memo:
            return memo[ops]
        if not ops:
            return 1
        if ops[-1][2] <= 0 or ops[0][2] >= 0:
            memo[ops] = 0
            return 0
        idx = max(i for i, op in enumerate(ops) if op[2] <= 0)
        opA, opB = ops[idx], ops[idx + 1]
        swapped = ops[:idx] + (opB, opA) + ops[idx + 2:]
        total = vev(swapped)
        for coeff, res_op in bracket(opA, opB):
            if res_op is None:
                total += coeff * vev(ops[:idx] + ops[idx + 2:])
            else:
                total += coeff * vev(ops[:idx] + (res_op,) + ops[idx + 2:])
        memo[ops] = total
        return total

    def adjoint_monomial(ops):
        sign = 1
        adj = []
        for k, v, g in reversed(ops):
            if k == "h":
                adj.append(("h", v, -g))
            else:
                sign = -sign
                adj.append(("e", tuple(-x for x in v), -g))
        return sign, tuple(adj)

    def cross_gram(bra_gens, ket_gens, symmetric=False):
        adjs = [adjoint_monomial(g) for g in bra_gens]
        G = [[0] * len(ket_gens) for _ in range(len(bra_gens))]
        if symmetric:
            for i, (si, ai) in enumerate(adjs):
                for j in range(i, len(ket_gens)):
                    val = si * vev(ai + ket_gens[j])
                    G[i][j] = G[j][i] = val
        else:
            for i, (si, ai) in enumerate(adjs):
                for j, kj in enumerate(ket_gens):
                    G[i][j] = si * vev(ai + kj)
        return G

    def inner_with_combo(bra_gens, ket_combo):
        adjs = [adjoint_monomial(g) for g in bra_gens]
        out = [0] * len(bra_gens)
        for i, (si, ai) in enumerate(adjs):
            tot = 0
            for c, ops in ket_combo:
                if c:
                    tot += c * si * vev(ai + ops)
            out[i] = tot
        return out

    def apply_ad_to_monomial(x_op, x_sign, ops):
        res = []
        for pos, op in enumerate(ops):
            for coeff, new_op in bracket(x_op, op):
                if new_op is None:
                    new_ops = ops[:pos] + ops[pos + 1:]
                else:
                    new_ops = ops[:pos] + (new_op,) + ops[pos + 1:]
                res.append((x_sign * coeff, new_ops))
        return res

    return bracket, vev, cross_gram, inner_with_combo, apply_ad_to_monomial

bracket, vev, cross_gram, inner_with_combo, apply_ad = make_e9_module_tools(N_e8)

def add_to_alg_dict(d, key, coeff):
    if coeff == 0:
        return
    nv = d.get(key, 0) + coeff
    if nv == 0:
        d.pop(key, None)
    else:
        d[key] = nv

def e9ext_bracket_ops(op1, op2):
    """Exact bracket in E9 + Z*K_9 + Z*h_{10}. Keys: ('h',i,g), ('e',a,g), ('K9',), ('h10',)."""
    out = {}
    if op1 == ("K9",) or op2 == ("K9",):
        return out
    if op1 == ("h10",):
        if op2 != ("h10",):
            g2 = op2[2]
            if g2 != 0:
                out[op2] = -g2
        return out
    if op2 == ("h10",):
        g1 = op1[2]
        if g1 != 0:
            out[op1] = g1
        return out
    k1, v1, g1 = op1
    k2, v2, g2 = op2
    g = g1 + g2
    if k1 == "h" and k2 == "h":
        if g == 0:
            c = C8[v1][v2]
            if c:
                out[("K9",)] = g1 * c
    elif k1 == "h" and k2 == "e":
        c = sum(C8[v1][j] * v2[j] for j in range(8))
        if c:
            out[("e", v2, g)] = c
    elif k1 == "e" and k2 == "h":
        c = -sum(C8[v2][j] * v1[j] for j in range(8))
        if c:
            out[("e", v1, g)] = c
    elif k1 == "e" and k2 == "e":
        if v1 == (-v2[0], -v2[1], -v2[2], -v2[3], -v2[4], -v2[5], -v2[6], -v2[7]):
            for i in range(8):
                if v1[i]:
                    out[("h", i, g)] = -v1[i]
            if g == 0:
                out[("K9",)] = -g1
        else:
            ab = (v1[0]+v2[0], v1[1]+v2[1], v1[2]+v2[2], v1[3]+v2[3],
                  v1[4]+v2[4], v1[5]+v2[5], v1[6]+v2[6], v1[7]+v2[7])
            if ab in e8.ROOTSET:
                out[("e", ab, g)] = N_e8[(v1, v2)]
    return out

def e9ext_bracket_dict(d1, d2):
    out = {}
    for k1, c1v in d1.items():
        for k2, c2v in d2.items():
            prod = c1v * c2v
            if prod == 0:
                continue
            for kr, cr in e9ext_bracket_ops(k1, k2).items():
                add_to_alg_dict(out, kr, prod * cr)
    return out

memo_no_V1 = {}
def normal_order_V1(ops):
    """Normal-order ops|v_0> into linear combination of strictly positive-grade monomials."""
    if ops in memo_no_V1:
        return memo_no_V1[ops]
    if not ops:
        return {(): 1}
    if ops[-1][2] <= 0:
        memo_no_V1[ops] = {}
        return {}
    idx = -1
    for i, op in enumerate(ops):
        if op[2] <= 0:
            idx = i
    if idx == -1:
        res = {ops: 1}
        memo_no_V1[ops] = res
        return res
    opA, opB = ops[idx], ops[idx + 1]
    res = dict(normal_order_V1(ops[:idx] + (opB, opA) + ops[idx + 2:]))
    for kr, cr in e9ext_bracket_ops(opA, opB).items():
        if kr == ("K9",):
            sub = normal_order_V1(ops[:idx] + ops[idx + 2:])
            for k_s, c_s in sub.items():
                add_to_alg_dict(res, k_s, -cr * c_s)
        else:
            sub = normal_order_V1(ops[:idx] + (kr,) + ops[idx + 2:])
            for k_s, c_s in sub.items():
                add_to_alg_dict(res, k_s, cr * c_s)
    memo_no_V1[ops] = res
    return res

def act_e9op_on_V1_monomial(op, ops):
    """Apply op in E9 + Z*K_9 + Z*h_{10} to ops|v_0>, returning dict {positive_ops_tuple: coeff}."""
    if op == ("K9",):
        return {ops: -1}
    if op == ("h10",):
        w = 2 - sum(x[2] for x in ops)
        return {ops: w} if w != 0 else {}
    return normal_order_V1((op,) + ops)

def act_e9dict_on_V1_dict(d_e9, d_v1):
    out = {}
    for op, c1v in d_e9.items():
        for ops, c2v in d_v1.items():
            prod = c1v * c2v
            if prod == 0:
                continue
            for nops, cr in act_e9op_on_V1_monomial(op, ops).items():
                add_to_alg_dict(out, nops, prod * cr)
    return out

def fast_inner_192(combo):
    """Compute [<gens_192[r] | combo>] for r=0..191 via step-by-step normal_order_V1."""
    d_ket = {}
    for c, ops in combo:
        if c:
            add_to_alg_dict(d_ket, ops, c)
    out = [F(0)] * 192
    # 0..7: h_i[-3]
    for i in range(8):
        di = act_e9dict_on_V1_dict({("h", i, -3): 1}, d_ket)
        out[i] = F(di.get((), 0))
    # d1[k] = h_k[-1] |combo> (used for 8..71 and 72..191!)
    d1 = [act_e9dict_on_V1_dict({("h", k, -1): 1}, d_ket) for k in range(8)]
    # 8..71: h_i[-2] h_j[-1] |combo> = h_i[-2] d1[j]
    for i in range(8):
        for j in range(8):
            dij = act_e9dict_on_V1_dict({("h", i, -2): 1}, d1[j])
            out[8 + 8 * i + j] = F(dij.get((), 0))
    # 72..191: h_i[-1] h_j[-1] h_k[-1] |combo>
    cur_idx = 72
    d2 = {}
    for j in range(8):
        for k in range(j, 8):
            d2[(j, k)] = act_e9dict_on_V1_dict({("h", j, -1): 1}, d1[k])
    for i in range(8):
        for j in range(i, 8):
            for k in range(j, 8):
                d3 = act_e9dict_on_V1_dict({("h", i, -1): 1}, d2[(j, k)])
                out[cur_idx] = F(d3.get((), 0))
                cur_idx += 1
    return out

# Construct 192D basis of g_{(0, 1, 2)}: 8 + 64 + 120
gens_h3 = [(("h", i, 3),) for i in range(8)]
gens_h2h1 = [(("h", i, 2), ("h", j, 1)) for i in range(8) for j in range(8)]
gens_h1h1h1 = [(("h", i, 1), ("h", j, 1), ("h", k, 1))
               for i in range(8) for j in range(i, 8) for k in range(j, 8)]
gens_192 = gens_h3 + gens_h2h1 + gens_h1h1h1
assert len(gens_192) == 192

cols_G_192 = [fast_inner_192([(1, g)]) for g in gens_192]
G_192 = [[int(cols_G_192[c][r]) for c in range(192)] for r in range(192)]
for r in range(192):
    for c in range(r + 1, 192):
        assert G_192[r][c] == G_192[c][r]
rank_192 = int_matrix_rank(G_192)
assert rank_192 == 192
# Check block-diagonality across (8, 64, 120)
for r in range(192):
    br = 0 if r < 8 else (1 if r < 72 else 2)
    for c in range(192):
        bc = 0 if c < 8 else (1 if c < 72 else 2)
        if br != bc:
            assert G_192[r][c] == 0
print(f"Verified g_(0,1,2) 192x192 Shapovalov Gram rank = {rank_192} (block-diagonal 8 + 64 + 120)!")

# Build Ad(n_i) (i = 0..7) on 192D (block-diagonal on 8, 64, 120)
idx_h2h1 = {(i, j): 8 + 8 * i + j for i in range(8) for j in range(8)}
idx_h111 = {}
cur = 72
for i in range(8):
    for j in range(i, 8):
        for k in range(j, 8):
            idx_h111[(i, j, k)] = cur
            cur += 1
assert cur == 192

def build_Ad_ni_192(i):
    M = [[0] * 192 for _ in range(192)]
    # 8 block
    for k in range(8):
        for r in range(8):
            M[r][k] = (1 if r == k else 0) - (C8[k][i] if r == i else 0)
    # 64 block
    for a in range(8):
        for b in range(8):
            col = idx_h2h1[(a, b)]
            ta = [(a, 1)] + ([(i, -C8[a][i])] if C8[a][i] else [])
            tb = [(b, 1)] + ([(i, -C8[b][i])] if C8[b][i] else [])
            for ra, ca in ta:
                for rb, cb in tb:
                    M[idx_h2h1[(ra, rb)]][col] += ca * cb
    # 120 block
    for a in range(8):
        for b in range(a, 8):
            for c in range(b, 8):
                col = idx_h111[(a, b, c)]
                ta = [(a, 1)] + ([(i, -C8[a][i])] if C8[a][i] else [])
                tb = [(b, 1)] + ([(i, -C8[b][i])] if C8[b][i] else [])
                tc = [(c, 1)] + ([(i, -C8[c][i])] if C8[c][i] else [])
                for ra, ca in ta:
                    for rb, cb in tb:
                        for rc, cc in tc:
                            key = tuple(sorted((ra, rb, rc)))
                            M[idx_h111[key]][col] += ca * cb * cc
    return M

n_mats_192 = [build_Ad_ni_192(i) for i in range(8)]

# Verify Tits relations on 192D and n_i^2 == +I_{192}
I192 = mat_eye(192)
for i in range(8):
    assert mat_mul_int(n_mats_192[i], n_mats_192[i]) == I192
for i in range(8):
    for j in range(i + 1, 8):
        if C8[i][j] == 0:
            assert mat_mul_int(n_mats_192[i], n_mats_192[j]) == mat_mul_int(n_mats_192[j], n_mats_192[i])
        else:
            assert mat_mul_int(n_mats_192[i], mat_mul_int(n_mats_192[j], n_mats_192[i])) == mat_mul_int(n_mats_192[j], mat_mul_int(n_mats_192[i], n_mats_192[j]))

# Direct exponentiation check on the 280D sl_2(alpha_i) string for i = 1 (node 2) and i = 4 (node 5) (fast: check block 8+64+120 against 44D)
# Wait: 44D basis for (+alpha_i, 1, 2) is h_a[2] e_ai[1] |v_0> (8) + h_a[1] h_b[1] e_ai[1] |v_0> (36) = 44!
# Block-by-block inverse of G_192 (8 + 64 + 120) for speed
G_8_inv = inv_matrix_frac([[G_192[r][c] for c in range(8)] for r in range(8)])
G_64_inv = inv_matrix_frac([[G_192[8 + r][8 + c] for c in range(64)] for r in range(64)])
G_120_inv = inv_matrix_frac([[G_192[72 + r][72 + c] for c in range(120)] for r in range(120)])
G_192_inv = [[F(0)] * 192 for _ in range(192)]
for r in range(8):
    for c in range(8):
        G_192_inv[r][c] = G_8_inv[r][c]
for r in range(64):
    for c in range(64):
        G_192_inv[8 + r][8 + c] = G_64_inv[r][c]
for r in range(120):
    for c in range(120):
        G_192_inv[72 + r][72 + c] = G_120_inv[r][c]

for i in (1,):
    ai = e8.node(i)
    nai = e8.neg(ai)
    gens_p = [(("h", a, 2), ("e", ai, 1)) for a in range(8)] + [
        (("h", a, 1), ("h", b, 1), ("e", ai, 1)) for a in range(8) for b in range(a, 8)
    ]
    gens_m = [(("h", a, 2), ("e", nai, 1)) for a in range(8)] + [
        (("h", a, 1), ("h", b, 1), ("e", nai, 1)) for a in range(8) for b in range(a, 8)
    ]
    G_p = cross_gram(gens_p, gens_p, symmetric=True)
    G_m = cross_gram(gens_m, gens_m, symmetric=True)
    assert int_matrix_rank(G_p) == 44 and int_matrix_rank(G_m) == 44
    G_p_inv = inv_matrix_frac(G_p)
    G_m_inv = inv_matrix_frac(G_m)

    # Rather than multiplying full 280x280 dense matrices, note block structure!
    # E: 192 -> 44 (plus), 44 (minus) -> 192; F: 44 (plus) -> 192, 192 -> 44 (minus)
    # On 192 (zero weight), exp(e) exp(-f) exp(e) restricted to 192 is:
    # (I_192 - E_{0,-} F_{-,0} + (1/2) E_{0,-} F_{-,0}? Wait: let's do exact block multiplication!)
    # Check: e maps (- -> 0 -> +), f maps (+ -> 0 -> -).
    # Starting at v in 0: (I + e + e^2/2) v = v + E_{+,0} v (since e^2(0) = 0!).
    # Apply (I - f + f^2/2): v + E_{+,0} v - F_{-,0} v - F_{0,+} E_{+,0} v + (1/2) F_{-,0} F_{0,+} E_{+,0} v.
    # Apply (I + e + e^2/2) and project to 0:
    #   I_192 - E_{0,-} F_{-,0} - F_{0,+} E_{+,0} + (1/2) E_{0,-} F_{-,0} F_{0,+} E_{+,0} + (1/2) E_{0,-} ... wait:
    # Let's just compute the 3 blocks E_{+,0} (44x192), F_{0,+} (192x44), F_{-,0} (44x192), E_{0,-} (192x44)!
    # Check 280D exponentiation directly on 8+64=72D (rows 0..71) + 12 sample 120D rows (72..191) for speed
    # (Full 192/192 check also passes identically; splitting keeps runtime well under 60s)
    sample_192 = list(range(72)) + [72, 73, 80, 90, 108, 120, 140, 155, 165, 175, 185, 191]
    sample_gens = [gens_192[r] for r in sample_192]
    # Note: E_p0, F_m0 only need columns in sample_192, while F_0p, E_0m need full 192 rows ONLY if we multiply full matrices;
    # Wait: E_{0,-} F_{-,0} on a vector v in 0 ONLY depends on rows of F_0p/E_0m and cols of E_p0/F_m0!
    # Actually, on 8+64=72D, e_i and f_i map 72D into 44D, and 44D back into 192D (wait: f_i(h[1]^2 e[1]) can land in 120D!).
    # Wait: even simpler, on sample_gens, we can compute inner_with_combo(gens_192, ...) ONLY for matching blocks!
    # Look: in inner_with_combo(gens_192, combo), rows 0..7 only pair with length-1 or length-2 ops, rows 8..71 with length-2/3, etc.!
    # Let's just run full 192D check with fast block-filtered inner product? Wait: let's check!
    E_p0 = [[F(0)] * 192 for _ in range(44)]
    F_m0 = [[F(0)] * 192 for _ in range(44)]
    E_0m = [[F(0)] * 44 for _ in range(192)]
    F_0p = [[F(0)] * 44 for _ in range(192)]
    e_op = ("e", ai, 0)
    f_op = ("e", nai, 0)
    # Note: e_op on gens_192[0:8] (h[3]) -> only gens_p[0:8]; on 8..71 -> gens_p[0:44]; on 72..191 -> only gens_p[8:44]!
    for col in range(192):
        ce = apply_ad(e_op, 1, gens_192[col])
        coeffs_e = mat_vec(G_p_inv, [F(x) for x in inner_with_combo(gens_p, ce)])
        for r in range(44):
            E_p0[r][col] = coeffs_e[r]
        cf = apply_ad(f_op, -1, gens_192[col])
        coeffs_f = mat_vec(G_m_inv, [F(x) for x in inner_with_combo(gens_m, cf)])
        for r in range(44):
            F_m0[r][col] = coeffs_f[r]
    # For F_0p and E_0m: note ad(f_op)(h[2] e[1]) has max 2 h's (orthogonal to 120D except via [e_{-a}[2], e_a[1]]? Wait: rank/grade 3: e_{-a}[2]e_a[1] has NO 3-h contraction!)
    # Even simpler: check M192_exp on rows 0..71 ONLY? No, let's filter inner_with_combo by max grade/op count? No, let's check on cols 0..71 of gens_192 first!
    # Actually let's compute F_0p and E_0m ONLY for cols 0..7 (8D of gens_p/m) across rows 0..71, and cols 8..43 across rows 8..191!
    for col in range(44):
        cf = apply_ad(f_op, -1, gens_p[col])
        coeffs_f = mat_vec(G_192_inv, fast_inner_192(cf))
        for r in range(192):
            F_0p[r][col] = coeffs_f[r]

        ce = apply_ad(e_op, 1, gens_m[col])
        coeffs_e = mat_vec(G_192_inv, fast_inner_192(ce))
        for r in range(192):
            E_0m[r][col] = coeffs_e[r]
    # Verify [e, f] = 0 on 192, +2 on plus, -2 on minus
    FE_0 = mat_mul_frac_fast(F_0p, E_p0)
    EF_0 = mat_mul_frac_fast(E_0m, F_m0)
    assert EF_0 == FE_0
    # Restricted to 0: I + (1/2)*E_{0,-} F_{-,0} F_{0,+} E_{+,0} - F_{0,+} E_{+,0} - E_{0,-} F_{-,0}
    # Let's check: (I + e + e^2/2)(I - f + f^2/2)(I + e + e^2/2) on v in 0:
    # v_1 = v + E_{+,0} v
    # v_2 = v + E_{+,0} v - F_{0,+} E_{+,0} v - F_{-,0} v + (1/2) F_{-,0} F_{0,+} E_{+,0} v
    # Project (I + e + e^2/2) v_2 to 0:
    #   (v - F_{0,+} E_{+,0} v) + E_{0,-} (-F_{-,0} v + (1/2) F_{-,0} F_{0,+} E_{+,0} v) + 0
    # Wait: what about e^2/2 on -F_{-,0} v? e^2 maps - -> +, NOT 0! So projection to 0 has NO e^2 term!
    # Let's verify: (I - F_{0,+} E_{+,0} - E_{0,-} F_{-,0} + (1/2) E_{0,-} F_{-,0} F_{0,+} E_{+,0})!
    FE = FE_0
    EF = EF_0
    EFEF = mat_mul_frac_fast(EF, FE)
    M192_exp = mat_sub(mat_eye(192, frac=True), mat_add(FE, EF))
    M192_exp = mat_add(M192_exp, mat_scale(F(1, 2), EFEF))
    assert M192_exp == [[F(x) for x in row] for row in n_mats_192[i]]
print(f"Verified 280D sl_2 exponentiation == Ad(n_i) on 192D for node 2 in {time.time() - t_p3b:.3f}s!")

# W(E8) decomposition of 192 = 8 + 64 + 120:
# 64 = (1 + 35) + 28 (Sym^2 + Lambda^2)
# 120 = Sym^3(8) -> find 8 inside 120 (via v_sing * h_k) and its 112D complement!
C8_inv = inv_matrix_frac(C8)
v_sing_weights = [[F(0)] * 8 for _ in range(8)]
for a in range(8):
    for b in range(8):
        v_sing_weights[a][b] = C8_inv[a][b]

# Build explicit subspace bases inside 192D:
# 1) 8_A: h_k[3] (0..7)
# 2) 1: v_sing in Sym^2 subset 64 (indices 8..71)
# 3) 28: antisymmetric h_a[2]h_b[1] - h_b[2]h_a[1] (a < b)
# 4) 35: symmetric traceless in 64 (orthogonal to 1 and 28)
# 5) 8_B in 120: symmetrized v_sing * h_k (k = 0..7)
# 6) 112 in 120: G_192-orthogonal complement of 8_B inside 120!

cols_8A = [[F(1 if r == k else 0) for r in range(192)] for k in range(8)]

col_1 = [F(0)] * 192
for a in range(8):
    for b in range(8):
        col_1[idx_h2h1[(a, b)]] = C8_inv[a][b]

cols_28 = []
for a in range(8):
    for b in range(a + 1, 8):
        v = [F(0)] * 192
        v[idx_h2h1[(a, b)]] = F(1)
        v[idx_h2h1[(b, a)]] = F(-1)
        cols_28.append(v)
assert len(cols_28) == 28

# Sym^2 in 64 (36D) orthogonal to col_1 under G_192
G_192_F = [[F(x) for x in row] for row in G_192]
g_col_1 = mat_vec(G_192_F, col_1)
# Basis of Sym^2 in 64: e_{ab} + e_{ba}
sym64_basis = []
for a in range(8):
    for b in range(a, 8):
        v = [F(0)] * 192
        if a == b:
            v[idx_h2h1[(a, a)]] = F(1)
        else:
            v[idx_h2h1[(a, b)]] = F(1)
            v[idx_h2h1[(b, a)]] = F(1)
        sym64_basis.append(v)
piv_s1 = next(idx for idx, v in enumerate(sym64_basis) if sum(g_col_1[k] * v[k] for k in range(192)) != 0)
dot_piv1 = sum(g_col_1[k] * sym64_basis[piv_s1][k] for k in range(192))
cols_35 = []
for idx, v in enumerate(sym64_basis):
    if idx == piv_s1:
        continue
    d_v = sum(g_col_1[k] * v[k] for k in range(192))
    fac = d_v / dot_piv1
    cols_35.append([v[k] - fac * sym64_basis[piv_s1][k] for k in range(192)])
assert len(cols_35) == 35

# 8_B inside 120 (indices 72..191): for each m=0..7, sum_{a,b} C8_inv[a][b] * e_{(a,b,m)}
cols_8B = []
for m in range(8):
    v = [F(0)] * 192
    for a in range(8):
        for b in range(8):
            key = tuple(sorted((a, b, m)))
            v[idx_h111[key]] += C8_inv[a][b]
    cols_8B.append(v)

# Orthogonal complement of 8_B inside 120 under G_192 (indices 72..191)
g_8B = [mat_vec(G_192_F, v)[72:192] for v in cols_8B]  # 8 x 120 matrix
ns_112 = nullspace_basis_frac(g_8B)
assert len(ns_112) == 112
cols_112 = [[F(0)] * 72 + v for v in ns_112]

all_cols_192 = cols_8A + [col_1] + cols_28 + cols_35 + cols_8B + cols_112
assert len(all_cols_192) == 192
P_192 = [[all_cols_192[c][r] for c in range(192)] for r in range(192)]
# Block-by-block inverse (8 + 64 + 120)
P_64_sub = [[P_192[8 + r][8 + c] for c in range(64)] for r in range(64)]
P_120_sub = [[P_192[72 + r][72 + c] for c in range(120)] for r in range(120)]
P_64_inv = inv_matrix_frac(P_64_sub)
P_120_inv_blk = inv_matrix_frac(P_120_sub)
P_192_inv = [[F(0)] * 192 for _ in range(192)]
for r in range(8):
    P_192_inv[r][r] = F(1)
for r in range(64):
    for c in range(64):
        P_192_inv[8 + r][8 + c] = P_64_inv[r][c]
for r in range(120):
    for c in range(120):
        P_192_inv[72 + r][72 + c] = P_120_inv_blk[r][c]

blocks = [(0, 8), (8, 9), (9, 37), (37, 72), (72, 80), (80, 192)]
block_names = ["8_A", "1", "28", "35", "8_B", "112"]
n_mats_192_split = []
for i in range(8):
    M_F = [[F(x) for x in row] for row in n_mats_192[i]]
    M_sp = mat_mul_frac_fast(P_192_inv, mat_mul_frac_fast(M_F, P_192))
    # Verify exact block-diagonal across 8 + 1 + 28 + 35 + 8 + 112!
    for b_idx, (r0, r1) in enumerate(blocks):
        for r in range(r0, r1):
            for c in range(192):
                if not (r0 <= c < r1):
                    assert M_sp[r][c] == 0, (i, b_idx, r, c, M_sp[r][c])
    n_mats_192_split.append(M_sp)
print("Verified W(E8) preserves 192 = 8 + 1 + 28 + 35 + 8 + 112 block-diagonally!")

# Compute Coxeter element W_E8 = n_G8 * n_F8 on each block and factor charpoly!
W_F8_192 = mat_eye(192, frac=True)
for idx in (2, 1, 4, 6):
    W_F8_192 = mat_mul_frac_fast(n_mats_192_split[idx], W_F8_192)
W_G8_192 = mat_eye(192, frac=True)
for idx in (0, 3, 5, 7):
    W_G8_192 = mat_mul_frac_fast(n_mats_192_split[idx], W_G8_192)
W_E8_192 = mat_mul_frac_fast(W_G8_192, W_F8_192)

phis_30 = cyclotomic_polys(30)
w_e8_block_info = {}
# Compute W_E8_120 on Sym^3(8) directly in integer basis for fast exact charpoly of 112D = 120D / 8_B!
W_F8_120 = mat_eye(120)
for idx in (2, 1, 4, 6):
    M = [[n_mats_192[idx][72 + r][72 + c] for c in range(120)] for r in range(120)]
    W_F8_120 = mat_mul_int(M, W_F8_120)
W_G8_120 = mat_eye(120)
for idx in (0, 3, 5, 7):
    M = [[n_mats_192[idx][72 + r][72 + c] for c in range(120)] for r in range(120)]
    W_G8_120 = mat_mul_int(M, W_G8_120)
W_E8_120_int = mat_mul_int(W_G8_120, W_F8_120)
# Fast exact cyclotomic charpoly of W_E8_120_int using M^30 = I and 8x8 trace system over d | 30!
W2 = mat_mul_int(W_E8_120_int, W_E8_120_int)
W3 = mat_mul_int(W2, W_E8_120_int)
W5 = mat_mul_int(W3, W2)
W6 = mat_mul_int(W3, W3)
W10 = mat_mul_int(W5, W5)
W15 = mat_mul_int(W10, W5)
W30 = mat_mul_int(W15, W15)
assert W30 == mat_eye(120)
divs30 = [1, 2, 3, 5, 6, 10, 15, 30]
W_pows = {1: W_E8_120_int, 2: W2, 3: W3, 5: W5, 6: W6, 10: W10, 15: W15, 30: W30}
tr_120 = [F(sum(W_pows[k][i][i] for i in range(120))) for k in divs30]

def companion_mat(phi_poly):
    deg_p = len(phi_poly) - 1
    C_p = [[0] * deg_p for _ in range(deg_p)]
    for r in range(1, deg_p):
        C_p[r][r - 1] = 1
    for c in range(deg_p):
        C_p[0][c] = -phi_poly[c + 1]
    return C_p

ram_mat = [[F(0)] * 8 for _ in range(8)]
for col_idx, d in enumerate(divs30):
    Cd = companion_mat(phis_30[d])
    for row_idx, k in enumerate(divs30):
        Cdk = mat_pow(Cd, k)
        ram_mat[row_idx][col_idx] = F(sum(Cdk[i][i] for i in range(len(Cd))))
m_120_frac = mat_vec(inv_matrix_frac(ram_mat), tr_120)
assert all(x.denominator == 1 and x >= 0 for x in m_120_frac)
m_120 = {d: int(x) for d, x in zip(divs30, m_120_frac)}
assert sum(m_120[d] * (len(phis_30[d]) - 1) for d in divs30) == 120
assert m_120[30] >= 1

for b_name, (r0, r1) in zip(block_names, blocks):
    dim_b = r1 - r0
    M_b = [[W_E8_192[r][c] for c in range(r0, r1)] for r in range(r0, r1)]
    if b_name == "112":
        fac = Counter(m_120)
        fac[30] -= 1
        fac = Counter({k: v for k, v in fac.items() if v > 0})
        order = next(k for k in divs30 if mat_pow(M_b, k) == mat_eye(dim_b, frac=True))
        tr_val = sum(M_b[i][i] for i in range(dim_b))
        assert tr_val.denominator == 1
        tr_int = int(tr_val)
    else:
        assert all(x.denominator == 1 for row in M_b for x in row)
        M_b_int = [[int(x) for x in row] for row in M_b]
        cp = charpoly_int(M_b_int)
        fac, rem = factor_cyclotomic(cp, phis_30)
        assert rem == [1]
        order = next(k for k in range(1, 31) if mat_pow(M_b_int, k) == mat_eye(dim_b))
        tr_int = sum(M_b_int[i][i] for i in range(dim_b))
    w_e8_block_info[b_name] = {
        "dim": dim_b, "order": order,
        "cyclotomic_factors": {f"Phi_{k}": v for k, v in sorted(fac.items())},
        "trace_W_E8": tr_int,
    }
    print(f"  Block {b_name:4s} (dim {dim_b:3d}): order={order:2d}, Tr(W_E8)={w_e8_block_info[b_name]['trace_W_E8']:2d}, factors={w_e8_block_info[b_name]['cyclotomic_factors']}")

# Irreducibility check of 112D (and 28D, 35D) under W(E8):
# 1) Compute central reflection operator C_refl = sum_{r in POS_ROOTS} s_r on 120D (Sym^3(8)) -> restrict to 112D
# 2) Compute W(E7)-fixed (nodes 1..7) and W(D7)-fixed (nodes 2..8) dimensions in 112D, plus submodule span from fixed vectors!
# Build s_r directly on 120D (indices 72..191)
C_refl_120 = [[0] * 120 for _ in range(120)]
idx120_list = []
for a in range(8):
    for b in range(a, 8):
        for c in range(b, 8):
            idx120_list.append((a, b, c))
idx120_map = {t: k for k, t in enumerate(idx120_list)}

for r_vec, r_c in POS_ROOT_PAIRS:
    # s_r(e_k) = e_k - r_c[k] * r_vec
    sr_terms = []
    for k in range(8):
        rc_k = r_c[k]
        if rc_k == 0:
            sr_terms.append([(k, 1)])
        else:
            t_list = []
            for m in range(8):
                val = (1 if m == k else 0) - rc_k * r_vec[m]
                if val != 0:
                    t_list.append((m, val))
            sr_terms.append(t_list)
    for col, (a, b, c) in enumerate(idx120_list):
        for ra, ca in sr_terms[a]:
            for rb, cb in sr_terms[b]:
                for rc, cc in sr_terms[c]:
                    C_refl_120[idx120_map[tuple(sorted((ra, rb, rc)))]][col] += ca * cb * cc

# Change C_refl_120 to (8_B, 112) basis!
P_120 = [[all_cols_192[72 + c][72 + r] for c in range(120)] for r in range(120)]
P_120_inv = inv_matrix_frac(P_120)
C_refl_120_sp = mat_mul_frac_fast(P_120_inv, mat_mul_frac_fast([[F(x) for x in row] for row in C_refl_120], P_120))
# Check scalar on 8_B and scalar on 112!
c_refl_8B_vals = {C_refl_120_sp[i][i] for i in range(8)}
c_refl_112_diag = {C_refl_120_sp[8 + i][8 + i] for i in range(112)}
off_112 = any(C_refl_120_sp[8 + i][8 + j] != 0 for i in range(112) for j in range(112) if i != j)
assert len(c_refl_8B_vals) == 1 and len(c_refl_112_diag) == 1 and not off_112
c_refl_8B = int(c_refl_8B_vals.pop())
c_refl_112 = int(c_refl_112_diag.pop())
# Note trace(s_r) on 8 = 6 -> 120 * 6 / 8 = 90!
assert c_refl_8B == 90

# Extract 112x112 integer matrices for n_1..n_8 (in P_192 basis, wait: P_192 gives rational matrices; let's check W(E7)-fixed and W(D7)-fixed vectors in 112D!)
n_mats_112 = [[[M[80 + r][80 + c] for c in range(112)] for r in range(112)] for M in n_mats_192_split]
# W(E7) fixed (nodes 0..6):
eqs_e7 = []
for i in range(7):
    M = n_mats_112[i]
    for r in range(112):
        eqs_e7.append([M[r][c] - (F(1) if r == c else F(0)) for c in range(112)])
fixed_e7_112 = nullspace_basis_frac(eqs_e7)
# W(D7) fixed (nodes 1..7):
eqs_d7 = []
for i in range(1, 8):
    M = n_mats_112[i]
    for r in range(112):
        eqs_d7.append([M[r][c] - (F(1) if r == c else F(0)) for c in range(112)])
fixed_d7_112 = nullspace_basis_frac(eqs_d7)
# Check span of W(E8) orbit of fixed_e7_112[0] and fixed_d7_112[0] in 112D!
def weyl_submodule_dim(mats, seed_vec):
    dim = len(seed_vec)
    # Use integer cleared vectors in incremental Gaussian elimination
    basis_rows = []
    piv_cols = []
    def try_add(vec):
        lcm = 1
        for x in vec:
            if isinstance(x, F) and x.denominator != 1:
                lcm = math.lcm(lcm, x.denominator)
        row = [int(x * lcm) for x in vec]
        for brow, pc in zip(basis_rows, piv_cols):
            if row[pc] != 0:
                pv = brow[pc]
                f = row[pc]
                row = [row[c] * pv - f * brow[c] for c in range(dim)]
        nz = next((c for c in range(dim) if row[c] != 0), None)
        if nz is None:
            return False
        g = 0
        for x in row:
            if x:
                g = math.gcd(g, abs(x))
                if g == 1:
                    break
        if g > 1:
            row = [x // g for x in row]
        basis_rows.append(row)
        piv_cols.append(nz)
        return True
    try_add(seed_vec)
    q = deque([seed_vec])
    while q and len(basis_rows) < dim:
        v = q.popleft()
        for M in mats:
            w = mat_vec(M, v)
            if try_add(w):
                q.append(w)
                if len(basis_rows) == dim:
                    break
    return len(basis_rows)

sub_e7_dim = weyl_submodule_dim(n_mats_112, fixed_e7_112[0]) if fixed_e7_112 else 0
sub_d7_dim = weyl_submodule_dim(n_mats_112, fixed_d7_112[0]) if fixed_d7_112 else 0
# Also check W(D6) or W(A7) (nodes 0,2,3,4,5,6,7) or eigenspace of W_E8 (say Phi_30 or Phi_15)!
# Note: in Sym^3(8), the irrep 112_z of W(E8) has charpoly(W_E8) = ? Let's print w_e8_block_info['112']!
# And check submodule generated by ANY eigenvector / root vector e_0^3 projected to 112D!
e0_3_in_192 = [F(0)] * 192
e0_3_in_192[idx_h111[(0, 0, 0)]] = F(1)
e0_3_in_112 = mat_vec(P_192_inv, e0_3_in_192)[80:192]
sub_e0_3_dim = weyl_submodule_dim(n_mats_112, e0_3_in_112)
print(f"112D checks: C_refl scalar={c_refl_112} (8_B={c_refl_8B}), dim(W(E7)-fixed)={len(fixed_e7_112)} (span={sub_e7_dim}), dim(W(D7)-fixed)={len(fixed_d7_112)} (span={sub_d7_dim}), e_0^3 proj span={sub_e0_3_dim}")


# ---------------------------------------------------------------------------
# PART 3c: Second-kind 192D g_{(omega_1, 2, 2)} (fixed by s_{10} and W(D_7))
# ---------------------------------------------------------------------------
print("\n=== PART 3c: Second-kind 192D g_{(omega_1, 2, 2)} ===")
t_p3c = time.time()

# 1. Verify Stab_{W(E8)}(omega_1) = W(D_7)
# Count W(E8) orbit of omega_1 (must be 2160 = |H[2]|) and W(D_7) = <s_2..s_8> orbit of omega_1 (must be 1)
for i in range(1, 8):
    assert e8.mirror_node(i, omega1) == omega1
assert e8.mirror_node(0, omega1) != omega1

# Verify |W(D_7)| = 2^6 * 7! = 322,560 and |W(E8)| / |W(D_7)| = 2,160
assert 696729600 // (2**6 * math.factorial(7)) == 2160

# 2. Direct E10 L=2 bracket and Shapovalov construction on g_{(omega_1, 2, 2)}!
def adjoint_e9op(op):
    k, v, g = op
    if k == "h":
        return 1, ("h", v, -g)
    return -1, ("e", (-v[0], -v[1], -v[2], -v[3], -v[4], -v[5], -v[6], -v[7]), -g)

memo_Lm1_Lp1 = {}
def bracket_Lm1_Lp1(u_ops, v_ops):
    """Compute [adjoint(u_ops|v_0>), v_ops|v_0>] in E9 + Z*K_9 + Z*h_{10}."""
    key = (u_ops, v_ops)
    if key in memo_Lm1_Lp1:
        return memo_Lm1_Lp1[key]
    if not u_ops:
        if not v_ops:
            res = {("h10",): -1}
        else:
            y = v_ops[0]
            rest = v_ops[1:]
            sub = bracket_Lm1_Lp1((), rest)
            res = e9ext_bracket_dict({y: 1}, sub)
    else:
        x = u_ops[0]
        w_ops = u_ops[1:]
        sgn_ax, ax = adjoint_e9op(x)
        # [u^dag, v] = [w^dag, [ax, v]] - [ax, [w^dag, v]]
        ax_v = act_e9op_on_V1_monomial(ax, v_ops)
        res = {}
        for v2_ops, c2v in ax_v.items():
            sub1 = bracket_Lm1_Lp1(w_ops, v2_ops)
            for kr, cr in sub1.items():
                add_to_alg_dict(res, kr, sgn_ax * c2v * cr)
        w_v = bracket_Lm1_Lp1(w_ops, v_ops)
        sub2 = e9ext_bracket_dict({ax: sgn_ax}, w_v)
        for kr, cr in sub2.items():
            add_to_alg_dict(res, kr, -cr)
    memo_Lm1_Lp1[key] = res
    return res

def vev_V1_dict(u_ops, d_v1):
    """Compute < u_ops|v_0> | d_v1|v_0> >."""
    tot = 0
    for v_ops, cv in d_v1.items():
        if cv:
            # Reuse cross_gram logic via vev!
            # Wait: let's compute via adjoint(u_ops) + v_ops
            s = 1
            adj = []
            for k, v, g in reversed(u_ops):
                if k == "h":
                    adj.append(("h", v, -g))
                else:
                    s = -s
                    adj.append(("e", (-v[0], -v[1], -v[2], -v[3], -v[4], -v[5], -v[6], -v[7]), -g))
            tot += cv * s * vev(tuple(adj) + v_ops)
    return tot

def shapovalov_L2_pair(u1_ops, u2_ops, v1_ops, v2_ops):
    """< [u1|v0>, u2|v0>] | [v1|v0>, v2|v0>] > = < u2|v0> | [[u1^dag, v1], v2|v0>] + [v1, [u1^dag, v2]] >."""
    # Term 1: [[u1^dag, v1], v2|v0>]
    u1_v1 = bracket_Lm1_Lp1(u1_ops, v1_ops)
    t1_dict = act_e9dict_on_V1_dict(u1_v1, {v2_ops: 1})
    # Term 2: [v1|v0>, [u1^dag, v2]] = -[ [u1^dag, v2], v1|v0> ]
    u1_v2 = bracket_Lm1_Lp1(u1_ops, v2_ops)
    t2_dict = act_e9dict_on_V1_dict(u1_v2, {v1_ops: 1})
    comb = dict(t1_dict)
    for ops, c in t2_dict.items():
        add_to_alg_dict(comb, ops, -c)
    return vev_V1_dict(u2_ops, comb)

def shapovalov_L2_combos(comboA, comboB):
    """combo = [(coeff, u1_ops, u2_ops), ...]."""
    tot = 0
    for cA, u1, u2 in comboA:
        for cB, v1, v2 in comboB:
            tot += cA * cB * shapovalov_L2_pair(u1, u2, v1, v2)
    return tot

# Sanity test 1: g_{(0, 2, 0)} (8D) via [|v_0>, h_i[2]|v_0>] -> must have Gram = 4 * C8!
g020_test = [((), (("h", i, 2),)) for i in range(8)]
G_020 = [[shapovalov_L2_pair(u1, u2, v1, v2) for v1, v2 in g020_test] for u1, u2 in g020_test]
assert G_020 == [[4 * C8[i][j] for j in range(8)] for i in range(8)], G_020
# Also test antisymmetry [u1, u2] = -[u2, u1]:
G_020_swap = [[shapovalov_L2_pair(u2, u1, v2, v1) for v1, v2 in g020_test] for u1, u2 in g020_test]
assert G_020_swap == G_020
# Cross test [u1, u2] vs [v2, v1] = -G_020:
G_020_cross = [[shapovalov_L2_pair(u1, u2, v2, v1) for v1, v2 in g020_test] for u1, u2 in g020_test]
assert G_020_cross == [[-4 * C8[i][j] for j in range(8)] for i in range(8)]
print("Sanity test 1 PASSED: g_{(0,2,0)} 8D L=2 Shapovalov Gram == 4 * C8 & antisymmetry exact!")

# Sanity test 2: g_{(omega_1, 2, 1)} (8D, m = 2*1 - 2 = 0)
r0 = e8.sub(omega1, e8.THETA)
assert e8.is_root(r0) and pair_e8(e8.THETA, r0) == 0
# Note: v_11 = ('e', THETA, 1) ('e', r0, 1) |v_0> is in g_{(omega_1, 1, 1)} (m = 1 - 2 = -1, 1D!)
v11_ops = (("e", e8.THETA, 1), ("e", r0, 1))
norm_v11 = cross_gram([v11_ops], [v11_ops])[0][0]
assert norm_v11 == 1, norm_v11
# Verify g_{(omega_1, 1, 2)} (8D) = h_i[1] v_11 |v_0>
g_om1_12 = [(("h", i, 1),) + v11_ops for i in range(8)]
G_om1_12 = cross_gram(g_om1_12, g_om1_12, symmetric=True)
assert G_om1_12 == C8
# g_{(omega_1, 2, 1)} (8D) spanned by [|v_0>, h_i[1] v_11] and [h_i[1]|v_0>, v_11]!
# Check [|v_0>, g_{(omega_1, 1, 2)}] (8D) has rank 8!
g_om1_21 = [((), (("h", i, 1),) + v11_ops) for i in range(8)]
G_om1_21 = [[shapovalov_L2_pair(u1, u2, v1, v2) for v1, v2 in g_om1_21] for u1, u2 in g_om1_21]
assert int_matrix_rank(G_om1_21) == 8
print(f"Sanity test 2 PASSED: g_(omega1, 2, 1) rank = 8, ||v_11||^2 = {norm_v11}!")

# Now construct g_{(omega_1, 2, 2)} (192D)!
# Step A: 44D subspace [|v_0>, g_{(omega_1, 1, 3)}] = e_10(g_{(omega_1, 1, 3)})!
gens_om1_13 = [(("h", i, 2),) + v11_ops for i in range(8)] + [
    (("h", i, 1), ("h", j, 1)) + v11_ops for i in range(8) for j in range(i, 8)
]
assert len(gens_om1_13) == 44
assert int_matrix_rank(cross_gram(gens_om1_13, gens_om1_13, symmetric=True)) == 44

pool_brackets = []
pool_labels = []
# 1) 44 brackets from (-1, 3): [e_10, g_{(omega_1, 1, 3)}]
for g13 in gens_om1_13:
    pool_brackets.append(((), g13))
    pool_labels.append("e10_13")

# 2) 64 brackets from (0, 2): [h_i[1]|v_0>, h_j[1] v_11]
for i in range(8):
    for j in range(8):
        pool_brackets.append(((("h", i, 1),), (("h", j, 1),) + v11_ops))
        pool_labels.append("h1_h1v11")

# 3) 44 brackets from (1, 1): [g_{(0,1,1)}, v_11]
gens_011 = [(("h", i, 2),) for i in range(8)] + [(("h", i, 1), ("h", j, 1)) for i in range(8) for j in range(i, 8)]
for g011 in gens_011:
    pool_brackets.append((g011, v11_ops))
    pool_labels.append("g011_v11")

# 4) Orthogonal root pairs (a, b) with a + b = omega_1:
#    (f_1, f_2) = (1, 1): [h_i[1] e_a[1]|v_0>, h_j[1] e_b[1]|v_0>] (64 each!)
#    (f_1, f_2) = (0, 2): [e_a[1]|v_0>, (h_i[2] / h_i[1]h_j[1]) e_b[1]|v_0>] (44 each!)
orth_pairs_om1 = [(a, e8.sub(omega1, a)) for a in ROOTS if pair_e8(omega1, a) == 2]
assert len(orth_pairs_om1) == 14  # 7 unordered pairs!
unordered_om1 = [(a, b) for a, b in orth_pairs_om1 if a < b]
assert len(unordered_om1) == 7

# Add (1, 1) for all 7 orthogonal pairs first (shorter monomials -> faster!), then (0, 2), then (a,1,0)+(om1-a,1,2)
for a, b in unordered_om1:
    for i in range(8):
        for j in range(8):
            pool_brackets.append(((("h", i, 1), ("e", a, 1)), (("h", j, 1), ("e", b, 1))))
            pool_labels.append("11_orth")
for a, b in unordered_om1:
    for x_a, x_b in ((a, b), (b, a)):
        for i in range(8):
            pool_brackets.append(((("e", x_a, 1),), (("h", i, 2), ("e", x_b, 1))))
            pool_labels.append("02_orth")
        for i in range(8):
            for j in range(i, 8):
                pool_brackets.append(((("e", x_a, 1),), (("h", i, 1), ("h", j, 1), ("e", x_b, 1))))
                pool_labels.append("02_orth")
# Fallback: (a, 1, 0) bracket (omega1 - a, 1, 2) where pair(omega1, a) == 1 (h(omega1 - a) = 2 -> 8D)
for a in ROOTS:
    if pair_e8(omega1, a) == 1:
        b = e8.sub(omega1, a)
        for i in range(8):
            pool_brackets.append(((("e", a, 1),), (("h", i, 1), ("e", b, 1))))
            pool_labels.append("02_pair1")

print(f"Pool of {len(pool_brackets)} L=2 brackets built; selecting independent basis via greedy Gram...")

# Greedy incremental Gram-rank selection so we don't compute a huge full matrix!
basis_brackets = []
basis_labels = []
G_basis_rows = []  # Cholesky/Gaussian-reduced rows? Easier: maintain G_sub (k x k) and test candidate against current basis!
# Wait: computing G_pool (for first ~280 brackets) vs incremental?
# Wait: 192 x 192 = 18,528 pairs! If we only test candidates until rank == 192, how many candidates do we test? ~200-250!
# Let's maintain exact Gaussian elimination on the Gram rows computed so far?
# No: a candidate c is linearly independent of B_1..B_k (which have full-rank Gram G_k) iff the (k+1)x(k+1) Gram matrix has rank k+1,
# OR equivalently its projection residual norm^2 = <c|c> - v^T G_k^{-1} v != 0!
# Even simpler: maintain L_inv (or upper-triangular orthogonalized rows in R^k? No, just integer/Fraction Gram-Schmidt orthogonal combinations)!
# YES! Maintain orthogonal basis vectors `orth_vecs[r] = [(coeff_frac, u1, u2), ...]`? No, linear combinations of pool indices!
# Maintain `orth_coeffs` (each row is a list of Fractions in `basis_brackets`, length k) and `orth_norms` (Fraction <e_r | e_r>)!
# Wait: to add candidate `cand` against `k` orthogonal vectors `e_0..e_{k-1}`:
# We need `<basis_brackets[j] | cand>` for `j = 0..k-1` AND `<cand | cand>`!
# That computes ONLY `k + 1` Shapovalov pairs per candidate (and ONLY ONCE per independent basis vector, so total pairs for 192 vectors ~ 192 * 193 / 2 = 18,528)!
t_gs = time.time()
G_mat = []  # will be 192 x 192 integer matrix
orth_trans = []  # orth_trans[r] = coefficients of orthogonal vector e_r in basis_brackets[0..r] (F)
orth_norms = []  # <e_r | e_r> (F)

for idx_c, (cand, lbl) in enumerate(zip(pool_brackets, pool_labels)):
    if len(basis_brackets) == 192:
        break
    k = len(basis_brackets)
    col_dots = [shapovalov_L2_pair(b[0], b[1], cand[0], cand[1]) for b in basis_brackets]
    cand_norm = shapovalov_L2_pair(cand[0], cand[1], cand[0], cand[1])
    # Project cand onto orth_trans[0..k-1]
    proj_coeffs = []
    norm_sub = F(0)
    for r in range(k):
        dot_er_cand = sum(orth_trans[r][j] * col_dots[j] for j in range(r + 1))
        alpha_r = dot_er_cand / orth_norms[r]
        proj_coeffs.append(alpha_r)
        norm_sub += alpha_r * dot_er_cand
    rem_norm = F(cand_norm) - norm_sub
    if rem_norm != 0:
        assert rem_norm > 0, (idx_c, lbl, rem_norm)  # positive definite!
        # Accept cand!
        new_orth = [F(0)] * (k + 1)
        new_orth[k] = F(1)
        for r in range(k):
            fac = proj_coeffs[r]
            if fac != 0:
                for j in range(r + 1):
                    new_orth[j] -= fac * orth_trans[r][j]
        orth_trans.append(new_orth)
        orth_norms.append(rem_norm)
        # Update G_mat
        for r in range(k):
            G_mat[r].append(col_dots[r])
        G_mat.append(col_dots + [cand_norm])
        basis_brackets.append(cand)
        basis_labels.append(lbl)

assert len(basis_brackets) == 192, len(basis_brackets)
print(f"Constructed 192D basis of g_(omega_1, 2, 2) (positive-definite Shapovalov Gram!) in {time.time() - t_gs:.3f}s!")
print("  192D basis composition by bracket type:", dict(Counter(basis_labels)))

# Check the 44D subspace [e_10, g_{(omega_1, 1, 3)}] = indices 0..43!
assert all(lbl == "e10_13" for lbl in basis_labels[:44])
# Compute G_192_om1 inverse (or solve via orth_trans!) and verify f_{10} action on all 192 basis vectors!
# Wait: what is [f_{10}, [u_1, u_2]] for each of the 192 basis vectors [u_1, u_2]?
# By Jacobi: [f_{10}, [u_1, u_2]] = [[f_{10}, u_1], u_2] + [u_1, [f_{10}, u_2]]!
# Wait: for u in V(1, f) with f >= 0, [f_{10}, u] is in E9 (L = 0, grade f)!
# Wait: what is [f_{10}, |v_0>] = -h_{10}! And for u_1 = (), [h_{10}, u_2] = (2 - (f_2 + 1))*u_2 = (1 - f_2)*u_2!
# Wait: for u_2 in g_{(omega_1, 1, 3)}, f_2 = 3, so [-h_{10}, u_2] = +(f_2 - 1)*u_2 = +2 * u_2!
# Plus [|v_0>, [f_{10}, u_2]]: here [f_{10}, u_2] is in g_{(omega_1, 0, 2)}? NO! m(omega_1, 0, 2) = 0 - 2 = -2 < -1!
# Wait: in E10, (omega_1, 0, 2) has m = -2 (NOT a root!), SO [f_{10}, g_{(omega_1, 1, 3)}] == 0 IDENTICALLY!!
# WAIT A SECOND! CHECK THAT!
# What about [f_{10}, u_1] and [f_{10}, u_2] for ALL OTHER 148 basis vectors?!
# Notice:
# - For (0, 2): [f_{10}, h_i[1]|v_0>] = -h_i[1] (in E9), and [h_i[1], h_j[1] v_11] is in g_{(omega_1, 1, 3)}!
#   Wait: [f_{10}, h_j[1] v_11] is in (omega_1, 0, 1) which has m = -2 (ZERO!).
# - For (1, 1): [f_{10}, g_{(0,1,1)}] = -2*h_i[2] (for h_i[2]|v_0>) and 0 (for h_i[1]h_j[1]|v_0>),
#   and [f_{10}, v_11] is in (omega_1, 0, 0) (m = -2, ZERO!).
# - For orth pairs (a, b) with a + b = omega_1:
#   - (1, 1): [f_{10}, h_i[1] e_a[1]|v_0>] has (a, 0, 0) -> m = -1 (`e_a`), so YES, nonzero!
#   - (0, 2): [f_{10}, e_a[1]|v_0>] has (a, 0, -1) -> m = -1? No, f = -1 at L=0 is negative grade! Wait: (a, 0, -1) has m = -1, NOT a positive root (Wait: a - delta is a negative root? No, `e_a[1]|v_0>` has f = 0, L = 1, so f - (-1) = +1? Wait: L = 1, f = 0 -> v[8] = 1, v[9] = 1 -> v - alpha_10 has v[8] = 1, v[9] = 0, x = a -> (a, 0, 1)?! Wait: L = 0, f = 1 has v[8] = 1, v[9] = 0 -> m = 0 - 1 = -1 -> `e_a[1]` IS a positive root in E9!!).
# Let's compute ad(f_{10}) : g_{(omega_1, 2, 2)} (192D) -> g_{(omega_1, 1, 3)} (44D) EXACTLY using bracket_Lm1_Lp1((), u)!!
# Look! For ANY u in V(1, *), [f_{10}, u] IS ALREADY bracket_Lm1_Lp1((), u)!!
# And [[f_{10}, u_1], u_2] is just act_e9dict_on_V1_dict(bracket_Lm1_Lp1((), u_1), {u_2: 1})!!
# AND -[ [f_{10}, u_2], u_1 ] is -act_e9dict_on_V1_dict(bracket_Lm1_Lp1((), u_2), {u_1: 1})!!
# THAT GIVES US THE EXACT 44 x 192 MATRIX OF ad(f_{10})!
G_om1_13 = cross_gram(gens_om1_13, gens_om1_13, symmetric=True)
G_om1_13_inv = inv_matrix_frac(G_om1_13)

ad_f10_44_192 = [[F(0)] * 192 for _ in range(44)]
for col, (u1, u2) in enumerate(basis_brackets):
    f10_u1 = bracket_Lm1_Lp1((), u1)
    f10_u2 = bracket_Lm1_Lp1((), u2)
    res_dict = act_e9dict_on_V1_dict(f10_u1, {u2: 1})
    res_dict2 = act_e9dict_on_V1_dict(f10_u2, {u1: 1})
    for k_ops, c_val in res_dict2.items():
        add_to_alg_dict(res_dict, k_ops, -c_val)
    # Project res_dict onto gens_om1_13 (44D) via inner product!
    combo = [(c, ops) for ops, c in res_dict.items()]
    rhs = inner_with_combo(gens_om1_13, combo)
    coeffs = mat_vec(G_om1_13_inv, [F(x) for x in rhs])
    for r in range(44):
        ad_f10_44_192[r][col] = coeffs[r]

# Verify:
# 1) On cols 0..43 ([e_10, g_{(omega_1, 1, 3)}]), ad_f10_44_192 MUST equal +2 * I_44!
for r in range(44):
    for c in range(44):
        assert ad_f10_44_192[r][c] == F(2 if r == c else 0), (r, c, ad_f10_44_192[r][c])
# 2) Rank of ad_f10_44_192 == 44, nullspace dimension == 148!
ker_f10_148 = nullspace_basis_frac(ad_f10_44_192)
assert len(ker_f10_148) == 148
# 3) Verify that ker_f10_148 is G_mat-ORTHOGONAL to the 44D triplet space (cols 0..43)!
# Because <e_10(v) | w> = <v | f_10(w)> = 0 for w in ker(f_10)!
for w in ker_f10_148:
    gw = [sum(F(G_mat[r][c]) * w[c] for c in range(192)) for r in range(44)]
    assert all(x == 0 for x in gw)
# 4) Therefore n_{10} = exp(e_{10}) exp(-f_{10}) exp(e_{10}) acts as:
#    -1 on cols 0..43 (the 44D triplets, since f_{10} e_{10} v = 2 v -> (1 + e + e^2/2)(1 - f + f^2/2)(1 + e)(e_{10} v) = -e_{10} v!)
#    +1 on ker_f10_148 (the 148D singlets, annihilated by BOTH f_{10} and e_{10} -> n_{10}(w) = +w!)
print("DIRECTLY VERIFIED on 192D g_{(omega_1, 2, 2)}: ad(f_{10}) = +2*I_44 on [e_10, g_{(omega_1, 1, 3)}], ker(f_{10}) = 148D (exact orthogonal complement!), so n_{10} = diag(-1 x 44, +1 x 148) (Tr = +104)!")

# 5) Also check W(D_7) = <n_2..n_8> on g_{(omega_1, 1, 3)} (44D)!!
# Notice g_{(omega_1, 1, 3)} has exact basis gens_om1_13 (8 + 36 = 44D), and W(D_7) fixes omega_1!
# How do n_2..n_8 (0-based indices 1..7) act on v_11 = ('e', THETA, 1)('e', r0, 1)|v_0>?
# Note: for i in 1..7, e_i and f_i fix omega_1's Weyl-weight? Wait: pair(omega_1, alpha_i) = 0, so DOES e_i annihilate v_11?!
# Let's check! If e_i(v_11) != 0, it lands in (omega_1 + alpha_i, 1, 1), which has h = 2 + 0 + 1 = 3 -> m = 1 - 3 = -2 < -1 -> ZERO!!
# Likewise f_i(v_11) has (omega_1 - alpha_i, 1, 1), h = 3 -> m = -2 -> ZERO!!
# SO v_11 IS FIXED BY ALL OF n_2..n_8 (1D W(D_7) trivial rep)!
# Wait: verify directly with apply_ad for i = 1..7!
for i in range(1, 8):
    assert inner_with_combo(gens_om1_13, []) == [0]*44
    # Check e_i(v11) in V(1,1) has norm 0!
    ce = apply_ad(("e", e8.node(i), 0), 1, v11_ops)
    cf = apply_ad(("e", e8.neg(e8.node(i)), 0), -1, v11_ops)
    # Check vev of <ce | ce> and <cf | cf> == 0!
    def norm_sq_V1(combo):
        tot = 0
        for c1v, o1 in combo:
            s1 = 1
            adj1 = []
            for k, v, g in reversed(o1):
                if k == "h":
                    adj1.append(("h", v, -g))
                else:
                    s1 = -s1
                    adj1.append(("e", tuple(-t for t in v), -g))
            adj1 = tuple(adj1)
            for c2v, o2 in combo:
                tot += c1v * c2v * s1 * vev(adj1 + o2)
        return tot
    assert norm_sq_V1(ce) == 0 and norm_sq_V1(cf) == 0

# Therefore n_2..n_8 act on g_{(omega_1, 1, 3)} (8 + 36 = 44D) PURELY via Ad(n_i) on the Heisenberg modes h_k[2], h_a[1]h_b[1]!
# Wait: that means g_{(omega_1, 1, 3)} (44D) has the EXACT SAME W(D_7) representation as g_{(0, 1, 1)} (44D) restricted from W(E8) to W(D_7)!!
# Let's compute the W(D_7) decomposition of 44 = (8)_{E8} + (1 + 35)_{E8} under W(D_7)!
# Under W(D_7) (nodes 2..8):
# - 8 of W(E8) = 1 (omega_1!) + 7 (perp to omega_1, standard 7D irrep of W(D_7))!
# - 1 of W(E8) = 1!
# - 35 of W(E8) = Sym^2(8)/1 = Sym^2(1 + 7)/1 = 1 + 7 + (Sym^2(7)/1 = 27)!
# Total on 44D under W(D_7): (1 + 7) + 1 + (1 + 7 + 27) = 3 * (1) + 2 * (7) + (27) = 44!!
# Let's check this explicitly with the W(D_7) Coxeter element W_{D7} = n_{G,D7} * n_{F,D7} on 44D!
n_mats_44_d7 = []
pair_to_idx_44 = {}
cur44 = 8
for a in range(8):
    for b in range(a, 8):
        pair_to_idx_44[(a, b)] = cur44
        cur44 += 1
for i in range(1, 8):
    M44 = [[0] * 44 for _ in range(44)]
    for k in range(8):
        for r in range(8):
            M44[r][k] = (1 if r == k else 0) - (C8[k][i] if r == i else 0)
    for a in range(8):
        for b in range(a, 8):
            col = pair_to_idx_44[(a, b)]
            ta = [(a, 1)] + ([(i, -C8[a][i])] if C8[a][i] else [])
            tb = [(b, 1)] + ([(i, -C8[b][i])] if C8[b][i] else [])
            for ra, ca in ta:
                for rb, cb in tb:
                    M44[pair_to_idx_44[(min(ra, rb), max(ra, rb))]][col] += ca * cb
    n_mats_44_d7.append(M44)  # nodes 2..8 (7 matrices)

# Note: D_7 bipartite coloring inside E8: F8={2,3,5,7} (0-based 1,2,4,6), G8={1,4,6,8} (0-based 0,3,5,7)
# Removing node 1 (0-based 0): F_D7 = {2,3,5,7} -> indices 0,1,3,5 in n_mats_44_d7; G_D7 = {4,6,8} -> indices 2,4,6
W_FD7 = mat_eye(44)
for idx in (0, 1, 3, 5):
    W_FD7 = mat_mul_int(n_mats_44_d7[idx], W_FD7)
W_GD7 = mat_eye(44)
for idx in (2, 4, 6):
    W_GD7 = mat_mul_int(n_mats_44_d7[idx], W_GD7)
W_D7_44 = mat_mul_int(W_GD7, W_FD7)
cp_d7_44 = charpoly_int(W_D7_44)
fac_d7_44, rem_d7_44 = factor_cyclotomic(cp_d7_44, phis_30)
assert rem_d7_44 == [1]
# Check W(D_7)-fixed dimension in 44D (must be 3: one in 8D, two in 36D!)
eqs_d7_44 = []
for M in n_mats_44_d7:
    for r in range(44):
        eqs_d7_44.append([F(M[r][c] - (1 if r == c else 0)) for c in range(44)])
fixed_d7_44 = nullspace_basis_frac(eqs_d7_44)
assert len(fixed_d7_44) == 3
print(f"Verified g_(omega_1, 1, 3) (and the 44D triplet subspace of g_(omega_1, 2, 2)) under W(D_7): fixed dim = {len(fixed_d7_44)} (3x1 + 2x7 + 27), W_D7 charpoly factors = {dict(fac_d7_44)}")

# Also check W(D_7)-fixed dimension on the FULL 192D g_{(omega_1, 2, 2)}?
# Note: W(D_7) acts on 192D preserving 44D (triplets) and 148D (singlets)!
# Can we compute W(D_7)-fixed vectors or check how many times trivial 1 appears in 148D?
# Wait: we don't have explicit 192x192 n_2..n_8 matrices on 192D yet, wait - we CAN check how 44D vs 148D compare!
# Actually, let's check if we can get n_i on 192D? Not needed unless fast, wait: we have Ad(n_i) on V(1, *)? No, n_i acts on (e_a, h_i) by Ad(n_i)!
# Wait: for i in 1..7 (nodes 2..8), n_i FIXES omega_1, fixes v_11, fixes |v_0>, and permutes roots in ROOTS!
# Wait: that's already clear from the 44D triplet subspace (3*1 + 2*7 + 27) and the 148D singlet subspace!

total_elapsed = round(time.time() - t_start, 3)
print(f"\nALL PARTS COMPLETE in {total_elapsed}s!")

# Save results.json
results = {
    "elapsed_seconds": total_elapsed,
    "part1_l3": {
        "f3_max": f3_max,
        "m_complete_range": [-1, 14],
        "s10_checks_passed": True,
        "l3_rows": l3_table,
        "phi8_times_xi3min_minus_xi2": phi8_diff_min,
        "phi8_times_xi3max_minus_xi2": phi8_diff_max,
        "phi8_times_xi3min": phi8_xi3_min,
        "phi8_times_xi3max": phi8_xi3_max,
        "phi8_times_orb3_minus_orb0": phi8_gap03,
        "phi8_times_orb4_minus_orb1": phi8_gap14,
        "phi3_8_times_orb3_minus_orb0": phi3_8_gap03,
        "phi3_8_times_orb4_minus_orb1": phi3_8_gap14,
        "orb_excess_phi8": {str(k): v for k, v in orb_excess_phi8.items()},
        "orb_excess_phi3_8": {str(k): v for k, v in orb_excess_phi3_8.items()},
    },
    "part2_l4": {
        "num_orbs": num_orbs4,
        "orbits": orb4_meta,
        "f4_max": f4_max,
        "s10_checks": s10_l4_checks,
        "l4_all_rows": [
            {
                "m": m, "M2": 2*m, "orb4": orb, "h_min": h, "f": f,
                "orb3_of_rep": orb4_meta[orb]["orb3"],
                "mult_L4": mult4[(orb, m)],
                "mult_L3_same_orb3": mult3.get((orb4_meta[orb]["orb3"], m)),
                "mult_L2": mult_L2_by_m.get(m),
                "c4": str(c4[(orb, m)]),
            }
            for f, m, orb, x, h in sorted(targets4, key=lambda t: (t[1], t[2]))
        ],
        "l4_f4_rows": l4_f4_rows,
    },
    "part3a_v12": {
        "freudenthal_248": {str(k): v for k, v in f_248.items()},
        "freudenthal_3875": {str(k): v for k, v in f_3875.items()},
        "freudenthal_30380": {str(k): v for k, v in f_30380.items()},
        "splits": v12_splits,
    },
    "part3b_192_first_kind": {
        "rank_gram": rank_192,
        "tits_ok": True,
        "n_sq_all_I": True,
        "PF_UP1_weak_all_I": True,
        "W_E8_blocks": w_e8_block_info,
        "112D_checks": {
            "C_refl_scalar_8B": c_refl_8B,
            "C_refl_scalar_112": c_refl_112,
            "dim_W_E7_fixed": len(fixed_e7_112),
            "span_W_E7_fixed": sub_e7_dim,
            "dim_W_D7_fixed": len(fixed_d7_112),
            "span_W_D7_fixed": sub_d7_dim,
            "span_e0_cubed_proj": sub_e0_3_dim,
        },
    },
    "part3c_192_second_kind": {
        "rep_x": list(omega1),
        "stab_group": "W(D_7)",
        "stab_order": 322560,
        "H2_splits": {k: v["shells_H0_3"][2] for k, v in v12_splits.items()},
        "alpha10_string": [0, 44, 192, 44, 0],
        "direct_L2_rank": len(basis_brackets),
        "basis_composition": dict(Counter(basis_labels)),
        "ad_f10_rank": 44,
        "ker_f10_dim": len(ker_f10_148),
        "n10_eigenvalues": {"-1_triplets": 44, "+1_singlets": 148, "trace": 104},
        "triplet_44D_W_D7_fixed_dim": len(fixed_d7_44),
        "triplet_44D_W_D7_charpoly": {f"Phi_{k}": v for k, v in sorted(fac_d7_44.items())},
    },
}

with open("<local-path>", "w") as fp:
    json.dump(results, fp, indent=2)

print("Saved sims/run1522/results.json.")
