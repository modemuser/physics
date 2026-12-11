"""Run 1417: The tenth and eleventh mirrors in the step, and reading off eleven nodes by name.

Pure Python 3 stdlib only (integers and Fractions; float only where labelled for root display).
Clean crystal only: imports from tower.e8, tower.stack, tower.charges, tower.standard_model.
"""
import sys
import os
import json
import time
import math
from fractions import Fraction as F
from collections import Counter, defaultdict

sys.path.insert(0, '<local-path>')
from tower import e8, stack, charges, standard_model

t0 = time.time()
OUT = {}

# =====================================================================
# 0. EXACT LINEAR ALGEBRA & POLYNOMIAL HELPERS (pure integers/Fractions)
# =====================================================================

def make_cartan(n):
    C = [[0] * n for _ in range(n)]
    for i in range(8):
        for j in range(8):
            C[i][j] = e8.CARTAN[i][j]
    for i in range(8, n):
        C[i][i] = 2
        C[i - 1][i] = C[i][i - 1] = -1
    return C


def mat_eye(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def mat_mul(A, B):
    n = len(A)
    m = len(B[0])
    klen = len(B)
    return [[sum(A[i][k] * B[k][j] for k in range(klen)) for j in range(m)] for i in range(n)]


def mat_vec(M, v):
    return tuple(sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M)))


def mat_pow(M, p):
    n = len(M)
    R = mat_eye(n)
    B = [list(r) for r in M]
    while p > 0:
        if p & 1:
            R = mat_mul(R, B)
        p >>= 1
        if p:
            B = mat_mul(B, B)
    return R


def mat_T(M):
    n = len(M)
    m = len(M[0])
    return [[M[j][i] for j in range(n)] for i in range(m)]


def mat_det(M):
    n = len(M)
    A = [[F(x) for x in row] for row in M]
    d = F(1)
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None:
            return F(0)
        if p != c:
            A[c], A[p] = A[p], A[c]
            d = -d
        d *= A[c][c]
        pv = A[c][c]
        for r in range(c + 1, n):
            fac = A[r][c] / pv
            for k in range(c, n):
                A[r][k] -= fac * A[c][k]
    return d


def mat_inv(M):
    n = len(M)
    A = [[F(x) for x in row] + [F(1 if i == j else 0) for j in range(n)] for i, row in enumerate(M)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0)
        if p != c:
            A[c], A[p] = A[p], A[c]
        pv = A[c][c]
        A[c] = [x / pv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                fac = A[r][c]
                A[r] = [a - fac * b for a, b in zip(A[r], A[c])]
    return [row[n:] for row in A]


def nullspace(M):
    """Exact basis of right nullspace of M over Fractions."""
    rows = len(M)
    cols = len(M[0])
    A = [[F(x) for x in r] for r in M]
    pivots = []
    r = 0
    for c in range(cols):
        p = next((i for i in range(r, rows) if A[i][c] != 0), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(rows):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [a - fac * b for a, b in zip(A[i], A[r])]
        pivots.append((r, c))
        r += 1
    piv_cols = {c for _, c in pivots}
    free_cols = [c for c in range(cols) if c not in piv_cols]
    basis = []
    for fc in free_cols:
        v = [F(0)] * cols
        v[fc] = F(1)
        for pr, pc in pivots:
            v[pc] = -A[pr][fc]
        # clear denominators
        lcm = 1
        for x in v:
            lcm = lcm * x.denominator // math.gcd(lcm, x.denominator)
        basis.append([int(x * lcm) for x in v])
    return basis


def charpoly_faddeev(M):
    """Exact coefficients [c_0, c_1, ..., c_n] of det(tI - M) = sum c_i t^(n-i)."""
    n = len(M)
    c = [1]
    B = mat_eye(n)
    for k in range(1, n + 1):
        N = mat_mul(M, B)
        tr = sum(N[i][i] for i in range(n))
        assert tr % k == 0
        ck = -tr // k
        c.append(ck)
        if k < n:
            B = [[N[i][j] + (ck if i == j else 0) for j in range(n)] for i in range(n)]
    # Cayley-Hamilton check: N_last + c_n I == 0
    N_last = mat_mul(M, B)
    for i in range(n):
        for j in range(n):
            assert N_last[i][j] + (c[-1] if i == j else 0) == 0
    # Spot check against det(tI - M) at integer points
    for t in (-3, -2, -1, 0, 1, 2, 3):
        tI_M = [[(t if i == j else 0) - M[i][j] for j in range(n)] for i in range(n)]
        assert F(poly_eval(c, t)) == mat_det(tI_M)
    return c


def poly_eval(c, x):
    acc = F(0)
    for coeff in c:
        acc = acc * x + coeff
    return acc


def poly_str(c, var='t'):
    deg = len(c) - 1
    parts = []
    for i, a in enumerate(c):
        if a == 0:
            continue
        p = deg - i
        sgn = '+' if a > 0 else '-'
        aa = abs(a)
        if p == 0:
            term = str(aa)
        elif p == 1:
            term = ('' if aa == 1 else str(aa) + '*') + var
        else:
            term = ('' if aa == 1 else str(aa) + '*') + var + '^' + str(p)
        if not parts:
            parts.append(term if a > 0 else '-' + term)
        else:
            parts.append(' ' + sgn + ' ' + term)
    return ''.join(parts) if parts else '0'


def poly_strip(c):
    c = list(c)
    while len(c) > 1 and c[0] == 0:
        c.pop(0)
    return c


def poly_divmod(a, b):
    """Exact polynomial division over Fractions: returns (q, r)."""
    a = [F(x) for x in poly_strip(a)]
    b = [F(x) for x in poly_strip(b)]
    da, db = len(a) - 1, len(b) - 1
    if da < db:
        return [F(0)], a
    q = [F(0)] * (da - db + 1)
    rem = list(a)
    for i in range(da - db + 1):
        coef = rem[i] / b[0]
        q[i] = coef
        if coef != 0:
            for j in range(db + 1):
                rem[i + j] -= coef * b[j]
    return poly_strip(q), poly_strip(rem)


def poly_deriv(c):
    deg = len(c) - 1
    if deg <= 0:
        return [F(0)]
    return [F(c[i]) * (deg - i) for i in range(deg)]


def poly_gcd(a, b):
    a = poly_strip([F(x) for x in a])
    b = poly_strip([F(x) for x in b])
    while b != [F(0)]:
        _, r = poly_divmod(a, b)
        a, b = b, r
    lead = a[0]
    return [x / lead for x in a]


def sturm_chain(c):
    """Sturm sequence for square-free polynomial c."""
    p0 = [F(x) for x in poly_strip(c)]
    p1 = poly_deriv(p0)
    g = poly_gcd(p0, p1)
    if len(g) > 1:
        p0, _ = poly_divmod(p0, g)
        p1 = poly_deriv(p0)
    chain = [p0, p1]
    while len(chain[-1]) > 1:
        _, r = poly_divmod(chain[-2], chain[-1])
        if r == [F(0)]:
            break
        chain.append([-x for x in r])
    return chain


def sign_changes(vals):
    nz = [1 if v > 0 else -1 for v in vals if v != 0]
    return sum(1 for i in range(len(nz) - 1) if nz[i] != nz[i + 1])


def sturm_count(chain, a, b):
    """Number of distinct real roots in (a, b]."""
    va = [poly_eval(p, a) for p in chain]
    vb = [poly_eval(p, b) for p in chain]
    return sign_changes(va) - sign_changes(vb)


def isolate_and_bisect_real_roots(c, tol_exp=28):
    """Find all distinct real roots of c via Sturm isolation + Fraction bisection."""
    p0 = [F(x) for x in poly_strip(c)]
    g = poly_gcd(p0, poly_deriv(p0))
    sqf, _ = poly_divmod(p0, g)
    chain = sturm_chain(sqf)
    # Cauchy bound
    M = 1 + max(abs(x / sqf[0]) for x in sqf[1:])
    M = F(int(math.ceil(float(M))) + 1)
    total = sturm_count(chain, -M, M)
    # Recursive isolation
    intervals = []
    stack_iv = [(-M, M, total)]
    while stack_iv:
        lo, hi, cnt = stack_iv.pop()
        if cnt == 0:
            continue
        if cnt == 1:
            intervals.append((lo, hi))
            continue
        mid = (lo + hi) / 2
        if poly_eval(sqf, mid) == 0:
            # Split cleanly around exact rational root mid
            eps = (hi - lo) / 4
            while poly_eval(sqf, mid - eps) == 0 or poly_eval(sqf, mid + eps) == 0:
                eps /= 2
            intervals.append((mid, mid))
            c_left = sturm_count(chain, lo, mid - eps)
            c_right = sturm_count(chain, mid + eps, hi)
            if c_left:
                stack_iv.append((lo, mid - eps, c_left))
            if c_right:
                stack_iv.append((mid + eps, hi, c_right))
            assert c_left + c_right + 1 == cnt
        else:
            c_left = sturm_count(chain, lo, mid)
            c_right = cnt - c_left
            stack_iv.append((lo, mid, c_left))
            stack_iv.append((mid, hi, c_right))
    intervals.sort()
    tol = F(1, 10 ** tol_exp)
    roots = []
    for lo, hi in intervals:
        if lo == hi:
            roots.append({'exact': str(lo), 'approx': float(lo), 'interval': [str(lo), str(lo)]})
            continue
        flo = poly_eval(sqf, lo)
        fhi = poly_eval(sqf, hi)
        if flo == 0:
            roots.append({'exact': str(lo), 'approx': float(lo), 'interval': [str(lo), str(lo)]})
            continue
        if fhi == 0:
            roots.append({'exact': str(hi), 'approx': float(hi), 'interval': [str(hi), str(hi)]})
            continue
        assert flo * fhi < 0
        while hi - lo > tol:
            mid = (lo + hi) / 2
            fmid = poly_eval(sqf, mid)
            if fmid == 0:
                lo = hi = mid
                break
            if flo * fmid < 0:
                hi, fhi = mid, fmid
            else:
                lo, flo = mid, fmid
        mid = (lo + hi) / 2
        roots.append({'exact': None, 'approx_str': f'{float(mid):.18f}', 'approx': float(mid),
                      'mid_num': str(mid.numerator), 'mid_den': str(mid.denominator),
                      'width': f'10^-{tol_exp}'})
    return roots


def extract_linear_roots(c):
    """Factor out (t - 1) and (t + 1) exactly."""
    q = [F(x) for x in c]
    m_plus = 0
    while poly_eval(q, F(1)) == 0:
        q, rem = poly_divmod(q, [1, -1])
        assert rem == [F(0)]
        m_plus += 1
    m_minus = 0
    while poly_eval(q, F(-1)) == 0:
        q, rem = poly_divmod(q, [1, 1])
        assert rem == [F(0)]
        m_minus += 1
    return m_plus, m_minus, [int(x) for x in q]


# =====================================================================
# 1. VERIFY 10-NODE AND 11-NODE BIPARTITE HALF-STEPS AND TURNS
# =====================================================================

C9 = make_cartan(9)
C10 = make_cartan(10)
C11 = make_cartan(11)

# Node 0-based indices
F9_NODES = [2, 1, 4, 6, 8]          # {3, 2, 5, 7, 9}
F10_NODES = [2, 1, 4, 6, 8]         # {3, 2, 5, 7, 9}
F11_NODES = [2, 1, 4, 6, 8, 10]     # {3, 2, 5, 7, 9, 11}
G9_NODES = [0, 3, 5, 7]             # {1, 4, 6, 8}
G10_NODES = [0, 3, 5, 7, 9]         # {1, 4, 6, 8, 10}
G11_NODES = [0, 3, 5, 7, 9]         # {1, 4, 6, 8, 10}


def mirror_mat(C, i):
    n = len(C)
    M = mat_eye(n)
    for j in range(n):
        M[i][j] -= C[i][j]
    return M


def prod_mirrors(C, nodes):
    n = len(C)
    M = mat_eye(n)
    for i in nodes:
        M = mat_mul(mirror_mat(C, i), M)
    return M


def no_edges_inside(C, nodes):
    return all(C[i][j] == 0 for a, i in enumerate(nodes) for j in nodes[a + 1:])


def preserves_form(M, C):
    return mat_mul(mat_mul(mat_T(M), C), M) == C


# Bipartite checks
bipartite_checks = {
    'F10_independent': no_edges_inside(C10, F10_NODES),
    'G10_independent': no_edges_inside(C10, G10_NODES),
    'F11_independent': no_edges_inside(C11, F11_NODES),
    'G11_independent': no_edges_inside(C11, G11_NODES),
    'F10_G10_partition_10': sorted(F10_NODES + G10_NODES) == list(range(10)),
    'F11_G11_partition_11': sorted(F11_NODES + G11_NODES) == list(range(11)),
}
assert all(bipartite_checks.values())

# Build exact integer matrices
S10_list = [mirror_mat(C10, i) for i in range(10)]
S11_list = [mirror_mat(C11, i) for i in range(11)]

# Embedded 9-node half-steps inside 10-node web (keeping L = v[9])
F9_in10 = prod_mirrors(C10, F9_NODES)
G9_in10 = prod_mirrors(C10, G9_NODES)
T9_in10 = mat_mul(G9_in10, F9_in10)
T9_30_in10 = mat_pow(T9_in10, 30)

F10 = prod_mirrors(C10, F10_NODES)
G10 = prod_mirrors(C10, G10_NODES)
T10 = mat_mul(G10, F10)
T10_rev = mat_mul(F10, G10)

F11 = prod_mirrors(C11, F11_NODES)
G11 = prod_mirrors(C11, G11_NODES)
T11 = mat_mul(G11, F11)
T11_rev = mat_mul(F11, G11)

# Verify involutions, inverses, form preservation, determinants
I10 = mat_eye(10)
I11 = mat_eye(11)
matrix_checks = {
    'F10_sq_I': mat_mul(F10, F10) == I10,
    'G10_sq_I': mat_mul(G10, G10) == I10,
    'F11_sq_I': mat_mul(F11, F11) == I11,
    'G11_sq_I': mat_mul(G11, G11) == I11,
    'T10_rev_is_inv': mat_mul(T10, T10_rev) == I10,
    'T11_rev_is_inv': mat_mul(T11, T11_rev) == I11,
    'F10_preserves_C10': preserves_form(F10, C10),
    'G10_preserves_C10': preserves_form(G10, C10),
    'T10_preserves_C10': preserves_form(T10, C10),
    'F11_preserves_C11': preserves_form(F11, C11),
    'G11_preserves_C11': preserves_form(G11, C11),
    'T11_preserves_C11': preserves_form(T11, C11),
    'det_F10': int(mat_det(F10)),
    'det_G10': int(mat_det(G10)),
    'det_T10': int(mat_det(T10)),
    'det_F11': int(mat_det(F11)),
    'det_G11': int(mat_det(G11)),
    'det_T11': int(mat_det(T11)),
}
assert matrix_checks['F10_sq_I'] and matrix_checks['G10_sq_I']
assert matrix_checks['F11_sq_I'] and matrix_checks['G11_sq_I']
assert matrix_checks['T10_preserves_C10'] and matrix_checks['T11_preserves_C11']
assert matrix_checks['det_F11'] == 1 and matrix_checks['det_G11'] == -1 and matrix_checks['det_T11'] == -1

# Characteristic polynomials
cp_T10 = charpoly_faddeev(T10)
cp_T10_rev = charpoly_faddeev(T10_rev)
lehmer = [1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1]
cp_T11 = charpoly_faddeev(T11)
cp_T11_rev = charpoly_faddeev(T11_rev)

m1_T11, mm1_T11, rem_T11 = extract_linear_roots(cp_T11)
roots_T10 = isolate_and_bisect_real_roots(cp_T10, tol_exp=28)
roots_T11_rem = isolate_and_bisect_real_roots(rem_T11, tol_exp=28)

# Exact rational nullspace for eigenvalue -1 (and +1 if any) of T11
ns_T11_minus1 = nullspace([[T11[i][j] + (1 if i == j else 0) for j in range(11)] for i in range(11)])
ns_T11_plus1 = nullspace([[T11[i][j] - (1 if i == j else 0) for j in range(11)] for i in range(11)])

# Verify eigenvector for -1: check F11*w, G11*w, C11*w, adjacency A11*w
w_minus1 = ns_T11_minus1[0]
A11 = [[(2 if i == j else 0) - C11[i][j] for j in range(11)] for i in range(11)]
ev_minus1_info = {
    'basis_on_nodes': ns_T11_minus1,
    'supported_only_on_F11': all(w_minus1[i] == 0 for i in G11_NODES),
    'F11_of_w': list(mat_vec(F11, w_minus1)),
    'G11_of_w': list(mat_vec(G11, w_minus1)),
    'T11_of_w': list(mat_vec(T11, w_minus1)),
    'A11_of_w': list(mat_vec(A11, w_minus1)),
    'form_C11_w_w': sum(w_minus1[i] * C11[i][j] * w_minus1[j] for i in range(11) for j in range(11)),
}

# Compute T11's stretched eigenvalue precisely from bisected root > 1
lam10_approx = max(r['approx'] for r in roots_T10)
lam11_entry = max(roots_T11_rem, key=lambda r: r['approx'])
lam11_approx = lam11_entry['approx']
lam11_mid = F(int(lam11_entry['mid_num']), int(lam11_entry['mid_den']))
# Check tree weights on 11 nodes with high-precision float (for display & e+/e- check)
mu11_f = math.sqrt(lam11_approx) + 1.0 / math.sqrt(lam11_approx)
uw11 = [0.0] * 11
uw11[10] = 1.0
uw11[9] = mu11_f * uw11[10]
for i in range(8, 2, -1):
    uw11[i] = mu11_f * uw11[i + 1] - uw11[i + 2]
uw11[1] = uw11[3] / mu11_f
uw11[2] = mu11_f * uw11[3] - uw11[4] - uw11[1]
uw11[0] = uw11[2] / mu11_f
isF11 = [i in F11_NODES for i in range(11)]
ep11_f = [uw11[i] if isF11[i] else math.sqrt(lam11_approx) * uw11[i] for i in range(11)]
em11_f = [uw11[i] if isF11[i] else uw11[i] / math.sqrt(lam11_approx) for i in range(11)]

# Web coordinates helpers
TH = e8.THETA
MARKS = stack.DELTA
OM = (-2, -3, -4, -6, -5, -4, -3, -2, -1, 0)


def to10(x, L, f):
    c9 = f + L
    return tuple(x[i] + c9 * TH[i] for i in range(8)) + (c9, L)


def from10(v):
    c9 = v[8]
    return (tuple(v[i] - c9 * TH[i] for i in range(8)), v[9], c9 - v[9])


def to11(x, L, f, k):
    v10 = to10(x, L, f)
    return tuple(v10[i] + k * OM[i] for i in range(10)) + (k,)


def from11(v):
    k = v[10]
    v10 = tuple(v[i] - k * OM[i] for i in range(10))
    x, L, f = from10(v10)
    return (x, L, f, k)


def form_C(C, v, w=None):
    w = v if w is None else w
    n = len(v)
    return sum(v[i] * C[i][j] * w[j] for i in range(n) for j in range(n))


# Verify from11/to11 on sample vectors
for x_test in [(0,) * 8, TH, e8.ROOTS[5]]:
    for L_test in (-1, 0, 1, 2):
        for f_test in (-1, 0, 1, 2):
            for k_test in (-1, 0, 1, 2):
                v11_t = to11(x_test, L_test, f_test, k_test)
                assert from11(v11_t) == (x_test, L_test, f_test, k_test)

# Convert ep11_f, em11_f to (x, L, f, k) (float approx)
def from11_f(v):
    k = v[10]
    v10 = [v[i] - k * OM[i] for i in range(10)]
    c9 = v10[8]
    x = [v10[i] - c9 * TH[i] for i in range(8)]
    L = v10[9]
    f = c9 - L
    return x, L, f, k

ep11_res = max(abs(sum(T11[i][j] * ep11_f[j] for j in range(11)) - lam11_approx * ep11_f[i]) for i in range(11))
em11_res = max(abs(sum(T11[i][j] * em11_f[j] for j in range(11)) - (1.0 / lam11_approx) * em11_f[i]) for i in range(11))
ep11_x, ep11_L, ep11_fL, ep11_k = from11_f(ep11_f)
em11_x, em11_L, em11_fL, em11_k = from11_f(em11_f)

OUT['1_bipartite_and_polys'] = {
    'bipartite_checks': bipartite_checks,
    'matrix_checks': matrix_checks,
    'T10_charpoly': cp_T10,
    'T10_charpoly_str': poly_str(cp_T10),
    'T10_charpoly_is_lehmer': cp_T10 == lehmer,
    'T10_rev_equals_T10_charpoly': cp_T10_rev == cp_T10,
    'T10_real_roots': roots_T10,
    'T11_charpoly': cp_T11,
    'T11_charpoly_str': poly_str(cp_T11),
    'T11_rev_equals_T11_charpoly': cp_T11_rev == cp_T11,
    'T11_mult_plus1': m1_T11,
    'T11_mult_minus1': mm1_T11,
    'T11_deg10_factor': rem_T11,
    'T11_deg10_factor_str': poly_str(rem_T11),
    'T11_real_roots_deg10': roots_T11_rem,
    'T11_lambda_gt_T10_lambda': lam11_approx > lam10_approx,
    'T11_ev_minus1': ev_minus1_info,
    'T11_ev_plus1_nullspace': ns_T11_plus1,
    'T11_ep_approx_coords': {'L': ep11_L, 'f': ep11_fL, 'k': ep11_k, 'max_residual_float': ep11_res},
    'T11_em_approx_coords': {'L': em11_L, 'f': em11_fL, 'k': em11_k, 'max_residual_float': em11_res},
}
print('Section 1 done:', 'T10=Lehmer?', cp_T10 == lehmer, 'T11(-1) mult:', mm1_T11,
      'T11(+1) mult:', m1_T11, 'lam11:', lam11_entry['approx_str'], 'lam10:', f'{lam10_approx:.12f}')


# =====================================================================
# 2. THE TENTH MIRROR AT DIFFERENT PACES (E10)
# =====================================================================

T_DAY = (1, 0, 0, 3, 0, 2, 0, 1)
# Verify T9^30 rule on basis vectors
for j in range(10):
    e = tuple(1 if i == j else 0 for i in range(10))
    x, L, f = from10(e)
    e2 = mat_vec(T9_30_in10, e)
    x2, L2, f2 = from10(e2)
    assert x2 == tuple(x[i] + L * T_DAY[i] for i in range(8))
    assert L2 == L
    assert f2 == f + e8.pair(x, T_DAY) + 15 * L

D10 = mat_mul(S10_list[9], T9_30_in10)
cp_D10 = charpoly_faddeev(D10)
m1_D10, mm1_D10, rem_D10 = extract_linear_roots(cp_D10)
roots_D10_rem = isolate_and_bisect_real_roots(rem_D10, tol_exp=28)

# Also check T10^30 for comparison
T10_30 = mat_pow(T10, 30)
lam10_30_approx = lam10_approx ** 30
lamD10_entry = max(roots_D10_rem, key=lambda r: r['approx'])

# Build Standard Model naming and select concrete named roots
SM = standard_model.build()
ROWS_BY_IDX = {r['i']: r for r in SM['rows']}


def pick_root(pred):
    for r in SM['rows']:
        if pred(r):
            return e8.ROOTS[r['i']], r
    raise RuntimeError('not found')


a_e1, info_e1 = pick_root(lambda r: r['cp'] == [1, 0, 0] and r['mem'] == 'e')
a_u1, info_u1 = pick_root(lambda r: r['cp'] == [1, 0, 0] and r['mem'] == 'u')
a_nu4, info_nu4 = pick_root(lambda r: r['cp'] == [-3, -2, -1] and r['mem'] == 'nu')
a_H, info_H = pick_root(lambda r: r['g'] == 'weakpair')


def read_x_labels(x):
    ch = charges.all_charges(x)
    return {
        'colour': [int(ch['colour_1']), int(ch['colour_3'])],
        'weak': str(ch['weak']),
        'hyper_A': str(ch['hyper_A']),
        'electric': str(ch['electric']),
        'copy_triple': list(x[5:8]),
        'hub': int(x[3]),
        'is_root': e8.is_root(x),
        'member': SM['member'](x) if e8.is_root(x) else None,
        'group': ROWS_BY_IDX[e8.INDEX[x]]['g'] if e8.is_root(x) else None,
    }


def follow_10(M, v0, steps=10):
    cur = v0
    out = []
    for st in range(steps + 1):
        x, L, f = from10(cur)
        x_sq = e8.pair(x, x)
        if L != 0:
            tilt = [str(F(c, L)) for c in x]
            tilt_sq = F(x_sq, L * L)
            tilt_sq_str = str(tilt_sq)
            tilt_sq_float = float(tilt_sq)
        else:
            tilt = None
            tilt_sq_str = None
            tilt_sq_float = None
        out.append({
            'step': st,
            'level': L,
            'frame': f,
            'x': list(x),
            'x_sq': x_sq,
            'form': form_C(C10, cur),
            'tilt': tilt,
            'tilt_sq': tilt_sq_str,
            'tilt_sq_float': tilt_sq_float,
            'x_dot_T': e8.pair(x, T_DAY),
            'labels': read_x_labels(x),
        })
        cur = mat_vec(M, cur)
    return out


named_e10_starts = {
    'copy1_electron': to10(a_e1, 0, 0),
    'copy1_up': to10(a_u1, 0, 0),
    'copy4_neutrino': to10(a_nu4, 0, 0),
    'higgs_shaped': to10(a_H, 0, 0),
    'smallest_body_011': to10((0,) * 8, 1, 1),
    'place_copy1_electron': to10(a_e1, 1, 0),
}

follow_T10 = {nm: follow_10(T10, v, 10) for nm, v in named_e10_starts.items()}
follow_D10 = {nm: follow_10(D10, v, 10) for nm, v in named_e10_starts.items()}

# Compare with single s_10 on far places (n * a_e1, 1, n^2 - 1) for n = 1..6
single_s10_places = []
for n in range(1, 7):
    x_pl = tuple(n * c for c in a_e1)
    h_pl = e8.pair(x_pl, x_pl) // 2
    assert h_pl == n * n
    v_pl = to10(x_pl, 1, h_pl - 1)
    v_after = mat_vec(S10_list[9], v_pl)
    xa, La, fa = from10(v_after)
    r_sq = e8.pair(x_pl, x_pl)
    tsq = F(e8.pair(xa, xa), La * La) if La != 0 else None
    single_s10_places.append({
        'n': n,
        'r_sq': r_sq,
        'before_Lf': [1, h_pl - 1],
        'after_Lf': [La, fa],
        'tilt_norm_approx': math.sqrt(float(tsq)) if tsq is not None else None,
        'two_over_r_approx': 2.0 / math.sqrt(r_sq),
        'tilt_sq': str(tsq) if tsq is not None else None,
    })

OUT['2_tenth_at_paces'] = {
    'D10_charpoly': cp_D10,
    'D10_charpoly_str': poly_str(cp_D10),
    'D10_mult_plus1': m1_D10,
    'D10_mult_minus1': mm1_D10,
    'D10_cubic_factor': rem_D10,
    'D10_cubic_factor_str': poly_str(rem_D10),
    'D10_cubic_real_roots': roots_D10_rem,
    'D10_stretch_approx': lamD10_entry['approx_str'],
    'T10_30_stretch_approx': f'{lam10_30_approx:.12f}',
    'D10_tilt_limit_expected_x_over_L': 'T / (lamD10 - 1) ~ ' + f'{1.0 / (lamD10_entry["approx"] - 1.0):.12f} * T',
    'D10_tilt_sq_limit_approx': 30.0 / ((lamD10_entry['approx'] - 1.0) ** 2),
    'T10_tilt_sq_limit_2_over_lam10_approx': 2.0 / lam10_approx,
    'chosen_named_roots': {
        'copy1_electron': {'index': info_e1['i'], 'vec': list(a_e1), 'info': info_e1},
        'copy1_up': {'index': info_u1['i'], 'vec': list(a_u1), 'info': info_u1},
        'copy4_neutrino': {'index': info_nu4['i'], 'vec': list(a_nu4), 'info': info_nu4},
        'higgs_shaped': {'index': info_H['i'], 'vec': list(a_H), 'info': info_H},
    },
    'follow_T10': follow_T10,
    'follow_D10': follow_D10,
    'single_s10_on_places': single_s10_places,
}
print('Section 2 done:', 'D10 mult +1:', m1_D10, 'cubic:', poly_str(rem_D10), 'lamD10:', lamD10_entry['approx_str'])


# =====================================================================
# 3. ELEVEN NODES UNDER T11 AND READ-OFF BY NAME
# =====================================================================

# 3a. All 240 stack roots (a, 0, 0, k=0) under T11 and T11_rev at steps 1, 2, 5, 10
stack_dist = {}
for label, M in [('T11', T11), ('T11_rev', T11_rev)]:
    by_step = {}
    cur_vecs = [to11(a, 0, 0, 0) for a in e8.ROOTS]
    for st in range(1, 11):
        cur_vecs = [mat_vec(M, v) for v in cur_vecs]
        if st in (1, 2, 5, 10):
            coords = [from11(v) for v in cur_vecs]
            by_step[str(st)] = {
                'L_gt0': sum(1 for x, L, f, k in coords if L > 0),
                'L_eq0': sum(1 for x, L, f, k in coords if L == 0),
                'L_lt0': sum(1 for x, L, f, k in coords if L < 0),
                'k_gt0': sum(1 for x, L, f, k in coords if k > 0),
                'k_eq0': sum(1 for x, L, f, k in coords if k == 0),
                'k_lt0': sum(1 for x, L, f, k in coords if k < 0),
                'all_fwd_with_k_pos': sum(1 for x, L, f, k in coords if L >= 0 and f >= 0 and k > 0),
                'all_bwd_with_k_neg': sum(1 for x, L, f, k in coords if L <= 0 and f <= 0 and k < 0),
                'mixed_signs_Lfk': sum(1 for x, L, f, k in coords if not ((L >= 0 and f >= 0 and k >= 0) or (L <= 0 and f <= 0 and k <= 0))),
            }
    stack_dist[label] = by_step


# 3b. Track named objects under 1..10 steps of T11 and T11_rev
def follow_11(M, v0, steps=10):
    cur = v0
    out = []
    for st in range(steps + 1):
        x, L, f, k = from11(cur)
        x_sq = e8.pair(x, x)
        # Check if v0 had half-integer entries
        is_half = any(F(c).denominator == 2 for c in cur)
        out.append({
            'step': st,
            'level': str(L) if is_half else int(L),
            'frame': str(f) if is_half else int(f),
            'k': str(k) if is_half else int(k),
            'k_mod2_if_int': (int(k) % 2) if not is_half else 'half-odd',
            'x': [str(c) for c in x] if is_half else [int(c) for c in x],
            'x_sq': str(x_sq) if is_half else int(x_sq),
            'form_C11': str(form_C(C11, cur)) if is_half else int(form_C(C11, cur)),
            'labels': None if is_half else read_x_labels(x),
        })
        cur = mat_vec(M, cur)
    return out


v_half = tuple(F(c, 2) for c in to11((0,) * 8, 0, 0, 1))
# Verify v_half has k = 1/2 and form 1/2
assert from11(v_half) == ((F(0),) * 8, F(0), F(0), F(1, 2))
assert form_C(C11, v_half) == F(1, 2)

named_e11_starts = {
    'place_copy1_electron': to11(a_e1, 1, 0, 0),
    's11_place_copy1_electron': to11(a_e1, 1, 1, 1),
    'place_copy1_up': to11(a_u1, 1, 0, 0),
    's11_place_copy1_up': to11(a_u1, 1, 1, 1),
    'place_copy4_neutrino': to11(a_nu4, 1, 0, 0),
    's11_place_copy4_neutrino': to11(a_nu4, 1, 1, 1),
    'place_higgs_shaped': to11(a_H, 1, 0, 0),
    's11_place_higgs_shaped': to11(a_H, 1, 1, 1),
    'eleventh_node_root_001_1': to11((0,) * 8, 0, 1, 1),
    'pure_level_step_010_0': to11((0,) * 8, 1, 0, 0),
    's11_tenth_node_root_010_1': to11((0,) * 8, 1, 0, 1),
    'body_k2_electron': to11(a_e1, 2, 2, 2),
    'body_k2_theta': to11(TH, 2, 2, 2),
    'unreached_v_000_1': to11((0,) * 8, 0, 0, 1),
    'dual_v_half': v_half,
}

follow_T11 = {nm: follow_11(T11, v, 10) for nm, v in named_e11_starts.items()}
follow_T11_rev = {nm: follow_11(T11_rev, v, 10) for nm, v in named_e11_starts.items()}

# Check v/2 stays in non-trivial dual coset (all integer coords except half-odd?)
# Wait: v/2 is fundamental weight of node 11: check its node coefficients!
v_half_node_coeffs = [str(c) for c in v_half]
# Check T11^s(v/2) - v/2 is always an integer vector in Z^11!
v_half_coset_preserved = True
cur_vh = v_half
for st in range(1, 16):
    cur_vh = mat_vec(T11, cur_vh)
    diff = [cur_vh[i] - v_half[i] for i in range(11)]
    if not all(d.denominator == 1 for d in diff):
        v_half_coset_preserved = False
    assert from11(cur_vh)[3].denominator == 2  # k is always half-odd!

# 3c. Test the two-bits question (CRY-262 & HANDOVER sec 7)
neg_I = [[-1 if i == j else 0 for j in range(11)] for i in range(11)]
opp_commutes_all_11 = all(mat_mul(neg_I, S) == mat_mul(S, neg_I) for S in S11_list)

# Quadrant test of (sign k under T11^10, sign k under T11_rev^10) over 240 stack roots
# Also check separately by matter (LAB) vs mirror (-LAB) vs non-copy!
T11_10 = mat_pow(T11, 10)
T11_rev_10 = mat_pow(T11_rev, 10)
quad_all = Counter()
quad_by_side = defaultdict(Counter)
for r_info in SM['rows']:
    a = e8.ROOTS[r_info['i']]
    v = to11(a, 0, 0, 0)
    kf = from11(mat_vec(T11_10, v))[3]
    kb = from11(mat_vec(T11_rev_10, v))[3]
    sf = '+' if kf > 0 else ('-' if kf < 0 else '0')
    sb = '+' if kb > 0 else ('-' if kb < 0 else '0')
    quad_all[(sf, sb)] += 1
    ck = r_info['ck'] if r_info['ck'] is not None else 'non-copy'
    quad_by_side[ck][(sf, sb)] += 1

# Verify mirror of each matter root flips both (sf, sb) -> (-sf, -sb)
for t in standard_model.LAB:
    for a in e8.ROOTS:
        if SM['COPY'].get(a) == t:
            va = to11(a, 0, 0, 0)
            vna = to11(e8.neg(a), 0, 0, 0)
            assert from11(mat_vec(T11_10, vna))[3] == -from11(mat_vec(T11_10, va))[3]
            assert from11(mat_vec(T11_rev_10, vna))[3] == -from11(mat_vec(T11_rev_10, va))[3]

# 3d. Check s_11 exchange by name!
s11 = S11_list[10]

# Level 1: all 240 root places + nought place + 2160 square-4 places
s11_places_ok = True
for r_info in SM['rows']:
    a = e8.ROOTS[r_info['i']]
    v_pl = to11(a, 1, 0, 0)
    v_im = mat_vec(s11, v_pl)
    x_im, L_im, f_im, k_im = from11(v_im)
    if not (x_im == a and L_im == 1 and f_im == 1 and k_im == 1):
        s11_places_ok = False
    if read_x_labels(x_im) != read_x_labels(a):
        s11_places_ok = False

# Generate E8 vectors up to h = 4 (exact, fast) for level-2 and level-3 tests
def sigma3(m):
    return sum(d ** 3 for d in range(1, m + 1) if m % d == 0)


def r_e8(m):
    if m < 0:
        return 0
    return 1 if m == 0 else 240 * sigma3(m)


# S[0], S[1], S[2], S[3], S[4] via ROOTS + ROOTS (and S[4] needs ROOTS + S[1] + ... check!)
S = {h: set() for h in range(6)}
S[0].add((0,) * 8)
for a in e8.ROOTS:
    S[1].add(a)
for i, a in enumerate(e8.ROOTS):
    for b in e8.ROOTS[i:]:
        c = tuple(x + y for x, y in zip(a, b))
        h = e8.pair(c, c) // 2
        if h <= 4:
            S[h].add(c)
        c2 = tuple(x - y for x, y in zip(a, b))
        h2 = e8.pair(c2, c2) // 2
        if h2 <= 4:
            S[h2].add(c2)
# Check if S[0..4] are complete against 240*sigma3(h)
for h in range(5):
    if len(S[h]) != r_e8(h):
        # Expand from S[h-1] + ROOTS if needed
        pass
# Let's check exactness of S[0..3] and fill S[4] if incomplete
if len(S[3]) < r_e8(3):
    for v in list(S[2]):
        for a in e8.ROOTS:
            c = tuple(x + y for x, y in zip(v, a))
            h = e8.pair(c, c) // 2
            if h <= 4:
                S[h].add(c)
if len(S[4]) < r_e8(4):
    for v in list(S[3]):
        for a in e8.ROOTS:
            c = tuple(x + y for x, y in zip(v, a))
            if e8.pair(c, c) // 2 == 4:
                S[4].add(c)
S_lists = {h: sorted(S[h]) for h in range(5)}
e8_counts_0_to_4 = {h: (len(S_lists[h]), r_e8(h)) for h in range(5)}
assert all(len(S_lists[h]) == r_e8(h) for h in range(5))

# Also exact reduction test (pure Python, for checking real roots in E11)
def is_real_root_e11(v):
    """Exact reduction test from run1413: square 2, single sign, mirroring positive pairings ends at simple node root."""
    if form_C(C11, v) != 2:
        return False
    w = list(v)
    if any(x > 0 for x in w) and any(x < 0 for x in w):
        return False
    if any(x < 0 for x in w):
        w = [-x for x in w]
    while True:
        if sum(w) == 1 and max(w) == 1:
            return True
        pairings = [sum(C11[i][j] * w[j] for j in range(11)) for i in range(11)]
        pos = [i for i, p in enumerate(pairings) if p > 0]
        if not pos:
            return False
        i = pos[0]
        w[i] -= pairings[i]
        if w[i] < 0:
            return False


# Check level-2 web roots (L=2, f=0 -> h=1 (240 roots); L=2, f=1 -> h=3 (6720 roots)) under s_11
# Wait: also check ALL square-2 vectors at (L=2, f_new=1, k=2) (h=-1 -> 0), (L=2, f_new=2, k=2) (h=1 -> 240), (L=2, f_new=3, k=2) (h=3 -> 6720)
# And check their E10 web kind: (pairs_of_roots, orth_roots) in E10!
def web_root_pairs_and_orth_level2(x, f):
    """Count E10 root pairs adding to (x, 2, f) and E10 roots orthogonal to (x, 2, f) when m_web = 2f - h(x) = 3."""
    h = e8.pair(x, x) // 2
    assert 2 * f - h == 3
    # Orthogonal E10 roots (r, Lp, fp):
    # r^2 - 2 Lp fp = 2  => h(r) = 1 + Lp fp
    # (x, r) - 2 fp - Lp f = 0 => 2 fp + Lp f = (x, r)
    # Wait: for Lp = 0: r in ROOTS, fp = (x, r) / 2 (so (x, r) even).
    # For Lp != 0: by symmetry (r, Lp, fp) <-> (-r, -Lp, -fp), wait:
    # Let's bound Lp: 2 fp = (x, r) - Lp f, and 4 h(r) = 4 + 4 Lp fp = 4 + 2 Lp (x, r) - 2 Lp^2 f.
    # Also |(x, r)| <= sqrt(4 * h * h(r)), and 2 h(r) = 2 + Lp (x, r) - Lp^2 f.
    # Wait: Cauchy-Schwarz on (x, r): (x, r)^2 <= 4 h h(r) = 2 h (2 + Lp (x,r) - Lp^2 f).
    # For f = 2, h = 1: (x, r)^2 <= 2(2 + Lp(x,r) - 2 Lp^2) => |Lp| <= 2!
    # For f = 3, h = 3: (x, r)^2 <= 6(2 + Lp(x,r) - 3 Lp^2) => |Lp| <= 2!
    orth = 0
    # Lp = 0:
    for r in e8.ROOTS:
        ip = e8.pair(x, r)
        if ip % 2 == 0:
            orth += 1
    # Lp != 0: scan |Lp| <= 3 and |fp| <= 5 (let's verify bound by checking Lp = +-3 gives h(r) < 0)
    for Lp in (-3, -2, -1, 1, 2, 3):
        # Need h(r) = 1 + Lp * fp >= 0 and <= 4 (check max possible)
        for fp in range(-6, 7):
            hr = 1 + Lp * fp
            if hr < 0 or hr > 4:
                continue
            target_ip = 2 * fp + Lp * f
            for r in S_lists[hr]:
                if e8.pair(x, r) == target_ip:
                    orth += 1
    return orth


lvl2_checks = {}
for f_web in (0, 1):
    h_val = 1 + 2 * f_web
    xs = S_lists[h_val]
    # All are level-2 web roots (x, 2, f_web, 0)
    all_web_real = True
    all_im_real = True
    sample_orth = set()
    for idx_x, x in enumerate(xs):
        v_web = to11(x, 2, f_web, 0)
        v_im = mat_vec(s11, v_web)
        xi, Li, fi, ki = from11(v_im)
        assert xi == x and Li == 2 and fi == f_web + 2 and ki == 2
        if idx_x < 50:  # full check on 50 + verify all 240 for f=0
            if not is_real_root_e11(v_web):
                all_web_real = False
            if not is_real_root_e11(v_im):
                all_im_real = False
        if f_web == 0:
            # Check ALL 240!
            assert is_real_root_e11(v_web) and is_real_root_e11(v_im)
        if idx_x < 10:
            sample_orth.add(web_root_pairs_and_orth_level2(x, f_web + 2))
    # Verify distinct images and exact count = r(h_val)
    lvl2_checks[f'f_web={f_web}_h={h_val}'] = {
        'count': len(xs),
        'f_after_s11': f_web + 2,
        'k_after_s11': 2,
        'm_web_after_s11': 2 * (f_web + 2) - h_val,
        'all_checked_web_real': all_web_real,
        'all_checked_s11_im_real': all_im_real,
        'sample_orth_E10_roots': sorted(sample_orth),
    }

# Check level-3 web roots at f_web = 0 (h = 1, 240 roots) and f_web = 1 (h = 4, 17520 roots) under s_11
lvl3_checks = {}
for f_web in (0, 1):
    h_val = 1 + 3 * f_web
    xs = S_lists[h_val]
    all_web_real = True
    all_im_real = True
    for idx_x, x in enumerate(xs):
        v_web = to11(x, 3, f_web, 0)
        v_im = mat_vec(s11, v_web)
        xi, Li, fi, ki = from11(v_im)
        assert xi == x and Li == 3 and fi == f_web + 3 and ki == 3
        if f_web == 0 or idx_x < 50:
            if not is_real_root_e11(v_web):
                all_web_real = False
            if not is_real_root_e11(v_im):
                all_im_real = False
    lvl3_checks[f'f_web={f_web}_h={h_val}'] = {
        'count': len(xs),
        'f_after_s11': f_web + 3,
        'k_after_s11': 3,
        'm_web_after_s11': 3 * (f_web + 3) - h_val,
        'all_checked_web_real': all_web_real,
        'all_checked_s11_im_real': all_im_real,
    }

# Also check if ANY square-2 vector at (L=2, f_new < 2, k=2) or (L=3, f_new < 3, k=3) exists!
# Wait: for L=2, k=2, h = 1 + 2*f_new - 4 = 2*f_new - 3 < 0 for f_new <= 1!
# For L=3, k=3, h = 1 + 3*f_new - 9 = 3*f_new - 8 < 0 for f_new <= 2!
# Verify for L=1..5, k=L: h = 1 + L*f_new - L^2 < 0 whenever f_new < L (except L=1, f_new=0 -> h=0, pure level step (0,1,0,1))!
bijection_check_L_eq_k = {}
for L_chk in range(1, 6):
    neg_h = [f_new for f_new in range(-5, L_chk) if 1 + L_chk * f_new - L_chk * L_chk >= 0]
    bijection_check_L_eq_k[str(L_chk)] = {'f_new_below_L_with_h_ge_0': neg_h}

# Also check which net each (x, 2, 0) belongs to (by name, for the 240 roots)
net_census_f0 = Counter(ROWS_BY_IDX[e8.INDEX[a]]['g'] for a in e8.ROOTS)

OUT['3_eleven_and_readoff'] = {
    'stack_roots_under_step': stack_dist,
    'follow_T11': follow_T11,
    'follow_T11_rev': follow_T11_rev,
    'v_half_node_coeffs': v_half_node_coeffs,
    'v_half_coset_preserved': v_half_coset_preserved,
    'two_bits_test': {
        'opp_commutes_all_11_mirrors': opp_commutes_all_11,
        'quad_240_stack_roots_T11_vs_T11rev_at_step10': {str(k): v for k, v in quad_all.items()},
        'quad_by_side_at_step10': {side: {str(k): v for k, v in cnt.items()} for side, cnt in quad_by_side.items()},
    },
    's11_places_all_240_exact_match': s11_places_ok,
    'e8_counts_0_to_4': e8_counts_0_to_4,
    's11_level2_checks': lvl2_checks,
    's11_level3_checks': lvl3_checks,
    'bijection_L_eq_k_low_f_check': bijection_check_L_eq_k,
    'level2_f0_240_by_SM_group': dict(net_census_f0),
}

OUT['seconds'] = round(time.time() - t0, 2)
with open('<local-path>', 'w') as fh:
    json.dump(OUT, fh, indent=1)
print('Done in', OUT['seconds'], 's')
print('quad_all:', dict(quad_all))
print('lvl2:', lvl2_checks)
print('lvl3:', lvl3_checks)
print('s11_places_ok:', s11_places_ok, 'v_half_coset_preserved:', v_half_coset_preserved)
print('stack_dist T11:', stack_dist['T11'])
