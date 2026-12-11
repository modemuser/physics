"""run2168: E17 = E8 + E8' + Z t.  The three E8s (first; E8' orthogonal to t; the rational E8'' orthogonal to N on the
nine links), the turn of seventeen reflections, the 126 four-link stages, and the ladder of orthogonal E8s to n = 40.
Exact integers / Fractions / sympy rationals (floats only inside the short-vector search, every vector re-checked exactly).
Run: PYTHONPATH=. .venv/bin/python sims/run2168/run.py > sims/run2168/out.txt
"""
import sys, os, json, itertools, collections, time
from fractions import Fraction as Fr
from math import isqrt, gcd, sqrt
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
import numpy as np
import sympy as sp
from physics import e8, tick, spacetime

C = collections.Counter
RES = {}; FAILS = []
T0 = time.time()
def check(key, cond, detail=''):
    print(('OK   ' if cond else 'FAIL ') + key + ((' | ' + str(detail)) if detail != '' else ''), flush=True)
    RES[key] = {'ok': bool(cond), 'detail': str(detail)}
    if not cond: FAILS.append(key)
def note(key, val):
    print('     ' + key + ' : ' + str(val), flush=True); RES[key] = {'note': str(val)}
def say(*a): print(*a, flush=True)

# ---------------------------------------------------------------- the links' lattice: Z^k, <a,b> = a.b - A B
def q(a, b): return sum(x * y for x, y in zip(a, b)) - sum(a) * sum(b)
def add(a, b, c=1): return tuple(x + c * y for x, y in zip(a, b))
def scal(c, a): return tuple(c * x for x in a)
def sols(m, s, qq):
    out = []
    def rec(pre, m_, s_, q_):
        if m_ == 0:
            if s_ == 0 and q_ == 0: out.append(tuple(pre))
            return
        if s_ * s_ > m_ * q_: return
        b = isqrt(q_)
        for x in range(-b, b + 1): rec(pre + [x], m_ - 1, s_ - x, q_ - x * x)
    rec([], m, s, qq)
    return out
def e8_products(vs, form=q):
    """True iff every vector has products 2 (1), 1 (56), 0 (126), -1 (56), -2 (1) with the set: the 240 roots of E8."""
    want = C({2: 1, 1: 56, 0: 126, -1: 56, -2: 1})
    return len(vs) == 240 and all(C(form(v, w) for w in vs) == want for v in vs)
def rootsys(vecs, form=q):
    n = len(vecs)
    if n == 0: return 'none'
    pos = {v: i for i, v in enumerate(vecs)}
    adj = [[j for j in range(n) if j != i and form(vecs[i], vecs[j]) != 0] for i in range(n)]
    seen = set(); comps = []
    for i in range(n):
        if i in seen: continue
        st = [i]; comp = set()
        while st:
            x = st.pop()
            if x in comp: continue
            comp.add(x); st.extend(adj[x])
        seen |= comp
        rk = sp.Matrix([list(vecs[x]) for x in comp]).rank(); cnt = len(comp); cands = []
        if cnt == rk * (rk + 1): cands.append('A%d' % rk)
        if rk >= 4 and cnt == 2 * rk * (rk - 1): cands.append('D%d' % rk)
        if (rk, cnt) == (6, 72): cands = ['E6']
        if (rk, cnt) == (7, 126): cands = ['E7']
        if (rk, cnt) == (8, 240): cands = ['E8']
        comps.append(cands[0] if len(cands) == 1 else '?(rank %d, %d roots)' % (rk, cnt))
    return ' + '.join(sorted(comps))
def int_kernel(rows, n):
    """saturated Z-basis of {x in Z^n : row.x = 0 for every row} (integer column reduction)."""
    A = [list(map(int, r)) for r in rows]
    U = [[int(i == j) for j in range(n)] for i in range(n)]
    col = 0
    for i in range(len(A)):
        while True:
            nz = [j for j in range(col, n) if A[i][j] != 0]
            if len(nz) <= 1: break
            nz.sort(key=lambda j: abs(A[i][j])); p = nz[0]
            for j in nz[1:]:
                f = A[i][j] // A[i][p]
                for row in A: row[j] -= f * row[p]
                for row in U: row[j] -= f * row[p]
        nz = [j for j in range(col, n) if A[i][j] != 0]
        if nz:
            p = nz[0]
            for row in A: row[col], row[p] = row[p], row[col]
            for row in U: row[col], row[p] = row[p], row[col]
            col += 1
    return [tuple(U[i][j] for i in range(n)) for j in range(col, n)]
def hnf_rows(rows, n):
    """row-echelon Z-basis of the lattice spanned by integer rows."""
    A = [list(map(int, r)) for r in rows if any(r)]
    basis = []; c = 0
    while A and c < n:
        A = [r for r in A if any(r)]
        col = [r for r in A if r[c] != 0]
        if not col: c += 1; continue
        while len(col) > 1:
            col.sort(key=lambda r: abs(r[c])); p = col[0]
            for r in col[1:]:
                f = r[c] // p[c]
                for j in range(n): r[j] -= f * p[j]
            col = [r for r in col if r[c] != 0]
        p = col[0]; basis.append(tuple(p)); A = [r for r in A if r is not p and any(r)]; c += 1
    return basis
def gram(B, form=q): return [[form(a, b) for b in B] for a in B]
def idet(M): return int(sp.Matrix(M).det())
def lll_gram(B, form=q):
    """LLL-reduce a basis B (tuples) of a positive definite lattice for the given form; exact Fractions."""
    B = [tuple(b) for b in B]; n = len(B)
    def gs():
        mu = [[Fr(0)] * n for _ in range(n)]; d = [Fr(0)] * n; G = gram(B, form)
        for i in range(n):
            for j in range(i):
                mu[i][j] = (G[i][j] - sum(mu[i][l] * mu[j][l] * d[l] for l in range(j))) / d[j]
            d[i] = G[i][i] - sum(mu[i][l] ** 2 * d[l] for l in range(i))
        return mu, d
    k = 1; mu, d = gs()
    while k < n:
        for j in range(k - 1, -1, -1):
            r = round(mu[k][j])
            if r:
                B[k] = add(B[k], B[j], -r)
                for l in range(j): mu[k][l] -= r * mu[j][l]
                mu[k][j] -= r
        if d[k] >= (Fr(3, 4) - mu[k][k - 1] ** 2) * d[k - 1]: k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]; mu, d = gs(); k = max(k - 1, 1)
    return B
def short_vectors(B, bound=2, form=q):
    """all lattice vectors x in span_Z(B) with form(x,x) == bound (positive definite), Fincke-Pohst after LLL; exact re-check."""
    B = lll_gram(B, form); n = len(B); G = np.array(gram(B, form), dtype=float)
    L = np.linalg.cholesky(G)           # G = L L^T ; norm = sum_i (sum_j>=i x_j L[j][i])^2
    out = []; x = [0] * n
    def rec(i, rem):
        if i < 0:
            v = tuple(sum(x[j] * B[j][c] for j in range(n)) for c in range(len(B[0])))
            if form(v, v) == bound: out.append(v)
            return
        s = sum(x[j] * L[j][i] for j in range(i + 1, n)); r = sqrt(max(rem, 0.0)) + 1e-9
        lo = int(np.ceil((-r - s) / L[i][i])); hi = int(np.floor((r - s) / L[i][i]))
        for xi in range(lo, hi + 1):
            x[i] = xi; y = (xi * L[i][i] + s) ** 2
            if y <= rem + 1e-9: rec(i - 1, rem - y)
        x[i] = 0
    rec(n - 1, bound + 1e-9)
    return out

# ================================================================ 1. the three E8s at E17
say('== 1. the three E8s at E17  (M_17 = Z^9 on the nine links, <a,b> = a.b - AB)')
K = 9
n_ = [tuple(int(i == j) for j in range(K)) for i in range(K)]
N = (1,) * K
t = (-5, -5) + (3,) * 7
check('1a t = (-5,-5,3^7): <t,t> = -8, <N,N> = -72, <t,N> = -88, <t,n_i> = -16 (i = 1,2), -8 (else): t.M_17 = 8Z',
      q(t, t) == -8 and q(N, N) == -72 and q(t, N) == -88 and [q(t, x) for x in n_] == [-16, -16] + [-8] * 7)
E1 = []
for A in range(-8, 9):
    for a1 in range(-9, 10):
        a2 = -A - a1
        qr = 2 + A * A - a1 * a1 - a2 * a2
        if qr < 0: continue
        for rest in sols(7, 2 * A, qr): E1.append((a1, a2) + rest)
lev = C(sum(v) for v in E1)
check("1b E8' = roots of M_17 orthogonal to t = {a : 2(a_1+a_2) + a_3+..+a_9 = 0, norm 2}: 240 with E8's products; by level A: 44, 42, 35, 14, 7 (A = 0, +-1, .., +-4)",
      e8_products(E1) and all(q(v, t) == 0 for v in E1) and [lev[i] for i in range(0, 5)] == [44, 42, 35, 14, 7] and all(lev[i] == lev[-i] for i in range(5)), sorted(lev.items()))
note("1b examples of E8' roots by level", {A: next(v for v in E1 if sum(v) == A) for A in range(0, 5)})
third = Fr(1, 3)
steps = [add(n_[i], n_[j], -1) for i in range(K) for j in range(K) if i != j]
tri = []
for S in itertools.combinations(range(K), 3):
    v = tuple(Fr(int(i in S)) - third for i in range(K)); tri += [v, scal(-1, v)]
E2 = [tuple(Fr(x) for x in v) for v in steps] + tri
check("1c E8'' = 72 steps n_i - n_j and 168 vectors +-(n_i+n_j+n_k - N/3): 240 of norm 2, E8's products, all orthogonal to N; coordinates in Z/3 only (denominators 1 and 3); lattice members exactly the 72 steps (A8, index 3)",
      e8_products(E2) and all(q(v, N) == 0 for v in E2) and {Fr(x).denominator for v in E2 for x in v} == {1, 3}
      and sum(1 for v in E2 if all(x.denominator == 1 for x in v)) == 72)
common = [v for v in E1 if tuple(Fr(x) for x in v) in set(E2)]
check("1d E8' and E8'' share exactly 44 roots, an A6 + A1 (steps among links 3..9 and +-(n_1 - n_2)); no triple is orthogonal to t",
      len(common) == 44 and rootsys(common) == 'A1 + A6' and not any(q(v, t) == 0 for v in tri), rootsys(common))
nu0 = (7, 7) + (-4,) * 7
tau0 = tuple(Fr(3, 8) * (Fr(x) - Fr(11, 9)) for x in t)
check("1e N = 8 nu_0 + 11 t with nu_0 = (7,7,-4^7) in E8', norm 14;  t = (8/3) tau_0 + (11/9) N with tau_0 = (-7/3,-7/3,(2/3)^7) in E8'', norm 14; both orthogonal to the common A6 + A1",
      add(scal(8, nu0), scal(11, t)) == N and q(nu0, nu0) == 14 and q(nu0, t) == 0 and 2 * (nu0[0] + nu0[1]) + sum(nu0[2:]) == 0
      and tau0 == (Fr(-7, 3),) * 2 + (Fr(2, 3),) * 7 and q(tau0, tau0) == 14 and q(tau0, N) == 0 and sum(tau0) == 0
      and all(q(nu0, v) == 0 and q(tau0, v) == 0 for v in common))
note("1e so each of E8', E8'' is A6 + A1 + <14> glued (det 7 x 2 x 14 = 14^2, index 14); the common lattice is A6 + A1 = the orthogonal complement of nu_0 in E8' and of tau_0 in E8'' (by hand: a root lattice of the same rank and determinant 14 inside it)", '')
ch = Fr(q(t, N) ** 2, q(t, t) * q(N, N))
check('1f the two time axes: cosh^2(eta) = <t,N>^2 / (<t,t><N,N>) = 121/9: cosh eta = 11/3, sinh eta = 4 sqrt7/3, tanh eta = 4 sqrt7/11, sech eta = 3/11, tanh^2(eta/2) = 4/7 (not rational: no clean u)',
      ch == Fr(121, 9) and Fr(Fr(11, 3) - 1, Fr(11, 3) + 1) == Fr(4, 7), ch)
d0 = (-2, -2) + (1,) * 7
def refl(v, d):
    c = Fr(2 * q(v, d), q(d, d)); return tuple(Fr(x) - c * y for x, y in zip(v, d))
E1set = {tuple(Fr(x) for x in v) for v in E1}
img = [refl(v, d0) for v in E2]
check("1g the reflection r in d = N/3 - t ~ (-2,-2,1^7) (norm 6): r(N/3) = t, r(tau_0) = nu_0, and r carries the 240 vectors of E8'' ONTO the 240 roots of E8'",
      q(d0, d0) == 6 and refl(scal(third, N), d0) == tuple(Fr(x) for x in t) and refl(tau0, d0) == tuple(Fr(x) for x in nu0) and set(img) == E1set)
kinds = C()
for v, w in zip(E2, img):
    kd = 'edge' if all(x.denominator == 1 for x in v) else 'triangle'
    kinds[(kd, 'fixed' if v == w else 'moved', abs(int(sum(w))))] += 1
note("1g edges and triangles of the nine links -> E8' roots by |level|: (kind, fixed or moved, |A|): count", sorted(kinds.items()))
img2 = [refl(refl(v, tau0), d0) for v in E2]
check("1g the other isometry of the (t, N) plane with N/3 -> t (the boost of rapidity eta, tau_0 -> -nu_0) does NOT carry E8'' to E8'",
      refl(refl(scal(third, N), tau0), d0) == tuple(Fr(x) for x in t) and set(img2) != E1set, 'roots landing in E8\': %d of 240' % len(set(img2) & E1set))
note('1g r is not an isometry of M_17: <n_i, d> = -5, -2 are not multiples of 3 (r x = x - (<x,d>/3) d)', [q(x, d0) for x in n_])
# the lattice E8' + E8''
gens = [scal(3, v) for v in E1] + [tuple(int(3 * x) for x in v) for v in E2]
H = hnf_rows(gens, K); dH = idet([list(r) for r in H])
def inlat(v, Hb):
    v = list(v)
    for r in Hb:
        p = next(i for i, x in enumerate(r) if x)
        if v[p] % r[p]: return False
        f = v[p] // r[p]; v = [x - f * y for x, y in zip(v, r)]
    return not any(v)
contains_M = all(inlat(scal(3, x), H) for x in n_)
idx = Fr(3 ** K, abs(dH))
H9 = [tuple(3 * y for y in r) for r in H]      # a basis of 9 L
glue = tuple(int(3 * x_) for x_ in tri[0])
check("1h L = E8' + E8'' (Z-span of the 480 vectors): rank 9, L = M_17 + Z (n_1+n_2+n_3 - N/3), index 3 over M_17 (det L = -8/9); t and N/3 are in L, t/3 and N/9 are not; L is not an integral lattice (<n_i, triple> is in Z/3), so it does not split as E8'' + a line",
      len(H) == 9 and contains_M and idx == 3 and inlat(glue, H) and inlat(scal(3, N), H9) and inlat(scal(9, t), H9) and not inlat(scal(3, t), H9) and not inlat(N, H9)
      and {Fr(q(n_[0], v)).denominator for v in tri} == {3}, 'index [L : M_17] = %s' % idx)
note("1h M_17 = E8' + Z t (CRY-1902) is inside L; E8'' cut M_17 = A8 (index 3 in E8''); E8' cut E8'' = A6 + A1 (index 14 x ... in each: det 14)", '')
note("1h the 36 images of t under the permutations of the links give 36 lattices E8'_(ij); E8'' is the same for all (it is fixed by S9)", '')

# ================================================================ 2. the turn of E17
say('\n== 2. the turn c_17 = (tick, standard order) then s_10..s_17, on E17 = E8 + M_17 (split basis: 8 simple roots, 9 links)')
n17 = 17
C17 = sp.Matrix(spacetime.cartan(n17)); Lk = spacetime.null_links(n17)
Bm = sp.zeros(n17, n17)
for i in range(8): Bm[i, i] = 1
for j in range(9):
    for i in range(n17): Bm[i, 8 + j] = Lk[j][i]
assert abs(Bm.det()) == 1
G17 = Bm.T * C17 * Bm; Bi = Bm.inv()
C8 = sp.Matrix(e8.CARTAN.tolist())
assert G17[:8, :8] == C8 and G17[:8, 8:].is_zero_matrix and G17[8:, 8:] == sp.Matrix(9, 9, lambda i, j: 0 if i == j else -1)
def srefl(node):
    e = sp.zeros(n17, 1); e[node - 1] = 1
    return Bi * (sp.eye(n17) - e * (e.T * C17)) * Bm
SX = {i: srefl(i) for i in range(1, n17 + 1)}
STD = list(tick.STANDARD_ORDER)
Tm = sp.eye(n17)
for i in STD + list(range(10, n17 + 1)): Tm = SX[9 if i == 0 else i] * Tm
Wstd = sp.Matrix(np.array(tick.tick_matrix()).tolist())
assert Tm.T * G17 * Tm == G17 and Tm[:8, :8] == Wstd
x = sp.symbols('x')
cp = sp.factor_list(Tm.charpoly(x).as_expr())
note('2a characteristic polynomial of c_17, factors (degree, multiplicity)', [(sp.Poly(f, x).degree(), m, str(f) if sp.Poly(f, x).degree() <= 4 else 'deg %d' % sp.Poly(f, x).degree()) for f, m in cp[1]])
big = max(cp[1], key=lambda fm: sp.Poly(fm[0], x).degree())[0]
rts = sp.Poly(big, x).nroots(n=20)
lam = max(abs(complex(r)) for r in rts); onc = sum(1 for r in rts if abs(abs(complex(r)) - 1) < 1e-9)
cyc = [f for f, m in cp[1] if sp.Poly(f, x).degree() <= 2]
check('2a c_17 has the factor x + 1 once, no other cyclotomic factor, value at 1 equal to 9 - 17 = -8 up to sign; the rest is one Salem factor of degree 16 (digits: lambda_17 below, 14 roots on the circle)',
      any(sp.expand(f - (x + 1)) == 0 for f, m in cp[1]) and len(cp[1]) == 2 and abs(Tm.charpoly(x).as_expr().subs(x, 1)) == 8 and onc == 14, 'lambda_17 = %.12f' % lam)
theta = sp.Matrix(list(e8.THETA))
E8blk = Tm[:8, 8:]; LKblk = Tm[8:, 8:]; DN = Tm[8:, :8]
cth = []
okth = True
for j in range(9):
    col = E8blk[:, j]; c = sp.Rational(col[0], theta[0]); okth &= (col == c * theta); cth.append(int(c))
check('2b links -> first E8 in one turn: c(n_j) has first-E8 part c_j theta, a multiple of the highest root only', okth, 'c_j = %s' % cth)
perm = []
for j in range(9):
    col = [int(v) for v in LKblk[:, j]]; perm.append(col)
note('2b link part of c(n_j), j = 1..9 (columns as coefficient lists on n_1..n_9)', perm)
g_row = [[int(v) for v in DN[i, :]] for i in range(9)]
rows_nz = [i + 1 for i in range(9) if any(g_row[i])]
thC = (theta.T * C8)
check('2b first E8 -> links in one turn: c(a) = W a + g(a) n_k with one link n_k and g(a) = <a, phi> for one root phi of E8 (CRY-1760 at E17)',
      len(rows_nz) == 1 and (sp.Matrix(g_row[rows_nz[0] - 1]).T * C8.inv() * sp.Matrix(g_row[rows_nz[0] - 1]))[0, 0] == 2
      and all(v.is_integer for v in C8.inv() * sp.Matrix(g_row[rows_nz[0] - 1])), 'phi = %s;' % [int(v) for v in C8.inv() * sp.Matrix(g_row[rows_nz[0] - 1])] + ' link k = %s; g on the simple roots = %s; <theta, a_i> = %s' % (rows_nz, g_row[rows_nz[0] - 1] if rows_nz else None, [int(v) for v in thC]))
def split(v):   # link vector (9) -> 17 split column
    return sp.Matrix([0] * 8 + [sp.Rational(Fr(c).numerator, Fr(c).denominator) for c in v])
def desc(col):
    e = [col[i] for i in range(8)]; l = [col[8 + i] for i in range(9)]
    c = sp.Rational(e[0], theta[0]) if e[0] != 0 else 0
    return ('%s theta' % c if sp.Matrix(e) == c * theta else 'E8 part %s' % e, tuple(l))
cN = Tm * split(N); ct = Tm * split(t)
note('2c c(N) = (first-E8 part, link part)', desc(cN)); note('2c c(t) = (first-E8 part, link part)', desc(ct))
def qs(u, v): return (u.T * G17 * v)[0, 0]
check("2c the turn keeps neither time axis: c(N) != +-N, c(t) != +-t; <c N, N>, <c t, t>, <c t, N> below", cN != split(N) and cN != -split(N) and ct != split(t) and ct != -split(t),
      (qs(cN, split(N)), qs(ct, split(t)), qs(ct, split(N))))
Bp = int_kernel([(2, 2) + (1,) * 7], 9)
check("2d a Z-basis of E8' (kernel of 2(a_1+a_2)+a_3+..+a_9): Gram even, determinant 1", idet(gram(Bp)) == 1 and all(q(b, b) % 2 == 0 for b in Bp))
imgs = [Tm * split(b) for b in Bp]
e8rank = sp.Matrix.hstack(*[im[:8, :] for im in imgs]).rank()
tcomp = [qs(im, split(t)) for im in imgs]
inside = [b for b, im in zip(Bp, imgs)]
Mcond = sp.Matrix([[im[i] for im in imgs] for i in range(8)] + [tcomp])   # conditions for c(x) to stay in E8': no E8 part, orthogonal to t
kerdim = 8 - Mcond.rank()
note("2d c(E8'): rank of its first-E8 part; rank of the conditions 'c x in E8'' on x in E8'; dimension of {x in E8' : c x in E8'}", (e8rank, Mcond.rank(), kerdim))
# largest c-invariant subspace inside E8' (x) Q, inside M_17 (x) Q and inside the first E8 (x) Q
def inv_sub(Bcols):
    V = sp.Matrix.hstack(*Bcols)
    while True:
        # V' = {v in V : c v in V}
        r = V.shape[1]
        if r == 0: return 0
        M = sp.Matrix.hstack(Tm * V, -V)
        ns = M.nullspace()
        if len(ns) == r: return r
        if not ns: return 0
        V = sp.Matrix.hstack(*[V * z[:r, :] for z in ns])
        V = sp.Matrix.hstack(*V.columnspace())
dims = (inv_sub([split(b) for b in Bp]), inv_sub([split(v) for v in n_]), inv_sub([sp.eye(17)[:, i] for i in range(8)]))
check("2d the turn keeps no subspace of E8' (x) Q, none of M_17 (x) Q, none of the first E8 (x) Q (largest c-invariant subspace inside each: dimension 0): it mixes both E8s with the line t",
      dims == (0, 0, 0), dims)
ev = (Tm + sp.eye(17)).nullspace()
v2 = ev[0] * sp.ilcm(*[sp.fraction(c)[1] for c in ev[0]]); v2 = v2 / sp.igcd(*[int(c) for c in v2])
note('2d the one vector with c v = -v (primitive): first-E8 part, link part, norm, <v,t>, <v,N>', ([int(c) for c in v2[:8]], [int(c) for c in v2[8:]], qs(v2, v2), qs(v2, split(t)), qs(v2, split(N))))
# compression of the turn to E8'
Gp = sp.Matrix(gram(Bp)); BpM = sp.Matrix.hstack(*[split(b) for b in Bp])
Pc = Gp.inv() * (BpM.T * G17 * Tm * BpM)
note("2e compression of the turn to E8' (project c x back on E8'): integral matrix?  isometry?  determinant", (all(c.is_integer for c in Pc), Pc.T * Gp * Pc == Gp, Pc.det()))
pk = Tm; kept = []
for k_ in range(1, 61):
    if all(((pk * split(b))[:8, :]).is_zero_matrix and qs(pk * split(b), split(t)) == 0 for b in Bp): kept.append(k_)
    pk = Tm * pk
check("2e no power c^k, k = 1..60, carries E8' to itself", kept == [], kept)
# the nine-cycle alone
Sg = sp.eye(n17)
for i in range(10, n17 + 1): Sg = SX[i] * Sg
sgl = Sg[8:, 8:]
is_perm = all(sorted(int(v) for v in sgl[:, j]) == [0] * 8 + [1] for j in range(9)) and Sg[:8, 8:].is_zero_matrix and Sg[:8, :8] == sp.eye(8)
sig = [next(i for i in range(9) if sgl[i, j] == 1) for j in range(9)]
def act9(v):
    w = [0] * 9
    for j in range(9): w[sig[j]] = v[j]
    return tuple(w)
E2set = set(E2)
A8b = [add(n_[i], n_[i + 1], -1) for i in range(8)]
SgA = sp.Matrix([[Fr(0)] * 8] * 8)
# matrix of the cycle on the sum-zero space in the basis of steps
def coords_A8(v):   # v sum-zero vector -> coefficients on n_i - n_(i+1)
    out = []; acc = 0
    for i in range(8): acc += v[i]; out.append(acc)
    return out
SgA = sp.Matrix([coords_A8(act9(b)) for b in A8b]).T
cpS = sp.factor(SgA.charpoly(x).as_expr())
check("2f s_10..s_17 alone is a 9-cycle of the links, fixes the first E8 and N; on E8'' it permutes the 240 vectors, order 9, polynomial (x^2+x+1)(x^6+x^3+1) = Phi_3 Phi_9: A8's Coxeter element, not the tick (Phi_1 Phi_2 Phi_3 Phi_5) and not E8's Coxeter element (Phi_30); it does not keep E8'",
      is_perm and sorted(sig) == list(range(9)) and {act9(v) for v in E2} == E2set and sp.expand(cpS - (x**2 + x + 1) * (x**6 + x**3 + 1)) == 0
      and {act9(v) for v in E1} != set(E1), 'cycle %s; %s' % (sig, cpS))
stab = sum(1 for p in itertools.permutations(range(9)) if tuple(t[p[i]] for i in range(9)) == t)
note("2f permutations of the nine links that keep t (hence E8'): 2! 7! = %d of 9!; they are the Weyl group of the common A6 + A1" % stab, stab == 2 * 5040)
# are the roots of E8' real roots of E17?
C17l = [[int(C17[i, j]) for j in range(n17)] for i in range(n17)]
def is_real_root(v):
    col = Bm * split(v); xr = [int(c) for c in col]
    if all(c <= 0 for c in xr): xr = [-c for c in xr]
    for _ in range(100000):
        if any(c < 0 for c in xr): return False
        if sum(xr) == 1: return True
        p = [sum(C17l[i][j] * xr[j] for j in range(n17)) for i in range(n17)]
        i = max(range(n17), key=lambda i_: p[i_])
        if p[i] <= 0: return False
        xr[i] -= p[i]
    return False
sanity = True; vv = sp.eye(17)[:, 3]
for _ in range(6):
    vv = Tm * vv
    lv = tuple(Fr(int(c)) for c in vv[8:]) ; xr = [int(c) for c in Bm * vv]
    # test on the root coordinates directly
    def _rr(xr):
        xr = list(xr)
        if all(c <= 0 for c in xr): xr = [-c for c in xr]
        for _ in range(100000):
            if any(c < 0 for c in xr): return False
            if sum(xr) == 1: return True
            p = [sum(C17l[i][j] * xr[j] for j in range(n17)) for i in range(n17)]
            i = max(range(n17), key=lambda i_: p[i_])
            if p[i] <= 0: return False
            xr[i] -= p[i]
    sanity &= _rr(xr)
realE1 = [v for v in E1 if is_real_root(v)]
bylev = {}
for A in range(0, 5):
    vs = sols(9, A, 2 + A * A); bylev[A] = (len(vs), sum(is_real_root(v) for v in vs))
check("2g of the 240 roots of E8' only the 44 common ones (level 0, the A6 + A1 of steps) are real roots of E17 (descent to a simple root; test passed on six images of a simple root under the turn); the other 196 are lattice vectors of norm 2 that are not roots of the diagram: W(E8') is NOT inside W(E17)",
      sanity and len(realE1) == 44 and all(sum(v) == 0 for v in realE1), len(realE1))
note('2g norm-2 vectors of M_17 by level A = 0..4: (how many, how many are real roots of E17)', bylev)
note("2g so the reflections in E8' 's roots are isometries of the lattice E17 but not elements of its Weyl group; the turn c_17 induces no element on E8' (2d, 2e)", '')

# ================================================================ 3. the 126 stages
say('\n== 3. the 126 four-link stages at E17')
ST = [frozenset(s) for s in itertools.combinations(range(9), 4)]
ours = frozenset(range(4))
ov = C(len(s & ours) for s in ST)
def NS(s): return tuple(int(i in s) for i in range(9))
check('3a 126 stages; against one: 1, 20, 60, 40, 5 share 4, 3, 2, 1, 0 links; <N_S - N_S\', N_S - N_S\'> = 2(4 - k); each stage has Gram 1 - J (det -3) and its twelve steps are an A3',
      len(ST) == 126 and [ov[k] for k in (4, 3, 2, 1, 0)] == [1, 20, 60, 40, 5]
      and all(q(add(NS(s), NS(ours), -1), add(NS(s), NS(ours), -1)) == 2 * (4 - len(s & ours)) for s in ST)
      and all(rootsys([add(n_[i], n_[j], -1) for i in s for j in s if i != j]) == 'A3' for s in ST[:126]))
note('3a a step lies in C(7,2) = 21 stages (nets), a sheet (three links) in 6, a line in 21, a link in 56; pairs of stages by links shared (3, 2, 1, 0)',
     tuple(126 * ov[k] // 2 for k in (3, 2, 1, 0)))
def in_stage(a, S):
    B = sum(a[i] for i in range(9) if i not in S)
    f = [Fr(a[i]) + Fr(B, 3) if not isinstance(B, Fr) else a[i] + B / 3 for i in sorted(S)]
    Tt = sum(f); m2 = Tt * Tt - sum(x_ * x_ for x_ in f)
    if all(x_ == 0 for x_ in f): kind = 'nothing'
    elif m2 > 0: kind = 'time-like'
    elif m2 == 0: kind = 'null'
    else: kind = 'space-like'
    rest = kind == 'time-like' and len(set(f)) == 1
    v2 = (1 - 4 * m2 / (3 * Tt * Tt)) if kind == 'time-like' else None
    return kind, m2, rest, v2, f
# check of the projection formula on one sample
sv = E1[100]; S0 = ST[37]; _, _, _, _, f0 = in_stage(sv, S0)
pv = [Fr(0)] * 9
for i, c in zip(sorted(S0), f0): pv[i] = c
check('3b projection formula f_j = a_j + B/3 (B = sum of the coefficients outside the stage): the remainder is orthogonal to the stage\'s four links (sample)',
      all(q(add(tuple(Fr(c) for c in sv), tuple(pv), -1), n_[i]) == 0 for i in S0))
lk = C()
for s in ST:
    kind, m2, rest, v2, _ = in_stage(n_[0], s); lk[(kind, str(m2), rest)] += 1
check('3b a link: null in the 56 stages that hold it, at rest with m^2 = 4/3 in the other 70 (the unit of mass below)', lk == C({('null', '0', False): 56, ('time-like', '4/3', True): 70}), dict(lk))
def table(vecs, keyf):
    by = collections.defaultdict(C); restc = collections.defaultdict(C); movc = collections.defaultdict(C)
    for v in vecs:
        kt = keyf(v); nr = 0; nm = 0
        for s in ST:
            kind, m2, rest, v2, _ = in_stage(v, s)
            tag = 'at rest' if rest else ('moving v^2=%s' % v2 if v2 is not None else '')
            by[kt][(kind, 'm^2=%s' % m2, tag)] += 1; nr += rest; nm += (kind == 'time-like' and not rest)
        restc[kt][nr] += 1; movc[kt][nm] += 1
    return by, restc, movc
def show(nm, by, restc, movc):
    out = {}
    for kt in sorted(by):
        nv = sum(restc[kt].values())
        row = {'%s %s %s' % k_: Fr(c, nv) for k_, c in sorted(by[kt].items(), key=lambda kv: -kv[1])}
        say('     %s %s (%d vectors): stages per vector: %s' % (nm, kt, nv, {k_: str(v) for k_, v in row.items()}))
        say('          stages at rest per vector: %s ; stages moving per vector: %s' % (dict(restc[kt]), dict(movc[kt])))
        out[str(kt)] = {'per vector': {k_: str(v) for k_, v in row.items()}, 'at rest': dict(restc[kt]), 'moving': dict(movc[kt])}
    RES[nm] = out
    return out
by2, r2, m2_ = table(E2, lambda v: 'step (edge)' if all(x_.denominator == 1 for x_ in v) else 'triple (triangle)')
o2 = show("3c E8''", by2, r2, m2_)
check("3c E8'': a step is never time-like (space-like m^2 = -2 in 21 stages, -2/3 in 70, nothing in 35); a triple is at rest in exactly the 15 stages disjoint from it, m^2 = 4/27 = (1/9)(4/3), space-like in the other 111; no vector of E8'' is a moving body in any stage",
      r2['step (edge)'] == C({0: 72}) and r2['triple (triangle)'] == C({15: 168}) and m2_['step (edge)'] == C({0: 72}) and m2_['triple (triangle)'] == C({0: 168})
      and by2['triple (triangle)'][('time-like', 'm^2=4/27', 'at rest')] == 168 * 15
      and by2['step (edge)'][('space-like', 'm^2=-2', '')] == 72 * 21 and by2['step (edge)'][('nothing', 'm^2=0', '')] == 72 * 35)
by1, r1, m1_ = table(E1, lambda v: 'level |A| = %d' % abs(sum(v)))
o1 = show("3d E8'", by1, r1, m1_)
tl = {kt: sorted({k_[1] + ' ' + k_[2] for k_ in by1[kt] if k_[0] == 'time-like'}) for kt in by1}
note("3d E8': the time-like appearances by level", tl)
check("3d roots of the second holon E8' DO appear as bodies: level +-1 at rest in 15 stages with m^2 = 4/3 (a link's mass), level +-2 at rest in 1 (4/3), level +-3 in 15 (16/3 = 4 x), level +-4 in 15 (12 = 9 x); and some are MOVING bodies in some stages (none was at E16)",
      r1['level |A| = 1'] == C({15: 84}) and r1['level |A| = 2'] == C({1: 70}) and r1['level |A| = 3'] == C({15: 28}) and r1['level |A| = 4'] == C({15: 14})
      and r1['level |A| = 0'] == C({0: 44}) and sum(c for kt in m1_ for k_, c in m1_[kt].items() if k_ > 0) > 0
      and ('time-like', 'm^2=4/3', 'at rest') in by1['level |A| = 1'] and ('time-like', 'm^2=16/3', 'at rest') in by1['level |A| = 3'] and ('time-like', 'm^2=12', 'at rest') in by1['level |A| = 4'])
tot_rest = sum(k_ * c for kt in r1 for k_, c in r1[kt].items()); tot_mov = sum(k_ * c for kt in m1_ for k_, c in m1_[kt].items())
perstage_rest = C(); perstage_mov = C()
for s in ST:
    a = b = 0
    for v in E1:
        kind, m2, rest, v2, _ = in_stage(v, s); a += rest; b += (kind == 'time-like' and not rest)
    perstage_rest[(len(s & {0, 1}), a)] += 1; perstage_mov[(len(s & {0, 1}), b)] += 1
note("3d E8' totals over 240 x 126: appearances at rest, moving; per stage by (number of links 1, 2 it holds, roots of E8' at rest in it): stages", (tot_rest, tot_mov, sorted(perstage_rest.items())))
note("3d per stage (number of links 1, 2 it holds, roots of E8' moving in it): stages", sorted(perstage_mov.items()))
# the first holon carried to the links by the isometry pixels -> links
R = np.array(e8.ROOTS, dtype=np.int64); CA = np.array(e8.CARTAN, dtype=np.int64)
G = R @ CA @ R.T
ROOTS = [tuple(int(x_) for x_ in r) for r in R]; IDX = {r: i for i, r in enumerate(ROOTS)}
ridx = lambda v: IDX.get(tuple(int(x_) for x_ in v), -1)
WT = np.array(tick.tick_matrix(), dtype=np.int64)
Wp = np.array([ridx(WT @ R[i]) for i in range(240)])
THETA = np.array(e8.THETA, dtype=np.int64)
def orbit(r):
    o = [int(r)]
    while Wp[o[-1]] != r: o.append(int(Wp[o[-1]]))
    return o
Fd = np.array([tick.day_sum(ROOTS[i]) for i in range(240)])
cyc5 = [r for r in range(240) if len(orbit(r)) == 5 and Fd[r] == -6 and all(G[r, s] == 1 for s in orbit(r)[1:])]
H5 = orbit(min(cyc5)); assert set(cyc5) == set(H5)
J6 = [r for r in range(240) if all(G[r, h] == 1 for h in H5)]
eights = [H5 + list(T_) for T_ in itertools.combinations(J6, 3) if all(G[a, b] == 1 for a, b in itertools.combinations(T_, 2))]
assert len(eights) == 2
f3 = [r for r in range(240) if sorted(int(x_) for x_ in G[r, H5]) == [0, 0, 1, 1, 1]]
def EO(r):
    s, e, o = r, 0, 0
    for tt in range(30):
        s = Wp[s]; b = int(R[s] @ CA @ THETA)
        if tt % 2 == 0: e += b
        else: o += b
    return (e, o)
PRt = [r for r in f3 if EO(r) == (-9, 6)]; NRt = [r for r in f3 if EO(r) == (6, -9)]
assert len(PRt) == 10 and len(NRt) == 10
fours = [(p, p2, nn, n2) for p, p2 in itertools.combinations(PRt, 2) for nn, n2 in itertools.combinations(NRt, 2)
         if all(G[a, b] == 0 for a, b in itertools.combinations((p, p2, nn, n2), 2))]
assert len(fours) == 30
Eh = eights[0]; HV = [R[h] for h in Eh]
def phi(xv):
    """first E8 -> E8'': x = sum a_j (p_j - s/9), p_0 = 0 (origin, sent to link 9), p_i = h_i (sent to link i); a_j = <x,p_j> - <x,s>/9."""
    pr = [Fr(int(np.asarray(xv) @ CA @ h)) for h in HV]; s9 = sum(pr) / 9
    return tuple(p - s9 for p in pr) + (-s9,)
PH = [phi(R[i]) for i in range(240)]
check("3e the isometry of CRY-1902 made explicit: phi(x) = sum_j (<x,p_j> - <x,s>/9) n_j carries the 240 roots of the first E8 onto the 240 vectors of E8'' and keeps all products (pixels: origin -> link 9, places h_i -> links 1..8)",
      set(PH) == E2set and all(q(PH[i], PH[j]) == int(G[i, j]) for i in range(0, 240, 7) for j in range(240)))
kindP = C(('edge' if all(x_.denominator == 1 for x_ in PH[r]) else 'triangle') for r in PRt + NRt)
f4 = C(); f4rest = 0
for fo in fours:
    sm = tuple(sum(PH[r][c] for r in fo) for c in range(9))
    assert sorted(sm)[0] == -2 and sorted(sm)[-1] == 2 and sm[8] == -2    # 2 (n_k - n_9)
    for s in ST:
        kind, m2, rest, v2, _ = in_stage(sm, s); f4[(kind, str(m2))] += 1; f4rest += rest
check("3e a closed four p + p' + n + n' = 2 h_k of the first holon goes to the doubled step 2(n_k - n_9): at rest in NO stage (space-like m^2 = -8 in 21, -8/3 in 70, nothing in 35), against 35 of 70 under run 2166's pairing at E16; its four members are triangles, each at rest in 15 stages with m^2 = 4/27",
      f4rest == 0 and f4 == C({('space-like', '-8'): 30 * 21, ('space-like', '-8/3'): 30 * 70, ('nothing', '0'): 30 * 35}) and kindP == C({'triangle': 20}), (dict(f4), dict(kindP)))
com = C()
for fo in fours:
    sets = [frozenset(s for s in ST if in_stage(PH[r], s)[2]) for r in fo]
    com[(len(sets[0] & sets[1]), len(sets[2] & sets[3]), len(sets[0] & sets[2]), len(frozenset.intersection(*sets)))] += 1
note("3e per closed four: stages in which both protons rest, both neutrons rest, a proton and a neutron rest, all four rest", dict(com))

# ================================================================ 4. the ladder
say('\n== 4. mutually orthogonal E8s in E_n = E8 + M_n, n <= 40  (M_n = Z^(n-8) on the links)')
KMAX = 32
def emb(v, k=KMAX): return tuple(v) + (0,) * (k - len(v))
unit = lambda j, k=KMAX: tuple(int(i == j) for i in range(k))
# level 1: E8' on the first nine links
B1 = [emb(b) for b in Bp]
def represent(Bas, target):
    """the vector u of the unimodular lattice with basis Bas such that <u, x> = <target, x> for all x in it."""
    Gi = sp.Matrix(gram(Bas)).inv(); p = sp.Matrix([q(target, b) for b in Bas]); c = Gi * p
    assert all(v.is_integer for v in c)
    return tuple(sum(int(c[i]) * Bas[i][j] for i in range(len(Bas))) for j in range(len(Bas[0])))
levels = []   # (first n, tau, basis of the E8, lambda maker)
tau = emb(t); used = 9
u1 = represent(B1, unit(9))
lam_shift = u1                                  # lambda_j = n_j - (sum of the shifts so far), j >= used
check("4a level 1 (n = 17): the complement of E8' in M_n is Z t + sum_j Z (n_j - nu_0), j >= 10, with nu_0 = (7,7,-4^7) the vector of E8' that represents n_j; <t,t> = -8, <t,l> = -11, <l,l> = -14, <l,l'> = -15; shifted by t: null vectors l - t with mutual product -1 and <t, l - t> = -3",
      u1 == emb(nu0) and q(tau, tau) == -8 and q(tau, add(unit(9), lam_shift, -1)) == -11 and q(add(unit(9), lam_shift, -1), add(unit(9), lam_shift, -1)) == -14
      and q(add(unit(9), lam_shift, -1), add(unit(10), lam_shift, -1)) == -15)
E8s = [B1]; taus = [tau]; shifts = [lam_shift]; firsts = [17]; params = []
def find_s(a, b, c):
    """rank 9 lattice Z tau + 8 lambda (Gram a; b; c on the diagonal, c - 1 off): s with <s,s> = -D and <s, lattice> in D Z, D = |det|."""
    Gm = sp.Matrix(9, 9, lambda i, j: a if i == j == 0 else (b if 0 in (i, j) else (c if i == j else c - 1)))
    D = abs(int(Gm.det())); Gi = Gm.inv()
    A_, Bq, E_, F_ = Gi[0, 0], Gi[0, 1], Gi[1, 1] - Gi[1, 2], Gi[1, 2]
    best = None
    for z0 in range(0, 81):
        for Z in range(-120, 121):
            S = (sp.Rational(-1, D) - A_ * z0 * z0 - 2 * Bq * z0 * Z - F_ * Z * Z) / E_
            if not S.is_integer or S < 0 or (int(S) - Z) % 2 or Z * Z > 8 * int(S): continue
            zs = sols(8, Z, int(S))
            if zs:
                z = (z0,) + max(zs); cvec = D * Gi * sp.Matrix(z)
                assert all(v.is_integer for v in cvec)
                cand = (z0 + abs(Z), tuple(int(v) for v in cvec), z, D)
                if best is None or cand[0] < best[0]: best = cand
        if best is not None: break
    return best, Gm
for lvl in (2, 3):
    lam = [add(unit(j), shifts[-1], -1) for j in range(used, used + 8)]
    a, b, c = q(taus[-1], taus[-1]), q(taus[-1], lam[0]), q(lam[0], lam[0])
    assert all(q(lam[i], lam[j]) == (c if i == j else c - 1) for i in range(8) for j in range(8)) and all(q(taus[-1], l) == b for l in lam)
    assert all(q(l, x_) == 0 for l in lam for Bs in E8s for x_ in Bs) and all(q(taus[-1], x_) == 0 for Bs in E8s for x_ in Bs)
    best, Gm = find_s(a, b, c)
    if best is None:
        check('4b level %d: a vector s of norm -D with s.R in D Z found' % lvl, False, 'search z0 <= 40, |Z| <= 60 found nothing'); break
    _, cvec, z, D = best
    R9 = [taus[-1]] + lam
    s = tuple(sum(cvec[i] * R9[i][j] for i in range(9)) for j in range(KMAX))
    # the E8: s-perp inside R9
    kc = int_kernel([[q(s, r) for r in R9]], 9)
    Bn = [tuple(sum(kv[i] * R9[i][j] for i in range(9)) for j in range(KMAX)) for kv in kc]
    Gn = gram(Bn)
    posdef = all(sp.Matrix(Gn)[:i, :i].det() > 0 for i in range(1, 9))
    rts = short_vectors(Bn)
    ok = (q(s, s) == -D and D == 8 * lvl and all(q(s, r) % D == 0 for r in R9) and idet(Gn) == 1 and posdef and all(Gn[i][i] % 2 == 0 for i in range(8))
          and e8_products(rts) and all(q(x_, y_) == 0 for x_ in Bn for Bs in E8s for y_ in Bs))
    check('4b level %d (n = %d): in the complement of the %d E8s (rank 9, Gram a = %d, b = %d, c = %d, det -%d) the vector s = %s tau + %s lambda has <s,s> = -%d and s.R in %d Z; its orthogonal complement is even, unimodular, positive, with 240 roots of E8\'s products, orthogonal to all earlier E8s: E_%d = E8^%d + <-%d>'
          % (lvl, 8 * lvl + 9, lvl, a, b, c, D, cvec[0], list(cvec[1:]), D, D, 8 * lvl + 9, lvl + 1, D), ok, 'dual coordinates z = %s' % (z,))
    params.append((8 * lvl + 9 - 8, a, b, c))
    used += 8
    un = represent(Bn, add(unit(used), shifts[-1], -1))
    sh = add(shifts[-1], un); bb = q(s, add(unit(used), sh, -1))
    if bb > 0: s = scal(-1, s); bb = -bb
    kk = round(Fr(-bb, q(s, s)))              # lambda -> lambda + kk s, to make <s, lambda> small
    sh = add(sh, s, -kk)
    E8s.append(Bn); taus.append(s); shifts.append(sh); firsts.append(8 * lvl + 9)
lam = [add(unit(j), shifts[-1], -1) for j in range(used, KMAX)]
if lam:
    params.append((firsts[-1], q(taus[-1], taus[-1]), q(taus[-1], lam[0]), q(lam[0], lam[0])))
note('4b complement after m E8s (beyond the first): Z tau + lambda_j with (first n, <tau,tau>, <tau,lambda>, <lambda,lambda>; <lambda,lambda\'> one less)', params)
# determinant check at every n: the m E8s plus (tau, lambdas) fill M_n
rows = []; okdet = True
for n in range(9, 41):
    k = n - 8; m = (n - 1) // 8 - 1          # E8s inside M_n
    if m == 0:
        rest_rank = k; dR = idet([[0 if i == j else -1 for j in range(k)] for i in range(k)]) if k > 1 else 0
        rest = 'M_n itself (the links), rank %d' % k
    else:
        used_m = 9 + 8 * (m - 1)
        Bs = [taus[m - 1]] + [add(unit(j), shifts[m - 1], -1) for j in range(used_m, k)]
        assert all(all(x_ == 0 for x_ in v[k:]) for v in Bs)
        Gr = gram(Bs); dR = idet(Gr); rest_rank = len(Bs)
        rest = 'rank %d' % rest_rank + (': <%d>' % Gr[0][0] if rest_rank == 1 else '')
    okdet &= (dR == 9 - n)
    nullv = ''
    if m >= 1 and rest_rank == 2: nullv = '; has a null vector' if isqrt(n - 9) ** 2 == n - 9 else '; no null vector (%d not a square)' % (n - 9)
    rows.append((n, m + 1, rest, dR, nullv))
check('4c for every n = 9..40 the rest lattice (links not used, with the last time-like vector) has determinant 9 - n, so E_n = E8^m + rest exactly, m = floor((n-1)/8): 1 (n = 9..16), 2 (17..24), 3 (25..32), 4 (33..40); m is the largest possible (the form has n - 1 positive directions)',
      okdet and len(E8s) == 3)
for r_ in rows: say('     n = %2d: %d orthogonal E8s; rest %s, det %d%s' % r_)
RES['ladder'] = [list(map(str, r_)) for r_ in rows]
# the other even unimodular lattice at E25
try:
    tp = (9,) * 6 + (-7,) * 10 + (-23,)
    okt = q(tp, tp) == -16 and all(q(tp, unit(j, 17)) % 16 == 0 for j in range(17))
    Bk = int_kernel([[q(tp, unit(j, 17)) for j in range(17)]], 17)
    t1 = time.time(); r16 = short_vectors(Bk); ty = rootsys(r16)
    check("4d at E25 another time axis t' = (9^6,-7^10,-23) (norm -16, t'.M in 16 Z): its orthogonal complement in M_25 is even unimodular of rank 16 with 480 roots; type below (E8 + E8 or D16: both lattices can occur, by hand from the genus)",
          okt and idet(gram(Bk)) == 1 and len(r16) == 480, '%s (%.0f s)' % (ty, time.time() - t1))
except Exception as ex:
    note("4d the complement of t' at E25 not typed", repr(ex))
note('4e comparison (not a result): a new orthogonal E8 appears at n = 17, 25, 33 (and 41, by signature not before); the returns of the turn are n = 9, 13, 18, 25, 38 (CRY-1759, CRY-291): only 25 is on both lists; at 18 and at 34 the rank-2 rest has a null vector (9 and 25 are squares), at 26 not', '')

say('\nchecks: %d, failed: %d %s   (%.0f s)' % (sum(1 for v in RES.values() if isinstance(v, dict) and 'ok' in v), len(FAILS), FAILS, time.time() - T0))
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
