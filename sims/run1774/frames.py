"""Run 1774: exact checks on frames, the day, the four-arm word and 120.

Conventions: E_n in root coordinates, nodes 1..8 as Mathlib's CartanMatrix.E (Bourbaki:
1-3-4-5-6-7-8 with 2 on 4), node 9 (the closing node) on 8, node 10 on 9, 11 on 10, 12 on 11.
Index k-1 in Python for node k. Inner product <u,v> = u^T C v. Frame of an E9 vector = its
coefficient on node 9 (Physics/Stack/Nine.frameOf).
"""
from fractions import Fraction
from itertools import product
from math import gcd
from collections import Counter
import sympy as sp

def cartan(n):
    edges = [(1, 3), (3, 4), (4, 2), (4, 5), (5, 6), (6, 7), (7, 8)]
    edges += [(k, k + 1) for k in range(8, n)]
    C = [[0] * n for _ in range(n)]
    for i in range(n):
        C[i][i] = 2
    for a, b in edges:
        if a <= n and b <= n:
            C[a - 1][b - 1] = C[b - 1][a - 1] = -1
    return C

def ip(C, u, v):
    n = len(C)
    return sum(u[i] * C[i][j] * v[j] for i in range(n) for j in range(n) if C[i][j])

def refl(C, r, v):
    k = ip(C, v, r) * Fraction(2, ip(C, r, r)) if ip(C, r, r) != 2 else ip(C, v, r)
    return tuple(v[i] - k * r[i] for i in range(len(v)))

def simple(n, k):
    return tuple(1 if i == k - 1 else 0 for i in range(n))

def matrix_of(C, word):
    """word: list of roots, applied first to last. Returns map as sympy matrix on columns."""
    n = len(C)
    cols = []
    for k in range(n):
        v = simple(n, k + 1)
        for r in word:
            v = refl(C, r, v)
        cols.append(v)
    return sp.Matrix(n, n, lambda i, j: cols[j][i])

C8, C9 = cartan(8), cartan(9)
marks = (2, 3, 4, 6, 5, 4, 3, 2)
delta = marks + (1,)

# ---- C1: E8 roots and E9 frames
def e8_roots():
    roots = set(simple(8, k) for k in range(1, 9))
    frontier = list(roots)
    while frontier:
        new = []
        for v in frontier:
            for k in range(1, 9):
                w = refl(C8, simple(8, k), v)
                if w not in roots:
                    roots.add(w); new.append(w)
        frontier = new
    return sorted(roots)

R8 = e8_roots()
assert len(R8) == 240
theta = max(R8, key=sum)
assert theta == marks
def ofPair(a, n):
    return tuple(a[i] + n * marks[i] for i in range(8)) + (n,)
def wOf(v):
    return tuple(v[i] - v[8] * marks[i] for i in range(8))
assert all(ip(C9, ofPair(a, n), ofPair(a, n)) == 2 for a in R8 for n in (-2, 0, 3))
assert ip(C9, delta, delta) == 0 and all(ip(C9, delta, simple(9, k)) == 0 for k in range(1, 10))
print("C1: 240 E8 roots; alpha + n delta has square 2 for every n; delta null and in the kernel")

# ---- C2, C3: the day
orders = {
    "out from the hub (hub first, closing last)": [4, 2, 3, 5, 1, 6, 7, 8, 9],
    "bipartite F then G": [9, 7, 5, 2, 3, 8, 6, 4, 1],
    "tower numbering 1..8 then closing": [1, 2, 3, 4, 5, 6, 7, 8, 9],
}
for name, order in orders.items():
    T = matrix_of(C9, [simple(9, k) for k in order])
    T30 = T ** 30
    D = T30 - sp.eye(9)
    # translation: D v = <v, beta> delta for some beta; read beta from the columns
    coeff = [D[8, j] for j in range(9)]  # coefficient of delta = last row since delta_9 = 1
    assert all(D[i, j] == coeff[j] * delta[i] for i in range(9) for j in range(9)), name
    # coeff[j] = <alpha_j, beta>; beta in E8 (pairs 0 with delta)
    f = Counter()
    fr = {}
    for a in R8:
        v = sp.Matrix(ofPair(a, 0))
        k = sum(coeff[j] * v[j] for j in range(9))
        f[k] += 1; fr[a] = k
    tot = sum(fr.values()); sq = sum(x * x for x in fr.values()); ab = Fraction(sum(abs(x) for x in fr.values()), 240)
    # first returns
    Tl = [[int(T[i, j]) for j in range(9)] for i in range(9)]
    def app(v):
        return tuple(sum(Tl[i][j] * v[j] for j in range(9)) for i in range(9))
    offs = Counter(); ringlen = Counter(); badring = 0
    for a in R8:
        v0 = ofPair(a, 0); v = app(v0); t = 1
        while wOf(v) != a:
            v = app(v); t += 1
        offs[v[8]] += 1; ringlen[t] += 1
        if t != 30 // gcd(30, fr[a]) or v[8] * gcd(30, fr[a]) != fr[a]:
            badring += 1
    plus1 = [a for a in R8 if fr[a] == 1]
    # is plus1 one ring of the tick (E8 part)?
    a = plus1[0]; v = ofPair(a, 0); ring = set()
    for _ in range(30):
        ring.add(wOf(v)); v = app(v)
    print(f"\nC2 [{name}] T9^30 is a pure translation; frames a day over the 240:",
          dict(sorted(f.items())), "sum", tot, "sum sq", sq, "mean |f|", ab)
    print(f"C3 [{name}] first return offsets", dict(sorted(offs.items())),
          "ring lengths", dict(sorted(ringlen.items())), "exceptions to r=30/gcd, offset=f/gcd:", badring,
          "| the 30 with f=+1 are one ring:", ring == set(plus1))
    # per tick: frame change distribution of one turn
    step = Counter(app(ofPair(a, 0))[8] for a in R8)
    print(f"   one tick moves frames by", dict(sorted(step.items())))

# ---- C5: four-arm word
# find h and four mutually orthogonal roots a_i, <h,a_i> = -1, 2h + sum a = 0
h = theta
cands = [a for a in R8 if ip(C8, a, h) == -1]
found = None
for i, a1 in enumerate(cands):
    for a2 in cands[i + 1:]:
        if ip(C8, a1, a2): continue
        for a3 in cands:
            if a3 <= a2 or ip(C8, a1, a3) or ip(C8, a2, a3): continue
            a4 = tuple(-2 * h[k] - a1[k] - a2[k] - a3[k] for k in range(8))
            if a4 in set(cands) and a4 > a3 and ip(C8, a4, a1) == 0 and ip(C8, a4, a2) == 0 and ip(C8, a4, a3) == 0:
                found = (a1, a2, a3, a4); break
        if found: break
    if found: break
arms = found
def up(a, m):  # E9 root a + m delta
    return ofPair(a, m)
Rw = [up(a, 1) for a in arms]
Rm = matrix_of(C9, Rw)
Rneg = matrix_of(C9, [up(tuple(-x for x in a), 1) for a in arms])
print("\nC5 four arms of theta found:", arms)
print("   R(theta at frame 0) =", tuple(Rm * sp.Matrix(ofPair(h, 0))), "= -theta + 4 delta:",
      tuple(Rm * sp.Matrix(ofPair(h, 0))) == ofPair(tuple(-x for x in h), 4))
print("   R^2 = 1:", Rm * Rm == sp.eye(9))
fc = Counter(); ok = True
for a in R8:
    w = tuple(Rm * sp.Matrix(ofPair(a, 0)))
    fc[w[8]] += 1
    ok &= (w[8] == 2 * ip(C8, a, h))
print("   frame change of R over the 240:", dict(sorted(fc.items())), "equals 2<x,h>:", ok)
E = Rneg * Rm
shift_ok = all(tuple(E * sp.Matrix(ofPair(a, n))) == ofPair(a, n + 4 * ip(C8, a, h)) for a in R8 for n in (0, 5))
print("   arms of -h after arms of h = shift by 4h (frame + <x,4h>):", shift_ok, "| |4h|^2 =", 16 * ip(C8, h, h))
print("   theta back after 8 frames:", tuple(E * sp.Matrix(ofPair(h, 0))) == ofPair(h, 8))

# ---- C6: 120
def phi(n): return sp.totient(n)
def min_degree(n):
    # least total degree of a product of cyclotomics whose orders have lcm n (allow Phi_1, Phi_2 freely)
    fac = sp.factorint(n)
    s = 0
    for p, e in fac.items():
        q = p ** e
        s += 0 if q == 2 else phi(q)
    return s
possible = [n for n in range(1, 200) if min_degree(n) <= 8]
print("\nC6a orders allowed in GL_8(Z) by cyclotomic degree (<200):", possible)
print("    min degree for 120:", min_degree(120), "| 60:", min_degree(60), "| 30:", min_degree(30))

# affine ADE: sum of squared marks, Coxeter number, |translation|^2 of c^h
def affine(typ, n):
    """Return (Cartan of affine diagram, marks) with node 0 the affine node."""
    import numpy as np
    if typ == 'A':
        N = n + 1; C = [[0]*N for _ in range(N)]
        for i in range(N):
            C[i][i] = 2; C[i][(i+1) % N] = C[(i+1) % N][i] = -1 if N > 2 else -2
        return C, [1]*N, n + 1
    if typ == 'D':
        N = n + 1; E = [(0, 2), (1, 2)] + [(i, i+1) for i in range(2, n - 1)] + [(n-2, n-1), (n-2, n)]
        m = [1, 1] + [2]*(n-3) + [1, 1]; h = 2*n - 2
    if typ == 'E':
        if n == 6:
            E = [(0,1),(1,2),(2,3),(3,4),(2,5),(5,6)]; m = [1,2,3,2,1,2,1]; h = 12
        if n == 7:
            E = [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(3,7)]; m = [1,2,3,4,3,2,1,2]; h = 18
        if n == 8:
            E = [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(5,8)]; m = [1,2,3,4,5,6,4,2,3]; h = 30
        N = n + 1
    C = [[0]*N for _ in range(N)]
    for i in range(N): C[i][i] = 2
    for a, b in E: C[a][b] = C[b][a] = -1
    return C, m, h

print("\nC6b/c affine ADE: sum m^2, h, sum m^2 / h, |b|^2 of c^h (c = product of all mirrors in index order)")
for typ, n in [('A',2),('A',3),('A',4),('A',5),('A',7),('D',4),('D',5),('D',6),('D',8),('E',6),('E',7),('E',8)]:
    C, m, h = affine(typ, n)
    N = len(C)
    assert all(sum(C[i][j]*m[j] for j in range(N)) == 0 for i in range(N))
    c = matrix_of(C, [simple(N, k) for k in range(1, N+1)])
    # find first k with c^k - 1 of rank 1 (pure translation)
    P = sp.eye(N); kk = None
    for k in range(1, 4*h + 1):
        P = P * c
        D = P - sp.eye(N)
        if D.rank() == 1:
            kk = k; break
    # D v = <v,beta> m ; read beta pairings: D[i,j] = coeff_j * m[i]
    i0 = max(range(N), key=lambda i: abs(m[i]) if True else 0)
    i0 = [i for i in range(N) if m[i] == 1][0]
    coeff = [D[i0, j] for j in range(N)]
    # beta in the finite lattice: solve finite Gram: |beta|^2 = coeff restricted to finite nodes times inverse Gram
    fin = [i for i in range(N) if i != 0]
    G = sp.Matrix(len(fin), len(fin), lambda a, b: C[fin[a]][fin[b]])
    pv = sp.Matrix([coeff[i] for i in fin])
    bsq = (pv.T * G.inv() * pv)[0]
    sm2 = sum(x*x for x in m)
    print(f"   {typ}{n}~: sum m^2 = {sm2}, h = {h}, ratio {sp.Rational(sm2, h)}, first pure translation at c^{kk}, |b|^2 = {bsq}")

# ---- C7: E12 four days
C12 = cartan(12)
d = [delta + (0, 0, 0)]
for j in range(3):
    d.append(tuple(d[-1][i] + (1 if i == 9 + j else 0) for i in range(12)))
th12 = theta + (0,) * 4
gram = [[ip(C12, d[i], d[j]) for j in range(4)] for i in range(4)]
print("\nC7 Gram of delta_1..delta_4 in E12:", gram)
bs = []
for j in range(4):
    beta = tuple(d[j][i] - th12[i] for i in range(12))
    assert ip(C12, beta, beta) == 2
    T = matrix_of(C12, [simple(12, k) for k in [4, 2, 3, 5, 1, 6, 7, 8]] + [beta])
    D = T ** 30
    # Eichler: D x = x - <x,b> dj + <x,dj> b - 15 <x,dj> dj ; recover b from D applied to e8 simple roots
    dj = sp.Matrix(d[j])
    Cm = sp.Matrix(C12)
    # for x in E8 (<x,dj>=0): D x - x = -<x,b> dj ; get <alpha_k,b> for k=1..8
    pb = []
    for k in range(1, 9):
        x = sp.Matrix(simple(12, k)); y = D * x - x
        lam = None
        for i in range(12):
            if dj[i] != 0:
                lam = y[i] / dj[i]; break
        assert y == lam * dj
        pb.append(-lam)
    # b in E8 coordinates: solve C8 b = pb
    bvec = sp.Matrix(C8).inv() * sp.Matrix(pb)
    b12 = sp.Matrix(list(bvec) + [0]*4)
    ok = True
    for x in [sp.Matrix(simple(12, k)) for k in range(1, 13)]:
        xb = (x.T * Cm * b12)[0]; xd = (x.T * Cm * dj)[0]
        ok &= (D * x == x - xb * dj + xd * b12 - 15 * xd * dj)
    bs.append(tuple(bvec))
    print(f"   D_{j+1}: Eichler form with delta_{j+1}: {ok}; b = {tuple(bvec)}, |b|^2 = {(bvec.T*sp.Matrix(C8)*bvec)[0]}")
print("   the four b equal:", len(set(bs)) == 1)

# ---- C8: two gradings: principal height (all nine coefficients) and the frame
print("\nC8 principal height H(v) = sum of the nine coefficients; mark-weighted count S(v) = sum mark_i * coeff_i")
mk9 = marks + (1,)
ok = True; hts = set(); sws = set()
for a in R8:
    for n in range(-3, 4):
        v = ofPair(a, n)
        H = sum(v); S = sum(mk9[i] * v[i] for i in range(9))
        ok &= (H == 30 * n + sum(a)) and (S == 120 * n + sum(marks[i] * a[i] for i in range(8)))
        hts.add(sum(a)); sws.add(sum(marks[i] * a[i] for i in range(8)))
print("   H = 30 n + ht(alpha) and S = 120 n + S8(alpha) on all 240 x 7 frames:", ok,
      "| ht range", min(hts), max(hts), "| S8 range", min(sws), max(sws))
print("   sum of marks", sum(mk9), "sum of squared marks", sum(x * x for x in mk9))
for name, order in orders.items():
    T = matrix_of(C9, [simple(9, k) for k in order])
    Tl = [[int(T[i, j]) for j in range(9)] for i in range(9)]
    dH = Counter()
    for a in R8:
        v = ofPair(a, 0); w = tuple(sum(Tl[i][j] * v[j] for j in range(9)) for i in range(9))
        dH[sum(w) - sum(v)] += 1
    print(f"   [{name}] change of H in one tick over the 240:", dict(sorted(dH.items())))
# exceptions in C3 are exactly the 28 at rest?
