import sys; sys.path.insert(0, "<local-path>")
from lib import *
KR = {n: kernel_roots(S[n]) for n in RUNGS}
print("kernel roots of 18:", [r for r in KR[18]]); print("kernel roots of 25:", KR[25]); print("13:", KR[13])
cl = closure(list(KR[18]) + list(KR[25]))
print("closure size", len(cl))
# is the closure A3 the commutant A3 (e7, e8, -theta)? compare with the span
Xa = sp.Matrix.hstack(e(7), e(8), -TH)
span_cl = sp.Matrix([list(r) for r in cl]).rank()
inside = all(sp.Matrix.hstack(Xa, vec(r)).rank() == 3 for r in cl)
print("rank of closure", span_cl, " every root of the closure in span(e7,e8,-theta):", inside)
# simple roots of the A3: e7, e8 and third
pos = [r for r in cl if sum(r) > 0 or True]
others = [r for r in cl if tuple(r) not in (tuple(e(7)), tuple(e(8)), tuple(-e(7)), tuple(-e(8)))]
print("closure roots (12):", sorted(cl))
# action of A3 on copies: orbits of the four barycentres
rs = [tuple(int(x) for x in r) for r in cl]
Ca = [[sum(CL[i][j] * a[j] for j in range(8)) for i in range(8)] for a in rs]
def refl(v, k):
    p = sum(v[i] * Ca[k][i] for i in range(8)); return tuple(v[i] - p * rs[k][i] for i in range(8))
orb = {tuple(T16)}; fr = [tuple(T16)]
while fr:
    nf = []
    for tup in fr:
        for k in range(len(rs)):
            new = tuple(refl(x, k) for x in tup)
            if new not in orb: orb.add(new); nf.append(new)
    fr = nf
print("size of orbit of the 4-tuple of copy barycentres under the pair's reflection group:", len(orb), "(24 = all of S4 on the 4 copies)")
perms = set()
idx = {t: i for i, t in enumerate(T16)}
for tup in orb:
    if all(x in idx for x in tup): perms.add(tuple(idx[x] for x in tup))
print("distinct copy permutations realised:", len(perms))
# 4-cycle element: find g in group with quarter-turn on copies and check its commutator with the tick c
import numpy as np
Cn = np.array(C.tolist(), dtype=float)
def mir(i):
    M = sp.eye(8)
    for j in range(8): M[i, j] -= C[i, j]
    return M
Fm = sp.eye(8)
for k in (2, 3, 5, 7): Fm = mir(k - 1) * Fm
Gm = sp.eye(8)
for k in (1, 4, 6, 8): Gm = mir(k - 1) * Gm
c = Gm * Fm
def sref(a):  # reflection matrix on coordinate columns: x -> x - <x,a> a
    a = vec(a); return sp.eye(8) - a * (a.T * C)
a7, a8, = e(7), e(8)
third = [r for r in cl if ip(vec(r), e(8)) == -1 and ip(vec(r), e(7)) == 0]
print("roots with <r,e8> = -1, <r,e7> = 0:", third)
x3 = vec(third[0]) if third else None
g = sref(a7) * sref(a8) * sref(x3)
print("g = s_e7 s_e8 s_x : order", [k for k in range(1, 13) if g**k == sp.eye(8)][:1], " g^2 =-1 on a 2-plane: rank(g^2+1) =", (g**2 + sp.eye(8)).rank(), " commutes with tick c:", g * c == c * g)
# centraliser fact check: does any c^k (k=1..29) equal g?  and orders of c^k
print("g in <c>:", any(c**k == g for k in range(1, 31)))
# orders of elements of <c> are divisors of 30: a quarter turn (order 4) is impossible
# which roots of E8 does the A3 differ from the commutant A3? the third simple root of the commutant is -theta
print("is -theta in closure:", tuple(-TH) in cl, "  theta in closure:", tuple(TH) in cl)
# rung-9, 13 closures with the copy chain
for a, b in itertools.combinations(RUNGS, 2):
    cl2 = closure(list(KR[a]) + list(KR[b]))
    if cl2:
        d = describe(list(cl2)); cy = three_cycle(list(cl2))
        print("pair", a, b, d["type"], "order", d["order"], "3-cycle(1,2,3):", cy[0])
