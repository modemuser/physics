import os, itertools, math
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__))
N10 = 10
def cartan(n=10):
    C = [[0]*n for _ in range(n)]
    for i in range(n): C[i][i] = 2
    def e(a, b): C[a][b] = -1; C[b][a] = -1
    for a, b in [(0,2),(2,3),(1,3)]: e(a, b)
    for a in range(3, n-1): e(a, a+1)
    return C
C = cartan(10)
delta9 = [2,3,4,6,5,4,3,2,1]
DELTA = delta9 + [0]            # null, perp E8, <delta,a9> = -1
DELTAP = [d for d in DELTA]; DELTAP[9] = 1   # delta' = alpha_9 + delta
THETA = [2,3,4,6,5,4,3,2]
TVEC = [3,6,8,15,10,6,3,1]
def ip(u, v): return sum(u[i]*C[i][j]*v[j] for i in range(10) for j in range(10))
def refl(v, i):
    c = sum(C[i][j]*v[j] for j in range(10)); w = list(v); w[i] -= c; return w
TICK9 = [3,1,2,4,0,5,6,7,8]
def apply(v, order):
    for i in order: v = refl(v, i)
    return v
def dec(v):
    """(a8 tuple, k, m) with v = a + k delta + m delta'"""
    k = v[8]-v[9]; m = v[9]
    return tuple(v[i]-v[8]*delta9[i] for i in range(8)), k, m
def lift(a, k, m):
    return [a[i]+(k+m)*delta9[i] for i in range(8)] + [k+m, m]
def e8_roots():
    roots = set(tuple(1 if j == i else 0 for j in range(8)) for i in range(8))
    fr = list(roots)
    while fr:
        nf = []
        for a in fr:
            for i in range(8):
                v = list(a)+[0,0]; w = tuple(refl(v, i)[:8])
                if w not in roots: roots.add(w); nf.append(w)
        fr = nf
    assert len(roots) == 240
    return sorted(roots)
def pair8(a, b): return ip(list(a)+[0,0], list(b)+[0,0])
