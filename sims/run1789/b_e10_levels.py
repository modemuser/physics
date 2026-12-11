"""H-047: E10's decomposition by level under A9 (the gravity line), levels 0..3 (and 4 as a check).
Independent of run 1545: own Peterson recursion for root multiplicities, own Freudenthal for A9.
E10 = E8 (tower/e8.py, Bourbaki order) + node 9 on node 8 + node 10 on node 9.
Level = coefficient on node 2 (deleting node 2 leaves the chain 1-3-4-5-6-7-8-9-10 = A9). Exact integers / Fractions."""
import sys, json
from fractions import Fraction as F
from itertools import product
sys.path.insert(0, '<local-path>')
from tower import e8

n = 10
A = [[0]*n for _ in range(n)]
for i in range(8):
    for j in range(8):
        A[i][j] = e8.CARTAN[i][j]
for i in range(8, 10):
    A[i][i] = 2
A[7][8] = A[8][7] = -1     # node 9 on node 8
A[8][9] = A[9][8] = -1     # node 10 on node 9
import sympy as sp
print('det of E10 Cartan matrix:', sp.Matrix(A).det())
LEV = 1                     # index of node 2
CHAIN = [0, 2, 3, 4, 5, 6, 7, 8, 9]   # nodes 1,3,4,...,10 in chain order
for a, b in zip(CHAIN, CHAIN[1:]):
    assert A[a][b] == -1
for a in CHAIN:
    for b in CHAIN:
        if b not in (a,) and abs(CHAIN.index(a)-CHAIN.index(b)) > 1: assert A[a][b] == 0
print('node 2 attaches to node', [k+1 for k in range(n) if A[LEV][k] == -1])

def ip(u, v): return sum(u[i]*A[i][j]*v[j] for i in range(n) for j in range(n) if A[i][j])
def ht(v): return sum(v)
MAXL = int(sys.argv[1]) if len(sys.argv) > 1 else 3
# Peterson: (b, b - 2 rho) c_b = sum_{b'+b''=b} (b', b'') c_b' c_b'' ; c_b = sum_k mult(b/k)/k ; (rho, a_i) = 1
simple = [tuple(1 if i == j else 0 for i in range(n)) for j in range(n)]
c = {}; mult = {}
for s in simple: c[s] = F(1); mult[s] = 1
by_h = {1: list(simple)}
H = 1
while True:
    H += 1
    cands = set()
    for g in by_h[H-1]:
        for s in simple:
            b = tuple(x+y for x, y in zip(g, s))
            if b[LEV] <= MAXL: cands.add(b)
    # multiples of lower roots with this height (c nonzero though mult may be 0)
    for g in list(mult):
        for k in range(2, 8):
            b = tuple(k*x for x in g)
            if ht(b) == H and b[LEV] <= MAXL: cands.add(b)
    new = []
    keys = list(c.keys())
    import numpy as np
    K = np.array(keys, dtype=np.int64)
    for b in cands:
        nb = ip(b, b)
        if nb > 2:
            # not a root; but c_b = sum_k mult(b/k)/k is nonzero when b is a multiple of a root (e.g. 2 alpha, norm 8)
            cb = F(0)
            for k in range(2, 20):
                if all(x % k == 0 for x in b):
                    cb += F(mult.get(tuple(x//k for x in b), 0), k)
            if cb != 0: c[b] = cb
            continue
        lhs = nb - 2*ht(b)
        tot = F(0)
        sel = np.nonzero((K <= np.array(b)).all(axis=1))[0]
        for t in sel:
            b1 = keys[t]
            b2 = tuple(x-y for x, y in zip(b, b1))
            if b2 not in c: continue
            tot += ip(b1, b2)*c[b1]*c[b2]
        if lhs == 0:
            assert tot == 0
            continue
        cb = tot/lhs
        # subtract multiples
        m = cb
        for k in range(2, 20):
            if all(x % k == 0 for x in b):
                g = tuple(x//k for x in b)
                m -= F(mult.get(g, 0), k)
        assert m.denominator == 1 and m >= 0, (b, m)
        if cb != 0: c[b] = cb
        if m > 0:
            mult[b] = int(m); new.append(b)
    if not new and H > 200: break
    by_h[H] = new
    if not new and all(not by_h.get(H-k) for k in range(0, 3)): break
print('max height reached', H, ' roots found', len(mult))

# A9 weights: Dynkin labels (b, a_j) for j in the chain
def labels(b): return tuple(sum(b[i]*A[i][j] for i in range(n)) for j in CHAIN)
def a9dim(lam):
    num = F(1)
    m = len(lam)+1
    for i in range(m):
        for j in range(i+1, m):
            num *= F(sum(lam[k]+1 for k in range(i, j)), j-i)
    return num
# Freudenthal on A9 with weights given as labels; inner product on weight space of A9 via inverse Cartan
CA = sp.Matrix([[A[i][j] for j in CHAIN] for i in CHAIN])
CAi = CA.inv()
def wip(l1, l2):  # (lam1, lam2) for weights in Dynkin labels: l1^T C^-1 l2
    return sum(F(int(sp.numer(CAi[i, j])), int(sp.denom(CAi[i, j])))*l1[i]*l2[j] for i in range(9) for j in range(9) if CAi[i, j] != 0)
posA9 = []   # positive roots of A9 as labels
for i in range(9):
    for j in range(i, 9):
        v = [0]*9
        for k in range(i, j+1): v[k] = 1
        posA9.append(tuple(sum(v[k]*int(CA[k, l]) for k in range(9)) for l in range(9)))
rho = tuple([1]*9)
def character(lam):
    """all weight multiplicities of the irrep with highest weight lam (Freudenthal)"""
    lam = tuple(lam)
    simpl = [tuple(int(CA[k, l]) for l in range(9)) for k in range(9)]
    # weights by depth
    mlt = {lam: 1}
    layer = [lam]; depth = 0
    lr = tuple(a+b for a, b in zip(lam, rho)); nlr = wip(lr, lr)
    while layer:
        depth += 1
        cand = set()
        for mu in layer:
            for s in simpl:
                cand.add(tuple(a-b for a, b in zip(mu, s)))
        nxt = []
        for mu in cand:
            mr = tuple(a+b for a, b in zip(mu, rho))
            den = nlr - wip(mr, mr)
            if den == 0: continue
            tot = F(0)
            for al in posA9:
                k = 1
                while True:
                    nu = tuple(a+k*b for a, b in zip(mu, al))
                    if nu not in mlt: break
                    tot += mlt[nu]*wip(nu, al)
                    k += 1
            m = 2*tot/den
            if m > 0:
                assert m.denominator == 1
                mlt[mu] = int(m); nxt.append(mu)
        layer = nxt
    return mlt

out = {}
for L in range(0, MAXL+1):
    roots_L = {b: m for b, m in mult.items() if b[LEV] == L}
    if L == 0:
        # positive and negative A9 roots + 10 Cartan directions = gl(10)
        npos = len(roots_L)
        out[0] = dict(positive_roots=npos, total=2*npos+10, note='2 x 45 roots + 10 Cartan = 100 = gl(10) = adjoint 99 + 1')
        print('level 0:', out[0]); continue
    wts = {}
    for b, m in roots_L.items():
        lb = labels(b); wts[lb] = wts.get(lb, 0)+m
    total = sum(wts.values())
    rem = dict(wts); irreps = []
    real = sum(1 for b in roots_L if ip(b, b) == 2); null = sum(1 for b in roots_L if ip(b, b) == 0); neg = sum(1 for b in roots_L if ip(b, b) < 0)
    nullm = sorted({m for b, m in roots_L.items() if ip(b, b) == 0}); negm = sorted({(ip(b, b), m) for b, m in roots_L.items() if ip(b, b) < 0})
    while any(v for v in rem.values()):
        dom = [l for l, v in rem.items() if v and all(x >= 0 for x in l)]
        # highest: maximal sum of (labels . C^-1 . rho) i.e. height
        hw = max(dom, key=lambda l: wip(l, rho))
        k = rem[hw]
        ch = character(hw)
        for mu, v in ch.items():
            rem[mu] = rem.get(mu, 0) - k*v
            assert rem[mu] >= 0, ('negative remainder', L, hw, mu)
        irreps.append(dict(highest_weight=list(hw), dim=int(a9dim(hw)), outer_mult=k))
    out[L] = dict(total_dim=total, real_roots=real, null_roots=null, null_mults=nullm, imag_neg=neg, imag_neg_norm_mult=[list(t) for t in negm],
                  dominant_weights={str(l): v for l, v in wts.items() if all(x >= 0 for x in l)},
                  irreps=irreps)
    print('level', L, json.dumps(out[L]))
# the inner multiplicity of the null weight in the level-3 top irrep
json.dump(dict(levels=out, n_roots=len(mult)), open('<local-path>', 'w'), indent=1)
