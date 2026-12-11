"""Run 1806: which (label, place) pairs lambda + x are roots of E12. Exact integers. Lean numbering of Physics/SpaceTime/FourNullLinks.lean.
Run from repo root: .venv/bin/python sims/run1806/run.py"""
import sys, itertools, json
from fractions import Fraction as Fr
from collections import Counter, defaultdict
sys.path.insert(0, '.')
N = 12
EDG = [(i, i+1) for i in range(10)] + [(2, 11)]
NB = [[] for _ in range(N)]
for a, b in EDG: NB[a].append(b); NB[b].append(a)
def pair_e(v, i): return 2*v[i] - sum(v[j] for j in NB[i])        # <v, alpha_i>
def ip(u, v): return sum(u[i]*pair_e(v, i) for i in range(N))
def add(u, v): return tuple(a+b for a, b in zip(u, v))
def sub(u, v): return tuple(a-b for a, b in zip(u, v))
def neg(u): return tuple(-a for a in u)
def smul(c, u): return tuple(c*a for a in u)
Z = (0,)*N
n = [(2,4,6,5,4,3,2,1,0,0,0,3),(2,4,6,5,4,3,2,1,1,0,0,3),(2,4,6,5,4,3,2,1,1,1,0,3),(2,4,6,5,4,3,2,1,1,1,1,3)]
E8idx = [0,1,2,3,4,5,6,11]
assert all(ip(n[i], n[j]) == (0 if i == j else -1) for i in range(4) for j in range(4))
assert all(pair_e(n[i], k) == 0 for i in range(4) for k in E8idx)
def link(c): 
    v = Z
    for ci, ni in zip(c, n): v = add(v, smul(ci, ni))
    return v
def lnorm(c): return -2*sum(c[i]*c[j] for i in range(4) for j in range(i+1, 4))
def classify(v, cap=100000):
    if not any(v): return 'zero'
    if all(x >= 0 for x in v): pass
    elif all(x <= 0 for x in v): v = neg(v)
    else: return 'no'
    v = list(v); nrm = sum(v[i]*pair_e(v, i) for i in range(N))
    if nrm > 2: return 'no'
    if nrm in (1,) : return 'no'
    for _ in range(cap):
        p = [pair_e(v, i) for i in range(N)]
        pos = [i for i in range(N) if p[i] > 0]
        if not pos:
            if nrm == 2: return 'no'
            supp = [i for i in range(N) if v[i] > 0]
            seen = {supp[0]}; fr = [supp[0]]
            while fr:
                a = fr.pop()
                for b in supp:
                    if b not in seen and (b in NB[a]): seen.add(b); fr.append(b)
            return 'imag' if len(seen) == len(supp) else 'no'
        if nrm == 2 and sum(v) == 1: return 'real'
        i = pos[0]; v[i] -= p[i]
        if v[i] < 0 or any(x < 0 for x in v): return 'no'
    return 'cap'
# ---- E8 lattice vectors
sim = [tuple(1 if j == i else 0 for j in range(N)) for i in range(N)]
roots = {sim[i] for i in E8idx}; fr = list(roots)
while fr:
    new = []
    for r in fr:
        for i in E8idx:
            t = list(r); t[i] -= pair_e(r, i); t = tuple(t)
            if t not in roots: roots.add(t); new.append(t)
    fr = new
roots |= {neg(r) for r in roots}
assert len(roots) == 240
R = sorted(roots)
OUT = {}
def say(*a): print(*a); sys.stdout.flush()
# ---- item 1: index
import sympy as sp
Gm = sp.Matrix(N, N, lambda i, j: 2 if i == j else (-1 if j in NB[i] else 0))
detE12 = Gm.det()
basis = [sim[i] for i in E8idx] + n
Bm = sp.Matrix(basis)               # rows: E8 simple roots then links, in simple-root coords of E12
dB = Bm.det()
say("det Gram(E12) =", detE12, "; det of change of basis (E8 simple roots + n_1..n_4) =", dB, "-> index of E8+L in Z^12 =", abs(dB))
OUT['index'] = dict(detGram=int(detE12), det_basis=int(dB))
# decomposition of a vector v = lambda + x  (lambda in E8 lattice, x in link lattice): linear solve with Bm
Binv = Bm.inv()
def decompose(v):
    co = sp.Matrix([v]) * Binv     # v = sum co_k basis_k
    return [int(c) for c in co[:8]], [int(c) for c in co[8:]]
# ---- orbit reps of lambda
def pairing_sets():
    pass
orth = {}
a0 = R[0]
O = [r for r in R if ip(a0, r) == 0]
a1 = O[0]; O2 = [r for r in O if ip(a1, r) == 0]; a2 = O2[0]; O3 = [r for r in O2 if ip(a2, r) == 0]; a3 = O3[0]
lam = {'0': Z, 'root': a0, 'n4': add(a0, a1), 'n6': add(add(a0, a1), a2), 'n8a_2root': smul(2, a0)}
# n8 other orbit: a0+a1+a2+a3 may be 2*root; search a norm-8 vector not twice a root
cand = add(add(a0, a1), add(a2, a3)); 
say("four orthogonal roots sum norm", ip(cand, cand), "is 2*root:", any(smul(2, r) == cand for r in R))
for k, v in lam.items(): say(' lambda', k, 'norm', ip(v, v))
assert ip(lam['n4'], lam['n4']) == 4 and ip(lam['n6'], lam['n6']) == 6
# E8 norm-4 vectors: all
# ---- link vectors by box
def boxX(B):
    return list(itertools.product(range(-B, B+1), repeat=4))
B = 4
X = boxX(B)
bynorm = defaultdict(list)
for c in X: bynorm[lnorm(c)].append(c)
say("box", B, "link vectors by norm:", {k: len(v) for k, v in sorted(bynorm.items())})
OUT['box'] = B
# ---- table: status of lambda + x for each rep lambda and each x with norm(lambda)+norm(x) <= 2
tab = {}
detail = {}
for key, l in lam.items():
    nl = ip(l, l)
    cnt = defaultdict(Counter); det_real = defaultdict(list)
    for c in X:
        nx = lnorm(c)
        if nl + nx > 2: continue
        if key == '0' and not any(c): continue
        st = classify(add(l, link(c)))
        cnt[(nl, nx)][st] += 1
        if st == 'real': det_real[(nl, nx)].append(c)
    tab[key] = {str(k): dict(v) for k, v in sorted(cnt.items())}
    detail[key] = det_real
    say("\nlambda =", key, "(norm", nl, ")")
    for k, v in sorted(cnt.items()): say("  (norm lambda, norm x) =", k, dict(v))
OUT['table_by_lambda_rep'] = tab
# orbit invariance check: random other lambdas of the same norm vs rep, a sample of x
import random
random.seed(1)
Vn4 = list({add(r, s) for r in R for s in R if ip(r, s) == 0})
say("E8 norm-4 vectors found as sums of orthogonal roots:", len(Vn4), "(expected 2160)")
Xs = [c for c in X if lnorm(c) in (-2, 0)]
bad = 0; tested = 0
for l in random.sample(Vn4, 40):
    for c in random.sample(Xs, 40):
        v = add(l, link(c)); s1 = classify(v); s2 = classify(add(lam['n4'], link(c))); tested += 1
        if s1 != s2: bad += 1
say("orbit invariance (norm 4): tested", tested, "mismatches", bad)
bad = 0; tested = 0
Xr = [c for c in X if lnorm(c) == 0]
for l in random.sample(R, 40):
    for c in random.sample(Xr, 40):
        tested += 1
        if classify(add(l, link(c))) != classify(add(a0, link(c))): bad += 1
say("orbit invariance (roots, null x): tested", tested, "mismatches", bad)
OUT['orbit_checks'] = dict(norm4_bad=bad)
# ---- what distinguishes real x for lambda root?  null x: list by invariants
def inv(c):
    s = sum(c); s2 = sum(x*x for x in c); return (s, s2)
say("\nnull x with root lambda: status by (sum c, sum c^2) [sum c = -<x,w>/3]")
tbl = defaultdict(Counter)
for c in X:
    if lnorm(c) == 0 and any(c): tbl[inv(c)][classify(add(a0, link(c)))] += 1
for k, v in sorted(tbl.items()): say("  ", k, dict(v))
OUT['null_x_root_lambda_by_inv'] = {str(k): dict(v) for k, v in sorted(tbl.items())}
# is it : x = m * (single n_j)?  and others
ex_real = [c for c in detail['root'][(2, 0)]]
single = [c for c in ex_real if sum(1 for x in c if x) == 1]
say("null x real with root lambda:", len(ex_real), "; of them multiples of a single link:", len(single))
say("examples of real non-single:", [c for c in ex_real if c not in single][:12])
nullx_all = [c for c in X if lnorm(c) == 0 and any(c)]
say("null x not real:", [c for c in nullx_all if c not in set(ex_real)][:12], " count", len(nullx_all) - len(ex_real))
OUT['null_real_count'] = [len(ex_real), len(single), len(nullx_all)]
json.dump(OUT, open('sims/run1806/results.json', 'w'), indent=1, default=str)
