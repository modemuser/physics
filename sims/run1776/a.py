# Run 1776 a: exact root facts on E12 (A) and the Lorentz part (F). Integers, Fractions, sympy only.
import sys, json, itertools
import numpy as np, sympy as sp
sys.path.insert(0, '<local-path>')
from fractions import Fraction as Fr
OUT = {}
# E8 (Bourbaki numbering, as run 1668)
EDGES = [(1,3),(3,4),(4,2),(4,5),(5,6),(6,7),(7,8)]
C8 = 2*np.eye(8, dtype=int)
for a,b in EDGES: C8[a-1,b-1] = C8[b-1,a-1] = -1
simple = [tuple(int(i==j) for j in range(8)) for i in range(8)]
ip8 = lambda u,v: int(np.array(u)@C8@np.array(v))
def refl(a,v):
    k = ip8(a,v); return tuple(v[i]-k*a[i] for i in range(8))
roots = set(simple); fr = list(simple)
while fr:
    nx = []
    for r in fr:
        for a in simple:
            y = refl(a,r)
            if y not in roots: roots.add(y); nx.append(y)
    fr = nx
roots = sorted(roots); assert len(roots) == 240
theta = (2,3,4,6,5,4,3,2)
assert theta in roots and all(all(abs(r[i]) <= theta[i] for i in range(8)) for r in roots)
neg = lambda r: tuple(-x for x in r)
# D5 x A3 orbits and M+ (as run 1668)
a0 = neg(theta); B = {i+1: simple[i] for i in range(8)}
gens = [B[i] for i in range(1,6)] + [a0, B[8], B[7]]
seen = {}; orbits = []
for r in roots:
    if r in seen: continue
    orb = {r}; f = [r]
    while f:
        nx = []
        for x in f:
            for a in gens:
                y = refl(a,x)
                if y not in orb: orb.add(y); nx.append(y)
        f = nx
    for x in orb: seen[x] = len(orbits)
    orbits.append(sorted(orb))
TR = [(1,0,0),(1,1,0),(1,1,1),(-3,-2,-1)]
Mplus = sorted(r for r in roots if (r[5],r[6],r[7]) in TR); Mminus = sorted(neg(r) for r in Mplus)
assert len(Mplus) == 64 and not set(Mplus) & set(Mminus)
assert sorted(len(o) for o in orbits) == [12,40,60,64,64]
assert any(set(o) == set(Mminus) for o in orbits) and any(set(o) == set(Mplus) for o in orbits)
# E12: basis = 8 E8 simple roots + a9 = n1 - theta, a10..a12 = n_{j+1} - n_j
# vectors stored as (E8 coeffs in simple roots, n coefficients (4))
GM = np.ones((4,4), dtype=int)*(-1); np.fill_diagonal(GM, 0)   # n_i.n_j = -1, n_i.n_i = 0 (Gram 1 - J)
def ip12(u,v):
    return int(np.array(u[:8])@C8@np.array(v[:8]) + np.array(u[8:])@GM@np.array(v[8:]))
def vec(e8=(0,)*8, n=(0,0,0,0)): return tuple(e8)+tuple(n)
n = [vec(n=tuple(int(i==j) for i in range(4))) for j in range(4)]
th = vec(theta)
E12s = [vec(simple[i]) for i in range(8)]
E12s += [tuple(a-b for a,b in zip(n[0],th))] + [tuple(a-b for a,b in zip(n[j+1],n[j])) for j in range(3)]
G12 = np.array([[ip12(u,v) for v in E12s] for u in E12s])
# check Cartan matrix: diag 2, off-diagonal 0/-1, tree T_{2,3,9}
assert all(G12[i,i] == 2 for i in range(12))
edges12 = sorted((i+1,j+1) for i in range(12) for j in range(i+1,12) if G12[i,j] == -1)
assert all(G12[i,j] in (0,-1) for i in range(12) for j in range(12) if i != j)
OUT['E12_edges'] = edges12
OUT['det_E12_Cartan'] = int(round(sp.Matrix(G12.tolist()).det()))
# coordinates in the E12 simple roots: solve exactly
Bm = sp.Matrix([list(v) for v in E12s]).T   # 12x12, columns = simple roots in (e8,n) coords
Binv = Bm.inv()
def coeffs(v): return [int(c) for c in (Binv*sp.Matrix(list(v)))]
light = []
for j in range(4):
    for e in roots:
        light.append((+1, j, e, tuple(a+b for a,b in zip(n[j], vec(e)))))
        light.append((-1, j, e, tuple(-(a+b) for a,b in zip(n[j], vec(e)))))
assert len(light) == 1920 and len(set(l[3] for l in light)) == 1920
pos = negc = mixed = 0
for s,j,e,l in light:
    assert ip12(l,l) == 2
    c = coeffs(l)
    if all(x >= 0 for x in c): pos += 1; assert s == +1
    elif all(x <= 0 for x in c): negc += 1; assert s == -1
    else: mixed += 1
OUT['light_roots'] = {'total':1920, 'positive':pos, 'negative':negc, 'mixed':mixed}
# explicit coefficient formula for n_j + e: E8 part theta + e, a9 = 1, a10..a_{8+j} = 1
ok = all(coeffs(tuple(a+b for a,b in zip(n[j],vec(e)))) == [theta[i]+e[i] for i in range(8)] + [1] + [1 if t < j else 0 for t in range(3)]
         for j in range(4) for e in roots)
OUT['coefficient_formula_n_j_plus_e'] = ok
# labels per link: E8 part of each root
kind = {}
for r in roots:
    kind[r] = 'M+' if r in Mplus else 'M-' if r in Mminus else {40:'D5',12:'A3',60:'(10,6)'}[len(orbits[seen[r]])]
per_link = {}
for s,j,e,l in light:
    E8part = e if s == 1 else neg(e)
    key = ('forward' if s == 1 else 'backward')
    per_link.setdefault(key, {}).setdefault(kind[E8part], 0); per_link[key][kind[E8part]] += 1
OUT['E8_parts_on_links_(all_four_links)'] = per_link
# currents: m (x) e is the same for a root and its opposite
cur = lambda l: tuple(int(a*b) for a in l[8:] for b in l[:8])
OUT['current_same_for_opposite_root'] = all(cur(l) == cur(tuple(-x for x in l)) for _,_,_,l in light)
OUT['distinct_currents'] = len(set(cur(l) for _,_,_,l in light))
# G1 edges (undirected lines {l, -l}) per link with matter forward label
OUT['edges_per_link_with_forward_label'] = {k: sum(1 for e in roots if kind[e]==k) for k in ['M+','M-','D5','A3','(10,6)']}
# w0 = -1 on E8 is in W(E8): the longest element of E8 acts as -1 (E8 has -1 in its Weyl group). Check by building w0 as product of reflections
# use: -1 = product of reflections in 8 mutually orthogonal roots
orth = []
for r in roots:
    if all(ip8(r,s) == 0 for s in orth): orth.append(r)
    if len(orth) == 8: break
M = np.eye(8, dtype=int)
for r in orth:
    Rm = np.array([refl(r, simple[i]) for i in range(8)]).T   # columns: images of simple roots
    M = Rm @ M
OUT['minus_one_in_W(E8)_as_8_orthogonal_reflections'] = bool((M == -np.eye(8, dtype=int)).all())
# such reflections fix M pointwise in E12 (reflection in a pure E8 root r: x -> x - (x.r) r; n_j.r = 0)
OUT['E8_root_reflections_fix_n_j'] = all(ip12(n[j], vec(r)) == 0 for j in range(4) for r in roots)
# ---- F: the form on M and a discrete boost
GMs = sp.Matrix(GM.tolist())
OUT['M_gram'] = GM.tolist(); OUT['M_det'] = int(GMs.det())
ev = GMs.eigenvals(); OUT['M_gram_eigenvalues'] = {str(k): v for k,v in ev.items()}
def refl_M(v):   # reflection in v in M (coords in n basis), as an integer matrix if possible
    v = sp.Matrix(v); vv = (v.T*GMs*v)[0]
    return sp.eye(4) - 2*v*(v.T*GMs)/vv
S12 = refl_M([1,1,0,0]); S34 = refl_M([0,0,1,1]); S13 = refl_M([1,0,1,0])
Bst = S12*S34*S13
OUT['boost'] = {'matrix': [[int(x) for x in row] for row in Bst.tolist()],
                'integral': all(x.is_integer for x in Bst),
                'preserves_form': bool(Bst.T*GMs*Bst == GMs),
                'charpoly': str(sp.factor(Bst.charpoly().as_expr())),
                'eigenvalues': [str(sp.nsimplify(x)) for x in Bst.eigenvals()]}
# does the boost fix the time direction w = sum n_i up to sign? (it should not, it is a boost)
w = sp.Matrix([1,1,1,1]); OUT['boost_on_w'] = [int(x) for x in (Bst*w)]
json.dump(OUT, open('<local-path>','w'), indent=1, default=str)
for k,v in OUT.items(): print(k, ':', v)
