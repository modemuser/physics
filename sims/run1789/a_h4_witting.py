"""H-044: the H4 fold of E8 with the golden ratio, and the 40 Witting rays, on the project's 240 roots.
Exact over Q(sqrt5) (sympy) for the fold; exact integers for the rays.
Roots: tower/e8.py (simple-root coordinates, Bourbaki order, Gram = Cartan matrix)."""
import sys, json, itertools
sys.path.insert(0, '<local-path>')
import sympy as sp
from tower import e8

A = sp.Matrix(e8.CARTAN)
R = [sp.Matrix(v) for v in e8.ROOTS]
assert len(R) == 240 and all((r.T*A*r)[0] == 2 for r in R)

def refl(j):
    """matrix of the mirror of node j (0-based) on coefficient vectors"""
    M = sp.eye(8)
    for i in range(8):
        # s_j(e_i) = e_i - <e_i, a_j> a_j  (Cartan symmetric, |a_j|^2 = 2)
        M[j, i] -= A[j, i]
    return M
S = [refl(j) for j in range(8)]
c = sp.eye(8)
for j in range(8):
    c = c*S[j]                      # Coxeter element s1 s2 ... s8 (Bourbaki labels)
assert c**30 == sp.eye(8) and c**15 != sp.eye(8) and c**10 != sp.eye(8) and c**6 != sp.eye(8)
x = sp.symbols('x')
print('charpoly of c:', sp.factor(c.charpoly(x).as_expr()))

# --- (a) the H4 fold.  f1 = prod_{m in {1,11,19,29}} (x - zeta^m), a quartic over Q(sqrt5)
s5 = sp.sqrt(5); phi = (1+s5)/2
import cmath
facs = sp.factor_list(sp.cyclotomic_poly(30, x), extension=s5)[1]
assert len(facs) == 2
z1 = cmath.exp(2j*cmath.pi/30)
f1 = [sp.Poly(f, x) for f, e in facs if abs(complex(sp.N(f.subs(x, sp.Float(z1.real)+sp.I*sp.Float(z1.imag))))) < 1e-9][0]
f2 = [sp.Poly(f, x) for f, e in facs if sp.Poly(f, x) != f1][0]
for m in (1, 11, 19, 29):
    zm = cmath.exp(2j*cmath.pi*m/30)
    assert abs(complex(sp.N(f1.as_expr().subs(x, sp.Float(zm.real)+sp.I*sp.Float(zm.imag))))) < 1e-9
lc = f1.LC(); f1 = sp.Poly(sp.expand(f1.as_expr()/lc), x); lc2 = f2.LC(); f2 = sp.Poly(sp.expand(f2.as_expr()/lc2), x)
print('f1 =', f1.as_expr()); print('f2 =', f2.as_expr())
phi30 = sp.Poly(sp.cyclotomic_poly(30, x), x)
assert sp.expand(f1.as_expr()*f2.as_expr() - phi30.as_expr()) == 0
def polyM(P, M):
    out = sp.zeros(8)
    for cf in P.all_coeffs():
        out = out*M + cf*sp.eye(8)
    return out.applyfunc(sp.simplify)
K1 = polyM(f1, c); K2 = polyM(f2, c)
B1 = sp.Matrix.hstack(*K1.nullspace(simplify=True))   # V1 = ker f1(c): the H4 space (exponents 1,11,19,29)
B2 = sp.Matrix.hstack(*K2.nullspace(simplify=True))
assert B1.shape == (8, 4) and B2.shape == (8, 4)
G1 = (B1.T*A*B1).applyfunc(sp.simplify)
P1 = (B1*G1.inv()*B1.T*A).applyfunc(sp.simplify)        # orthogonal projector onto V1 for the E8 form
assert (P1*P1 - P1).applyfunc(sp.simplify) == sp.zeros(8)
# norm of the image of each root
def nrm(v): return sp.nsimplify(sp.simplify((v.T*A*v)[0]), [s5])
imgs = [P1*r for r in R]
norms = [nrm(v) for v in imgs]
shells = {}
for r, v, n in zip(R, imgs, norms):
    shells.setdefault(n, []).append(v)
print('shells (squared radius: count):', {str(k): len(v) for k, v in shells.items()})
(ra, Va), (rb, Vb) = sorted(shells.items(), key=lambda t: float(t[0]))
ratio = sp.nsimplify(sp.simplify(rb/ra), [s5])
print('ratio of squared radii', ratio, ' phi^2 =', sp.simplify(phi**2), ' equal:', sp.simplify(ratio - phi**2) == 0)
# distinct images
num = sp.lambdify([], sp.Matrix.hstack(*imgs), 'numpy')
import numpy as np
Inum = np.array(sp.N(sp.Matrix.hstack(*imgs), 30)).astype(float)
dist = len({tuple(np.round(Inum[:, k], 9)) for k in range(240)})
print('distinct images:', dist)
# 600-cell test: normalised inner products from each vertex, exact
def inner(u, v): return sp.nsimplify(sp.simplify((u.T*A*v)[0]), [s5])
cell_ok = {}
expected = {1: 1, phi/2: 12, sp.Rational(1, 2): 20, 1/(2*phi): 12, 0: 30}
for name, rr, V in (('inner', ra, Va), ('outer', rb, Vb)):
    # numeric first (fast) then exact on vertex 0 and 5 vertices
    Vn = np.array(sp.N(sp.Matrix.hstack(*V), 30)).astype(float)
    An = np.array(A).astype(float)
    Gm = Vn.T@An@Vn/float(rr)
    vals = np.round(Gm, 9)
    pattern = set()
    for i in range(120):
        u, cnt = np.unique(vals[i], return_counts=True)
        pattern.add(tuple(zip(u.tolist(), cnt.tolist())))
    exact_rows = []
    for i in (0, 17, 59):
        row = {}
        for j in range(120):
            t = sp.nsimplify(sp.simplify(inner(V[i], V[j])/rr), [s5])
            row[t] = row.get(t, 0)+1
        exact_rows.append({str(k): v for k, v in sorted(row.items(), key=lambda t: -float(t[0]))})
    cell_ok[name] = dict(sq_radius=str(rr), n=len(V), patterns=len(pattern), pattern=[list(p) for p in pattern][0], exact_rows=exact_rows)
    print(name, cell_ok[name])
# basis of V1 in root coordinates (exact), and a basis of the projection map
print('basis of V1 (columns, simple-root coordinates):'); sp.pprint(B1)
print('Gram of that basis:'); sp.pprint(G1)

# --- (b) the Witting rays: w = c^10
w = c**10
assert w**3 == sp.eye(8) and w != sp.eye(8)
assert (w - sp.eye(8)).det() != 0                 # no fixed vector
assert (w**2 + w + sp.eye(8)) == sp.zeros(8)       # w^2 + w + 1 = 0: E8 is a Z[w]-module
Ri = [tuple(int(a) for a in v) for v in e8.ROOTS]
wi = [[int(a) for a in row] for row in w.tolist()]
def ap(M, v): return tuple(sum(M[i][j]*v[j] for j in range(8)) for i in range(8))
Ai = e8.CARTAN
def ip(u, v): return sum(u[i]*Ai[i][j]*v[j] for i in range(8) for j in range(8))
seen = {}; rays = []
for v in Ri:
    if v in seen: continue
    orb = set()
    u = v
    for k in range(3):
        orb.add(u); orb.add(tuple(-a for a in u)); u = ap(wi, u)
    for o in orb: seen[o] = len(rays)
    rays.append(sorted(orb))
sizes = sorted({len(o) for o in rays})
print('rays:', len(rays), 'orbit sizes', sizes)
# Hermitian orthogonality: v orthogonal to the complex line of u iff <u,v> = 0 and <w u, v> = 0
rep = [o[0] for o in rays]
orth = [[j for j in range(40) if j != i and ip(rep[i], rep[j]) == 0 and ip(ap(wi, rep[i]), rep[j]) == 0] for i in range(40)]
deg = sorted({len(o) for o in orth})
# check orthogonality is a property of rays (any member)
for i in range(40):
    for j in orth[i]:
        assert all(ip(a, b) == 0 for a in rays[i] for b in rays[j])
# orthogonal tetrads
tet = set()
for i in range(40):
    for j, k, l in itertools.combinations(orth[i], 3):
        if k in orth[j] and l in orth[j] and l in orth[k]:
            tet.add(tuple(sorted((i, j, k, l))))
per_ray = sorted({sum(1 for t in tet if i in t) for i in range(40)})
# inner products |h|^2 between rays: real <u,v>^2 + ... use the Hermitian form h(u,v) = <u,v> + (<u,v> - 2<wu,v>)/sqrt(-3)... count classes by (<u,v>, <wu,v>) up to units
cls = {}
for i in range(40):
    for j in range(40):
        if i == j: continue
        a, b = ip(rep[i], rep[j]), ip(ap(wi, rep[i]), rep[j])
        # |h|^2 for h = (2/3)[(a) - ...]: use the invariant a^2 - a b + b^2 (the norm form of Z[w]) up to scale
        key = sp.Rational(2, 3)*(a*a + a*b + b*b)   # |projection of v on the complex line of u|^2 (Gram of u, wu is [[2,-1],[-1,2]])
        cls[key] = cls.get(key, 0)+1
print('ray orthogonality degree', deg, 'tetrads', len(tet), 'tetrads per ray', per_ray)
print('norm-form classes between distinct rays ((2/3)(a^2+ab+b^2) = squared length of the projection on the line, ordered pairs):', cls)
json.dump(dict(charpoly=str(sp.factor(c.charpoly(x).as_expr())), f1=str(f1.as_expr()), shells={str(k): len(v) for k, v in shells.items()},
               ratio=str(ratio), ratio_is_phi2=bool(sp.simplify(ratio-phi**2) == 0), distinct=dist, cells=cell_ok,
               B1=str(B1.tolist()), G1=str(G1.tolist()), rays=len(rays), ray_sizes=sizes, orth_degree=deg,
               tetrads=len(tet), tetrads_per_ray=per_ray, normform_classes={str(k): v for k, v in cls.items()}),
          open('<local-path>', 'w'), indent=1)
