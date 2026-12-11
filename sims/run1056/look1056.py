"""Run 1056: taking apart what paper I leaves over for bodies at rest (see lab_notes.md)."""
import json, os
import sympy as sp
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}
x, y, z = sp.symbols("x y z", real=True); X = (x, y, z)


def left(u):
    g = [sp.diff(u, v) for v in X]; g2 = sum(t ** 2 for t in g)
    return sp.Matrix(3, 3, lambda i, j: -sp.Rational(3, 2) * g[i] * g[j] + (sp.Rational(1, 2) * g2 if i == j else 0) + sp.Rational(1, 2) * u * sp.diff(u, X[i], X[j]))


# E1 for a general harmonic function: use the generic polynomial of degree 3 (enough for the divergence, which has third slopes)
cs = sp.symbols("c0:20"); mons = [x ** i * y ** j * z ** k for i in range(4) for j in range(4) for k in range(4) if i + j + k <= 3]
u = sum(c * m for c, m in zip(cs, mons)); lap = sp.Poly(sum(sp.diff(u, v, 2) for v in X), x, y, z).coeffs()
sol = sp.solve(lap, cs, dict=True)[0]; u = u.subs(sol)
R = left(u); tr = sp.expand(R.trace()); div = [sp.expand(sum(sp.diff(R[i, j], X[i]) for i in range(3))) for j in range(3)]
OUT["E1"] = dict(trace=str(tr), divergence=str(div)); print("E1: trace = %s; divergence = %s   (general harmonic polynomial of degree 3, %d free coefficients)" % (tr, div, len(u.free_symbols) - 3))
# E2, E3: one body, two bodies, at points with exact numbers (general symbolic simplification is too slow)
m1, m2 = sp.symbols("m1 m2", positive=True); dd = 2
r1 = sp.sqrt((x + 1) ** 2 + y ** 2 + z ** 2); r2 = sp.sqrt((x - 1) ** 2 + y ** 2 + z ** 2); u1 = m1 / r1; u2 = m2 / r2
L1 = left(u1); L2 = left(u2); L12 = left(u1 + u2)
pts = {"a test point": {x: sp.Rational(1, 7), y: sp.Rational(2, 5), z: -sp.Rational(1, 3)}, "half way": {x: 0, y: 0, z: 0},
       "a quarter of the way": {x: -sp.Rational(1, 2), y: 0, z: 0}, "on the plane half way, at height d/2": {x: 0, y: 1, z: 0}}
one = max(abs(sp.N(e.subs(pts["a test point"]).subs({m1: 1}))) for e in L1)
print("E2: one body alone, at a test point: largest entry %.1e" % one)
for name, P in pts.items():
    M = (L12 - L1 - L2).subs(P).applyfunc(sp.nsimplify).applyfunc(sp.simplify); Ms = (M / (m1 * m2)).applyfunc(sp.simplify)
    ev = sorted([complex(sp.N(e)).real for e in Ms.eigenvals(multiple=True)])
    print("    two bodies 2 apart, %s: left over = m1 m2 x %s; depends on the masses otherwise: %s; eigenvalues %s; trace %s" %
          (name, Ms.tolist(), bool(Ms.free_symbols), [round(e, 5) for e in ev], sp.simplify(Ms.trace())))
    OUT[name] = str(Ms.tolist())
# E4: one body, is the correction a relabelling?
m, a_ = sp.symbols("m a"); r = sp.sqrt(x ** 2 + y ** 2 + z ** 2); uu = m / r
# chi_ij for u = m/r: try chi = m^2 (A x_i x_j / r^4 + B delta / r^2), fit A, B to the three conditions
A, B = sp.symbols("A B"); chi = sp.Matrix(3, 3, lambda i, j: m ** 2 * (A * X[i] * X[j] / r ** 4 + (B / r ** 2 if i == j else 0)))
conds = []
for i in range(3):
    for j in range(i, 3):
        conds.append(sp.simplify((sum(sp.diff(chi[i, j], v, 2) for v in X) - sp.diff(uu, X[i]) * sp.diff(uu, X[j])).subs({x: 1, y: 2, z: 3})))
conds.append(sp.simplify((chi.trace() - uu ** 2 / 2).subs({x: 1, y: 2, z: 3})))
sAB = sp.solve(conds, [A, B], dict=True); print("E4: chi_ij for one body = m^2 (A x_i x_j / r^4 + B delta_ij / r^2) with %s" % sAB)
chi1 = chi.subs(sAB[0]); chk = max(sp.simplify(sum(sp.diff(chi1[i, j], v, 2) for v in X) - sp.diff(uu, X[i]) * sp.diff(uu, X[j])) for i in range(3) for j in range(3))
corr = -4 * chi1 + sp.Rational(1, 2) * uu ** 2 * sp.eye(3); xi = [a_ * m ** 2 * v / r ** 2 for v in X]
diff = sp.Matrix(3, 3, lambda i, j: sp.simplify(corr[i, j] - sp.diff(xi[j], X[i]) - sp.diff(xi[i], X[j])))
sa = sp.solve([sp.simplify(e.subs({x: 1, y: 2, z: 3})) for e in diff], a_, dict=True)
print("    the laplacian condition holds: %s; correction = d_i xi_j + d_j xi_i with xi_i = a m^2 x_i / r^2 for %s; what is left then: %s" %
      (chk == 0, sa, sp.simplify(diff.subs(sa[0])) if sa else "no such a"))
OUT["E4"] = dict(AB=str(sAB), a=str(sa))
json.dump(OUT, open(os.path.join(HERE, "res_look.json"), "w"), indent=1)
