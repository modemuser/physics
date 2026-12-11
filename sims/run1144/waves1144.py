"""Run 1144: plane waves in the labelling where everything waves: which amplitudes reach the curvature."""
import sympy as sp, itertools
t, x, y, z = sp.symbols('t x y z'); X = [t, x, y, z]; d = sp.diff; f = sp.Function('f')(t - z); eta = sp.diag(-1, 1, 1, 1)
def riemann(h): return {(a, b, c, e): sp.simplify((d(h[a, e], X[b], X[c]) + d(h[b, c], X[a], X[e]) - d(h[b, e], X[a], X[c]) - d(h[a, c], X[b], X[e])) / 2) for a, b, c, e in itertools.product(range(4), repeat=4)}
k = sp.Matrix([-1, 0, 0, 1]); h1 = f * k * k.T
R1 = riemann(h1); print("W1. field wave with its companions (h_00 = f, h_0z = -f, h_zz = f): nonzero curvature components:", sum(1 for v in R1.values() if v != 0))
names = {}; A = sp.zeros(4, 4)
for i in range(4):
    for j in range(i, 4):
        s = sp.Symbol('A%d%d' % (i, j)); A[i, j] = A[j, i] = s
kup = sp.Matrix([1, 0, 0, 1])        # k^mu
cond = [sum(kup[m] * A[m, n] for m in range(4)) for n in range(4)]
sol = sp.solve(cond, [A[0, 0], A[0, 1], A[0, 2], A[0, 3]], dict=True)[0]; A2 = A.subs(sol)
free = sorted(A2.free_symbols, key=str); print("W2. amplitudes left after 'no divergence':", free)
trA = sum(eta[m, m] * A2[m, m] for m in range(4)); h2 = (4 * A2 - 2 * eta * trA) * f
R2 = riemann(h2); vals = set(sp.factor(v / d(f, t, 2)) for v in R2.values() if v != 0)
print("    distinct nonzero curvature components over f'':", vals)
dep = set().union(*[v.free_symbols for v in vals]); print("    they depend on:", sorted(dep, key=str))
u, v = sp.symbols('u v'); ok = all(sp.simplify(val.subs({sp.Symbol('A11'): u + sp.Symbol('A22')}).diff(sp.Symbol('A22'))) == 0 for val in vals)
print("    only through A11 - A22 and A12:", ok and dep <= {sp.Symbol('A11'), sp.Symbol('A22'), sp.Symbol('A12')})
