"""226b theory: counts metric ds^2 = -(T/H)^2 dt^2 + H^4 dx^2 with a GENERAL harmonic U(x,y,z). Exact Ricci tensor."""
import time, sympy as sp
t0 = time.time()
t, x, y, z = sp.symbols('t x y z', real=True)
X = [t, x, y, z]
U = sp.Function('U')(x, y, z)
H = 1 + U/2; T = 1 - U/2
g = sp.diag(-(T/H)**2, H**4, H**4, H**4)
ginv = sp.diag(*[1/g[i, i] for i in range(4)])
n = 4
Gam = [[[sum(ginv[a, d]*(sp.diff(g[d, b], X[c]) + sp.diff(g[d, c], X[b]) - sp.diff(g[b, c], X[d])) for d in range(n))/2
         for c in range(n)] for b in range(n)] for a in range(n)]
def Ric(b, c):
    e = sum(sp.diff(Gam[a][b][c], X[a]) - sp.diff(Gam[a][b][a], X[c]) for a in range(n))
    e += sum(Gam[a][a][d]*Gam[d][b][c] - Gam[a][c][d]*Gam[d][b][a] for a in range(n) for d in range(n))
    return e
harm = {sp.Derivative(U, (z, 2)): -sp.Derivative(U, (x, 2)) - sp.Derivative(U, (y, 2))}
res = {}
for (b, c) in [(0, 0), (1, 1), (1, 2), (2, 2), (3, 3), (1, 3)]:
    e = sp.factor(sp.simplify(Ric(b, c).subs(harm).doit()))
    res[(b, c)] = e
    print(f'R_{b}{c} =', e)
print('t = %.1f s' % (time.time() - t0))
# second-order part: scale U -> eps U, expand
eps = sp.symbols('epsilon')
for k, e in res.items():
    s = sp.series(e.subs(U, eps*U).doit(), eps, 0, 3).removeO()
    print(f'R_{k} to O(U^2):', sp.factor(sp.simplify(s.coeff(eps, 2))))
# point masses: does R_12 vanish for U = M1/r1 + M2/r2 ? Evaluate the exact expression numerically.
M1, M2, d = 1.0, 0.7, 6.0
Up = M1/sp.sqrt((x - d/2)**2 + y**2 + z**2) + M2/sp.sqrt((x + d/2)**2 + y**2 + z**2)
for k, e in res.items():
    ee = e.subs(U, Up).doit()
    vals = [float(ee.subs({x: px, y: py, z: pz})) for px, py, pz in [(0.3, 2.0, 1.0), (5.0, 3.0, -2.0), (0.0, 4.0, 0.0)]]
    print(f'two masses R_{k} at 3 points:', ['%.3e' % v for v in vals])
Us = (M1 + M2)/sp.sqrt(x**2 + y**2 + z**2)
print('one mass R_11 at a point:', float(res[(1, 1)].subs(U, Us).doit().subs({x: 0.3, y: 2.0, z: 1.0})))
print('total t = %.1f s' % (time.time() - t0))
