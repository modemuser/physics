"""Run 1055: the Ricci tensor to second order for the static metric with a ruler that differs by direction."""
import itertools, json, os
import sympy as sp
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}
x, y, z, eps, c0, c1, kap = sp.symbols("x y z eps c0 c1 kappa"); X = (x, y, z)
# a general harmonic polynomial of degree two (no constant: it can be put into x)
a = sp.symbols("a1:4"); b = sp.symbols("b1:6")
Bm = sp.Matrix([[b[0], b[2], b[3]], [b[2], b[1], b[4]], [b[3], b[4], -b[0] - b[1]]])
u = sp.symbols("u0") + sum(a[i] * X[i] for i in range(3)) + sp.Rational(1, 2) * sum(Bm[i, j] * X[i] * X[j] for i in range(3) for j in range(3))
assert sp.simplify(sum(sp.diff(u, v, 2) for v in X)) == 0
# chi_ij: polynomial of degree <= 4 with laplacian d_iu d_ju, divergence (1/4) d_j(u^2), trace u^2/2
mons = [x ** i * y ** j * z ** k for i in range(5) for j in range(5) for k in range(5) if i + j + k <= 4]
pairs = [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)]; unk = {p: sp.symbols("k%d%d_0:%d" % (p[0], p[1], len(mons))) for p in pairs}
chi = sp.zeros(3, 3)
for p in pairs:
    e = sum(c * m for c, m in zip(unk[p], mons)); chi[p[0], p[1]] = e; chi[p[1], p[0]] = e
eqs = []
def coeffs(expr):
    return sp.Poly(sp.expand(expr), x, y, z).coeffs()
for (i, j) in pairs:
    eqs += coeffs(sum(sp.diff(chi[i, j], v, 2) for v in X) - sp.diff(u, X[i]) * sp.diff(u, X[j]))
for j in range(3):
    eqs += coeffs(sum(sp.diff(chi[i, j], X[i]) for i in range(3)) - sp.Rational(1, 4) * sp.diff(u ** 2, X[j]))
eqs += coeffs(chi[0, 0] + chi[1, 1] + chi[2, 2] - u ** 2 / 2)
allunk = [s for p in pairs for s in unk[p]]
sol = sp.solve(eqs, allunk, dict=True)
assert sol, "no chi found"
chi = chi.subs(sol[0]); free = sorted(chi.free_symbols - set(a) - set(b) - {x, y, z, sp.Symbol("u0")}, key=str)
chi = chi.subs({s: 0 for s in free})
print("chi_ij found: a polynomial of degree 4; free coefficients left (set to zero): %d" % len(free))
chk = max(len(coeffs(sum(sp.diff(chi[i, j], v, 2) for v in X) - sp.diff(u, X[i]) * sp.diff(u, X[j]))) and 0 for i, j in pairs)

# series arithmetic in eps, truncated after eps^2
def ser(e):
    e = sp.expand(e); return [e.coeff(eps, n) for n in range(3)]
def mul(p, q):
    return [sp.expand(sum(p[i] * q[n - i] for i in range(n + 1))) for n in range(3)]
def add(*ps):
    return [sp.expand(sum(p[n] for p in ps)) for n in range(3)]
def scale(c, p):
    return [sp.expand(c * t) for t in p]
def d(p, v):
    return [sp.diff(t, v) for t in p]
U = eps * u; g = [[[0, 0, 0] for _ in range(4)] for _ in range(4)]
g[0][0] = ser(-(1 - 2 * U + c0 * U ** 2))
for i in range(3):
    for j in range(3):
        g[i + 1][j + 1] = ser((1 + 2 * U + c1 * U ** 2) * (1 if i == j else 0) - 4 * kap * eps ** 2 * chi[i, j])
# inverse to order eps^2: g = eta + h1 + h2, ginv = eta - h1 - h2 + h1 eta h1 (indices raised with eta)
eta = [-1, 1, 1, 1]; gi = [[[0, 0, 0] for _ in range(4)] for _ in range(4)]
for m in range(4):
    for n in range(4):
        h1 = g[m][n][1]; h2 = g[m][n][2]
        quad = sum(g[m][k][1] * eta[k] * g[k][n][1] for k in range(4))
        gi[m][n] = [sp.Integer(eta[m]) if m == n else 0, sp.expand(-eta[m] * eta[n] * h1), sp.expand(-eta[m] * eta[n] * h2 + eta[m] * eta[n] * quad)]
# check the inverse
for m in range(4):
    for n in range(4):
        prod = add(*[mul(g[m][k], gi[k][n]) for k in range(4)])
        want = [1 if m == n else 0, 0, 0]
        assert all(sp.simplify(prod[t] - want[t]) == 0 for t in range(3)), (m, n)
co = (None, x, y, z)
def D(p, mu):
    return [0, 0, 0] if mu == 0 else d(p, co[mu])
Gam = [[[None] * 4 for _ in range(4)] for _ in range(4)]
for al in range(4):
    for m in range(4):
        for n in range(4):
            tot = [0, 0, 0]
            for be in range(4):
                inner = add(D(g[be][m], n), D(g[be][n], m), scale(-1, D(g[m][n], be)))
                tot = add(tot, scale(sp.Rational(1, 2), mul(gi[al][be], inner)))
            Gam[al][m][n] = tot
Ric = {}
for m in range(4):
    for n in range(m, 4):
        tot = [0, 0, 0]
        for al in range(4):
            tot = add(tot, D(Gam[al][m][n], al), scale(-1, D(Gam[al][m][al], n)))
            for be in range(4):
                tot = add(tot, mul(Gam[al][al][be], Gam[be][m][n]), scale(-1, mul(Gam[al][n][be], Gam[be][m][al])))
        Ric[(m, n)] = [sp.factor(sp.expand(t)) for t in tot]
print("order eps^1 of the Ricci tensor (must vanish, u harmonic):", {k: v[1] for k, v in Ric.items() if v[1] != 0} or "all zero")
second = {k: sp.expand(v[2]) for k, v in Ric.items()}
# conditions on c0, c1, kappa: every coefficient of every monomial in x, y, z, a, b, u0 must vanish
conds = set()
for k, e in second.items():
    if e != 0:
        for c in sp.Poly(e, x, y, z, *a, *b, sp.Symbol("u0")).coeffs():
            conds.add(sp.factor(c))
conds = [c for c in conds if c != 0]
solc = sp.solve(conds, [c0, c1, kap], dict=True)
print("values of (c0, c1, kappa) for which the Ricci tensor vanishes at order eps^2 for every u:", solc)
OUT["solution"] = str(solc)
def left(vals):
    return {k: sp.factor(e.subs(vals)) for k, e in second.items() if sp.simplify(e.subs(vals)) != 0}
p1 = left({c0: 2, c1: sp.Rational(3, 2), kap: 0})
print("paper I alone (c0 = 2, c1 = 3/2, kappa = 0): components left at order eps^2: %d of 10" % len(p1))
# say what is left in terms of slopes: compare with d_iu d_ju and delta |grad u|^2
gu = [sp.diff(u, v) for v in X]; g2 = sum(t ** 2 for t in gu)
for (m, n), e in sorted(p1.items()):
    if m == 0 and n == 0:
        print("   R_00 left: %s x |grad u|^2" % sp.simplify(e / g2))
    elif m >= 1:
        A, Bc, Cc = sp.symbols("A B C"); expr = sp.expand(e - A * gu[m - 1] * gu[n - 1] - (Bc * g2 if m == n else 0) - Cc * u * sp.diff(u, X[m - 1], X[n - 1]))
        s2 = sp.solve(sp.Poly(expr, x, y, z, *a, *b, sp.Symbol("u0")).coeffs(), [A, Bc, Cc], dict=True)
        print("   R_%d%d left = A d_iu d_ju + B delta |grad u|^2 + C u d_id_ju with %s" % (m, n, s2))
for name, vals in (("the tower's ruler with paper I's clock (c0 = 2, c1 = 2, kappa = 1)", {c0: 2, c1: 2, kap: 1}), ("clock and ruler read at U = u + u^2/4 (c0 = 3/2, c1 = 2, kappa = 1)", {c0: sp.Rational(3, 2), c1: 2, kap: 1})):
    print("%s: components left: %d of 10" % (name, len(left(vals)))); OUT[name] = len(left(vals))
json.dump(OUT, open(os.path.join(HERE, "res_twobody.json"), "w"), indent=1)
