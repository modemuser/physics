"""Run 1143: the ten equations with shares that change in time, by computer algebra."""
import sympy as sp
t, x, y, z, e = sp.symbols('t x y z epsilon'); X = [t, x, y, z]; S = [x, y, z]; d = sp.diff; n = 4
def ricci_fn(g, gi, first=None):
    f = (lambda q: q) if first is None else first
    G = [[[f(sum(gi[i, l] * (d(g[l, j], X[k]) + d(g[l, k], X[j]) - d(g[j, k], X[l])) for l in range(n)) / 2) for k in range(n)] for j in range(n)] for i in range(n)]
    return lambda j, k: sum(d(G[i][j][k], X[i]) - d(G[i][j][i], X[k]) + sum(G[i][i][l] * G[l][j][k] - G[i][k][l] * G[l][j][i] for l in range(n)) for i in range(n))
a = sp.Function('a')(t, x, y, z); w = sp.Function('w')(t, x, y, z); N = a / w; L = 4 * w ** 2
g = sp.diag(-N ** 2, L ** 2, L ** 2, L ** 2); gi = sp.diag(-1 / N ** 2, 1 / L ** 2, 1 / L ** 2, 1 / L ** 2); R = ricci_fn(g, gi)
h = d(w, t) / a
for i in (1, 2):
    r = sp.simplify(R(0, i)); c = sp.simplify(r / (N * d(h, X[i])))
    print("T1. R_0%d / [(alpha/omega) d_%d(omega-dot/alpha)] = %s" % (i, i, c), flush=True)
Rs = sp.simplify(sum(gi[m, m] * R(m, m) for m in range(4))); Gtt = sp.simplify((R(0, 0) - g[0, 0] * Rs / 2) / N ** 2)
lapw = sum(d(w, s, 2) for s in S)
print("T2. G_tt/N^2 - [12 h^2 - lap(omega)/(4 omega^5)] =", sp.simplify(Gtt - (12 * h ** 2 - lapw / (4 * w ** 5))), flush=True)
# T3: one body moving slowly
m, V1, V2, V3 = sp.symbols('m V1 V2 V3'); V = [V1, V2, V3]
rr = sp.sqrt(sum((S[i] - e * V[i] * t) ** 2 for i in range(3))); u = m / (2 * rr); a1 = (1 - u) / 2; w1 = (1 + u) / 2; N1 = a1 / w1; L1 = 4 * w1 ** 2
first = lambda q: q.subs(e, 0) + e * d(q, e).subs(e, 0)
pt = {x: sp.Rational(13, 10), y: sp.Rational(-7, 10), z: sp.Rational(9, 10), t: sp.Rational(3, 10), m: sp.Rational(2, 5), V1: sp.Rational(1, 3), V2: sp.Rational(-1, 5), V3: sp.Rational(1, 7)}
for flow in (True, False):
    g1 = sp.diag(-N1 ** 2, L1 ** 2, L1 ** 2, L1 ** 2); g1i = sp.diag(-1 / N1 ** 2, 1 / L1 ** 2, 1 / L1 ** 2, 1 / L1 ** 2)
    if flow:
        for i in range(3):
            g1[0, i + 1] = g1[i + 1, 0] = -(L1 ** 2 - N1 ** 2) * e * V[i]; g1i[0, i + 1] = g1i[i + 1, 0] = g1[0, i + 1] / (N1 ** 2 * L1 ** 2)
    R1 = ricci_fn(g1, g1i, first); worst = 0; worst0 = 0
    for j in range(4):
        for k in range(j, 4):
            val = abs(sp.N(d(R1(j, k), e).subs(e, 0).subs(pt), 25)); worst = max(worst, val)
            if j == 0 and k > 0: worst0 = max(worst0, val)
    print("T3. one moving body, %s the flow: largest first-order entry of the ten %.3e (mixed ones %.3e)" % ("with" if flow else "without", worst, worst0), flush=True)
print("    L^2 - N^2 for small u:", sp.series(((1 + sp.Symbol('u')) ** 4 - ((1 - sp.Symbol('u')) / (1 + sp.Symbol('u'))) ** 2), sp.Symbol('u'), 0, 3))
# T4: waves in the five-number part
f = sp.Function('f')(t, z); q = sp.Function('q')(t, z)
g2 = sp.diag(-1, 1, 1, 1) + e * sp.Matrix([[0, 0, 0, 0], [0, f, q, 0], [0, q, -f, 0], [0, 0, 0, 0]]); g2i = sp.diag(-1, 1, 1, 1) - e * sp.Matrix([[0, 0, 0, 0], [0, f, q, 0], [0, q, -f, 0], [0, 0, 0, 0]])
R2 = ricci_fn(g2, g2i, first); out = {}
for j in range(4):
    for k in range(j, 4):
        v = sp.simplify(d(R2(j, k), e).subs(e, 0))
        if v != 0: out[(j, k)] = v
print("T4. waves: nonzero first-order components:", out)
