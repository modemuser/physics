"""Run 1153: Einstein's swelling world with one mass, in counts of ticks and bits, against the full equations.
Evaluated to 30 digits at points, for an arbitrary swelling law a(t) (symbolic simplification was too slow)."""
import sympy as sp
t, x, y, z = sp.symbols('t x y z'); X = [t, x, y, z]; d = sp.diff; n = 4; m = sp.Rational(3, 10)
OUTS = []
for name, a in (("a = 1 + t/5 + t^2/7", 1 + t / 5 + t ** 2 / 7), ("a = (1 + t)^(2/3)", (1 + t) ** sp.Rational(2, 3))):
    r = sp.sqrt(x * x + y * y + z * z); u = m / (2 * a * r); tau = sp.sqrt(a) * (1 - u) / 2; eta = sp.sqrt(a) * (1 + u) / 2; h = d(a, t) / (2 * a)
    N = tau / eta; L = 4 * eta ** 2; g = sp.diag(-N ** 2, L ** 2, L ** 2, L ** 2); gi = sp.diag(-1 / N ** 2, 1 / L ** 2, 1 / L ** 2, 1 / L ** 2)
    G = [[[sum(gi[i, l] * (d(g[l, j], X[k]) + d(g[l, k], X[j]) - d(g[j, k], X[l])) for l in range(n)) / 2 for k in range(n)] for j in range(n)] for i in range(n)]
    def ric(j, k): return sum(d(G[i][j][k], X[i]) - d(G[i][j][i], X[k]) + sum(G[i][i][l] * G[l][j][k] - G[i][k][l] * G[l][j][i] for l in range(n)) for i in range(n))
    Rexpr = {(j, k): ric(j, k) for j in range(4) for k in range(j, 4)}
    print(name)
    for pt in ({t: sp.Rational(2, 5), x: sp.Rational(13, 10), y: sp.Rational(-7, 10), z: sp.Rational(9, 10)}, {t: sp.Rational(6, 5), x: sp.Rational(-21, 10), y: sp.Rational(3, 2), z: sp.Rational(1, 2)}):
        ev = lambda e: sp.N(e.subs(pt), 30)
        R = sp.zeros(4, 4)
        for (j, k), e in Rexpr.items(): R[j, k] = R[k, j] = ev(e)
        gp = g.subs(pt).evalf(30); gip = gi.subs(pt).evalf(30); Rs = sum(gip[q, q] * R[q, q] for q in range(4)); Gm = R - gp * Rs / 2
        H = ev(d(a, t) / a); Hd = ev(d(d(a, t) / a, t)); up = ev(u); Np = ev(N); Lp = ev(L)
        cnt = [ev(tau + eta - sp.sqrt(a)), ev(d(eta, t) - h * tau), ev(d(tau, t) - h * eta), ev(sum(d(eta, s, 2) for s in (x, y, z)))]
        p = [Gm[i, i] / Lp ** 2 / (8 * sp.pi.evalf(30)) for i in (1, 2, 3)]; pw = -(3 * H ** 2 + 2 * Hd * (1 + up) / (1 - up)) / (8 * sp.pi.evalf(30))
        print("   counts (budget, d eta/dt - h tau, d tau/dt - h eta, lap eta): %s" % ["%.1e" % abs(c) for c in cnt])
        print("   E1 mixed: %s | (eta/tau)^2 G_00 = %.12f, 3 H^2 = %.12f (diff %.1e) | off-diagonal space parts: %s" % (["%.1e" % abs(Gm[0, i]) for i in (1, 2, 3)], Gm[0, 0] / Np ** 2, 3 * H ** 2, abs(Gm[0, 0] / Np ** 2 - 3 * H ** 2), ["%.1e" % abs(Gm[i, j]) for i, j in ((1, 2), (1, 3), (2, 3))]))
        print("      space parts as a pressure: %.12f %.12f %.12f; the known form -(3H^2 + 2H'(1+u)/(1-u))/8pi = %.12f" % (p[0], p[1], p[2], pw), flush=True)
