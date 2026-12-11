"""Run 1123: a rule of second order that both exact one-body fields solve (see lab_notes.md)."""
import mpmath as mp
mp.mp.dps = 40; X0 = [mp.mpf("1.3"), mp.mpf("-0.7"), mp.mpf("0.9")]; V = [mp.mpf("0.3"), mp.mpf("-0.5"), mp.mpf("0.8")]; Jv = [mp.mpf(0), mp.mpf(0), mp.mpf(1)]
def parts(M):
    r = lambda x: mp.sqrt(x[0] ** 2 + x[1] ** 2 + x[2] ** 2); U = lambda x: M / r(x); u = lambda x: M / (2 * r(x)); L = lambda x: (1 + u(x)) ** 2; Nn = lambda x: (1 - u(x)) / (1 + u(x))
    boost = [lambda x, i=i: -(L(x) ** 2 - Nn(x) ** 2) * V[i] for i in range(3)]
    cr = lambda x: [Jv[1] * x[2] - Jv[2] * x[1], Jv[2] * x[0] - Jv[0] * x[2], Jv[0] * x[1] - Jv[1] * x[0]]
    turn = [lambda x, i=i: -4 * (cr(x)[i] / (2 * r(x) ** 3)) / L(x) * M for i in range(3)]          # J taken as M x (unit), so that both are of first order in M
    return U, boost, turn
def d1(f, j, x): return mp.diff(lambda *a: f(list(a)), tuple(x), tuple(1 if k == j else 0 for k in range(3)))
def d2(f, j, k, x): n = [0, 0, 0]; n[j] += 1; n[k] += 1; return mp.diff(lambda *a: f(list(a)), tuple(x), tuple(n))
def residual(U, G, a, b, c, d):
    g = [d1(U, j, X0) for j in range(3)]; H = [[d2(U, j, k, X0) for k in range(3)] for j in range(3)]; dG = [[d1(G[j], i, X0) for j in range(3)] for i in range(3)]      # dG[i][j] = d_i G_j
    out = []
    for i in range(3):
        lap = sum(d2(G[i], j, j, X0) for j in range(3)); out.append(lap + a * sum(g[j] * dG[j][i] for j in range(3)) + b * sum(g[j] * dG[i][j] for j in range(3)) + c * g[i] * sum(dG[j][j] for j in range(3)) + d * sum(G[j](X0) * H[j][i] for j in range(3)))
    return max(abs(v) for v in out)
for name, (a, b, c, d) in (("a = 1/4, b = 7/2, c = -7/2, d = 0", (mp.mpf(1) / 4, mp.mpf(7) / 2, -mp.mpf(7) / 2, 0)), ("the same with d = 2 (b = 11/2): a relabelling more", (mp.mpf(1) / 4, mp.mpf(11) / 2, -mp.mpf(7) / 2, 2)),
                           ("link weight alone, a = 1/4", (mp.mpf(1) / 4, 0, 0, 0)), ("link weight alone, a = 2", (mp.mpf(2), 0, 0, 0)), ("nothing added", (0, 0, 0, 0))):
    row = []
    for M in (mp.mpf("0.1"), mp.mpf("0.05"), mp.mpf("0.025")):
        U, boost, turn = parts(M); row.append((float(residual(U, boost, a, b, c, d) / M ** 2), float(residual(U, turn, a, b, c, d) / M ** 2)))
    print("%-52s residual / M^2 at M = 0.1, 0.05, 0.025:  moving body %s   turning body %s" % (name, " ".join("%.2e" % r_[0] for r_ in row), " ".join("%.2e" % r_[1] for r_ in row)), flush=True)
