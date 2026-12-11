"""Run 1121, B1: the Ricci tensor of the boosted field at a point, by high-precision differences (see lab_notes.md)."""
import mpmath as mp
mp.mp.dps = 40; Mm = mp.mpf("0.6")
def metric(X, V):
    t, x, y, z = X; r = mp.sqrt(x * x + y * y + (z - V * t) ** 2); u = Mm / (2 * r); Nn = (1 - u) / (1 + u); Ll = (1 + u) ** 2; g = mp.zeros(4, 4)
    g[0, 0] = -Nn ** 2; g[1, 1] = g[2, 2] = g[3, 3] = Ll ** 2; g[0, 3] = g[3, 0] = -(Ll ** 2 - Nn ** 2) * V; return g
def dg(X, V, c, h=mp.mpf("1e-10")):
    Xp = list(X); Xm = list(X); Xp[c] += h; Xm[c] -= h; return (metric(Xp, V) - metric(Xm, V)) / (2 * h)
def gamma(X, V):
    gi = metric(X, V) ** -1; d = [dg(X, V, c) for c in range(4)]
    return [[[sum(gi[a, e] * (d[c][e, b] + d[b][e, c] - d[e][b, c]) for e in range(4)) / 2 for c in range(4)] for b in range(4)] for a in range(4)]
def ricci(X, V, h=mp.mpf("1e-8")):
    G = gamma(X, V); dG = []
    for c in range(4):
        Xp = list(X); Xm = list(X); Xp[c] += h; Xm[c] -= h; Gp, Gm = gamma(Xp, V), gamma(Xm, V); dG.append([[[(Gp[a][b][e] - Gm[a][b][e]) / (2 * h) for e in range(4)] for b in range(4)] for a in range(4)])
    return [[sum(dG[a][a][b][c] - dG[c][a][b][a] + sum(G[a][a][e] * G[e][b][c] - G[a][c][e] * G[e][b][a] for e in range(4)) for a in range(4)) for c in range(4)] for b in range(4)]
X = [mp.mpf(0), mp.mpf("1.3"), mp.mpf("-0.7"), mp.mpf("0.9")]; dV = mp.mpf("1e-6")
R0 = ricci(X, mp.mpf(0)); Rp = ricci(X, dV); Rm = ricci(X, -dV)
w0 = max(abs(R0[b][c]) for b in range(4) for c in range(4)); w1 = max(abs((Rp[b][c] - Rm[b][c]) / (2 * dV)) for b in range(4) for c in range(4))
u = Mm / (2 * mp.sqrt(sum(v * v for v in X[1:]))); print("point at distance %.3f, U = %.3f there (strong field)" % (float(Mm / (2 * u)), float(2 * u)))
print("Ricci tensor at V = 0: largest entry %.1e; its slope in V at V = 0: largest entry %.1e" % (float(w0), float(w1)))
# the same with the linear mixed part -4 U V in place of -(L^2 - N^2) V, to see that the check can fail
_m = metric
def metric_lin(X, V):
    g = _m(X, V); t, x, y, z = X; r = mp.sqrt(x * x + y * y + (z - V * t) ** 2); g[0, 3] = g[3, 0] = -4 * (Mm / r) * V; return g
metric = metric_lin; Rp = ricci(X, dV); Rm = ricci(X, -dV); print("with -4 U V in its place: slope in V, largest entry %.1e" % float(max(abs((Rp[b][c] - Rm[b][c]) / (2 * dV)) for b in range(4) for c in range(4))))
