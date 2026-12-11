"""Run 1142: mixed (flow) equations and the energy equation of a solid with two shares, by computer algebra."""
import sympy as sp
t, x, y, z, e = sp.symbols('t x y z epsilon'); X = [t, x, y, z]; S = [x, y, z]; d = sp.diff
a = sp.Function('a')(x, y, z); w = sp.Function('w')(x, y, z); F = [sp.Function('F%d' % i)(x, y, z) for i in (1, 2, 3)]
N = a / w; L = 4 * w ** 2
def first(expr): return expr.subs(e, 0) + e * d(expr, e).subs(e, 0)
g = sp.zeros(4, 4); gi = sp.zeros(4, 4)
g[0, 0] = -N ** 2
for i in range(3):
    g[0, i + 1] = g[i + 1, 0] = -N ** 2 * e * F[i]; g[i + 1, i + 1] = L ** 2
    gi[0, i + 1] = gi[i + 1, 0] = -e * F[i] / L ** 2; gi[i + 1, i + 1] = 1 / L ** 2
gi[0, 0] = -1 / N ** 2      # to first order in epsilon
n = 4
G = [[[first(sum(gi[i, l] * (d(g[l, j], X[k]) + d(g[l, k], X[j]) - d(g[j, k], X[l])) for l in range(n)) / 2) for k in range(n)] for j in range(n)] for i in range(n)]
def ric(j, k): return sum(d(G[i][j][k], X[i]) - d(G[i][j][i], X[k]) + sum(G[i][i][l] * G[l][j][k] - G[i][k][l] * G[l][j][i] for l in range(n)) for i in range(n))
R00 = sp.simplify(ric(0, 0).subs(e, 0)); wgt = a ** 3 / w ** 5
for i in (0, 1):
    R0i = sp.simplify(d(ric(0, i + 1), e).subs(e, 0)); rest = sp.simplify(R0i - F[i] * R00)
    T = sum(d(wgt * (d(F[i], S[j]) - d(F[j], S[i])), S[j]) for j in range(3))
    j = (i + 1) % 3; k = sp.simplify(sp.expand(rest).coeff(sp.Derivative(F[i], (S[j], 2))) / wgt)
    print("F1. i = %d: k = %s; R_0i - F_i R_00 - k d_j[(a^3/w^5)(d_j F_i - d_i F_j)] = %s" % (i + 1, k, sp.simplify(rest - k * T)), flush=True)
# energy equation without flow
g0 = sp.diag(-N ** 2, L ** 2, L ** 2, L ** 2); g0i = g0.inv()
G0 = [[[sum(g0i[i, l] * (d(g0[l, j], X[k]) + d(g0[l, k], X[j]) - d(g0[j, k], X[l])) for l in range(n)) / 2 for k in range(n)] for j in range(n)] for i in range(n)]
def ric0(j, k): return sum(d(G0[i][j][k], X[i]) - d(G0[i][j][i], X[k]) + sum(G0[i][i][l] * G0[l][j][k] - G0[i][k][l] * G0[l][j][i] for l in range(n)) for i in range(n))
Rs = sum(g0i[m_, m_] * ric0(m_, m_) for m_ in range(4)); Gtt = sp.simplify((ric0(0, 0) - g0[0, 0] * Rs / 2) / N ** 2)
LW = sp.Symbol('LapW'); print("M1. G_tt / N^2 =", sp.factor(sp.simplify(Gtt.subs(d(w, z, 2), LW - d(w, x, 2) - d(w, y, 2)))))
