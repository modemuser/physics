"""Run 1141: the ten equations for a steady field with clock alpha/omega and ruler (2 omega)^2, by computer algebra."""
import sympy as sp
t, x, y, z = sp.symbols('t x y z'); X = [t, x, y, z]
a = sp.Function('a')(x, y, z); w = sp.Function('w')(x, y, z)
def ricci(g):
    gi = g.inv(); n = 4
    G = [[[sum(gi[i, l] * (sp.diff(g[l, j], X[k]) + sp.diff(g[l, k], X[j]) - sp.diff(g[j, k], X[l])) for l in range(n)) / 2 for k in range(n)] for j in range(n)] for i in range(n)]
    R = sp.zeros(n, n)
    for j in range(n):
        for k in range(j, n):
            e = sum(sp.diff(G[i][j][k], X[i]) - sp.diff(G[i][j][i], X[k]) + sum(G[i][i][l] * G[l][j][k] - G[i][k][l] * G[l][j][i] for l in range(n)) for i in range(n))
            R[j, k] = R[k, j] = sp.simplify(e)
    return R
def parts(a, w):
    g = sp.diag(-(a / w) ** 2, 16 * w ** 4, 16 * w ** 4, 16 * w ** 4); return ricci(g)
S = [x, y, z]; d = sp.diff
lap = lambda f: sum(d(f, s, 2) for s in S)
def E(a, w):
    M = sp.Matrix(3, 3, lambda i, j: a * d(w, S[i], S[j]) + w * d(a, S[i], S[j]) - 3 * (d(a, S[i]) * d(w, S[j]) + d(a, S[j]) * d(w, S[i])))
    return M - sp.eye(3) * M.trace() / 3
R = parts(a, w); Rs = R[1:, 1:]; tr = Rs.trace(); TF = Rs - sp.eye(3) * tr / 3
print("D1. five-number part: R_ij (trace removed) + E_ij/(alpha omega) =", sp.simplify(TF + E(a, w) / (a * w)).applyfunc(sp.simplify) == sp.zeros(3, 3))
print("    the form with the product: E - tracefree[dd(a w) - 4 sym] =", sp.simplify(E(a, w) - (lambda M: M - sp.eye(3) * M.trace() / 3)(sp.Matrix(3, 3, lambda i, j: d(a * w, S[i], S[j]) - 4 * (d(a, S[i]) * d(w, S[j]) + d(a, S[j]) * d(w, S[i]))))) == sp.zeros(3, 3))
print("    mixed (flow) equations:", [R[0, i] for i in (1, 2, 3)])
A_, W_ = sp.symbols('LapA LapW')
rtt = sp.simplify(R[0, 0]); trs = sp.simplify(tr)
# are they linear in the two laplacians and nothing else?
sub = {d(a, z, 2): A_ - d(a, x, 2) - d(a, y, 2), d(w, z, 2): W_ - d(w, x, 2) - d(w, y, 2)}
rtt2 = sp.simplify(rtt.subs(sub)); trs2 = sp.simplify(trs.subs(sub))
print("    clock equation R_tt =", sp.factor(rtt2)); print("    trace of the space part =", sp.factor(trs2))
print("    both vanish when both laplacians do:", sp.simplify(rtt2.subs({A_: 0, W_: 0})) == 0, sp.simplify(trs2.subs({A_: 0, W_: 0})) == 0)
m, m1, m2, b = sp.symbols('m m1 m2 b', positive=True); r = sp.sqrt(x * x + y * y + z * z); u = m / (2 * r)
print("D2. one body: E =", sp.simplify(E((1 - u) / 2, (1 + u) / 2)) == sp.zeros(3, 3))
u2 = m1 / (2 * sp.sqrt(x * x + y * y + (z - b) ** 2)) + m2 / (2 * sp.sqrt(x * x + y * y + (z + b) ** 2))
E2 = E((1 - u2) / 2, (1 + u2) / 2); pt = {x: sp.Rational(13, 10), y: sp.Rational(7, 10), z: sp.Rational(2, 5), b: 3, m1: sp.Rational(1, 5), m2: sp.Rational(3, 20)}
print("D3. two bodies, one u: E at a point =", [sp.N(E2[i, j].subs(pt), 5) for i in range(3) for j in range(i, 3)])
form = sp.Matrix(3, 3, lambda i, j: 2 * d(u2, S[i]) * d(u2, S[j]) - d(u2 ** 2, S[i], S[j]) / 4); form = form - sp.eye(3) * form.trace() / 3
print("    E - tracefree[2 du du - dd(u^2)/4] =", sp.simplify((E2 - form).subs(pt)) == sp.zeros(3, 3))
