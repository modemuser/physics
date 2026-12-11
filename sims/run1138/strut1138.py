"""Run 1138: Cotton tensor of the exact held pair against that of the tensor count (see lab_notes.md)."""
import sympy as sp, mpmath as mp, itertools, math
mp.mp.dps = 40
M3 = lambda f: mp.matrix([[f(i, j) for j in range(3)] for i in range(3)])
ZA, ZB = mp.mpf(-6), mp.mpf(6)
def weyl_metric(x, ma, mb):
    X_, Y_, Z_ = x; rho2 = X_ * X_ + Y_ * Y_; rho = mp.sqrt(rho2); ends = []; U = mp.mpf(0); k2 = mp.mpf(1)
    for m_, zc in ((ma, ZA), (mb, ZB)):
        if m_ == 0: continue
        z1, z2 = zc - m_, zc + m_; R1 = mp.sqrt(rho2 + (Z_ - z1) ** 2); R2 = mp.sqrt(rho2 + (Z_ - z2) ** 2); S = R1 + R2; U += mp.log((S - 2 * m_) / (S + 2 * m_)) / 2; ends.append(((z1, R1), (z2, R2)))
    E = lambda a, b: a[1] * b[1] + (Z_ - a[0]) * (Z_ - b[0]) + rho2
    for (a, b) in ends: k2 *= E(a, b) / (2 * a[1] * b[1])
    if len(ends) == 2:
        (a1, a2), (a3, a4) = ends; k2 *= (E(a1, a4) * E(a2, a3) / (E(a1, a3) * E(a2, a4)))
    q = k2 - 1; e = mp.exp(-2 * U); rx, ry = X_ / rho, Y_ / rho; P = [[rx * rx, rx * ry, 0], [rx * ry, ry * ry, 0], [0, 0, 1]]
    return M3(lambda i, j: e * ((1 if i == j else 0) + q * P[i][j])), mp.log(k2) / 2
# check the closed form of k against the known value on the line between the bodies and far away
ma, mb = mp.mpf("0.8"), mp.mpf("0.6"); _, kk = weyl_metric([mp.mpf("0.001"), mp.mpf(0), mp.mpf(0)], ma, mb); d = ZB - ZA
print("closed form of k: between the bodies %.8f (formula ln[(d^2-(m1+m2)^2)/(d^2-(m1-m2)^2)] = %.8f); far away (rho = 300) %.1e; on the axis beyond (z = 14, rho = 0.001) %.1e" % (float(kk), float(mp.log((d ** 2 - (ma + mb) ** 2) / (d ** 2 - (ma - mb) ** 2))), float(weyl_metric([mp.mpf(300), mp.mpf(0), mp.mpf(1)], ma, mb)[1]), float(weyl_metric([mp.mpf("0.001"), mp.mpf(0), mp.mpf(14)], ma, mb)[1])))
def shift(x, i, h): y = list(x); y[i] += h; return y
def christ(x, ma, mb, h=mp.mpf("1e-12")):
    g = weyl_metric(x, ma, mb)[0]; gi = g ** -1; dg = [(weyl_metric(shift(x, c, h), ma, mb)[0] - weyl_metric(shift(x, c, -h), ma, mb)[0]) / (2 * h) for c in range(3)]
    return [[[sum(gi[a, e] * (dg[c][e, b] + dg[b][e, c] - dg[e][b, c]) for e in range(3)) / 2 for c in range(3)] for b in range(3)] for a in range(3)], g, gi
def schouten(x, ma, mb, h=mp.mpf("1e-9")):
    Gm, g, gi = christ(x, ma, mb); dG = []
    for c in range(3):
        Gp = christ(shift(x, c, h), ma, mb)[0]; Gq = christ(shift(x, c, -h), ma, mb)[0]; dG.append([[[(Gp[a][b][e] - Gq[a][b][e]) / (2 * h) for e in range(3)] for b in range(3)] for a in range(3)])
    R = M3(lambda b, c: sum(dG[a][a][b][c] - dG[c][a][b][a] + sum(Gm[a][a][e] * Gm[e][b][c] - Gm[a][c][e] * Gm[e][b][a] for e in range(3)) for a in range(3)))
    Rs = sum(gi[a, b] * R[a, b] for a in range(3) for b in range(3)); return R - g * Rs / 4, Gm, g
def cotton(x, ma, mb, h=mp.mpf("1e-6")):
    S0, Gm, g = schouten(x, ma, mb); dS = [(schouten(shift(x, c, h), ma, mb)[0] - schouten(shift(x, c, -h), ma, mb)[0]) / (2 * h) for c in range(3)]
    DS = [[[dS[kq][l, j] - sum(Gm[e][kq][l] * S0[e, j] + Gm[e][kq][j] * S0[l, e] for e in range(3)) for j in range(3)] for l in range(3)] for kq in range(3)]          # D_k S_lj
    eps = lambda i, kq, l: (i - kq) * (kq - l) * (l - i) / 2
    return M3(lambda i, j: sum(eps(i, kq, l) * DS[kq][l][j] for kq in range(3) for l in range(3)))
X0 = [mp.mpf("1.3"), mp.mpf("4.7"), mp.mpf("-2.9")]
C1 = cotton(X0, mp.mpf("0.2"), mp.mpf(0)); print("X0. one body (m = 0.2): largest entry of the Cotton tensor %.1e" % float(max(abs(C1[i, j]) for i in range(3) for j in range(3))), flush=True)
# the tensor count's side, as in run 1130
x = sp.symbols('x0:3', real=True); y1 = sp.symbols('a0:3', real=True); y2 = sp.symbols('b0:3', real=True); r1 = sp.sqrt(sum((x[i] - y1[i]) ** 2 for i in range(3))); r2 = sp.sqrt(sum((x[i] - y2[i]) ** 2 for i in range(3))); dd = sp.sqrt(sum((y1[i] - y2[i]) ** 2 for i in range(3))); lnS = sp.log(r1 + r2 + dd)
pair = sp.Matrix(3, 3, lambda i, j: sp.diff(lnS, y1[i], y2[j]) + sp.diff(lnS, y1[j], y2[i])); I3 = sp.eye(3)
def cot_lin(h):
    tr = h.trace(); R = sp.Matrix(3, 3, lambda i, j: (sum(sp.diff(h[j, kq], x[kq], x[i]) + sp.diff(h[i, kq], x[kq], x[j]) for kq in range(3)) - sum(sp.diff(h[i, j], x[kq], 2) for kq in range(3)) - sp.diff(tr, x[i], x[j])) / 2); S = R - I3 * R.trace() / 4
    return sp.Matrix(3, 3, lambda i, j: sum(sp.LeviCivita(i, kq, l) * sp.diff(S[l, j], x[kq]) for kq in range(3) for l in range(3)))
pt = {x[0]: sp.Rational(13, 10), x[1]: sp.Rational(47, 10), x[2]: sp.Rational(-29, 10), y1[0]: 0, y1[1]: 0, y1[2]: -6, y2[0]: 0, y2[1]: 0, y2[2]: 6}
CL = sp.N((-4 * cot_lin(pair)).subs(pt), 30)          # per unit of m1 m2
Lam = sp.log((r1 + r2 + dd) / (r1 + r2 - dd)); hz = sp.zeros(3, 3); hz[2, 2] = 4 * Lam / dd ** 2          # per unit of m1 m2 and of the sign s
CS = sp.N(cot_lin(hz).subs(pt), 30)
for ma_, mb_ in (("0.1", "0.075"), ("0.05", "0.0375"), ("0.025", "0.01875")):
    ma, mb = mp.mpf(ma_), mp.mpf(mb_); CW = cotton(X0, ma, mb); scale = float(ma * mb); big = max(abs(float(CW[i, j])) for i in range(3) for j in range(3)); out = []
    for sgn in (+1, -1): out.append(max(abs(float(CW[i, j]) - (float(CL[i, j]) + sgn * float(CS[i, j])) * scale) for i in range(3) for j in range(3)) / big)
    print("X2. masses (%s, %s): exact pair against tensor count + strut: largest difference entry by entry %.2f%% (push, s = +1), %.1f%% (pull, s = -1); without the strut %.1f%%" % (ma_, mb_, 100 * out[0], 100 * out[1], 100 * max(abs(float(CW[i, j]) - float(CL[i, j]) * scale) for i in range(3) for j in range(3)) / big), flush=True)
