"""Run 1057: the Ricci tensor R_0i at the order (mass) x (spin) for a general steady field (see lab_notes.md)."""
import json, os, itertools
import sympy as sp
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}
x, y, z, eps, eta, c = sp.symbols("x y z eps eta c"); X = (x, y, z)
def series(e):
    e = sp.expand(e); return {(i, j): e.coeff(eps, i).coeff(eta, j) for i in range(2) for j in range(2)}
def mul(p, q):
    out = {k: 0 for k in p}
    for (a, b), u_ in p.items():
        for (a2, b2), v_ in q.items():
            if a + a2 <= 1 and b + b2 <= 1 and u_ != 0 and v_ != 0:
                out[(a + a2, b + b2)] += u_ * v_
    return {k: sp.expand(v) for k, v in out.items()}
def add(*ps):
    return {k: sp.expand(sum(p[k] for p in ps)) for k in ps[0]}
def scale(s, p):
    return {k: sp.expand(s * v) for k, v in p.items()}
ZERO = {(i, j): sp.Integer(0) for i in range(2) for j in range(2)}
co = (None, x, y, z)
def D(p, mu):
    return dict(ZERO) if mu == 0 else {k: sp.diff(v, co[mu]) for k, v in p.items()}


def ricci0i(u, Lv, extra=None):
    g = [[dict(ZERO) for _ in range(4)] for _ in range(4)]
    g[0][0] = series(-(1 - 2 * eps * u))
    for i in range(3):
        g[i + 1][i + 1] = series(1 + 2 * eps * u)
        h = -4 * eta * Lv[i] - 4 * eps * eta * c * u * Lv[i] + (eps * eta * extra[i] if extra else 0)
        g[0][i + 1] = series(h); g[i + 1][0] = series(h)
    et = [-1, 1, 1, 1]; gi = [[dict(ZERO) for _ in range(4)] for _ in range(4)]
    for m in range(4):
        for n in range(4):
            h1 = {k: (g[m][n][k] if k != (0, 0) else 0) for k in ZERO}        # g = eta + h
            quad = dict(ZERO)
            for k in range(4):
                hk1 = {kk: (g[m][k][kk] if kk != (0, 0) else 0) for kk in ZERO}; hk2 = {kk: (g[k][n][kk] if kk != (0, 0) else 0) for kk in ZERO}
                quad = add(quad, scale(et[k], mul(hk1, hk2)))
            base = dict(ZERO); base[(0, 0)] = sp.Integer(et[m]) if m == n else sp.Integer(0)
            gi[m][n] = add(base, scale(-et[m] * et[n], h1), scale(et[m] * et[n], quad))
    for m in range(4):                                                         # check the inverse to this order
        for n in range(4):
            prod = add(*[mul(g[m][k], gi[k][n]) for k in range(4)])
            for k, v in prod.items():
                assert sp.simplify(v - (1 if (k == (0, 0) and m == n) else 0)) == 0, (m, n, k, v)
    Gam = [[[None] * 4 for _ in range(4)] for _ in range(4)]
    for al in range(4):
        for m in range(4):
            for n in range(4):
                tot = dict(ZERO)
                for be in range(4):
                    inner = add(D(g[be][m], n), D(g[be][n], m), scale(-1, D(g[m][n], be)))
                    tot = add(tot, scale(sp.Rational(1, 2), mul(gi[al][be], inner)))
                Gam[al][m][n] = tot
    out = []
    for n in range(1, 4):
        m = 0; tot = dict(ZERO)
        for al in range(4):
            tot = add(tot, D(Gam[al][m][n], al), scale(-1, D(Gam[al][m][al], n)))
            for be in range(4):
                tot = add(tot, mul(Gam[al][al][be], Gam[be][m][n]), scale(-1, mul(Gam[al][n][be], Gam[be][m][al])))
        out.append(tot)
    return out


# general harmonic u (degree 2) and general harmonic, divergence-free L (degree 2)
a = sp.symbols("a0:4"); b = sp.symbols("b1:6")
Bm = sp.Matrix([[b[0], b[2], b[3]], [b[2], b[1], b[4]], [b[3], b[4], -b[0] - b[1]]])
u = a[0] + sum(a[i + 1] * X[i] for i in range(3)) + sp.Rational(1, 2) * sum(Bm[i, j] * X[i] * X[j] for i in range(3) for j in range(3))
mons = [x ** i * y ** j * z ** k for i in range(3) for j in range(3) for k in range(3) if i + j + k <= 2]
ls = [sp.symbols("l%d_0:%d" % (i, len(mons))) for i in range(3)]; Lv = [sum(cf * m for cf, m in zip(ls[i], mons)) for i in range(3)]
cond = []
for i in range(3):
    cond += sp.Poly(sum(sp.diff(Lv[i], v, 2) for v in X), x, y, z).coeffs()
cond += sp.Poly(sum(sp.diff(Lv[i], X[i]) for i in range(3)), x, y, z).coeffs()
sol = sp.solve(cond, [s for l in ls for s in l], dict=True)[0]; Lv = [sp.expand(e.subs(sol)) for e in Lv]
Lsyms = sorted(set().union(*[e.free_symbols for e in Lv]) - {x, y, z}, key=str)
print("general L: %d free coefficients; general u: %d" % (len(Lsyms), 9))
R = ricci0i(u, Lv)
print("M1: R_0i at order eta:", [sp.simplify(r[(0, 1)]) for r in R])
S = [sp.expand(r[(1, 1)]) for r in R]
allsyms = [x, y, z] + list(a) + list(b) + Lsyms
conds = set()
for e in S:
    if e != 0:
        for cf in sp.Poly(e, *allsyms).coeffs():
            conds.add(sp.factor(cf))
solc = sp.solve([cc for cc in conds if cc != 0], [c], dict=True)
print("M3: values of c for which R_0i vanishes at order eps x eta for every u and L:", solc if solc else "none")
OUT["c"] = str(solc)
# what is left, written in slopes: fit with a basis of bilinear terms
gu = [sp.diff(u, v) for v in X]; names = []; terms = []
def T(name, f):
    names.append(name); terms.append([sp.expand(f(i)) for i in range(3)])
T("d_ku d_kL_i", lambda i: sum(gu[k] * sp.diff(Lv[i], X[k]) for k in range(3)))
T("d_ku d_iL_k", lambda i: sum(gu[k] * sp.diff(Lv[k], X[i]) for k in range(3)))
T("L_k d_kd_iu", lambda i: sum(Lv[k] * sp.diff(u, X[k], X[i]) for k in range(3)))
T("u d_kd_kL_i (zero)", lambda i: u * sum(sp.diff(Lv[i], X[k], 2) for k in range(3)))
cf = sp.symbols("f0:%d" % len(terms))
for cval in (0, -1):
    eqs = []
    for i in range(3):
        expr = sp.expand(S[i].subs(c, cval) - sum(cf[n] * terms[n][i] for n in range(len(terms))))
        if expr != 0:
            eqs += sp.Poly(expr, *allsyms).coeffs()
    fit = sp.solve(eqs, cf[:3], dict=True)
    print("   with c = %d, R_0i at order eps x eta = sum of f x term, terms %s: %s" % (cval, names[:3], fit if fit else "does not fit these terms"))
    OUT[f"fit c={cval}"] = str(fit)
json.dump(OUT, open(os.path.join(HERE, "res_mixed.json"), "w"), indent=1)
