"""run2236 (b2): exact 1PN geodesic of the parametrised link metric of a moving source.

g_00 = -1 + 2U - 2U^2 + lam U V^2,  g_0i = -k U V_i,  g_ij = (1 + 2U) delta_ij,
U = mj_eff / r * (1 - mu (n.V)^2 / 2),  mj_eff = m2 (1 - c m1 / (2 rho)), rho = r12 a number (not differentiated).
Source at X(t) = V0 t + A t^2/2, V(t) = V0 + A t, A = m1 n12 / r^2 (Newtonian, a number).
Body 1 at the field point x; geodesic in coordinate time:
  a^i = -Gamma^i_ab w^a w^b + v^i Gamma^0_ab w^a w^b,  w = (1, v).
Bookkeeping: m -> s^2 m, V, v -> s V, s v, A -> s^2 A. Newton at s^2, 1PN at s^4.
Exact: sympy, rational sample points with rational r; coefficients read off by exact linear solve.
"""
import sympy as sp, random, json, itertools

t, s = sp.symbols('t s')
k, lam, mu, c, m1, m2 = sp.symbols('k lam mu c m1 m2')
X3 = sp.symbols('x y z')
V0 = sp.symbols('V0:3'); Ah = sp.symbols('A0:3'); vv = sp.symbols('v0:3'); rho = sp.Symbol('rho')

Xs = [s * V0[i] * t + s**2 * Ah[i] * t**2 / 2 for i in range(3)]
Vt = [s * V0[i] + s**2 * Ah[i] * t for i in range(3)]
d = [X3[i] - Xs[i] for i in range(3)]
r = sp.sqrt(sum(di**2 for di in d))
nV = sum(d[i] * Vt[i] for i in range(3)) / r
V2 = sum(Vi**2 for Vi in Vt)
mje = s**2 * m2 * (1 - c * s**2 * m1 / (2 * rho))
U = mje / r * (1 - mu * nV**2 / 2)
g = sp.zeros(4, 4)
g[0, 0] = -1 + 2 * U - 2 * U**2 + lam * U * V2
for i in range(3):
    g[0, i + 1] = g[i + 1, 0] = -k * U * Vt[i]
    g[i + 1, i + 1] = 1 + 2 * U
coords = [t, *X3]
# derivatives of g, then t = 0
dg = [[[sp.diff(g[a, b], coords[m]).subs(t, 0) for b in range(4)] for a in range(4)] for m in range(4)]
g0 = g.subs(t, 0)

def acc_at(pt, vel, Vel, M1=None):
    """exact series coefficients (s^2, s^4) of body 1's acceleration at field point pt with rational |pt|"""
    rr = sp.sqrt(sum(p**2 for p in pt)); assert rr.is_Rational
    nn = [sp.Rational(p) / rr for p in pt]
    sub = {X3[i]: pt[i] for i in range(3)}
    sub.update({V0[i]: Vel[i] for i in range(3)}); sub.update({vv[i]: vel[i] for i in range(3)})
    sub.update({Ah[i]: m1 * nn[i] / rr**2 for i in range(3)}); sub[rho] = rr   # body 2 pulled toward body 1
    G = g0.subs(sub); DG = [[[dg[m][a][b].subs(sub) for b in range(4)] for a in range(4)] for m in range(4)]
    eta = sp.diag(-1, 1, 1, 1); h = G - eta
    Gi = eta - eta * h * eta + eta * h * eta * h * eta          # enough to s^4
    w = [1] + [s * vel[i] for i in range(3)]
    def Gam(cc):  # Gamma^c_ab w^a w^b
        tot = 0
        for dd in range(4):
            if Gi[cc, dd] == 0: continue
            inner = sum(w[a] * DG[a][dd][b] * w[b] for a in range(4) for b in range(4)) \
                  - sp.Rational(1, 2) * sum(DG[dd][a][b] * w[a] * w[b] for a in range(4) for b in range(4))
            tot += Gi[cc, dd] * inner
        return tot
    G0 = Gam(0)
    out = []
    for i in range(3):
        ai = -Gam(i + 1) + s * vel[i] * G0
        ser = sp.expand(ai)
        out.append((sp.expand(ser.coeff(s, 2)), sp.expand(ser.coeff(s, 4))))
    return out, nn, rr

# rational points with rational |x|
PTS = [(1, 2, 2), (2, 3, 6), (1, 4, 8), (2, 6, 9), (4, 4, 7), (6, 6, 7), (2, 10, 11), (3, 4, 12)]
random.seed(2236)
rows = []; rhs = []  # unknown vector: a1..a8, b1..b4 (each a polynomial in k, lam, mu, c)
newton_ok = True
for trial in range(8):
    pt = PTS[trial]
    vel = [sp.Rational(random.randint(-9, 9), 7) for _ in range(3)]
    Vel = [sp.Rational(random.randint(-9, 9), 7) for _ in range(3)]
    out, nn, rr = acc_at(pt, vel, Vel)
    for i in range(3):
        newton_ok &= sp.simplify(out[i][0] + m2 * nn[i] / rr**2) == 0
    nv1 = sum(nn[i] * vel[i] for i in range(3)); nv2 = sum(nn[i] * Vel[i] for i in range(3))
    v1s = sum(x**2 for x in vel); v2s = sum(x**2 for x in Vel); v12 = sum(vel[i] * Vel[i] for i in range(3))
    for i in range(3):
        # 1PN part divided by m2/r^2; split into the m-free (velocity) part and the m1, m2 parts
        y = sp.expand(out[i][1] / (m2 / rr**2))
        yv = y.subs({m1: 0, m2: 0}); y1 = sp.expand(y).coeff(m1, 1).subs(m2, 0); y2 = sp.expand(y).coeff(m2, 1).subs(m1, 0)
        rows.append([nn[i] * v1s, nn[i] * v12, nn[i] * v2s, nn[i] * nv1**2, nn[i] * nv1 * nv2, nn[i] * nv2**2, 0, 0,
                     vel[i] * nv1, vel[i] * nv2, Vel[i] * nv1, Vel[i] * nv2]); rhs.append(yv)
        rows.append([0] * 6 + [nn[i] / rr, 0] + [0] * 4); rhs.append(y1)
        rows.append([0] * 7 + [nn[i] / rr] + [0] * 4); rhs.append(y2)
A = sp.Matrix(rows); Y = sp.Matrix(rhs)
print('Newton part exact at every sample:', newton_ok, ' design rank', A.rank())
sol = (A.T * A).LUsolve(A.T * Y)
sol = sp.Matrix([sp.factor(sp.expand(z)) for z in sol])
res = sp.Matrix([sp.expand(z) for z in (A * sol - Y)])
print('residual zero:', all(z == 0 for z in res))
names = ['a1', 'a2', 'a3', 'a4', 'a5', 'a6', 'a7', 'a8', 'b1', 'b2', 'b3', 'b4']
C = dict(zip(names, sol))
for nme in names: print(f'  {nme} = {C[nme]}')
EIH = dict(zip(names, [-1, 4, -2, 0, 0, sp.Rational(3, 2), 5, 4, 4, -3, -4, 3]))
at = {k: 4, lam: 4, mu: 1, c: 2}
print('at (k, lam, mu, c) = (4, 4, 1, 2): minus EIH =', [sp.simplify(C[n].subs(at) - EIH[n]) for n in names])
print('exact D^k (lam = k(k-2)/2), mu = 1, c = 2 at k = 4 the same; general k:')
# momentum conditions (CRY-1803) and Lorentz conditions (run 2132)
a = C
mom = [sp.expand(a['a1'] - a['a3'] - (a['b1'] + a['b2'] - a['b3'] - a['b4']) / 2), sp.expand(a['a7'] - a['a8'] - (a['b2'] - a['b3']))]
lor = [a['a1'] - a['a3'] - 1, a['a2'] + 2 * a['a3'], a['a4'] - a['a6'] + sp.Rational(3, 2), a['a5'] + 2 * a['a6'] - 3,
       a['b1'] - a['b4'] - 1, a['b2'] + a['b4'], a['b3'] + a['b4'] + 1]
lor = [sp.expand(z) for z in lor]
print('momentum conditions (= 0):', mom)
print('  solved for (lam, mu, c):', sp.solve(mom, [lam, mu, c], dict=True))
print('  solved for (k, c):', sp.solve(mom, [k, c], dict=True))
print('Lorentz conditions (= 0):', lor)
print('  solved:', sp.solve(lor, [k, lam, mu, c], dict=True))
print('momentum + Lorentz:', sp.solve(lor + mom, [k, lam, mu, c], dict=True))
# the exact Doppler family alone: lam = k(k-2)/2, mu = 1
ex = {lam: k * (k - 2) / 2, mu: 1}
print('exact D^k, mu = 1: momentum ->', sp.solve([z.subs(ex) for z in mom], [k, c], dict=True),
      ' Lorentz ->', sp.solve([z.subs(ex) for z in lor], [k, c], dict=True))
json.dump({n: str(C[n]) for n in names}, open('family.json', 'w'), indent=1)
