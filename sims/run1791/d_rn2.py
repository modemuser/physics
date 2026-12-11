"""D (second version, 3+1 form). Candidate: one table with a turn.
  2 omega = 1 + u, 2 alpha = 1 - u, tau the turn;  psi^2 = (2 omega)^2 - tau^2,  N psi^2 = 4 alpha omega + tau^2,  A_t = 2 tau / psi^2.
Static metric -N^2 dt^2 + psi^4 delta.  G = 1, Gaussian units.
  G_00 = (1/2) N^2 R(gamma),  G_0i = 0,  G_ij = G_ij(gamma) - (D_i D_j N - gamma_ij D^2 N)/N
  T_00 = |dA|^2_gamma/(8 pi),  T_ij = (-A_i A_j + (1/2) gamma_ij |dA|^2_gamma)/(4 pi N^2)
  Maxwell: d_i( psi^2 d_i A_t / N ) = 0.
Checks of the code: neutral two bodies reproduce CRY-069's G_ij and CRY-818's flux M1 M2/d^2."""
import sympy as sp, mpmath as mp, json, itertools
mp.mp.dps = 30
x, y, z = sp.symbols('x y z', real=True); C = [x, y, z]
def build(u, tau):
    P = (1+u)**2 - tau**2                 # psi^2
    N = (1 - u**2 + tau**2)/P
    At = 2*tau/P
    g = sp.diag(P**2, P**2, P**2); gi = sp.diag(1/P**2, 1/P**2, 1/P**2)
    Gam = [[[sp.Rational(1,2)*gi[a,a]*(sp.diff(g[a,b],C[c]) + sp.diff(g[a,c],C[b]) - sp.diff(g[b,c],C[a])) for c in range(3)] for b in range(3)] for a in range(3)]
    Ric = sp.zeros(3)
    for b in range(3):
        for c in range(b, 3):
            Ric[b,c] = sum(sp.diff(Gam[a][b][c], C[a]) for a in range(3)) - sum(sp.diff(Gam[a][b][a], C[c]) for a in range(3)) \
                + sum(Gam[a][a][d]*Gam[d][b][c] for a in range(3) for d in range(3)) - sum(Gam[a][c][d]*Gam[d][b][a] for a in range(3) for d in range(3))
            Ric[c,b] = Ric[b,c]
    R = sum(gi[a,a]*Ric[a,a] for a in range(3))
    dN = [sp.diff(N, c) for c in C]
    DDN = sp.zeros(3)
    for i in range(3):
        for j in range(3):
            DDN[i,j] = sp.diff(N, C[i], C[j]) - sum(Gam[k][i][j]*dN[k] for k in range(3))
    LapN = sum(gi[i,i]*DDN[i,i] for i in range(3))
    dA = [sp.diff(At, c) for c in C]; dA2 = sum(gi[i,i]*dA[i]**2 for i in range(3))
    E = {}
    E['00'] = sp.Rational(1,2)*N**2*R - 8*sp.pi*dA2/(8*sp.pi)
    for i in range(3):
        for j in range(i, 3):
            Gij = Ric[i,j] - g[i,j]*R/2 - (DDN[i,j] - g[i,j]*LapN)/N
            Tij = (-dA[i]*dA[j] + g[i,j]*dA2/2)/(4*sp.pi*N**2)
            E[f'{i+1}{j+1}'] = Gij - 8*sp.pi*Tij
            if i == 2 and j == 2:
                Gzz, Tzz = Gij, Tij
    maxw = sum(sp.diff(P*dA[i]/N, C[i]) for i in range(3))
    return E, maxw, N, P, Gzz, Tzz
def numf(expr):
    return sp.lambdify((x, y, z), expr, 'mpmath')
out = {}
rho = sp.sqrt(x**2 + y**2 + z**2)
# (i) one body, numbers at random points (30 digits)
M, Q = sp.Rational(7,10), sp.Rational(1,3)
E, maxw, N, P, Gzz, Tzz = build(M/(2*rho), Q/(2*rho))
pts = [(mp.mpf('1.5'), mp.mpf('-0.6'), mp.mpf('1.25')), (mp.mpf('0.4'), mp.mpf('0.9'), mp.mpf('-2.1'))]
worst = max(abs(numf(e)(*p)) for e in E.values() for p in pts); wm = max(abs(numf(maxw)(*p)) for p in pts)
print('one body (M=7/10, Q=1/3): max |G - 8 pi T| =', mp.nstr(worst, 5), '  Maxwell residual', mp.nstr(wm, 5))
# symbolic: the textbook RN form along the x axis
r = sp.Symbol('r', positive=True); Ms, Qs = sp.symbols('M Q', positive=True)
rr = sp.Symbol('rho', positive=True)
Pr = (1 + Ms/(2*rr))**2 - Qs**2/(4*rr**2); Nr = (1 - (Ms**2 - Qs**2)/(4*rr**2))/Pr; Ar = Qs/(rr*Pr)
R_areal = rr*Pr
print('  N^2 - (1 - 2M/R + Q^2/R^2), R = rho psi^2:', sp.simplify(Nr**2 - (1 - 2*Ms/R_areal + Qs**2/R_areal**2)),
      ';  A_t - Q/R:', sp.simplify(Ar - Qs/R_areal), ';  R factored:', sp.factor(sp.expand(R_areal*4*rr)), '/(4 rho)')
out['one_body'] = dict(max_residual=mp.nstr(worst, 5), maxwell=mp.nstr(wm, 5))
# (ii) two bodies at z = -1, +1 (d = 2)
M1, M2, Q1, Q2 = sp.symbols('M1 M2 Q1 Q2', real=True)
r1 = sp.sqrt(x**2 + y**2 + (z+1)**2); r2 = sp.sqrt(x**2 + y**2 + (z-1)**2)
cases = {'neutral': (sp.Rational(1,5), sp.Rational(3,10), 0, 0),
         'MP Q=M': (sp.Rational(1,5), sp.Rational(3,10), sp.Rational(1,5), sp.Rational(3,10)),
         'MP Q=-M': (sp.Rational(1,5), sp.Rational(3,10), -sp.Rational(1,5), -sp.Rational(3,10)),
         'proportional Q=M/2': (sp.Rational(1,5), sp.Rational(3,10), sp.Rational(1,10), sp.Rational(3,20)),
         'opposite Q': (sp.Rational(1,5), sp.Rational(3,10), sp.Rational(1,10), -sp.Rational(1,7)),
         'mixed Q1=M1, Q2=-M2': (sp.Rational(1,5), sp.Rational(3,10), sp.Rational(1,5), -sp.Rational(3,10))}
pt = (mp.mpf('0.3'), mp.mpf('0.2'), mp.mpf('0.1428571'))
out['two'] = {}
for name, (m1, m2, q1, q2) in cases.items():
    u = m1/(2*r1) + m2/(2*r2); tau = q1/(2*r1) + q2/(2*r2)
    E, maxw, N, P, Gzz, Tzz = build(u, tau)
    res = {k: numf(e)(*pt) for k, e in E.items()}
    mw = numf(maxw)(*pt)
    W = numf(N*P*(Gzz - 8*sp.pi*Tzz)); WG = numf(N*P*Gzz); WT = numf(N*P*8*sp.pi*Tzz)
    fl = {}
    for z0 in ('0', '0.35', '-0.5'):
        zz = mp.mpf(z0)
        f = lambda s, F: F(s, 0, zz)
        I = mp.quad(lambda s: 2*mp.pi*s*f(s, W), [0, 0.5, 1, 2, 5, 20, mp.inf])/(8*mp.pi)
        IG = mp.quad(lambda s: 2*mp.pi*s*f(s, WG), [0, 0.5, 1, 2, 5, 20, mp.inf])/(8*mp.pi)
        IT = mp.quad(lambda s: 2*mp.pi*s*f(s, WT), [0, 0.5, 1, 2, 5, 20, mp.inf])/(8*mp.pi)
        fl[z0] = (mp.nstr(I, 20), mp.nstr(IG, 20), mp.nstr(IT, 20))
    lead = (m1*m2 - q1*q2)/4
    print(f'{name}: residuals at a point: 00 {mp.nstr(res["00"],6)}, zz {mp.nstr(res["33"],6)}, xz {mp.nstr(res["13"],6)}; Maxwell {mp.nstr(mw,6)}')
    for z0, (I, IG, IT) in fl.items():
        print(f'    flux (1/8pi) int N psi^2 (G_zz - 8 pi T_zz) through z={z0}: {I}   [G part {IG}, EM part {IT}]   (M1M2 - Q1Q2)/d^2 = {float(lead)}')
    out['two'][name] = dict(res={k: mp.nstr(v, 8) for k, v in res.items()}, maxwell=mp.nstr(mw, 8), flux=fl, lead=str(lead))
json.dump(out, open('<local-path>', 'w'), indent=1)
