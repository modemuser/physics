"""Run 1796: a body in an ambient count. Which rule keeps the local tests of gravity?
Metric diag(-N^2, psi^4 delta), psi = 1 + U + a/(2 rho), chi = N psi = 1 - U - b/(2 rho), U constant."""
import json, sympy as sp
rho, th, ph, t = sp.symbols('rho theta phi t', positive=True)
U, a, b = sp.symbols('U a b', positive=True)

def einstein(psi, chi):
    N = chi/psi
    x = [t, rho, th, ph]
    g = sp.diag(-N**2, psi**4, psi**4*rho**2, psi**4*rho**2*sp.sin(th)**2)
    gi = g.inv()
    G = [[[sum(gi[i, l]*(sp.diff(g[l, j], x[k]) + sp.diff(g[l, k], x[j]) - sp.diff(g[j, k], x[l])) for l in range(4))/2
           for k in range(4)] for j in range(4)] for i in range(4)]
    def Ric(j, k):
        return sum(sp.diff(G[i][j][k], x[i]) - sp.diff(G[i][j][i], x[k])
                   + sum(G[i][i][l]*G[l][j][k] - G[i][k][l]*G[l][j][i] for l in range(4)) for i in range(4))
    R = sp.Matrix(4, 4, lambda j, k: Ric(j, k))
    Rs = sum(gi[i, i]*R[i, i] for i in range(4))
    return [sp.simplify(gi[i, i]*(R[i, i] - g[i, i]*Rs/2)) for i in range(4)]   # mixed G^i_i

out = {}
psi = 1 + U + a/(2*rho); chi = 1 - U - b/(2*rho)
Gm = einstein(psi, chi)
out['G_mixed_general'] = [str(sp.factor(e)) for e in Gm]
Gfix = [sp.simplify(e.subs(b, a*(1 - U)/(1 + U))) for e in Gm]
out['G_mixed_with_b_eq_a_N_bg'] = [str(e) for e in Gfix]
Gsum = [sp.factor(sp.simplify(e.subs(b, a))) for e in Gm]
out['G_mixed_with_b_eq_a'] = [str(e) for e in Gsum]

# PPN in the far observer's units: r = (1+U)^2 rho, t' = t (1-U)/(1+U)
r = sp.symbols('r', positive=True)
A = a*(1 + U); B = b*(1 + U)**2/(1 - U)
Nphys = (1 - B/(2*r))/(1 + A/(2*r))
assert sp.simplify(Nphys - ((chi/psi)*(1 + U)/(1 - U)).subs(rho, r/(1 + U)**2)) == 0
assert sp.simplify((1 + A/(2*r)) - (psi/(1 + U)).subs(rho, r/(1 + U)**2)) == 0
eps = sp.symbols('eps', positive=True)
g00 = sp.series((Nphys**2).subs(r, 1/eps), eps, 0, 3).removeO()
M = sp.simplify(g00.coeff(eps, 1)/(-2))
gam = sp.simplify(A/M)                       # g_ij = 1 + 2 gamma M/r
beta = sp.simplify(g00.coeff(eps, 2)/(2*M**2))   # g_00 = -(1 - 2M/r + 2 beta M^2/r^2)
out['M_phys'] = str(M); out['gamma_general'] = str(sp.factor(gam)); out['beta_general'] = str(sp.factor(beta))
out['gamma_b_eq_a'] = str(sp.simplify(gam.subs(b, a))); out['beta_b_eq_a'] = str(sp.simplify(beta.subs(b, a)))
out['gamma_fix'] = str(sp.simplify(gam.subs(b, a*(1 - U)/(1 + U)))); out['beta_fix'] = str(sp.simplify(beta.subs(b, a*(1 - U)/(1 + U))))
# is the fix the only b with gamma = 1?
out['b_for_gamma_1'] = [str(sp.simplify(s)) for s in sp.solve(sp.Eq(gam, 1), b)]
json.dump(out, open(__file__.replace('run.py', 'results.json'), 'w'), indent=1)
for k, v in out.items(): print(k, ':', v)
