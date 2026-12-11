"""H-098: Brill-Lindquist data psi = 1 + m1/(2 r1) + m2/(2 r2), exact by sympy.
ADM mass at infinity; the mass at each body's own end (inversion through r_i = m_i/2); the interaction energy;
the same in terms of the end masses; against STA-049 / run 1636 (the tower's shortfall); and the Komar mass of the
tower's static metric diag(-N^2, psi^4 delta) with N = (1 - u)/(1 + u), psi = 1 + u, u = U/2 (CRY-775, CRY-793)."""
import sympy as sp, json
m1, m2, d, R, th, rho = sp.symbols('m1 m2 d R theta rho', positive=True)
out = {}
# body 1 at the origin, body 2 at z = d. r1 = R, r2 = sqrt(R^2 + d^2 - 2 R d cos th)
r2 = sp.sqrt(R**2 + d**2 - 2*R*d*sp.cos(th))
psi = 1 + m1/(2*R) + m2/(2*r2)
# ADM: psi = 1 + M/(2R) + O(1/R^2) at infinity (monopole of the angular average); M_ADM = 2 lim R (psi_avg - 1)
eps = sp.symbols('eps', positive=True)
psi_inf = psi.subs(R, 1/eps)
avg = sp.integrate(sp.series(psi_inf, eps, 0, 3).removeO()*sp.sin(th), (th, 0, sp.pi))/2
M_ADM = sp.simplify(2*sp.diff(avg, eps).subs(eps, 0))
out['M_ADM'] = str(M_ADM)
# the end of body 1: R = A^2/rho with A = m1/2; new conformal factor psi' = psi * A/rho (flat metric pulls back as (A/rho)^4 flat)
A = m1/2
psi1 = sp.simplify(psi.subs(R, A**2/rho)*A/rho)
# monopole at rho -> infinity
psi1_inf = psi1.subs(rho, 1/eps)
ser = sp.series(psi1_inf, eps, 0, 3).removeO()
avg1 = sp.integrate(sp.expand(ser)*sp.sin(th), (th, 0, sp.pi))/2
assert sp.simplify(avg1.subs(eps, 0) - 1) == 0
M1 = sp.factor(sp.simplify(2*sp.diff(avg1, eps).subs(eps, 0)))
M2 = M1.subs({m1: m2, m2: m1}, simultaneous=True)
out['M1_end'] = str(M1); out['M2_end'] = str(M2)
E = sp.simplify(M_ADM - M1 - M2)
out['E_interaction_exact'] = str(E)
print('M_ADM =', M_ADM, ' M1 =', M1, ' M2 =', M2, ' E =', E)
# in terms of the end masses: solve M1 = m1 (1 + m2/(2d)), M2 = m2 (1 + m1/(2d)) perturbatively in 1/d
P1, P2, lam = sp.symbols('M_1 M_2 lambda', positive=True)
# series: m_i = sum_k a_ik lam^k with lam = 1/d
a = sp.symbols('a1:5'); b = sp.symbols('b1:5')
mm1 = P1 + sum(a[k]*lam**(k+1) for k in range(4)); mm2 = P2 + sum(b[k]*lam**(k+1) for k in range(4))
eqs = [sp.expand(mm1*(1 + mm2*lam/2) - P1), sp.expand(mm2*(1 + mm1*lam/2) - P2)]
sol = {}
for k in range(1, 5):
    e1 = sp.expand(eqs[0].subs(sol)).coeff(lam, k); e2 = sp.expand(eqs[1].subs(sol)).coeff(lam, k)
    s = sp.solve([e1, e2], [a[k-1], b[k-1]], dict=True)[0]; sol.update(s)
Ebl = sp.expand((-(mm1*mm2)*lam).subs(sol))
Ebl = sp.series(Ebl, lam, 0, 4).removeO()
out['E_in_end_masses_to_lam3'] = str(sp.factor_terms(sp.collect(sp.expand(Ebl), lam)))
print('E in end masses:', sp.collect(sp.expand(Ebl), lam))
# exact closed form for equal masses: M = m (1 + m/(2d)) -> m = d(-1 + sqrt(1 + 2M/d)); E = -m^2/d
Mq, mq = sp.symbols('M m', positive=True)
msol = [s for s in sp.solve(sp.Eq(Mq, mq*(1 + mq/(2*d))), mq) if s.is_positive is not False][0]
Eeq = sp.simplify(-msol**2/d)
out['E_equal_end_masses_exact'] = str(Eeq)
# STA-049's two-body mass (M1 + M2 - M1 M2/d)/(1 - M1 M2/(4 d^2)) - M1 - M2, expanded
Esta = sp.series(((P1 + P2 - P1*P2*lam)/(1 - P1*P2*lam**2/4) - P1 - P2), lam, 0, 4).removeO()
out['E_STA049_to_lam3'] = str(sp.collect(sp.expand(Esta), lam))
print('STA-049:', sp.collect(sp.expand(Esta), lam))
out['diff_BL_minus_STA049'] = str(sp.collect(sp.expand(Ebl - Esta), lam))
print('BL - STA049:', sp.collect(sp.expand(Ebl - Esta), lam))
# does BL in end masses equal STA-049 exactly for equal masses?  STA-049 equal: 2M/(1 + M/(2d)); BL: 2 m(M)
BLtot = sp.simplify(2*msol); STAtot = sp.simplify(2*Mq/(1 + Mq/(2*d)))
out['equal_mass_total_BL'] = str(BLtot); out['equal_mass_total_STA049'] = str(STAtot)
print('equal masses: BL total', BLtot, ' STA-049 total', STAtot, ' same:', sp.simplify(BLtot - STAtot) == 0)

# Komar mass of the tower's static metric: g = diag(-N^2, psi^4 delta), N = (1-u)/(1+u), psi = 1+u, u harmonic.
# Komar: M_K(S) = (1/4 pi) oint psi^2 grad N . dS_flat  (for conformally flat static metrics).
u = sp.Function('u')
xs = sp.symbols('x y z')
uu = sp.Function('u')(*xs)
N = (1 - uu)/(1 + uu); ps = 1 + uu
integrand = [sp.simplify(ps**2*sp.diff(N, xi)) for xi in xs]
out['komar_integrand_psi2_gradN'] = str(integrand)
print('psi^2 grad N =', integrand, ' -> Komar = -(1/2 pi) oint grad u . dS = sum of enclosed M_i for u = sum M_i/(2 r_i)')
# check with u = M1/(2 r1) + M2/(2 r2): flux of -2 grad u through a sphere round body 1 of radius eps < d
uu2 = m1/(2*R) + m2/(2*r2)
flux_density = sp.diff(-2*uu2, R)*R**2       # radial component times R^2
Kom = sp.simplify(sp.integrate(sp.series(flux_density, R, 0, 3).removeO()*sp.sin(th), (th, 0, sp.pi))*2*sp.pi/(4*sp.pi))
out['komar_small_sphere_round_body1'] = str(Kom)
print('Komar round body 1 (R -> 0):', Kom)
# the same metric's ADM mass: psi = 1 + (M1 + M2)/(2R) + ... -> M1 + M2 (the u parameters); N = 1 - 2u + ... -> same
out['tower_metric_ADM'] = 'M1 + M2 (the parameters of u = M1/(2 r1) + M2/(2 r2)); Komar at infinity the same'
json.dump(out, open('<local-path>', 'w'), indent=1)
