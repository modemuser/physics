"""Run 2301: use the light-mass tools: identities, a field, a boost, the rare stream, the angle per tick."""
import math
from fractions import Fraction as Fr
from physics import membrane as MB
from physics.hinge import from_counts, clock, ruler
c = math.sqrt(MB.LIGHT_MASS_C2); print(f'c = sqrt(242/5) = {c:.10f}; 11 sqrt10/5 = {11 * math.sqrt(10) / 5:.10f}')
bad = 0
for E in range(0, 40):
    for Q in range(0, 40):
        if E + Q == 0: continue
        h = from_counts(E, Q)
        bad += not (h.interval == 4 * h.alpha * h.omega and MB.light_mass_squared_from_shares(h.alpha, h.omega) == MB.LIGHT_MASS_C2 * h.interval ** 2)
        if Q: bad += not (h.interval == clock(h.u) * ruler(h.u))
print('(a) identities over all counts E, Q < 40: failures', bad)
print('(b) in a field, M = 1: rho, u, m/m_inf, 1 - u^2, clock N, (m/m_inf)/N')
for rho in (Fr(10**9), Fr(1000), Fr(10), Fr(2), Fr(1), Fr(3, 4), Fr(11, 20), Fr(51, 100)):
    u = Fr(1) / (2 * rho); r = MB.light_mass_in_field(Fr(1), rho) / c
    print(f'   rho={float(rho):>12.4g}  u={float(u):.4g}  m/m_inf={r:.12g}  1-u^2={float(1 - u * u):.12g}  N={float(clock(u)):.4g}  ratio/N={r / float(clock(u)):.4f}')
print('(c) a boost eta added to the depth y: d ln m / d eta numerically vs -2 tanh y')
for y in (0.0, math.log(2) / 2, 1.0, 3.0, 6.0):
    e = 1e-6; d = (math.log(MB.light_mass(math.tanh(y + e))) - math.log(MB.light_mass(math.tanh(y - e)))) / (2 * e)
    print(f'   y={y:.4f}: {d:+.6f}  vs {-2 * math.tanh(y):+.6f}')
print('(d) the rare stream: alpha, m / (4 c alpha)')
for a in (Fr(1, 2), Fr(1, 3), Fr(1, 10), Fr(1, 100), Fr(1, 10**6)):
    m = float(MB.light_mass_squared_from_shares(a, 1 - a)) ** 0.5
    print(f'   alpha={float(a):.6g}: m={m:.6g}, m/(4 c alpha) = {m / (4 * c * float(a)):.6f} (= omega)')
a, o = Fr(1, 3), Fr(2, 3)
print(f'(e) thirds: alpha omega = {a * o}; m = {float(MB.light_mass_squared_from_shares(a, o)) ** .5:.6f} = (8/9) c = {8 / 9 * c:.6f}')
