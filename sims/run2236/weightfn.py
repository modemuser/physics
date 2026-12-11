"""run2236: any weight f(D) of the exact Doppler factor on the eight links; to first post-Newtonian order only
f1 = f'(1) and f2 = f''(1) matter. Link sum h = U eta + (3U/8) sum_8 f(D_s) n_s n_s (n lowered = (-1, s)).
Read off h_0i = -f1 U V_i and h_00 = 2U + lam U V^2 with lam = (f2 - f1)/2; then family.py's coefficients give:
momentum (CRY-1803's two conditions): lam = mu + 3, c = 2; Lorentz: f1 = lam = 4, mu = 1."""
import sympy as sp, itertools
f1, f2, e = sp.symbols('f1 f2 e'); Vx, Vy, Vz = sp.Rational(3, 10), sp.Rational(-1, 5), sp.Rational(1, 7)
S = [sp.Matrix(s) / sp.sqrt(3) for s in itertools.product((1, -1), repeat=3)]
V = sp.Matrix([Vx, Vy, Vz]) * e
g = 1 / sp.sqrt(1 - (V.T * V)[0])
h00 = -1; h0 = sp.zeros(3, 1)
for s in S:
    D = 1 / (g * (1 - (V.T * s)[0])); f = 1 + f1 * (D - 1) + f2 * (D - 1)**2 / 2
    h00 += sp.Rational(3, 8) * f; h0 += -sp.Rational(3, 8) * f * s
h00s = sp.series(h00, e, 0, 3).removeO(); h0s = [sp.series(z, e, 0, 2).removeO() for z in h0]
V2 = (V.T * V)[0]
print('h_00/U - 2 - lam V^2 with lam = (f2 - f1)/2:', sp.simplify(h00s - 2 - (f2 - f1) / 2 * V2))
print('h_0i/U + f1 V_i:', [sp.simplify(h0s[i] + f1 * V[i]) for i in range(3)])
k = sp.Symbol('k')
print('power law f = D^k (f1 = k, f2 = k(k-1)) with momentum and mu = 1: k in', sp.solve(sp.Eq((k*(k-1) - k)/2, 4), k))
