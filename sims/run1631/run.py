"""run1631: Green function of the BCC 8-neighbour mean (E12 net), far field and anisotropy, static metric, wave speed.
Writes <local-path> Cube side 1 (M units); |s|^2 = 3/4; |X| in cube-side units."""
import json, sys
import numpy as np, mpmath as mp, sympy as sp
sys.path.insert(0, '<local-path>')
from green import G

OUT = {}
mp.mp.dps = 30

# ---- 1. G(0), Watson, nearest neighbour
watson = mp.gamma(mp.mpf(1) / 4) ** 4 / (4 * mp.pi ** 3)
series = mp.nsum(lambda m: (mp.binomial(2 * m, m) / mp.mpf(4) ** m) ** 3, [0, mp.inf])   # sum_m [C(2m,m)/4^m]^3 = G(0)
g0 = G(0, 0, 0, 60, 20)
g1 = G(1, 1, 1, 60, 20)
OUT['G0'] = {'numeric_double_integral': g0, 'watson_closed_form': str(watson), 'series_sum_binom_cubed': str(series),
             'abs_err_vs_watson': abs(g0 - float(watson)), 'G_nn': g1, 'G0_minus_Gnn': g0 - g1}
print('G0', g0, 'Watson', watson, 'series(nsum)', series, 'G0-Gnn', g0 - g1)

# harmonic check at a few sites: G(x) - mean_8 G = delta
def mean8(n):
    return sum(G(n[0] + a, n[1] + b, n[2] + c, 40, 16) for a in (-1, 1) for b in (-1, 1) for c in (-1, 1)) / 8
chk = []
for n in [(0, 0, 0), (2, 0, 0), (1, 1, 1), (4, 2, 0), (3, 3, 1)]:
    chk.append((n, G(*n, 40, 16) - mean8(n)))
OUT['harmonic_check'] = [(list(n), v) for n, v in chk]
print('G - mean8 G at sites (should be 1 at origin, 0 elsewhere):', chk)

# ---- 2. far field: A = 1/pi (cube side 1)
A = 1 / np.pi
OUT['A_cube_side_1'] = A
OUT['A_unit_s_equals_1'] = 2 / (np.sqrt(3) * np.pi)
dirs = {'axis [100]': lambda m: (2 * m, 0, 0), 'face diag [110]': lambda m: (2 * m, 2 * m, 0), 'body diag [111]': lambda m: (m, m, m)}
rad = {'axis [100]': lambda m: float(m), 'face diag [110]': lambda m: float(m * np.sqrt(2)), 'body diag [111]': lambda m: float(m * np.sqrt(3) / 2)}
far = {}
for name, f in dirs.items():
    rows = []
    for m in ([2, 4, 6, 8, 12, 16, 20] if name != 'body diag [111]' else [4, 8, 12, 16, 24, 32, 40]):
        n = f(m); r = rad[name](m)
        g = G(*n, 60, 20)
        rows.append({'m': m, 'r': r, 'G': g, 'rG': r * g, 'r3_G_minus_A_over_r': r ** 3 * (g - A / r)})
    far[name] = rows
    print(name)
    for x in rows:
        print('   r=%.4f G=%.10f  r*G=%.8f (A=%.8f)  r^3(G-A/r)=%.5f' % (x['r'], x['G'], x['rG'], A, x['r3_G_minus_A_over_r']))
OUT['far'] = far
# cubic harmonic K4 = (x^4+y^4+z^4)/r^4 - 3/5 : axis 2/5, face 1/2-3/5=-1/10, body 1/3-3/5=-4/15
K4 = {'axis [100]': 2 / 5, 'face diag [110]': -1 / 10, 'body diag [111]': -4 / 15}
fit = {k: far[k][-1]['r3_G_minus_A_over_r'] / K4[k] for k in K4}
OUT['K4'] = K4; OUT['D_over_K4_last'] = fit
print('D/K4 at largest r:', fit)
# 1/r^2 absent? compare r^2(G - A/r) -> 0 : report r^2 (G - A/r) at largest r
OUT['r2_G_minus_A_over_r'] = {k: far[k][-1]['r'] ** 2 * (far[k][-1]['G'] - A / far[k][-1]['r']) for k in far}
print('r^2(G-A/r):', OUT['r2_G_minus_A_over_r'])

# ---- 3. small-k: 1 - C = k^2/8 (cube side 1)
kx, ky, kz, e = sp.symbols('kx ky kz e', positive=True)
C = sp.cos(e * kx / 2) * sp.cos(e * ky / 2) * sp.cos(e * kz / 2)
ser = sp.series(1 - C, e, 0, 5).removeO()
OUT['one_minus_C_series'] = str(sp.simplify(ser))
print('1 - C =', sp.simplify(ser))
# continuum: -(1/8) lap G = v0 delta, v0 = 1/2 (two sites a cube) -> G = (1/2)*8/(4 pi r) = 1/(pi r)
print('A =', sp.Rational(1, 2) * 8 / (4 * sp.pi), '= 1/pi ; with |s|=1 (length unit sqrt3/2 x): 2/(sqrt3 pi)')

# ---- 4. wave speed: p(t+1)+p(t-1) = 2 C p  =>  cos w = C ; w^2 series
w = sp.symbols('w')
ws = sp.series(sp.acos(C), e, 0, 4)
OUT['omega_series'] = str(ws)
print('omega =', ws)
OUT['c_net'] = '1/2 axis per tick (cube side 1) = |s|/sqrt3 with |s| = sqrt3/2; link speed (|s| per tick) = sqrt3/2'

# ---- 5. static metric
U, M, r = sp.symbols('U M r', positive=True)
v = U / 2
alpha, omega = (1 - v) / 2, (1 + v) / 2
N = sp.simplify(alpha / omega); L = sp.simplify((2 * omega) ** 2); T = 2 * alpha; H = 2 * omega
OUT['static'] = {'N': str(N), 'L': str(L), 'S1: N^2 - (1 - 2U/L)': str(sp.simplify(N ** 2 - (1 - 2 * U / L))),
                 'L - H^2': str(sp.simplify(L - H ** 2)), 'L^2 - H^4': str(sp.simplify(L ** 2 - H ** 4))}
print('N =', N, ' L =', L, ' S1 residual:', sp.simplify(N ** 2 - (1 - 2 * U / L)), ' L^2 - H^4:', sp.simplify(L ** 2 - H ** 4))
# isotropic Schwarzschild (M = mass, G=c=1): ds2 = ((1-M/2r)/(1+M/2r))^2 dt^2 - (1+M/2r)^4 (dr^2 + r^2 dOmega^2); U = M/r
Ns = (1 - M / (2 * r)) / (1 + M / (2 * r)); g_space = (1 + M / (2 * r)) ** 4
sub = {U: M / r}
OUT['static']['N - N_Schw'] = str(sp.simplify(N.subs(sub) - Ns))
OUT['static']['L^2 - g_space_Schw'] = str(sp.simplify(L.subs(sub) ** 2 - g_space))
OUT['static']['L - sqrt(g_space)'] = str(sp.simplify(L.subs(sub) - (1 + M / (2 * r)) ** 2))
print('N - N_Schw:', sp.simplify(N.subs(sub) - Ns), ' L^2 - g_space:', sp.simplify(L.subs(sub) ** 2 - g_space))
# areal radius R = r L ; 1 - 2M/R = N^2
R = r * L.subs(sub)
OUT['static']['1 - 2M/R - N^2'] = str(sp.simplify(1 - 2 * M / R - N.subs(sub) ** 2))
print('1 - 2M/R - N^2 =', sp.simplify(1 - 2 * M / R - N.subs(sub) ** 2))
# coordinate light speed N/L (L the length factor) and the wrong 'L^(1/2)' reading
cl = sp.simplify((N / L).subs(sub))
OUT['static']['c_coord_over_cnet'] = str(cl)
print('coordinate light speed / c_net = N/L =', cl, '; first order:', sp.series(cl.subs(M, sp.Symbol('m') / 1), r, sp.oo, 3))
# first-order in U: N = 1 - U + ..., L = 1 + U + ... : g_tt = 1 - 2U, g_space = 1 + 2U (L^2): weight 1 each for L ; PPN gamma = 1
print('series N,L in U:', sp.series(N, U, 0, 3), sp.series(L, U, 0, 3), ' L^2:', sp.series(L ** 2, U, 0, 3))
# lattice potential in M: U(x) = M G(x)/A, with M = (source) * A ; far-field relative correction ~ D K4 / r^3 /(A/r) = D K4/(A r^2)
json.dump(OUT, open('<local-path>', 'w'), indent=1, default=str)
print('done')
