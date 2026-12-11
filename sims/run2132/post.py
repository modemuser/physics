"""run2132: place each fitted rule against EIH, the gauge direction, the Lorentz-invariant family,
the Lagrangian family and the PPN (gamma, beta) family plus gauge. Exact columns from gauge.py (gauge.json)."""
import json, numpy as np, sympy as sp
NAMES = ['a1', 'a2', 'a3', 'a4', 'a5', 'a6', 'a7', 'a8', 'b1', 'b2', 'b3', 'b4']
EIH = np.array([-1, 4, -2, 0, 0, 1.5, 5, 4, 4, -3, -4, 3], float)
gj = json.load(open('<local-path>'))
G = np.array([float(sp.Rational(z)) for z in gj['gauge_alpha_direction']])
LAG = np.array([[float(sp.Rational(z)) for z in gj['lagrangian_columns'][k]] for k in ('k', 'A', 'B', 'C', 'E', 'D')]).T
def lorentz(c):
    a1, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3, b4 = c
    return np.array([a1 - a3 - 1, a2 + 2 * a3, a4 - a6 + 1.5, a5 + 2 * a6 - 3, b1 - b4 - 1, b2 + b4, b3 + b4 + 1])
def ppn(g, b):   # Will's PPN two-body EOM, standard PPN gauge (gamma, beta only)
    return np.array([-g, 2 * (1 + g), -(1 + g), 0, 0, 1.5, 2 * g + 2 * b + 1, 2 * (g + b), 2 * g + 2, -(2 * g + 1), -(2 * g + 2), 2 * g + 1])
assert np.allclose(ppn(1, 1), EIH)
P0 = ppn(0, 0); Pg = ppn(1, 0) - P0; Pb = ppn(0, 1) - P0
print('Lagrangian span rank', np.linalg.matrix_rank(LAG), '; gauge direction in Lagrangian span:',
      np.linalg.norm(LAG @ np.linalg.lstsq(LAG, G, rcond=None)[0] - G) < 1e-12)
print('gauge direction satisfies the homogeneous Lorentz conditions:', np.allclose(lorentz(G) - lorentz(0 * G), 0))
# Lorentz AND Lagrangian: dimension of the intersection of the affine Lorentz set with the Lagrangian span
Lh = np.array([lorentz(e) - lorentz(np.zeros(12)) for e in np.eye(12)]).T; l0 = lorentz(np.zeros(12))
M = Lh @ LAG; sol0 = np.linalg.lstsq(M, -l0, rcond=None)[0]; ns = 6 - np.linalg.matrix_rank(M)
print('Lagrangian + Lorentz family dim', ns, '(PPN gamma, beta + gauge alpha = 3)')
C = json.load(open('<local-path>'))
out = {}
for key, v in C.items():
    if not key.endswith(('0.0001', '0.01')): continue
    c = np.array([v['coef'][n] for n in NAMES]); d = c - EIH
    alpha_fit = d @ G / (G @ G); gauge_res = np.linalg.norm(d - alpha_fit * G)
    lag_res = np.linalg.norm(LAG @ np.linalg.lstsq(LAG, c, rcond=None)[0] - c)
    B = np.stack([Pg, Pb, G], 1); p = np.linalg.lstsq(B, c - P0, rcond=None)[0]; ppn_res = np.linalg.norm(B @ p - (c - P0))
    out[key] = dict(minus_EIH=d.round(6).tolist(), alpha=alpha_fit, off_gauge=gauge_res, lorentz=lorentz(c).round(6).tolist(),
                    lagrangian_residual=lag_res, ppn_gamma=p[0], ppn_beta=p[1], ppn_alpha=p[2], ppn_residual=ppn_res)
    print(f'{key:38s} |rule-EIH| {np.linalg.norm(d):.1e}  off gauge line {gauge_res:.1e}  max|Lorentz| {np.abs(lorentz(c)).max():.1e}'
          f'  off Lagrangian {lag_res:.1e}  PPN fit gamma {p[0]:+.5f} beta {p[1]:+.5f} alpha {p[2]:+.5f} resid {ppn_res:.1e}')
json.dump(out, open('<local-path>', 'w'), indent=1)
