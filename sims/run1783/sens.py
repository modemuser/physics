"""Run 1783 part A: local structure of the family at its point nearest to equal amounts (in the phi gauge): the Jacobian of the
8 targets (tolerance units) with respect to (m_-1, m_1, m_2, m_3, Psi1, Psi2, s_u, d_u, s_d, d_d); singular values and directions:
the 8 pinned combinations, their widths (one tolerance / singular value), and the 2 free directions. Output sens_output.txt."""
import json, numpy as np
from scipy.optimize import minimize
from lib83 import *
from famsample import tabs, res
S = json.load(open('famsample.json'))
def U(x): return float(np.sum(np.log(np.asarray(x[:4]))**2) + x[4]**2 + x[5]**2)
def wr(x):
    x = np.array(x); x[4:6] = np.angle(np.exp(1j*x[4:6])); return x
cand = sorted([wr(s['x']) for s in S], key=U)[:40]
best = None
for x0 in cand:
    r = minimize(U, x0, constraints=[{'type': 'eq', 'fun': res}], method='SLSQP', options=dict(maxiter=400, ftol=1e-14))
    if np.max(np.abs(res(r.x))) < 1e-6 and (best is None or U(r.x) < U(best)): best = r.x
x = best
out = []
def say(*a):
    s = " ".join(str(v) for v in a); print(s); out.append(s)
names = ['m_-1', 'm_1', 'm_2', 'm_3', 'Psi1', 'Psi2', 's_u', 'd_u', 's_d', 'd_d']
say("point nearest to equal amounts (U = sum log^2 m + Psi^2):", dict(zip(names, np.round(x, 5))), f"U = {U(x):.5f}")
zu, zd = tabs(x); r = mix(Mz(zu), Mz(zd)); say("   check:", np.round(res(x), 8), "J", r['J'])
Jm = np.zeros((8, 10)); h = 1e-7
for k in range(10):
    e = np.zeros(10); e[k] = h; Jm[:, k] = (res(x + e) - res(x - e))/(2*h)
Uu, sv, Vt = np.linalg.svd(Jm)
say("singular values (tolerance units per unit of coordinate):", np.round(sv, 2))
for i in range(8):
    v = Vt[i]; big = np.argsort(-np.abs(v))[:4]
    say(f"  pinned direction {i}: width {1/sv[i]:.2e} (one tolerance); mostly " + ", ".join(f"{v[k]:+.3f} {names[k]}" for k in big)
        + "; driven by targets " + ", ".join(f"{Uu[k, i]:+.2f} {t}" for k, t in zip(range(8), ['m_u', 'm_c', 'm_d', 'm_s', 'Vus', 'Vcb', 'Vub', 'J']) if abs(Uu[k, i]) > 0.3))
for i in (8, 9):
    v = Vt[i]; say(f"  free direction {i-7}: " + ", ".join(f"{v[k]:+.3f} {names[k]}" for k in range(10)))
open('sens_output.txt', 'w').write("\n".join(out) + "\n")
