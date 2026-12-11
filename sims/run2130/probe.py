"""Probe: (1) how far each rule's acceleration is from EIH's along a Newtonian orbit, by eps = M/a;
(2) EIH's 1PN integrals over two orbits (q = 0.25, e = 0.3, eps = 0.01): conserved to O(eps^2)? dG/dt = P?
(3) timing."""
import time, numpy as np
from rules import *

print("(1) max |a_rule - a_EIH| / (M/a^2) along a Newtonian orbit (q=0.25, e=0.3), and the split into static and velocity parts")
for eps in (0.01, 0.005, 0.0025):
    a = 1 / eps; x0, v0, m = initial(0.8, 0.2, a, 0.3)
    # sample states on the Newtonian ellipse: integrate Newton cheaply
    def newt(x, v, m):
        d = x[:, 0] - x[:, 1]; r = np.linalg.norm(d, axis=1)[:, None]
        return np.stack([-m[:, 1:2] * d / r ** 3, m[:, 0:1] * d / r ** 3], 1)
    T = 2 * np.pi * a ** 1.5; X, V, t = integrate(newt, x0, v0, m, np.array([T / 4000]), 4000, every=50)
    XX = X[:, 0]; VV = V[:, 0]; mm = np.repeat(m, len(XX), 0)
    ae = RULES['EIH'](XX, VV, mm); line = f"  eps={eps:<7}"
    for k in ('D2', 'B0', 'static'):
        dd = np.abs(RULES[k](XX, VV, mm) - ae).max() / (eps ** 2)
        line += f"  {k}: {dd:.3e} (/eps^1 {dd/eps:.3f}, /eps^2 {dd/eps**2:.3f})"
    print(line, flush=True)

print("\n(2) EIH, q=0.25 e=0.3 eps=0.01, 2 orbits, 12000 steps/orbit")
a = 100.; x0, v0, m = initial(0.8, 0.2, a, 0.3); T = 2 * np.pi * a ** 1.5; spo = 12000
t0 = time.time(); X, V, t = integrate(RULES['EIH'], x0, v0, m, np.array([T / spo]), 2 * spo)
el = time.time() - t0
c = conserved(X, V, m); mu = 0.16; vN = np.sqrt(1 / a)
for k in ('P', 'PN'):
    q = c[k][:, 0]; print(f"  {k}: range |{k}-{k}(0)| max = {np.abs(q - q[0]).max():.3e}  (/(mu vN) = {np.abs(q-q[0]).max()/(mu*vN):.3e}; eps={1/a})")
E = c['E'][:, 0]; EN = 0.8 * 0.2 / (2 * a)
print(f"  E: max |E-E0| / (m1 m2/2a) = {np.abs(E - E[0]).max()/EN:.3e}")
# dG/dt vs P (centred differences)
tt = t[:, 0]; G = c['G'][:, 0]; P = c['P'][:, 0]
dG = (G[2:] - G[:-2]) / (tt[2:] - tt[:-2])[:, None]
print(f"  max |dG/dt - P| / (mu vN) = {np.abs(dG - P[1:-1]).max()/(mu*vN):.3e};  same with Newtonian G_N vs P_N: {np.abs((c['GN'][2:,0]-c['GN'][:-2,0])/(tt[2:]-tt[:-2])[:,None]-c['PN'][1:-1,0]).max()/(mu*vN):.3e}")
print(f"  timing: {2*spo} steps K=1 EIH {el:.2f}s", flush=True)
for k in ('D2', 'B0', 'static'):
    for K in (1, 12):
        xx = np.repeat(x0, K, 0); vv = np.repeat(v0, K, 0); mm = np.repeat(m, K, 0)
        t0 = time.time(); integrate(RULES[k], xx, vv, mm, np.full(K, T / spo), 2000); el = time.time() - t0
        print(f"  timing {k} K={K}: {el/2000*1e3:.3f} ms/step", flush=True)
