import sys, math; sys.dont_write_bytecode = True
import numpy as np, bands as Bd
m = math.pi/4
# 1. continuity of the w-band projector across a degeneracy line (x axis, qx = 0.7) and at rest
for base in ([0.7, 0, 0], [0, 0, 0], [0.7, math.pi, 0]):
    base = np.array(base)
    for eps in (1e-2, 1e-3):
        Ps = []
        for al in np.linspace(0, 2*np.pi, 7)[:-1]:
            d = np.array([0, math.cos(al), math.sin(al)]) if base[0] else np.array([math.cos(al)*0.6, math.sin(al)*0.8, 0.0]) / 1.0
            d = d/np.linalg.norm(d) if base[0] else np.array([math.cos(al)*math.sin(1.1), math.sin(al)*math.sin(1.1), math.cos(1.1)])
            Bw, Bt, ww, wt, bad = Bd.octet(base + eps*d, m)
            Ps.append(Bw[0] @ Bw[0].conj().T)
        print("base", base, "eps", eps, "max ||P_w(dir1) - P_w(dir2)||", max(np.abs(Ps[0]-P).max() for P in Ps), " w-t gap", abs(ww[0]-wt[0]))
# 2. analytic band selection vs energy-sorted selection (2185) at large q: does w cross the heavy band?
rng = np.random.default_rng(3); q = rng.uniform(-np.pi, np.pi, (4000, 3))
ww = Bd.lib03.om_w(q, m); wt = Bd.lib03.om_t(q, m)
print("share of q where w_w > pi - w_t (w above the heavy band; 2185's sorted pick 9:13 takes a heavy state):", np.mean(ww > np.pi - wt))
