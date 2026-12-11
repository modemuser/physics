"""Run 1782: the lead h = p (1 + c F) with the electron held on its KOIDE branch (S_e = 3/2, R_e = R_E0 to 1e-5 absolute; all
eigenvalues >= 0), 7 unknowns, 10 targets; started from lead.json's minima and random points.  Also the same with the electron's
(S, R) of the sign-flipped branch (-++), to compare with lead.py (d).  Output lead2_output.txt."""
import json, sys, numpy as np
from scipy.optimize import least_squares
from lib import *
out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); sys.stdout.flush(); out.append(s)
rng = np.random.default_rng(17827)
L = json.load(open('<local-path>'))['(a) h = 1 + c F, c complex']
def tabs(x):
    c = x[0] + 1j*x[1]
    return Mz(zhop(2*x[2], x[3], 1 + c*F_U)), Mz(zhop(2*x[4], x[5], 1 + c*F_D)), zhop(*KOIDE, x[6]*(1 + c*F_D))
BR = {'+++': (S_E0, R_E0), '-++': (1.668154, 0.303849)}
for bname, (S0, R0) in BR.items():
    best = None
    starts = [(np.r_[m['x'], p], m['js']) for m in L for p in (0.8, 0.9, 1.0, 1.1)]
    for k in range(200):
        starts.append((np.r_[0.3*rng.normal(size=2), rng.uniform(0.3, 1.1), rng.uniform(-np.pi, np.pi), rng.uniform(0.3, 1.1),
                             rng.uniform(-np.pi, np.pi), rng.uniform(0.6, 1.4)], (1, -1)[k % 2]))
    for x0, js in starts:
        def res(x):
            Mu, Md, ze = tabs(x); S, Rr = SR(ze)
            return np.r_[quark_res(mix(Mu, Md), js), (S - S0)/1e-5, (Rr - R0)/1e-5]
        r = least_squares(res, x0, method='trf', max_nfev=3000)
        if best is None or r.cost < best[0]: best = (r.cost, r.x, js, r.fun)
    x = best[1]; Mu, Md, ze = tabs(x); me = lb(Mz(ze))[1]
    say(f"electron branch {bname}: min chi^2 {2*best[0]:.4g}; c = {x[0]:+.4f}{x[1]:+.4f}i, p = {x[6]:.4f}; {summary(mix(Mu, Md))};"
        f" quark residuals {np.round(best[3][:8], 2)}; electron (S, R) residuals {np.round(best[3][8:]*1e-5, 7)}; Q_e {koideQ(me):.7f};"
        f" electron ratio errors {np.round(lepton_res(me)*SIGL, 6)}")
open('<local-path>', 'w').write("\n".join(out) + "\n")
