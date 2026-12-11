"""Run 1780: the smallest complex side amounts (up and down, Koide both) that give the guide CKM: minimise |x|^2
on the solution set (penalty continuation, then a check). Floats; exploration. Output complexB2_output.txt."""
import numpy as np
from scipy.optimize import minimize
import complexB as C
out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); out.append(s)
def build(x): return C.table(*C.KO, [1 + e for e in C.cplx(x[:4])]), C.table(*C.KO, [1 + e for e in C.cplx(x[4:])])
def cons(x):
    v = C.mix(*build(x)); return np.r_[np.log(np.array(v[:3])) - np.log(C.G), (v[3] - C.GJ)/C.GJ]
rng = np.random.default_rng(5); best = None
for _ in range(40):
    r = minimize(lambda x: x @ x, rng.uniform(-0.3, 0.3, 8), constraints=[{'type': 'eq', 'fun': cons}], method='SLSQP',
                 options=dict(maxiter=500, ftol=1e-12))
    if r.success and np.max(np.abs(cons(r.x))) < 1e-6 and (best is None or r.fun < best.fun): best = r
x = best.x; Mu, Md = build(x); v = C.mix(Mu, Md)
eu, ed = C.cplx(x[:4]), C.cplx(x[4:])
say(f"smallest solution: |x| = {np.sqrt(best.fun):.4f}; |V| {v[0]:.4f} {v[1]:.4f} {v[2]:.5f} J {v[3]:+.2e}")
for lab, e in (('up', eu), ('down', ed)):
    sd = [e[0], e[2], e[1]]
    say(f"  eta_{lab} on (12),(13),(23): |eta| {np.round(np.abs(sd), 4)}, arg/pi {np.round(np.angle(sd)/np.pi, 4)}")
_, s0 = C.lb(C.table(*C.KO, [1, 1, 1]))
say(f"  mass ratios (light/heavy, middle/heavy): up {v[4][0]**2/v[4][2]**2:.3e}, {v[4][1]**2/v[4][2]**2:.4f};"
    f" down {v[5][0]**2/v[5][2]**2:.3e}, {v[5][1]**2/v[5][2]**2:.4f}; unperturbed {s0[0]**2/s0[2]**2:.3e}, {s0[1]**2/s0[2]**2:.4f};"
    f" Koide Q up {C.koQ(v[4]):.5f}, down {C.koQ(v[5]):.5f}")
open('<local-path>', 'w').write("\n".join(out) + "\n")
