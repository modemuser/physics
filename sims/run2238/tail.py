"""Run 2238, part A2: the net's 1s at large momentum is its contact value times the machine's own symbols.
Eigen-equation on the net: (T(q) - E) phi(q) = g sum_x K(x) f(x) e^{-iqx};  for q >> p0 the sum -> K^(q) f(0) = f(0)/(2 lam(q)).
So phi_tail(q) = g f(0) / (2 lam(q) (T(q) - E)),  lam = 1 - cx cy cz,  T = arccos(cos m (1 - lam)) - m.
Compared with phi_net(q) computed directly, and both with hydrogen's 8 sqrt(pi) p0^(5/2)/(p0^2+p^2)^2 (absolute: phi_c = 2 phi_net).
"""
import sys, os, math, json
sys.dont_write_bytecode = True
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fock import load, octgrid, phi_at
m = math.pi / 4
out = {}
for aB in (4, 6, 8):
    d = load(aB, 'eee'); A, axes, par = octgrid(d, 0)
    g = math.pi / aB; E = float(d["E"][0]); p0 = 1 / aB
    i0 = np.nonzero((d["x"] == 0) & (d["y"] == 0) & (d["z"] == 0))[0][0]
    f0 = d["vec"][i0, 0] / math.sqrt(d["w"][i0])
    f0H = 2 / math.sqrt(math.pi * aB ** 3)            # f = 2 psi on the net (cell volume 4)
    sgn = np.sign(f0)
    rows = {}
    for k, dv in {'100': (1, 0, 0), '111': (1, 1, 1)}.items():
        e = np.array(dv, float) / np.linalg.norm(dv)
        pr = np.array([0.1, 0.2, 0.3, 0.5, 0.7, 1.0, 1.5])
        Q = pr[:, None] * e
        ph = sgn * phi_at(A, axes, par, Q)
        lam = 1 - np.prod(np.cos(Q), 1); T = np.arccos(math.cos(m) * (1 - lam)) - m
        tail = abs(f0) * g / (2 * lam * (T - E))
        H = 8 * math.sqrt(math.pi) * p0 ** 2.5 / (p0 ** 2 + pr ** 2) ** 2 / 2
        rows[k] = dict(p=pr.tolist(), net_over_H=(ph / H).tolist(), net_over_tail=(ph / tail).tolist())
        print(f"a_B={aB} {k}: f0/f0H={abs(f0)/f0H:.4f}")
        for j, p in enumerate(pr):
            print(f"   p a={p:.2f} p/p0={p/p0:5.2f}  net/H={ph[j]/H[j]:.4f}  net/tail={ph[j]/tail[j]:.4f}")
    out[aB] = dict(f0_over_hydrogen=float(abs(f0) / f0H), rows=rows)
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "tail.json"), "w"), indent=1)
