"""Run 1045, second part: an offset of the step count from site to site (see lab_notes.md). From the law only."""
import json, os
import numpy as np
from scipy.optimize import brentq
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}


def law(p, mu, th):
    c = np.cos(p).prod(); s = np.sin(p).prod(); return np.arcsin(np.sqrt(np.cos(th) ** 2 * np.cos(mu) ** 2 * (1 - c * c - s * s) + np.cos(th) ** 2 * np.sin(mu) ** 2))


def with_offset(p, mu, th, a):
    """sites along x read their neighbour's step count as a steps later per site: a wave e^{i(p.x - E t)} then has
    E = E0(p_x - E a, p_y, p_z); solve for E"""
    f = lambda E: E - law(np.array([p[0] - E * a, p[1], p[2]]), mu, th)
    return brentq(f, 0.0, 1.5)


th = 0.45; a = 0.02; c2 = np.cos(th) ** 2
print("dwell angle %.2f: light's speed %.4f, its square %.4f; offset a = %.2f steps per site along x" % (th, np.cos(th), c2, a))
print("change of the phase per step over (a x p_x): a drag by the flow V = -c^2 a reads -c^2 = %.4f in every column" % -c2)
rows = {}
for mu in (0.0, 0.05, 0.3, 1.0):
    r = []
    for pn in (0.02, 0.05, 0.1, 0.3):
        for sg in (1, -1):
            p = np.array([sg * pn, 0.01, 0.0]); r.append((with_offset(p, mu, th, a) - law(p, mu, th)) / (a * p[0]))
    rows[str(mu)] = [float(x) for x in r]
    print("   mass %.2f: p_x = +-0.02, +-0.05, +-0.1, +-0.3:  " % mu + "  ".join("%+.4f" % x for x in r))
print("across the flow (momentum 0.1 along y): change of the phase, mass 0 and 0.3: %.1e %.1e" % tuple(with_offset(np.array([0, 0.1, 0]), m_, th, a) - law(np.array([0, 0.1, 0.0]), m_, th) for m_ in (0.0, 0.3)))
OUT["rows"] = rows; json.dump(OUT, open(os.path.join(HERE, "res_offset.json"), "w"), indent=1)
