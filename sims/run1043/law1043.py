"""Run 1043: the law found for flips along jl and kl, tested (see lab_notes.md)."""
import os, json
import numpy as np
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "unused1043.py")).read().split("# a check of the 16 x 16")[0]
exec(src)
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}
w0 = 0.0
for _ in range(200):
    p = rng.uniform(-np.pi, np.pi, 3); w0 = max(w0, abs(weyl(p) @ weyl(-p) - np.cos(2 * p).prod()))
print("the move at p against the move at -p, as two unit quaternions: their dot product = cos 2px cos 2py cos 2pz: %.1e" % w0); OUT["dot"] = float(w0)
cases = {"jl alone": lambda a, mu, t: (np.cos(a), 0, 0, np.sin(a), 0), "kl alone": lambda a, mu, t: (np.cos(a), 0, 0, 0, np.sin(a)),
         "jl and kl": lambda a, mu, t: (np.cos(a), 0, 0, np.sin(a) * np.cos(t), np.sin(a) * np.sin(t)),
         "l and jl": lambda a, mu, t: (np.cos(a) * np.cos(mu), np.cos(a) * np.sin(mu), 0, np.sin(a), 0),
         "il and jl": lambda a, mu, t: (np.cos(a) * np.cos(mu), 0, np.cos(a) * np.sin(mu), np.sin(a), 0),
         "all four": lambda a, mu, t: (np.cos(a) * np.cos(mu), np.cos(a) * np.sin(mu) * np.cos(t), np.cos(a) * np.sin(mu) * np.sin(t), np.sin(a) * 0.6, np.sin(a) * 0.8)}
for name, qf in cases.items():
    worst = 0.0
    for _ in range(300):
        p = rng.uniform(-1.5, 1.5, 3); q = np.array(qf(rng.uniform(0.1, 1.4), rng.uniform(0.1, 1.4), rng.uniform(0, 6)))
        cs = np.sort(np.cos(np.angle(np.linalg.eigvals(step16(p, q))))); c = np.cos(p).prod(); s = np.sin(p).prod()
        root = np.sqrt(q[0] ** 2 * s * s + (q[3] ** 2 + q[4] ** 2) * (1 - np.cos(2 * p).prod()) / 2)
        worst = max(worst, np.abs(cs[:8] - (q[0] * c - root)).max(), np.abs(cs[8:] - (q[0] * c + root)).max())
    OUT[name] = float(worst); print("%-10s: all 16 phases against cos E = q0 ccc +- sqrt(q0^2 sss^2 + (qj^2 + qk^2)(1 - cos2px cos2py cos2pz)/2): %.1e" % (name, worst))
# along an axis
a = 0.4
for pn in (0.0, 0.2, 0.4, 0.9):
    ph = np.unique(np.round(np.abs(np.angle(np.linalg.eigvals(step16(np.array([pn, 0, 0]), np.array([np.cos(a), 0, 0, np.sin(a), 0]))))), 6))
    print("   flip 0.4 along jl, momentum %.1f along an axis: phases %s  (|p - a|, p + a = %.4f, %.4f)" % (pn, ph, abs(pn - a), pn + a))
for pn in (0.0, 0.2, 0.4, 0.9):
    p = pn * np.ones(3) / np.sqrt(3); ph = np.unique(np.round(np.abs(np.angle(np.linalg.eigvals(step16(p, np.array([np.cos(a), 0, 0, np.sin(a), 0]))))), 6))
    print("   the same along a body diagonal, |p| = %.1f: phases %s" % (pn, ph))
json.dump(OUT, open(os.path.join(HERE, "res_law.json"), "w"), indent=1)
