"""Run 1106 follow-up: sharing a table among dwell, tilts and one direction (see lab_notes.md)."""
import os, json, math, itertools
import numpy as np
from scipy.optimize import fsolve
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "..", "run1086", "frame1086.py")).read().split("rng = np.random.default_rng(7)")[0]; exec(src)
def frame_from(gxy, gyz, gzx):
    f = lambda a: [math.sin(a[0]) * math.cos(a[1]) - gxy, math.sin(a[1]) * math.cos(a[2]) - gyz, math.sin(a[2]) * math.cos(a[0]) - gzx]
    a = fsolve(f, [gxy, gyz, gzx], xtol=1e-14); c, s = np.cos(a), np.sin(a); return np.array([[c[0], s[0], 0], [0, c[1], s[1]], [s[2], 0, c[2]]]), a
def recipe(T, signs):
    v = np.array(signs) * np.sqrt(np.diag(T)); Nf, a = frame_from(-T[0, 1] + v[0] * v[1], -T[1, 2] + v[1] * v[2], -T[2, 0] + v[2] * v[0]); bs = np.linalg.solve(Nf, v); s = np.linalg.norm(bs)
    return Nf, a, (bs / s * math.asin(s) if s > 0 else bs)
rng = np.random.default_rng(17); th = 0.25; PS = rng.uniform(-1, 1, (20, 3)); w1 = w2 = 0.0; tl = []
for trial in range(20):
    T = sum(np.outer(t, t) for t in rng.normal(size=(3, 3)) * rng.uniform(0.05, 0.18, (3, 1))); want = math.cos(th) ** 2 * (np.eye(3) - T)
    for signs in ((1, 1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1)):
        Nf, a, b = recipe(T, signs); M, g = metric(0.0, th, b, Nf); w1 = max(w1, np.abs(g - want).max()); w2 = max(w2, max((lambda E: E[1] - E[0])(energies(p, 0.3, th, b, Nf)[0]) for p in PS[:6])); tl.append((trial, signs, np.abs(a).sum()))
print("K1. 20 random positive tables, four sign patterns each: light's table off cos^2(dwell)(1 - T) by at most %.1e; spin states apart (mass 0.3) at most %.0e" % (w1, w2))
best = {}; 
for trial, signs, sz in tl: best.setdefault(trial, []).append(sz)
print("    sum of the three tilts' sizes: least of the four patterns %.3f on average, largest %.3f on average (entries of T up to about 0.1)" % (np.mean([min(v) for v in best.values()]), np.mean([max(v) for v in best.values()])))
t = np.array([0.25, -0.15, 0.2]); Nf, a, b = recipe(np.outer(t, t), np.sign(t)); M, g = metric(0.0, th, b, Nf)
print("K2. one part t = %s: tilts %s; direction %s (sin of its size %.4f against |t| = %.4f); table off by %.1e" % (t, np.array2string(a, precision=1), np.round(b / np.linalg.norm(b), 4), math.sin(np.linalg.norm(b)), np.linalg.norm(t), np.abs(g - math.cos(th) ** 2 * (np.eye(3) - np.outer(t, t))).max()))
json.dump({"K1": [w1, w2]}, open(os.path.join(HERE, "res_recipe.json"), "w"))
