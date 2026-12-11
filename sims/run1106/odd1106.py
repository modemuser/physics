"""Run 1106: tilts with the parity sign as the body's lengths (see lab_notes.md)."""
import os, json, math
import numpy as np
from scipy.optimize import least_squares
HERE = os.path.dirname(os.path.abspath(__file__))
exec(open(os.path.join(HERE, "..", "run1086", "frame1086.py")).read().split("def two_steps")[0])
def frame_s(f, d, s):
    a = [f[i] + s * d[i] for i in range(3)]; c, sn = np.cos(a), np.sin(a); return np.array([[c[0], sn[0], 0], [0, c[1], sn[1]], [sn[2], 0, c[2]]])
def two_steps(p, mu, th, b, f, d):
    mh = rot(np.kron(SY, S0), mu / 2); beta = np.linalg.norm(b); Z = np.zeros((2, 2))
    def W(s):
        w, r, q = wq(p, frame_s(f, d, s)); mv = np.block([[w, Z], [Z, w.conj().T]]); B = rot(np.kron(SY, sd(b / beta)), s * beta / 2) if beta > 0 else I4
        return mh @ B @ rot(np.kron(SX, S0), s * th) @ B @ mh @ mv
    return W(-1) @ W(+1)
def energies(p, *a): return np.sort(-np.angle(np.linalg.eigvals(two_steps(np.array(p, float), *a))) / 2)[2:]
def metric(*a, h=0.004):
    fn = lambda p: float((energies(p, *a) ** 2).mean()); M2 = fn((0, 0, 0)); g = np.zeros((3, 3)); I = np.eye(3)
    for i in range(3): g[i, i] = (fn(h * I[i]) + fn(-h * I[i]) - 2 * M2) / (2 * h * h)
    for i, j in ((0, 1), (0, 2), (1, 2)): g[i, j] = g[j, i] = (fn(h * (I[i] + I[j])) + fn(-h * (I[i] + I[j])) - fn(h * (I[i] - I[j])) - fn(-h * (I[i] - I[j]))) / (8 * h * h)
    return math.sqrt(max(M2, 0)), g
rng = np.random.default_rng(13); PS = rng.uniform(-1, 1, (20, 3)); split = lambda *a: max((lambda E: E[1] - E[0])(energies(p, *a)) for p in PS); OUT = {}
Nbar = lambda f, d: 0.5 * (frame_s(f, d, 1) + frame_s(f, d, -1)); z3 = np.zeros(3); th = 0.25
d = (0.3, 0.2, 0.1); M, g = metric(0.0, th, z3, z3, d); want = math.cos(th) ** 2 * np.diag(np.cos(d) ** 2)
print("H1. light, odd tilts %s: lengths %s (wanted %s); off the wanted table by %.1e; spin states apart %.0e" % (d, np.round(np.diag(g), 5), np.round(np.diag(want), 5), np.abs(g - want).max(), split(0.0, th, z3, z3, d))); OUT["H1"] = [float(np.abs(g - want).max()), float(split(0.0, th, z3, z3, d))]
mu = 0.3; b = np.array([0.2, -0.1, 0.15]); M, g = metric(mu, th, b, z3, d); Nb = Nbar(z3, d); beta = np.linalg.norm(b); bh = b / beta; Er = math.asin(math.cos(th) * math.sin(mu))
tab = math.cos(th) ** 2 * (math.cos(mu) ** 2 * Nb @ Nb.T - math.sin(beta) ** 2 * np.outer(Nb @ bh, Nb @ bh)) * (2 * Er / math.sin(2 * Er))
print("H2. mass 0.3, direction on: rest energy off the law's by %.1e; table off the mean frame's by %.1e; spin states apart %.0e" % (abs(M - Er), np.abs(g - tab).max(), split(mu, th, b, z3, d))); OUT["H2"] = [float(abs(M - Er)), float(np.abs(g - tab).max()), float(split(mu, th, b, z3, d))]
f = (0.08, -0.05, 0.06); M, g = metric(0.0, th, z3, f, d); Nb = Nbar(f, d); want = math.cos(th) ** 2 * Nb @ Nb.T
print("H3. plain tilts %s and odd tilts: off the mean frame's table by %.1e (largest off-diagonal entry %.1e); spin states apart %.0e" % (f, np.abs(g - want).max(), np.abs(want - np.diag(np.diag(want))).max(), split(0.0, th, z3, f, d))); OUT["H3"] = float(np.abs(g - want).max())
print("H4. random shortening rulers: dwell + three plain + three odd tilts, no direction")
ok = 0; worst = 0.0; ws = 0.0
for trial in range(10):
    R, _ = np.linalg.qr(rng.normal(size=(3, 3))); Kt = R @ np.diag(1 - rng.uniform(0.02, 0.2, 3)) @ R.T
    res = lambda v: (metric(0.0, v[0], z3, v[1:4], v[4:7], h=0.01)[1] - Kt)[np.triu_indices(3)]
    best = None
    for st in range(6):
        v0 = np.concatenate([[rng.uniform(0.05, 0.2)], rng.normal(size=3) * 0.05, rng.uniform(0.1, 0.4, 3)]); sol = least_squares(res, v0, xtol=1e-14, ftol=1e-14, gtol=1e-14)
        if best is None or np.abs(sol.fun).max() < np.abs(best.fun).max(): best = sol
        if np.abs(best.fun).max() < 1e-9: break
    v = best.x; err = np.abs(metric(0.0, v[0], z3, v[1:4], v[4:7])[1] - Kt).max(); sp = max(split(0.0, v[0], z3, v[1:4], v[4:7]), split(0.3, v[0], z3, v[1:4], v[4:7])); ok += err < 1e-5; worst = max(worst, err); ws = max(ws, sp)
    print("   ruler %d: matched to %.1e; spin states apart (light or mass 0.3) %.0e; dwell %.3f, plain %s, odd %s" % (trial, err, sp, v[0], np.round(v[1:4], 3), np.round(np.abs(v[4:7]), 3)), flush=True)
print("   %d of 10 solved; worst %.1e; largest split %.0e" % (ok, worst, ws)); OUT["H4"] = [int(ok), worst, ws]
json.dump(OUT, open(os.path.join(HERE, "res.json"), "w"), indent=1)
