"""Run 1043: find the law of the pair (p, -p) with a steady flip along jl (exploratory)."""
import os, json
import numpy as np
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "unused1043.py")).read().split("# a check of the 16 x 16")[0]
exec(src)
rows = []
for _ in range(400):
    p = rng.uniform(-1.5, 1.5, 3); a = rng.uniform(0.1, 1.4); q = np.array([np.cos(a), 0, 0, np.sin(a), 0])
    cs = np.unique(np.round(np.cos(np.abs(np.angle(np.linalg.eigvals(step16(p, q))))), 10)); c = np.cos(p).prod(); s = np.sin(p).prod()
    half = (cs.max() - cs.min()) / 2; mean = (cs.max() + cs.min()) / 2
    X = (half ** 2 - q[0] ** 2 * s * s) / q[3] ** 2; wp = weyl(p); wm = weyl(-p)
    rows.append([X, mean - q[0] * c, *wp, *wm, *np.cos(p), *np.sin(p), c, s])
R = np.array(rows); print("mean of the two cosines minus q0 ccc: %.1e" % np.abs(R[:, 1]).max())
X = R[:, 0]; wp = R[:, 2:6]; wm = R[:, 6:10]; cp = R[:, 10:13]; sp = R[:, 13:16]; c = R[:, 16]; s = R[:, 17]
feats = {"1": np.ones(len(X)), "ccc^2": c * c, "sss^2": s * s}
for n, nm in enumerate("xyz"):
    feats["wp_%s^2" % nm] = wp[:, n + 1] ** 2; feats["wp_%s wm_%s" % (nm, nm)] = wp[:, n + 1] * wm[:, n + 1]
F = np.array(list(feats.values())).T; coef, res, rk, sv = np.linalg.lstsq(F, X, rcond=None)
print("fit of X = (half difference^2 - q0^2 sss^2) / sin^2 a:"); [print("   %-12s %+.6f" % (k, v)) for k, v in zip(feats, coef)]; print("   residual %.1e, rank %d of %d" % (np.abs(F @ coef - X).max(), rk, F.shape[1]))
