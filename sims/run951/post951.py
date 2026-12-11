"""Item 4 analysis: walk marks (centroid and mean radius <r>) vs the walk's own ray ensemble (same Wigner
function), continuum rays, and the central ray.  <r> is insensitive to the packet smearing along the orbit."""
import os, sys, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "run949"))
from rays949 import RayField, rhs                         # noqa: E402
import orbit951 as O                                       # noqa: E402


def ens(U, lo, shape, m, c, w, k0, t, disp, nray=4000, seed=7, dt=0.5):
    rng = np.random.default_rng(seed)
    x = c[None, :] + w * rng.standard_normal((nray, 2))
    k = k0[None, :] + rng.standard_normal((nray, 2)) / (2 * w)
    if nray == 1:
        x, k = c[None, :].copy(), k0[None, :].copy()
    fld = RayField(0.0, lo, shape, None, "full", U)
    out, tt = [], 0.0
    for tg in t:
        while tt < tg - 1e-9:
            h = min(dt, tg - tt)
            a1, b1 = rhs(fld, x, k, m, disp); a2, b2 = rhs(fld, x + h / 2 * a1, k + h / 2 * b1, m, disp)
            a3, b3 = rhs(fld, x + h / 2 * a2, k + h / 2 * b2, m, disp); a4, b4 = rhs(fld, x + h * a3, k + h * b3, m, disp)
            x = x + h / 6 * (a1 + 2 * a2 + 2 * a3 + a4); k = k + h / 6 * (b1 + 2 * b2 + 2 * b3 + b4); tt += h
        out.append([x[:, 0].mean(), x[:, 1].mean(), np.hypot(x[:, 0], x[:, 1]).mean()])
    return np.array(out)


def peri_time(t, r):
    i = int(np.argmin(r)); i = min(max(i, 1), len(r) - 2)
    y0, y1, y2 = r[i - 1], r[i], r[i + 1]; d = 0.5 * (y0 - y2) / (y0 - 2 * y1 + y2)
    return t[i] + d * (t[i + 1] - t[i]), y1


def main():
    d = json.load(open(os.path.join(HERE, "results", "orbit951.json")))
    p = d["params"]; t = np.array(d["t"])
    lo, shape = O.setup(p); U = O.field(lo, shape, p["M"], p["Rs"])
    v = p["f"] * np.sqrt(p["M"] / p["ra"]); k0 = np.array([0.0, p["m"] * v]); c = np.array([float(p["ra"]), 0.0])
    X, Y, R, Rse = (np.array(d[k]) for k in ("x", "y", "r", "r_se"))
    res = {}
    for name, disp, n in (("rays_lat", "lat", 4000), ("rays_gr", "gr", 4000), ("central_lat", "lat", 1)):
        e = ens(U, lo, shape, p["m"], c, p["w"], k0, t, disp, nray=n)
        dc = np.hypot(X - e[:, 0], Y - e[:, 1]); dr = R - e[:, 2]
        res[name] = dict(x=e[:, 0].tolist(), y=e[:, 1].tolist(), r=e[:, 2].tolist(), max_dcentroid=float(dc.max()),
                         max_dr=float(np.abs(dr).max()), rms_dr=float(np.sqrt((dr ** 2).mean())), peri=peri_time(t, e[:, 2]))
        print(f"  walk vs {name}: centroid max |d| {dc.max():.2f} cells; <r> max |dr| {np.abs(dr).max():.2f}, rms {np.sqrt((dr**2).mean()):.2f} "
              f"(mark se of <r> ≤ {Rse.max():.3f}); periapsis of <r> at t = {res[name]['peri'][0]:.0f}, r = {res[name]['peri'][1]:.1f}", flush=True)
    pw = peri_time(t, R)
    print(f"  walk <r> periapsis at t = {pw[0]:.0f}, r = {pw[1]:.1f}; edge {d['edge']:.1e}", flush=True)
    res["walk_peri"] = pw
    json.dump(res, open(os.path.join(HERE, "results", "orbit951_post.json"), "w"))


if __name__ == "__main__":
    main()
