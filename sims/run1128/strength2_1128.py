"""Run 1128: the strength of a turning lump's flow outside, against the moment of what it writes weighed by 1/c^2."""
import math, json, numpy as np
src = open("../run1127/exact1127.py").read(); exec(src.split('print("E1. in time")')[0])
cen = 32.0; X = [G[i] - cen for i in range(3)]; r = np.sqrt(sum(x * x for x in X)); kx, ky, kz = KF.reshape(N, 1, 1), KF.reshape(1, N, 1), KF.reshape(1, 1, N); c8 = np.cos(kx) * np.cos(ky) * np.cos(kz)
def inv_lap(s_):
    den = 2 * (c8 - 1); ok = np.abs(den) > 1e-9; h = np.zeros((N,) * 3, complex); h[ok] = np.fft.fftn(s_)[ok] / den[ok]; h[0, 0, 0] = 0; return np.real(np.fft.ifftn(h))
gc = 2 * math.pi; OUT = {}
for M, wid in ((1.0, 1.5), (0.5, 1.5), (0.25, 1.5), (1.0, 2.5), (2.0, 2.5)):
    rho = np.exp(-r ** 2 / (2 * wid ** 2)); rho *= M / rho.sum(); U = inv_lap(-2 * gc * rho); sh0 = (r > 6) & (r < 14)
    co = np.linalg.lstsq(np.stack([1 / r[sh0], np.ones(sh0.sum())], 1), U[sh0], rcond=None)[0]; U = U - co[1]
    Om = 0.01; s_ = [-Om * X[1] * rho, Om * X[0] * rho, np.zeros_like(rho)]; Fa = [inv_lap(-2 * (-4 * gc) * x) for x in s_]; F = [f.copy() for f in Fa]
    for it in range(80):
        divs, _ = curl_terms(U, F); Fn = [Fa[i] + inv_lap(-divs[i]) for i in range(3)]; ch = max(np.abs(Fn[i] - F[i]).max() for i in range(3)) / max(np.abs(f).max() for f in Fn); F = Fn
        if ch < 1e-12: break
    k = 1 / (1 - U / 2) ** 2; As = []
    for lo, hi in ((9, 14), (11, 17), (14, 20)):
        sh = (r > lo) & (r < hi); As.append(np.linalg.lstsq(np.stack([(k * Fa[0])[sh], np.ones(sh.sum())], 1), F[0][sh], rcond=None)[0][0])
    mom = X[0] * s_[1] - X[1] * s_[0]; u = U / 2; Nn = (1 - u) / (1 + u); L = (1 + u) ** 2; base = float(mom.sum())
    wts = {"1/c^2 = L^2/N^2": L ** 2 / Nn ** 2, "L/N^3": L / Nn ** 3, "L^5/N": L ** 5 / Nn, "1/c^4": L ** 4 / Nn ** 4, "1/c": L / Nn}
    print("M = %.2f, width %.1f: U at the centre %.3f; iterations %d (last change %.0e); strength outside over first order, in three shells: %s" % (M, wid, float(U.max()), it + 1, ch, np.round(As, 4)), flush=True)
    print("      moment of what is written, weighed by: " + "; ".join("%s: %.4f" % (nm, float((mom * wt).sum()) / base) for nm, wt in wts.items()), flush=True)
    drag = float((rho * (X[0] * F[1] - X[1] * F[0])).sum()); pred = (float((mom * L ** 2 / Nn ** 2).sum()) + drag) / base
    print("      with the drag taken off: (%.4f %+.4f) / first order = %.4f; measured %.4f; ratio %.4f" % (float((mom * L ** 2 / Nn ** 2).sum()) / base, drag / base, pred, As[1], pred / As[1]), flush=True)
    OUT["%s_%s" % (M, wid)] = [list(map(float, As)), {nm: float((mom * wt).sum()) / base for nm, wt in wts.items()}]
json.dump(OUT, open("res2.json", "w"), indent=1)
