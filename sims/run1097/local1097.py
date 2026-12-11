"""Run 1097 part 2: is the count one direction along the slope with size U? (see lab_notes.md)"""
import numpy as np, json
n = 96; ax = np.arange(n) - n / 2 + 0.37; X = np.stack(np.meshgrid(ax, ax, ax, indexing="ij"))
def fields(masses):
    U = np.zeros((n,) * 3); g = np.zeros((3, n, n, n)); rmin = np.full((n,) * 3, np.inf)
    for m, c in masses:
        dx = X - np.array(c)[:, None, None, None]; r = np.sqrt((dx ** 2).sum(0)); U += m / r; g += -m * dx / r ** 3; rmin = np.minimum(rmin, r)
    return U, g, rmin
def lap(f): return sum(np.roll(f, 1, a) + np.roll(f, -1, a) - 2 * f for a in range(3))
OUT = {}
for name, masses in (("one mass", [(1.0, (0.0, 0.0, 0.0))]), ("two masses, 24 apart", [(1.0, (-12.0, 0.0, 0.0)), (0.7, (12.0, 3.0, -2.0))]), ("two equal masses, 24 apart", [(1.0, (-12.0, 0.0, 0.0)), (1.0, (12.0, 0.0, 0.0))])):
    U, g, rmin = fields(masses); gn = g / np.sqrt((g ** 2).sum(0)); inner = np.zeros((n,) * 3, bool); inner[4:-4, 4:-4, 4:-4] = True; ok = inner & (rmin > 8)
    num = 0.0; den = 0.0; worst = np.zeros((n,) * 3)
    for a in range(3):
        for b in range(3):
            G = U ** 2 * ((a == b) - gn[a] * gn[b]) / 4; R = lap(G) - g[a] * g[b]; worst = np.maximum(worst, np.abs(R))
    size = (g ** 2).sum(0); share = worst[ok] / size[ok]
    print("%-28s remainder over |slope|^2, away from the masses: median %.3f, nine tenths of cells below %.3f, largest %.3f" % (name, np.median(share), np.quantile(share, 0.9), share.max())); OUT[name] = [float(np.median(share)), float(np.quantile(share, 0.9)), float(share.max())]
    if len(masses) == 2:
        mid = ok & (np.abs(X[1]) < 6) & (np.abs(X[2]) < 6) & (np.abs(X[0]) < 6); near = ok & (rmin < 11)
        print("   between the two: median %.3f; close to either mass (8 to 11 away): median %.3f" % (np.median(worst[mid] / size[mid]) if mid.any() else float("nan"), np.median(worst[near] / size[near])))
json.dump(OUT, open("res_local.json", "w"))
