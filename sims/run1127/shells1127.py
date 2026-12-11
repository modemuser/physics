"""Run 1127, E2 again: the same fit in shells at growing distance (differences over two cells are coarse close in)."""
import numpy as np
src = open("exact1127.py").read(); pre = src.split('print("E1. in time")')[0]; mid = src.split('print("E2. at rest: the turning lump, solved in full")')[1].split("k = 1 / (1 - U / 2) ** 2")[0]
exec(pre); exec(mid.replace("shell = (r > 5) & (r < 13)", "shell = (r > 5) & (r < 13)"))
k = 1 / (1 - U / 2) ** 2
for lo, hi in ((4, 7), (5, 9), (7, 11), (9, 14), (11, 17), (14, 20)):
    sh = (r > lo) & (r < hi); A2 = np.stack([((k - 1) * Fa[0])[sh], Fa[0][sh], np.ones(sh.sum())], 1); y = (F[0] - Fa[0])[sh]; c = np.linalg.lstsq(A2, y, rcond=None)[0]; res = y - A2 @ c
    print("   between %2d and %2d cells (U %.3f to %.3f): %.4f (exact 1); part of F_1 %+.3f; scatter %.3f" % (lo, hi, U[sh].min(), U[sh].max(), c[0], c[1], float(np.sqrt((res ** 2).mean()) / y.std())))
print("the fit put right: the lump's inside changes the strength of the WHOLE flow, so the exact form is F = A x F_1 / (1 - U/2)^2")
for lo, hi in ((5, 9), (7, 11), (9, 14), (11, 17), (14, 20)):
    sh = (r > lo) & (r < hi); y = F[0][sh]
    A2 = np.stack([(k * Fa[0])[sh], Fa[0][sh], np.ones(sh.sum())], 1); c = np.linalg.lstsq(A2, y, rcond=None)[0]; res = y - A2 @ c
    A1 = np.stack([(k * Fa[0])[sh], np.ones(sh.sum())], 1); c1 = np.linalg.lstsq(A1, y, rcond=None)[0]; r1 = y - A1 @ c1
    A0 = np.stack([Fa[0][sh], np.ones(sh.sum())], 1); c0 = np.linalg.lstsq(A0, y, rcond=None)[0]; r0 = y - A0 @ c0
    print("   between %2d and %2d cells: F = %.4f x F_1/(1-U/2)^2 %+.4f x F_1; with the exact shape alone: A = %.4f, scatter %.4f; with the first-order shape alone: scatter %.4f" % (lo, hi, c[0], c[1], c1[0], float(np.sqrt((r1 ** 2).mean()) / y.std()), float(np.sqrt((r0 ** 2).mean()) / y.std())))
print("one strength for the whole flow? the fitted strength shell by shell, with the exact shape and with the first-order shape")
for lo, hi in ((5, 9), (7, 11), (9, 14), (11, 17), (14, 20)):
    sh = (r > lo) & (r < hi); y = F[0][sh]; c1 = np.linalg.lstsq(np.stack([(k * Fa[0])[sh], np.ones(sh.sum())], 1), y, rcond=None)[0]; c0 = np.linalg.lstsq(np.stack([Fa[0][sh], np.ones(sh.sum())], 1), y, rcond=None)[0]
    print("   between %2d and %2d cells (mean 1/(1-U/2)^2 = %.4f): exact shape %.4f; first-order shape %.4f" % (lo, hi, float(k[sh].mean()), c1[0], c0[0]))
