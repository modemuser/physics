"""Run 1124: second order of the flow from the rule, with lattice differences, against the exact one-body fields."""
import math, numpy as np
N = 64; G = np.indices((N,) * 3).astype(float); cen = 32.0; X = [G[i] - cen for i in range(3)]; r = np.sqrt(sum(x * x for x in X))
KF = 2 * np.pi * np.fft.fftfreq(N); kx, ky, kz = KF.reshape(N, 1, 1), KF.reshape(1, N, 1), KF.reshape(1, 1, N); c8 = np.cos(kx) * np.cos(ky) * np.cos(kz)
def inv_lap(src):
    """solve 2 (corner mean - 1) f = src"""
    den = 2 * (c8 - 1); ok = np.abs(den) > 1e-9; h = np.zeros((N,) * 3, complex); h[ok] = np.fft.fftn(src)[ok] / den[ok]; h[0, 0, 0] = 0; return np.real(np.fft.ifftn(h))
D = lambda f, a: (np.roll(f, -2, axis=a) - np.roll(f, 2, axis=a)) / 4
M = 1.0; rho = np.exp(-r ** 2 / (2 * 1.5 ** 2)); rho *= M / rho.sum(); gcoup = 2 * math.pi
U = inv_lap(-2 * gcoup * rho); shell = (r > 5) & (r < 13); A_ = np.stack([1 / r[shell], np.ones(shell.sum())], 1); co = np.linalg.lstsq(A_, U[shell], rcond=None)[0]; U = U - co[1]
print("field of the lump: fitted as %.4f / r + constant between 5 and 13 (wanted 1 / r); U there from %.3f to %.3f" % (co[0], U[shell].min(), U[shell].max()))
g = [D(U, a) for a in range(3)]
def second(F1, cross=True):
    out = []
    dF = [[D(F1[j], i) for j in range(3)] for i in range(3)]; div = dF[0][0] + dF[1][1] + dF[2][2]
    for i in range(3):
        pert = -(15 / 4) * sum(g[j] * dF[j][i] for j in range(3))
        if cross: pert = pert + (7 / 2) * sum(g[j] * dF[i][j] for j in range(3)) - (7 / 2) * g[i] * div
        out.append(inv_lap(-pert))
    return out
def fit(y, x, x1=None):
    """y fitted as c0 x + c1 x1 + constant; x1 is the first-order shape, which the body's own inside adds to (its strength counted anew)"""
    cols = [x[shell]] + ([x1[shell]] if x1 is not None else []) + [np.ones(shell.sum())]; A2 = np.stack(cols, 1); c = np.linalg.lstsq(A2, y[shell], rcond=None)[0]; res = y[shell] - A2 @ c; return c[0], float(np.sqrt((res ** 2).mean()) / (y[shell] - y[shell].mean()).std()), (c[1] if x1 is not None else 0.0)
V = np.array([0.3, -0.5, 0.8]); F1 = [-4 * U * V[i] for i in range(3)]
for cross in (True, False):
    F2 = second(F1, cross); print("(a) moving lump, %s: F2 against U^2 V, component by component: %s (exact -7.5); scatter about the fit %s" % ("the whole rule   " if cross else "link weight alone", np.round([fit(F2[i], U ** 2 * V[i], U * V[i])[0] for i in range(3)], 3), np.round([fit(F2[i], U ** 2 * V[i], U * V[i])[1] for i in range(3)], 4))); print("      (with it a part of the first-order shape U V: %.3f)" % fit(F2[2], U ** 2 * V[2], U * V[2])[2])
Om = 0.01; src = [-Om * X[1] * rho, Om * X[0] * rho, np.zeros_like(rho)]; F1 = [inv_lap(-2 * (-4 * gcoup) * s_) for s_ in src]
Kx = -X[1] / np.where(r > 0, r, 1) ** 3; ky_ = X[0] / np.where(r > 0, r, 1) ** 3; Jz = float((X[0] * src[1] - X[1] * src[0]).sum())
c1 = fit(F1[0], Kx)[0]; print("(b) turning lump: first order against (z x x)/r^3: fitted %.5f; from its angular momentum, -4 x J/2 = %.5f" % (c1, -2 * Jz))
for cross in (True, False):
    F2 = second(F1, cross); print("(b) turning lump, %s: F2 against U F1, x and y components: %s (exact +1; link weight alone by hand 15/8); scatter %s" % ("the whole rule   " if cross else "link weight alone", np.round([fit(F2[i], U * F1[i], F1[i])[0] for i in (0, 1)], 3), np.round([fit(F2[i], U * F1[i], F1[i])[1] for i in (0, 1)], 4))); print("      (with it a part of the first-order shape F1: %.3f)" % fit(F2[0], U * F1[0], F1[0])[2])
