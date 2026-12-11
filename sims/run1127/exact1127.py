"""Run 1127: the flow in a field with the exact weight, on the lattice (see lab_notes.md)."""
import math, json, numpy as np
N = 64; G = np.indices((N,) * 3).astype(float); KF = 2 * np.pi * np.fft.fftfreq(N); SHP = ((N, 1, 1), (1, N, 1), (1, 1, N))
Ds = [lambda f, sh=sh: np.real(np.fft.ifftn(1j * KF.reshape(sh) * np.fft.fftn(f))) for sh in SHP]
D = lambda f, a: (np.roll(f, -2, axis=a) - np.roll(f, 2, axis=a)) / 4
def avg8(f):
    for ax in range(3): f = 0.5 * (np.roll(f, 1, axis=ax) + np.roll(f, -1, axis=ax))
    return f
w = lambda U: (1 - U / 2) ** 3 / (1 + U / 2) ** 5
dw = lambda U: (-1.5 * (1 - U / 2) ** 2 * (1 + U / 2) - 2.5 * (1 - U / 2) ** 3) / (1 + U / 2) ** 6
lump = lambda c, w2: np.exp(-sum((G[i] - c[i]) ** 2 for i in range(3)) / w2)
def curl_terms(U, F):
    Fjk = [[D(F[k], j) - D(F[j], k) for k in range(3)] for j in range(3)]; wm = w(U) - 1
    divs = [sum(D(wm * Fjk[j][i], j) for j in range(3)) for i in range(3)]            # sum_j D_j[(w - 1)(D_jF_i - D_iF_j)]
    sq = sum(Fjk[j][k] ** 2 for j in range(3) for k in range(3)); return divs, sq
print("E1. in time"); g = 0.3; gF = -4 * g; OUT = {}
for name, write_U in (("with what the flow writes into the field", True), ("without it", False)):
    U0 = 0.3 * lump((30, 32, 32), 72.0); U1 = 0.3 * lump((30.6, 32.3, 31.8), 72.0); cs = ((36, 30, 33), (33, 36, 30), (29, 33, 36)); mv = ((0.4, -0.2, 0.3), (-0.3, 0.5, 0.2), (0.2, 0.3, -0.5))
    F0 = [0.05 * lump(c, 60.0) for c in cs]; F1 = [0.05 * lump(tuple(c[k] + m_[k] for k in range(3)), 60.0) for c, m_ in zip(cs, mv)]; rec = []
    for t in range(40):
        divs, sq = curl_terms(U1, F1); dEdU = -(1 / (32 * g)) * dw(U1) * sq          # dE/dF_i = (1/8g) divs_i, so 2 g_F (-dE/dF_i) = divs_i
        U2 = 2 * avg8(U1) - U0 + (2 * g * (-dEdU) if write_U else 0.0); F2 = [2 * avg8(F1[i]) - F0[i] + divs[i] for i in range(3)]
        pU = np.array([-float((U2 * d_(U1)).sum()) / (2 * g) for d_ in Ds]); pF = sum(np.array([-float((F2[i] * d_(F1[i])).sum()) / (2 * gF) for d_ in Ds]) for i in range(3))
        rec.append(np.concatenate([pU, pF])); U0, U1 = U1, U2; F0, F1 = F1, F2
    rec = np.array(rec); tot = rec[:, :3] + rec[:, 3:]; sc = np.abs(rec[0, :3]).max(); fm = lambda a: " ".join("%.1e" % v for v in a)
    print("   %s: changes over 40 steps as a fraction of U's momentum: U %s; the flow %s; the sum %s; largest field value %.3f" % (name, fm(np.abs(rec[:, :3] - rec[0, :3]).max(0) / sc), fm(np.abs(rec[:, 3:] - rec[0, 3:]).max(0) / sc), fm(np.abs(tot - tot[0]).max(0) / sc), max(np.abs(U1).max(), max(np.abs(f).max() for f in F1))), flush=True)
    OUT[name] = [(np.abs(tot - tot[0]).max(0) / sc).tolist()]
print("E2. at rest: the turning lump, solved in full")
cen = 32.0; X = [G[i] - cen for i in range(3)]; r = np.sqrt(sum(x * x for x in X)); kx, ky, kz = KF.reshape(N, 1, 1), KF.reshape(1, N, 1), KF.reshape(1, 1, N); c8 = np.cos(kx) * np.cos(ky) * np.cos(kz)
def inv_lap(src):
    den = 2 * (c8 - 1); ok = np.abs(den) > 1e-9; h = np.zeros((N,) * 3, complex); h[ok] = np.fft.fftn(src)[ok] / den[ok]; h[0, 0, 0] = 0; return np.real(np.fft.ifftn(h))
M = 1.0; rho = np.exp(-r ** 2 / (2 * 1.5 ** 2)); rho *= M / rho.sum(); gc = 2 * math.pi; U = inv_lap(-2 * gc * rho); shell = (r > 5) & (r < 13)
co = np.linalg.lstsq(np.stack([1 / r[shell], np.ones(shell.sum())], 1), U[shell], rcond=None)[0]; U = U - co[1]
Om = 0.01; src = [-Om * X[1] * rho, Om * X[0] * rho, np.zeros_like(rho)]; Fa = [inv_lap(-2 * (-4 * gc) * s_) for s_ in src]; F = [f.copy() for f in Fa]
for it in range(40):
    divs, _ = curl_terms(U, F); Fn = [Fa[i] + inv_lap(-divs[i]) for i in range(3)]; ch = max(np.abs(Fn[i] - F[i]).max() for i in range(3)); F = Fn
    if ch < 1e-13 * max(np.abs(f).max() for f in F): break
print("   iterations %d, last change %.1e of the largest offset; U between 5 and 13 cells from %.3f to %.3f" % (it + 1, ch / max(np.abs(f).max() for f in F), U[shell].min(), U[shell].max()))
k = 1 / (1 - U / 2) ** 2
def fit(y, x, x1):
    A2 = np.stack([x[shell], x1[shell], np.ones(shell.sum())], 1); c = np.linalg.lstsq(A2, y[shell], rcond=None)[0]; res = y[shell] - A2 @ c; return c[0], c[1], float(np.sqrt((res ** 2).mean()) / (y[shell] - y[shell].mean()).std())
for i, nm in ((0, "x"), (1, "y")):
    c0, c1, sc_ = fit(F[i] - Fa[i], (k - 1) * Fa[i], Fa[i]); print("   %s component: F - F_1 against [1/(1 - U/2)^2 - 1] F_1: %.4f (exact 1); with a part of F_1: %+.4f; scatter about the fit %.3f" % (nm, c0, c1, sc_)); OUT["E2_" + nm] = [c0, c1, sc_]
c0, c1, sc_ = fit(F[0] - Fa[0], U * Fa[0], Fa[0]); print("   (against U F_1 alone, the second order: %.4f; scatter %.3f)" % (c0, sc_))
json.dump(OUT, open("res.json", "w"), indent=1)
