"""Run 1104: the field reading six entries through fourteen links and writing its stress (see lab_notes.md)."""
import os, sys, json, types, math, itertools
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); NN = 64
srcJ = open(os.path.join(HERE, "..", "run1014", "joined1014.py")).read().replace("N = 128", "N = %d" % NN)
J = types.ModuleType("joined1014"); J.__dict__["__file__"] = os.path.join(HERE, "..", "run1014", "joined1014.py"); J.__dict__["__name__"] = "joined1014"
exec(compile(srcJ, "joined1014.py", "exec"), J.__dict__); N = NN; OUT = {}
KF = J.KF; SHP = ((N, 1, 1), (1, N, 1), (1, 1, N)); D3 = [lambda f, sh=sh: np.real(np.fft.ifftn(1j * KF.reshape(sh) * np.fft.fftn(f))) for sh in SHP]
CORN = [np.array(e) for e in itertools.product((-1, 1), repeat=3)]; PAIRS = ((0, 1), (1, 2), (2, 0)); E3 = np.eye(3, dtype=int)
AXL = [(a, s * 2 * E3[a]) for a in range(3) for s in (1, -1)]
sh = lambda f, e: np.roll(f, shift=(-int(e[0]), -int(e[1]), -int(e[2])), axis=(0, 1, 2))
def mean_w(U, ph, ln):
    out = U.copy()
    for e in CORN:
        w = np.ones_like(U)
        for k, (a, b) in enumerate(PAIRS): w = w + 0.5 * (ph[k] + sh(ph[k], e)) * e[a] * e[b]
        out += w * (sh(U, e) - U) / 8
    for a, e in AXL: out += 0.5 * (ln[a] + sh(ln[a], e)) * (sh(U, e) - U) / 8
    return out
def written(U, g):
    sp = [-sum(e[a] * e[b] * (sh(U, e) - U) ** 2 for e in CORN) / (32 * g) for (a, b) in PAIRS]
    sl = [-sum((sh(U, e) - U) ** 2 for (a2, e) in AXL if a2 == a) / (32 * g) for a in range(3)]
    return sp, sl
print("G1. the law with uniform entries")
for ph, ln in (((0.05, 0.0, 0.0), (0.0, 0.0, 0.0)), ((0.0, 0.0, 0.0), (0.06, -0.04, 0.02)), ((0.08, -0.05, 0.06), (0.05, -0.08, 0.03))):
    K = np.diag(1 + np.array(ln))
    for k, (a, b) in enumerate(PAIRS): K[a, b] = K[b, a] = ph[k]
    worst = 0.0
    for kk in (np.array([0.02, 0.01, -0.015]), np.array([0.01, 0.02, 0.02]), np.array([0.03, 0.0, 0.0])):
        c = 1 + sum((1 + sum(ph[k] * e[a] * e[b] for k, (a, b) in enumerate(PAIRS))) * (math.cos(kk @ e) - 1) for e in CORN) / 8 + sum(ln[a] * (math.cos(kk @ e) - 1) for a, e in AXL) / 8
        worst = max(worst, abs(math.acos(c) ** 2 / (kk @ K @ kk) - 1))
    print("   tilts %s lengths %s: omega^2 over k.K.k differs from one by at most %.1e" % (ph, ln, worst)); OUT["G1_%s_%s" % (ph, ln)] = worst
g = 0.3; gph, gln = 4 * g, 8 * g; Z = np.zeros((N,) * 3)
r2 = lambda c: (J.GX - c[0]) ** 2 + (J.GY - c[1]) ** 2 + (J.GZ - c[2]) ** 2
U0 = 0.3 * np.exp(-r2((30, 32, 32)) / 72.0); U1 = 0.3 * np.exp(-r2((30.6, 32.3, 31.8)) / 72.0)
po, pc = [Z.copy() for _ in range(3)], [Z.copy() for _ in range(3)]; lo, lc = [Z.copy() for _ in range(3)], [Z.copy() for _ in range(3)]; rec = []
for t in range(40):
    U2 = 2 * mean_w(U1, pc, lc) - U0; sp, sl = written(U1, g)
    pn = [2 * J.avg8(pc[k]) - po[k] + 2 * gph * sp[k] for k in range(3)]; lnw = [2 * J.avg8(lc[k]) - lo[k] + 2 * gln * sl[k] for k in range(3)]
    pU = np.array([-float((U2 * D(U1)).sum()) / (2 * g) for D in D3])
    pT = sum(np.array([-float((pn[k] * D(pc[k])).sum()) / (2 * gph) for D in D3]) for k in range(3)) + sum(np.array([-float((lnw[k] * D(lc[k])).sum()) / (2 * gln) for D in D3]) for k in range(3))
    rec.append(np.concatenate([pU, pT])); U0, U1 = U1, U2; po, pc = pc, pn; lo, lc = lc, lnw
rec = np.array(rec); tot = rec[:, :3] + rec[:, 3:]
print("G2. field's momentum %s at the start; alone it changes by at most %s; field plus the six entries by at most %s; largest tilt %.1e, largest length %.1e" % (np.array2string(rec[0, :3], precision=4), np.array2string(np.abs(rec[:, :3] - rec[0, :3]).max(axis=0), precision=2), np.array2string(np.abs(tot - tot[0]).max(axis=0), precision=2), max(np.abs(c).max() for c in pc), max(np.abs(c).max() for c in lc)), flush=True)
OUT["G2"] = [np.abs(rec[:, :3] - rec[0, :3]).max(axis=0).tolist(), np.abs(tot - tot[0]).max(axis=0).tolist()]
Us = 0.3 * np.exp(-r2((26, 30, 32)) / 98.0) + 0.2 * np.exp(-r2((38, 35, 30)) / 72.0); sp, sl = written(Us, g); dU = [D(Us) for D in D3]; w3 = []
for k, (a, b) in enumerate(PAIRS):
    want = -dU[a] * dU[b] / (2 * g); big = np.abs(want) > 0.2 * np.abs(want).max(); w3.append(float(np.abs(sp[k][big] / want[big] - 1).max()))
for a in range(3):
    want = -dU[a] ** 2 / (4 * g); big = np.abs(want) > 0.2 * np.abs(want).max(); w3.append(float(np.abs(sl[a][big] / want[big] - 1).max()))
print("G3. field at rest: what is written over the stress, less one, at most: tilts %s, lengths %s" % (np.round(w3[:3], 3), np.round(w3[3:], 3))); OUT["G3"] = w3
# the static table: lattice's own inverse of 2 (avg8 - 1) h = -2 g_h sigma, against 4 chi in the continuum
kx = KF.reshape(SHP[0]); ky = KF.reshape(SHP[1]); kz = KF.reshape(SHP[2]); c8 = np.cos(kx) * np.cos(ky) * np.cos(kz); k2 = kx ** 2 + ky ** 2 + kz ** 2
def lat_solve(src, gh):
    den = c8 - 1; ok = np.abs(den) > 1e-9; h = np.zeros_like(np.fft.fftn(src)); h[ok] = (-gh * np.fft.fftn(src))[ok] / den[ok]; h[0, 0, 0] = 0; return np.real(np.fft.ifftn(h))
def chi4(a, b):
    s = np.fft.fftn(dU[a] * dU[b]); k2s = k2.copy(); k2s[0, 0, 0] = 1; h = -4 * s / k2s; h[0, 0, 0] = 0; return np.real(np.fft.ifftn(h))
tabs = [(lat_solve(sp[k], gph), chi4(a, b)) for k, (a, b) in enumerate(PAIRS)] + [(lat_solve(sl[a], gln), chi4(a, a)) for a in range(3)]
scale = max(np.abs(t[1]).max() for t in tabs); w4 = [float(np.abs(t[0] - t[1]).max() / scale) for t in tabs]
print("G4. static table laid down against 4 chi: largest difference over the largest entry: tilts %s, lengths %s (largest entry %.2e)" % (np.round(w4[:3], 3), np.round(w4[3:], 3), scale)); OUT["G4"] = w4
json.dump(OUT, open(os.path.join(HERE, "res.json"), "w"), indent=1)
