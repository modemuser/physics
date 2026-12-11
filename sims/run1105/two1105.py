"""Run 1105: long waves turned into each other by the table two lumps lay down (see lab_notes.md)."""
import os, json, math
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
exec(open(os.path.join(HERE, "..", "run1104", "six1104.py")).read().split('print("G1.')[0].replace("os.path.abspath(__file__)", "os.path.abspath(%r)" % os.path.join(HERE, "..", "run1104", "six1104.py")))
g = 0.3; gph, gln = 4 * g, 8 * g; Z = np.zeros((N,) * 3); OUT = {}
r2 = lambda c: (J.GX - c[0]) ** 2 + (J.GY - c[1]) ** 2 + (J.GZ - c[2]) ** 2
kx = KF.reshape(SHP[0]); ky = KF.reshape(SHP[1]); kz = KF.reshape(SHP[2]); c8 = np.cos(kx) * np.cos(ky) * np.cos(kz); k2 = kx ** 2 + ky ** 2 + kz ** 2
def lat_solve(src, gh):
    den = c8 - 1; ok = np.abs(den) > 1e-9; h = np.zeros_like(np.fft.fftn(src)); h[ok] = (-gh * np.fft.fftn(src))[ok] / den[ok]; h[0, 0, 0] = 0; return np.real(np.fft.ifftn(h))
def tables(U):
    """(tilts, lengths) laid down on the lattice; and the continuum 4 chi as a full 3x3 table of fields"""
    sp, sl = written(U, g); dU = [D(U) for D in D3]; k2s = k2.copy(); k2s[0, 0, 0] = 1; C = [[None] * 3 for _ in range(3)]
    for a in range(3):
        for b in range(a, 3):
            s = np.fft.fftn(dU[a] * dU[b]); h = -4 * s / k2s; h[0, 0, 0] = 0; C[a][b] = C[b][a] = np.real(np.fft.ifftn(h))
    return [lat_solve(sp[k], gph) for k in range(3)], [lat_solve(sl[a], gln) for a in range(3)], C
UA = 0.3 * np.exp(-r2((26, 30, 32)) / 98.0); UB = 0.2 * np.exp(-r2((38, 35, 30)) / 72.0)
TAB = {"both": tables(UA + UB), "A": tables(UA), "B": tables(UB)}
pairp = ([TAB["both"][0][k] - TAB["A"][0][k] - TAB["B"][0][k] for k in range(3)], [TAB["both"][1][k] - TAB["A"][1][k] - TAB["B"][1][k] for k in range(3)], [[TAB["both"][2][a][b] - TAB["A"][2][a][b] - TAB["B"][2][a][b] for b in range(3)] for a in range(3)])
ZL = [Z, Z, Z]; wave = lambda n: np.exp(2j * math.pi * (n[0] * J.GX + n[1] * J.GY + n[2] * J.GZ) / N)
def m_lat(n, n2, tab): V = wave(n); return complex(((mean_w(V, tab[0], tab[1]) - mean_w(V, ZL, ZL)) * np.conj(wave(n2))).mean())
def m_form(n, n2, tab):
    k = 2 * math.pi * np.array(n) / N; kp = 2 * math.pi * np.array(n2) / N; ph = np.conj(wave(np.array(n2) - np.array(n)))
    return -0.5 * sum(kp[a] * k[b] * complex((tab[2][a][b] * ph).mean()) for a in range(3) for b in range(3))
rng = np.random.default_rng(12); prs = []
while len(prs) < 60:
    n = rng.integers(-4, 5, 3); n2 = rng.integers(-4, 5, 3)
    if n.any() and n2.any() and (n != n2).any(): prs.append((n, n2))
for name, tab in (("M1. both lumps", TAB["both"]), ("M2. the pair's own part", pairp)):
    ml = np.array([m_lat(n, n2, tab) for n, n2 in prs]); mf = np.array([m_form(n, n2, tab) for n, n2 in prs]); big = np.abs(mf).max()
    print("%s: largest m %.3e; lattice against the formula: largest difference %.2e (%.1f%% of the largest m); median difference %.1f%%" % (name, big, np.abs(ml - mf).max(), 100 * np.abs(ml - mf).max() / big, 100 * np.median(np.abs(ml - mf)) / big), flush=True)
    OUT[name] = [float(big), float(np.abs(ml - mf).max())]
print("M3. in time")
n0 = np.array([3, 0, 0]); k0 = 2 * math.pi * 3 / N; om = math.acos(math.cos(k0)); tab = TAB["both"]; T = 40      # free: cos(om) = cos kx cos ky cos kz
V0 = wave(n0); V1 = wave(n0) * np.exp(-1j * om); tgt = [np.array([0, 3, 0]), np.array([-3, 0, 0]), np.array([0, 0, 3])]; got = {i: [0j, 0j] for i in range(3)}
for t in range(1, T):
    V2 = 2 * mean_w(V1, tab[0], tab[1]) - V0; V0, V1 = V1, V2
    for i, n2 in enumerate(tgt): got[i].append(complex((V1 * np.conj(wave(n2))).mean()))
for i, n2 in enumerate(tgt):
    m = m_form(n0, n2, tab); a = [0j, 0j]
    for t in range(1, T): a.append(2 * math.cos(om) * a[-1] - a[-2] + 2 * m * np.exp(-1j * om * t))
    a = np.array(a); gl = np.array(got[i]); print("   (3,0,0) into %s: m = %.3e; largest turned part %.3e; lattice against the one-mode sum: largest difference %.2e (%.1f%%)" % (tuple(n2), abs(m), np.abs(a).max(), np.abs(gl - a).max(), 100 * np.abs(gl - a).max() / np.abs(a).max()))
    OUT["M3_%s" % (tuple(int(x) for x in n2),)] = [float(abs(m)), float(np.abs(a).max()), float(np.abs(gl - a).max())]
json.dump(OUT, open(os.path.join(HERE, "res.json"), "w"), indent=1)
