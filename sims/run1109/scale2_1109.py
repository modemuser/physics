"""Run 1109, second look: rays from the packet's actual momenta (see lab_notes.md)."""
import os, json, math, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); B7 = os.path.join(HERE, "..", "run1107", "body1107.py"); src = open(B7).read().replace("os.path.abspath(__file__)", "os.path.abspath(%r)" % B7)
exec(src.split("# ---------- A: uniform table")[0])
exec("def cleaned" + open(os.path.join(HERE, "..", "run1107", "diag2_1107.py")).read().split("def cleaned")[1].split("def phase2")[0])
g = 0.3; gph, gln = 4 * g, 8 * g; wd = 4.0
rs = np.random.default_rng(1); ps = np.array(p0) + rs.standard_normal((400, 3)) / (2 * wd); ps = np.concatenate([ps, 2 * np.array(p0) - ps])
r2 = lambda c: (J.GX - c[0]) ** 2 + (J.GY - c[1]) ** 2 + (J.GZ - c[2]) ** 2
kx = KF.reshape(SHP[0]); ky = KF.reshape(SHP[1]); kz = KF.reshape(SHP[2]); c8 = np.cos(kx) * np.cos(ky) * np.cos(kz)
def lat_solve(src_, gh):
    den = c8 - 1; ok = np.abs(den) > 1e-9; h = np.zeros_like(np.fft.fftn(src_)); h[ok] = (-gh * np.fft.fftn(src_))[ok] / den[ok]; h[0, 0, 0] = 0; return np.real(np.fft.ifftn(h))
def per(d): return (d + N / 2) % N - N / 2
def lump(c, w2): return np.exp(-(per(J.GX - c[0]) ** 2 + per(J.GY - c[1]) ** 2 + per(J.GZ - c[2]) ** 2) / w2)
OUT = {}
for wA, wB in ((98.0, 72.0), (220.0, 170.0), (450.0, 350.0)):
    Us = 0.42 * lump((24, 30, 32), wA) + 0.30 * lump((40, 35, 30), wB); sp, sl = written(Us, g); hp = [lat_solve(sp[k], gph) for k in range(3)]; hl = [lat_solve(sl[a], gln) for a in range(3)]
    T = [[None] * 3 for _ in range(3)]
    for a in range(3): T[a][a] = -hl[a]
    for k, (a, b) in enumerate(PAIRS): T[a][b] = T[b][a] = -hp[k]
    Tm = np.stack([np.stack(T[a], -1) for a in range(3)], -2); c0 = -np.linalg.eigvalsh(Tm)[..., 0].min() + 0.03
    for a in range(3): T[a][a] = T[a][a] + c0
    cf = recipe(T); cell = (cf[0], cf[1], cf[2]); Em = sum(law(p, cf) for p in ps[::40]) / len(ps[::40]); F = [-D(Em) for D in D3]
    print("lumps of width^2 %.0f, %.0f: table's entries up to %.3f; largest force per step %.2e" % (wA, wB, max(max(np.abs(x).max() for x in hp), max(np.abs(x).max() for x in hl)), max(np.abs(f).max() for f in F)), flush=True)
    for centre in ((32, 26, 36), (30, 38, 26)):
        cell_c = ([Z + float(x[centre]) for x in cf[0]], [Z + float(x[centre]) for x in cf[1]], Z + float(cf[2][centre]))
        Eg = float(np.mean([law(p, ([float(x[centre]) for x in cf[0]], [float(x[centre]) for x in cf[1]], float(cf[2][centre]), cf[3][centre])) for p in ps]))
        P, M = start(p0, wd, centre, cell_c); P, M, kept = cleaned(P, M, cell_c, Eg); rec = [J.mean_momentum(P, M)]; pred = [np.zeros(3)]
        wk = sum(np.abs(np.fft.fftn(f_)) ** 2 for f_ in (P[0], P[1], M[0], M[1])); wk = (wk / wk.sum()).ravel(); idx = np.random.default_rng(3).choice(wk.size, 48, p=wk); ii = np.unravel_index(idx, (N,) * 3)
        pa = np.stack([KF[ii[0]], KF[ii[1]], KF[ii[2]]], -1); pa[:, 0] = np.where(np.abs(pa[:, 0]) > math.pi / 2, pa[:, 0] - np.sign(pa[:, 0]) * math.pi, pa[:, 0])
        Em2 = sum(law(p, cf) for p in pa) / len(pa); F = [-D(Em2) for D in D3]; print("      packet's momenta: mean %s, spread %s (made with mean %s, spread %.3f)" % (np.round(pa.mean(0), 3), np.round(pa.std(0), 3), p0, 1 / (2 * wd)))
        for t in range(24):
            dens = (np.abs(P) ** 2).sum(0) + (np.abs(M) ** 2).sum(0); pred.append(pred[-1] + np.array([float((dens * f).sum()) for f in F])); P, M = step(P, M, cell, sgf); rec.append(J.mean_momentum(P, M))
        gain = (np.array(rec) - rec[0])[24, 1:]; ray = np.array(pred)[24, 1:]
        print("   place %s: gained along y, z %s; rays %s; measured over rays %s" % (centre, np.array2string(gain, precision=5), np.array2string(ray, precision=5), np.round(gain / ray, 3)), flush=True)
        OUT["%s_%s" % (wA, centre)] = [gain.tolist(), ray.tolist()]
json.dump(OUT, open(os.path.join(HERE, "res2.json"), "w"), indent=1)
