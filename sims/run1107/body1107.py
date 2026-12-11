"""Run 1107: a body with mass reading the table of two lumps on the lattice (see lab_notes.md)."""
import os, sys, json, types, math, itertools
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); R1104 = os.path.join(HERE, "..", "run1104", "six1104.py")
exec(open(R1104).read().split('print("G1.')[0].replace("os.path.abspath(__file__)", "os.path.abspath(%r)" % R1104))
sys.modules["joined1014"] = J; sys.path.insert(0, os.path.join(HERE, "..", "run1023")); sys.argv = [sys.argv[0]]
import adopted1023 as A
bg, m = 0.02, 0.3; MU = m * (1 + bg / 2) ** 2; CD = A.cl(bg); SD = math.sqrt(1 - CD * CD); OUT = {}; Z = np.zeros((N,) * 3)
# ---------- the body's step
def rx(a, ang): c, s = np.cos(ang / 2), np.sin(ang / 2); return np.stack([c * a[0] - 1j * s * a[1], c * a[1] - 1j * s * a[0]])
def ry(a, ang): c, s = np.cos(ang / 2), np.sin(ang / 2); return np.stack([c * a[0] - s * a[1], s * a[0] + c * a[1]])
def rz(a, ang): return np.stack([np.exp(-0.5j * ang) * a[0], np.exp(0.5j * ang) * a[1]])
TURN = {0: rz, 1: rx, 2: ry}
def tilted(a, axis, sign, phi): R = TURN[axis]; return R(J.shift(R(a, -phi), axis, sign), phi)
def sig(bh, a): return np.stack([bh[2] * a[0] + (bh[0] - 1j * bh[1]) * a[1], (bh[0] + 1j * bh[1]) * a[0] - bh[2] * a[1]])
def step(P, M, cell, sg):
    ph, bh, beta = cell
    for ax in (2, 1, 0): P = tilted(P, ax, 1, ph[ax])
    for ax in (0, 1, 2): M = tilted(M, ax, -1, ph[ax])
    P, M = J.flip(P, M, MU / 2); ca, sa = np.cos(sg * beta / 2), np.sin(sg * beta / 2)
    P, M = ca * P - sa * sig(bh, M), ca * M + sa * sig(bh, P)
    P, M = CD * P - 1j * sg * SD * M, CD * M - 1j * sg * SD * P
    P, M = ca * P - sa * sig(bh, M), ca * M + sa * sig(bh, P)
    return J.flip(P, M, MU / 2)
# ---------- the recipe, for arrays of tables
def recipe(T):
    """T[a][b]: arrays (or numbers). Returns tilts (3), unit direction (3), size beta, and the frame rows"""
    v = [np.sqrt(T[a][a]) for a in range(3)]; gt = [-T[0][1] + v[0] * v[1], -T[1][2] + v[1] * v[2], -T[2][0] + v[2] * v[0]]; a = [np.arcsin(x) for x in gt]
    for _ in range(40): a = [np.arcsin(gt[0] / np.cos(a[1])), np.arcsin(gt[1] / np.cos(a[2])), np.arcsin(gt[2] / np.cos(a[0]))]
    c, s = [np.cos(x) for x in a], [np.sin(x) for x in a]; zero = 0 * c[0]
    Nf = np.stack([np.stack([c[0], s[0], zero], -1), np.stack([zero, c[1], s[1]], -1), np.stack([s[2], zero, c[2]], -1)], -2)
    bs = np.linalg.solve(Nf, np.stack(v, -1)[..., None])[..., 0]; sn = np.linalg.norm(bs, axis=-1)
    return a, [bs[..., i] / sn for i in range(3)], np.arcsin(sn), Nf
# ---------- the law's energy for arrays of cells
def law(p, cell_full):
    a, bh, beta, Nf = cell_full; r = 1.0; q = [0.0, 0.0, 0.0]
    for ax in range(3):
        c0, sv = math.cos(p[ax]), [math.sin(p[ax]) * Nf[..., ax, i] for i in range(3)]
        r, q = r * c0 - sum(q[i] * sv[i] for i in range(3)), [r * sv[i] + c0 * q[i] + (q[(i + 1) % 3] * sv[(i + 2) % 3] - q[(i + 2) % 3] * sv[(i + 1) % 3]) for i in range(3)]
    qb = sum(q[i] * bh[i] for i in range(3)); return np.arcsin(CD * np.sqrt(np.sin(MU) ** 2 * r * r + sum(x * x for x in q) - np.sin(beta) ** 2 * qb * qb))
def bare_law(p): r = math.cos(p[0]) * math.cos(p[1]) * math.cos(p[2]) - math.sin(p[0]) * math.sin(p[1]) * math.sin(p[2]); return math.asin(CD * math.sqrt(1 - (math.cos(MU) * r) ** 2))
even = (J.GX % 2 == 0); sgf = np.where(even, -1.0, 1.0)
def start(p0, width, centre, cell):
    u, _ = A.spinor(p0, m, bg); P, M, kept = A.project(*A.packet(p0, centre, width, u), m, bg)
    P1, M1 = step(P, M, cell, +1); ph1 = -np.angle(np.vdot(P, P1) + np.vdot(M, M1)); P1, M1 = P1 * np.exp(1j * ph1), M1 * np.exp(1j * ph1)
    P = np.where(even, P, P1); M = np.where(even, M, M1); nrm = math.sqrt(float((np.abs(P) ** 2).sum() + (np.abs(M) ** 2).sum())); return P / nrm, M / nrm
p0 = (0.2, 0.3, 0.25); wd = 5.0; rs = np.random.default_rng(1); ps = np.array(p0) + rs.standard_normal((400, 3)) / (2 * wd); ps = np.concatenate([ps, 2 * np.array(p0) - ps])
def phase_per_step(cell, steps=20):
    P, M = start(p0, wd, (N // 2,) * 3, cell); out = []
    for t in range(steps):
        P2, M2 = step(*step(P, M, cell, sgf), cell, sgf); out.append(-np.angle(np.vdot(P, P2) + np.vdot(M, M2)) / 2); P, M = step(P, M, cell, sgf)
    return float(np.mean(out[4:]))
# ---------- A: uniform table
rT = np.random.default_rng(5); Tu = sum(np.outer(t, t) for t in rT.normal(size=(3, 3)) * 0.12) + 0.02 * np.eye(3); cu = recipe([[Tu[a][b] for b in range(3)] for a in range(3)])
cell_u = ([Z + cu[0][i] for i in range(3)], [Z + cu[1][i] for i in range(3)], Z + cu[2]); cell_0 = ([Z, Z, Z], [Z + 1.0, Z, Z], Z)
E_u = phase_per_step(cell_u); E_0 = phase_per_step(cell_0); L_u = float(np.mean([law(p, cu) for p in ps])); L_0 = float(np.mean([bare_law(p) for p in ps]))
print("A. uniform table (entries up to %.3f; tilts %s, direction's size %.3f)" % (np.abs(Tu).max(), np.round(cu[0], 3), cu[2]))
print("   phase per step: with the table %.6f against the law %.6f; without %.6f against %.6f; what the table adds: %.6f against %.6f (%.1f%% apart)" % (E_u, L_u, E_0, L_0, E_u - E_0, L_u - L_0, 100 * abs((E_u - E_0) / (L_u - L_0) - 1)), flush=True)
OUT["A"] = [E_u, L_u, E_0, L_0]
# ---------- B: two lumps
g = 0.3; gph, gln = 4 * g, 8 * g
r2 = lambda c: (J.GX - c[0]) ** 2 + (J.GY - c[1]) ** 2 + (J.GZ - c[2]) ** 2
kx = KF.reshape(SHP[0]); ky = KF.reshape(SHP[1]); kz = KF.reshape(SHP[2]); c8 = np.cos(kx) * np.cos(ky) * np.cos(kz)
def lat_solve(src, gh):
    den = c8 - 1; ok = np.abs(den) > 1e-9; h = np.zeros_like(np.fft.fftn(src)); h[ok] = (-gh * np.fft.fftn(src))[ok] / den[ok]; h[0, 0, 0] = 0; return np.real(np.fft.ifftn(h))
Us = 0.42 * np.exp(-r2((24, 30, 32)) / 98.0) + 0.30 * np.exp(-r2((40, 35, 30)) / 72.0); sp, sl = written(Us, g); hp = [lat_solve(sp[k], gph) for k in range(3)]; hl = [lat_solve(sl[a], gln) for a in range(3)]
def table(with_lengths=True):
    T = [[None] * 3 for _ in range(3)]
    for a in range(3): T[a][a] = -hl[a] if with_lengths else Z.copy()
    for k, (a, b) in enumerate(PAIRS): T[a][b] = T[b][a] = -hp[k]
    Tm = np.stack([np.stack(T[a], -1) for a in range(3)], -2); c0 = -np.linalg.eigvalsh(Tm)[..., 0].min() + 0.03
    for a in range(3): T[a][a] = T[a][a] + c0
    return T, c0
T, c0 = table(); cf = recipe(T); cell = (cf[0], cf[1], cf[2])
print("B. two lumps: entries of the table up to %.3f (tilts) and %.3f (lengths); constant added %.3f; tilts used up to %.3f, direction's size %.3f to %.3f" % (max(np.abs(x).max() for x in hp), max(np.abs(x).max() for x in hl), c0, max(np.abs(x).max() for x in cf[0]), cf[2].min(), cf[2].max()), flush=True)
def force_field(cfull):
    Em = sum(law(p, cfull) for p in ps[::40]) / len(ps[::40]); return [-D(Em) for D in D3]
F_full = force_field(cf); F_tilt = force_field(recipe(table(False)[0]))
centre = (32, 26, 36); cell_c = tuple([[Z + float(x[centre]) for x in grp] for grp in (cf[0], cf[1])]) + (Z + float(cf[2][centre]),)
P, M = start(p0, wd, centre, cell_c); rec = [J.mean_momentum(P, M)]; pred = [np.zeros(3)]; predt = [np.zeros(3)]
for t in range(24):
    dens = (np.abs(P) ** 2).sum(0) + (np.abs(M) ** 2).sum(0); pred.append(pred[-1] + np.array([float((dens * F).sum()) for F in F_full])); predt.append(predt[-1] + np.array([float((dens * F).sum()) for F in F_tilt]))
    P, M = step(P, M, cell, sgf); rec.append(J.mean_momentum(P, M))
rec = np.array(rec) - rec[0]; pred = np.array(pred); predt = np.array(predt)
for t in (8, 16, 24): print("   after %2d steps: momentum gained (x, y, z) %s; rays with the whole table %s; rays with tilts only %s" % (t, np.array2string(rec[t], precision=5), np.array2string(pred[t], precision=5), np.array2string(predt[t], precision=5)))
print("   along y and z after 24 steps: measured over rays (whole table) %s; rays tilts-only over rays whole %s" % (np.round(rec[24, 1:] / pred[24, 1:], 3), np.round(predt[24, 1:] / pred[24, 1:], 3)))
OUT["B"] = [rec.tolist(), pred.tolist(), predt.tolist()]
json.dump(OUT, open(os.path.join(HERE, "res.json"), "w"), indent=1)
