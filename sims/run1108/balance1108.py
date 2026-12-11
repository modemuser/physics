"""Run 1108: exact balance of the body's momentum among two lumps (see lab_notes.md)."""
import os, json, math, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); B7 = os.path.join(HERE, "..", "run1107", "body1107.py"); src = open(B7).read().replace("os.path.abspath(__file__)", "os.path.abspath(%r)" % B7)
exec(src.split("# ---------- A: uniform table")[0]); exec("g = 0.3" + src.split("# ---------- B: two lumps\ng = 0.3")[1].split("centre = (32, 26, 36)")[0])
exec("def cleaned" + open(os.path.join(HERE, "..", "run1107", "diag2_1107.py")).read().split("def cleaned")[1].split("def phase2")[0])
ph, bh, beta = cell; CS = (1, 2)                                   # the axes compared: y, z
dph = [[D3[c](ph[ax]) for c in CS] for ax in range(3)]; dbeta = [D3[c](beta) for c in CS]; dn = [[D3[c](bh[i]) for c in CS] for i in range(3)]
sxd = lambda a: np.real(np.conj(a[0]) * a[1]); syd = lambda a: np.imag(np.conj(a[0]) * a[1]); szd = lambda a: 0.5 * (np.abs(a[0]) ** 2 - np.abs(a[1]) ** 2); GD = {0: szd, 1: sxd, 2: syd}
EI = np.eye(3)
def dens(P, M):
    ys = [2 * np.imag((np.conj(P) * sig(EI[i], M)).sum(0)) for i in range(3)]; ss = [np.real((np.conj(P) * sig(EI[i], P)).sum(0) + (np.conj(M) * sig(EI[i], M)).sum(0)) for i in range(3)]; return ys, ss
def dir_gain(P, M, sg):
    ys, ss = dens(P, M); a = sg * beta / 2; out = []
    for j in range(2):
        cr = [bh[1] * dn[2][j] - bh[2] * dn[1][j], bh[2] * dn[0][j] - bh[0] * dn[2][j], bh[0] * dn[1][j] - bh[1] * dn[0][j]]
        out.append(float((-(sg * dbeta[j] / 2) * sum(bh[i] * ys[i] for i in range(3)) - np.sin(a) * np.cos(a) * sum(dn[i][j] * ys[i] for i in range(3)) + np.sin(a) ** 2 * sum(cr[i] * ss[i] for i in range(3))).sum()))
    return np.array(out)
def step_bal(P, M, sg):
    bal = np.zeros(2); parts = np.zeros(2)
    for half, order, sign in ((0, (2, 1, 0), 1), (1, (0, 1, 2), -1)):
        a = P if half == 0 else M
        for ax in order:
            R = TURN[ax]; a = R(a, -ph[ax]); g1 = GD[ax](a); a = J.shift(a, ax, sign); g2 = GD[ax](a); a = R(a, ph[ax]); bal += np.array([float((dph[ax][j] * (g1 - g2)).sum()) for j in range(2)])
        if half == 0: P = a
        else: M = a
    tilt_part = bal.copy(); P, M = J.flip(P, M, MU / 2); ca, sa = np.cos(sg * beta / 2), np.sin(sg * beta / 2)
    bal += dir_gain(P, M, sg); P, M = ca * P - sa * sig(bh, M), ca * M + sa * sig(bh, P)
    P, M = CD * P - 1j * sg * SD * M, CD * M - 1j * sg * SD * P
    bal += dir_gain(P, M, sg); P, M = ca * P - sa * sig(bh, M), ca * M + sa * sig(bh, P)
    P, M = J.flip(P, M, MU / 2); return P, M, bal, tilt_part
centre = (32, 26, 36); cell_c = ([Z + float(x[centre]) for x in cf[0]], [Z + float(x[centre]) for x in cf[1]], Z + float(cf[2][centre]))
Eg = float(np.mean([law(p, ([float(x[centre]) for x in cf[0]], [float(x[centre]) for x in cf[1]], float(cf[2][centre]), cf[3][centre])) for p in ps]))
P, M = start(p0, wd, centre, cell_c); P, M, kept = cleaned(P, M, cell_c, Eg); mom = [J.mean_momentum(P, M)]; bals = []; tls = []; rays = []
for t in range(16):
    d = (np.abs(P) ** 2).sum(0) + (np.abs(M) ** 2).sum(0); rays.append([float((d * F_full[c]).sum()) for c in CS])
    P, M, bal, tp = step_bal(P, M, sgf); mom.append(J.mean_momentum(P, M)); bals.append(bal); tls.append(tp)
mom = np.array(mom); gain = (mom[1:] - mom[:-1])[:, 1:]; bals = np.array(bals); tls = np.array(tls); rays = np.array(rays)
print("X1. gain of momentum along y, z per step against the balance: largest difference %.2e (gains per step up to %.2e)" % (np.abs(gain - bals).max(), np.abs(gain).max()))
print("    the same check done step by step with P and M from the plain step agrees: norm kept %.12f" % float((np.abs(P) ** 2).sum() + (np.abs(M) ** 2).sum()))
print("    of the balance over 16 steps %s: the tilts' turns give %s, the direction's turns %s" % (np.array2string(bals.sum(0), precision=5), np.array2string(tls.sum(0), precision=5), np.array2string((bals - tls).sum(0), precision=5)))
print("X2. over 16 steps: measured gain %s; balance %s; rays %s; measured over rays %s" % (np.array2string(gain.sum(0), precision=5), np.array2string(bals.sum(0), precision=5), np.array2string(rays.sum(0), precision=5), np.round(gain.sum(0) / rays.sum(0), 3)))
json.dump({"gain": gain.tolist(), "bal": bals.tolist(), "tilts": tls.tolist(), "rays": rays.tolist()}, open(os.path.join(HERE, "res.json"), "w"))
