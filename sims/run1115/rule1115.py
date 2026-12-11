"""Run 1115: the flow's offsets with their own rule in time (see lab_notes.md)."""
import os, json, math, numpy as np
B7 = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "run1107", "body1107.py"); src = open(B7).read().replace("os.path.abspath(__file__)", "os.path.abspath(%r)" % B7)
exec(src.split("# ---------- A: uniform table")[0]); HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}; R2 = math.sqrt(0.5)
def tshift(psi, axis, sign, th):
    """one part of the move with a phase on each link; also the net weight hopping forward across each link"""
    if axis == 2: a, b = psi[0], psi[1]
    elif axis == 0: a, b = (psi[0] + psi[1]) * R2, (psi[0] - psi[1]) * R2
    else: a, b = (psi[0] - 1j * psi[1]) * R2, (psi[0] + 1j * psi[1]) * R2
    fw = lambda f: np.roll(np.exp(1j * th) * f, 1, axis=axis); bw = lambda f: np.exp(-1j * th) * np.roll(f, -1, axis=axis)
    if sign == 1: flux = np.abs(a) ** 2 - np.abs(np.roll(b, -1, axis=axis)) ** 2; a, b = fw(a), bw(b)
    else: flux = np.abs(b) ** 2 - np.abs(np.roll(a, -1, axis=axis)) ** 2; a, b = bw(a), fw(b)
    out = np.empty_like(psi)
    if axis == 2: out[0], out[1] = a, b
    elif axis == 0: out[0], out[1] = (a + b) * R2, (a - b) * R2
    else: out[0], out[1] = (a + b) * R2, 1j * (a - b) * R2
    return out, flux
def stepF(P, M, th, sg):
    fl = [0.0, 0.0, 0.0]
    for ax in (2, 1, 0): P, f = tshift(P, ax, 1, th[ax]); fl[ax] = fl[ax] + f
    for ax in (0, 1, 2): M, f = tshift(M, ax, -1, th[ax]); fl[ax] = fl[ax] + f
    P, M = J.flip(P, M, MU / 2); P, M = CD * P - 1j * sg * SD * M, CD * M - 1j * sg * SD * P; P, M = J.flip(P, M, MU / 2); return P, M, fl
C = lambda f: 0.5 * (f + J.avg8(f)); cell0 = ([Z, Z, Z], [Z + 1.0, Z, Z], Z); gF = 0.4; E0 = float(np.mean([bare_law(p) for p in ps]))
P, M = start(p0, wd, (N // 2,) * 3, cell0); old = [Z.copy() for _ in range(3)]; cur = [Z.copy() for _ in range(3)]; V = [J.avg8(c) for c in cur]; rec = []; hop = []; sums = []
for t in range(40):
    P, M, fl = stepF(P, M, [E0 * C(v) for v in V], sgf); new = [2 * V[a] - old[a] + 2 * gF * C(E0 * fl[a]) for a in range(3)]
    pf = sum(np.array([-float((new[a] * D(V[a])).sum()) / (2 * gF) for D in D3]) for a in range(3)); rec.append(np.concatenate([J.mean_momentum(P, M), pf])); hop.append([float(f.sum()) for f in fl])
    old, cur = cur, new; V = [J.avg8(c) for c in cur]; sums.append([float(c.sum()) for c in cur])
rec = np.array(rec); tot = rec[:, :3] + rec[:, 3:]; hop = np.array(hop); sums = np.array(sums)
print("R1. body's momentum changes by at most %s; body plus the three offsets by at most %s (x, y, z); largest offset %.2e" % (np.array2string(np.abs(rec[:, :3] - rec[0, :3]).max(0), precision=2), np.array2string(np.abs(tot - tot[0]).max(0), precision=2), max(np.abs(c).max() for c in cur)), flush=True)
h = 1e-4; vel = [float(np.mean([(bare_law(p + np.eye(3)[a] * h) - bare_law(p - np.eye(3)[a] * h)) / (2 * h) for p in ps])) for a in range(3)]
print("R2. net hopping across all links along x, y, z, mean over the steps: %s (steps differ by at most %.1e); the law's speed averaged over the packet: %s; ratio %s" % (np.round(hop[4:].mean(0), 5), np.abs(hop[4:] - hop[4:].mean(0)).max(), np.round(vel, 5), np.round(hop[4:].mean(0) / np.array(vel), 4)), flush=True)
print("R3. sums of the offsets over space after 10, 20, 40 steps: %s, %s, %s; ratio y/x and z/x at 40: %.4f, %.4f (speeds: %.4f, %.4f); growth 20->40 steps: %s" % (np.array2string(sums[9], precision=2), np.array2string(sums[19], precision=2), np.array2string(sums[39], precision=2), sums[39, 1] / sums[39, 0], sums[39, 2] / sums[39, 0], vel[1] / vel[0], vel[2] / vel[0], np.round(sums[39] / sums[19], 3)), flush=True)
OUT = {"R1": [np.abs(rec[:, :3] - rec[0, :3]).max(0).tolist(), np.abs(tot - tot[0]).max(0).tolist()], "hop": hop.tolist(), "vel": vel, "sums": sums.tolist()}
json.dump(OUT, open(os.path.join(HERE, "res.json"), "w"), indent=1)
