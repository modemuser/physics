"""Run 1088: one tilt of the frame as a field (see lab_notes.md). usage: field1088.py"""
import os, sys, json, types, math
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); NN = 64
srcJ = open(os.path.join(HERE, "..", "run1014", "joined1014.py")).read().replace("N = 128", "N = %d" % NN)
J = types.ModuleType("joined1014"); J.__dict__["__file__"] = os.path.join(HERE, "..", "run1014", "joined1014.py"); J.__dict__["__name__"] = "joined1014"
exec(compile(srcJ, "joined1014.py", "exec"), J.__dict__); sys.modules["joined1014"] = J
sys.path.insert(0, os.path.join(HERE, "..", "run1023")); sys.argv = [sys.argv[0]]
import adopted1023 as A
N = A.N; assert N == NN
bg, m = 0.02, 0.3; OUT = {}
KF = J.KF; kx = 1j * KF.reshape(N, 1, 1); Dx = lambda f: np.real(np.fft.ifftn(kx * np.fft.fftn(f)))
C = lambda f: 0.5 * (f + J.avg8(f))
sxh = lambda a: np.real(np.conj(a[0]) * a[1])                      # the spin about x, halved, at each site
def turn(a, ang):                                                   # exp(-i ang sigma_x / 2)
    c, s = np.cos(ang / 2), np.sin(ang / 2)
    return np.stack([c * a[0] - 1j * s * a[1], c * a[1] - 1j * s * a[0]])
def step(P, M, phi, sg):
    """the adopted step with the y part of the move tilted towards z by phi; returns the amount written into phi"""
    u = bg / 2; mu = m * (1 + u) ** 2; c = A.cl(bg); sn = math.sqrt(1 - c * c)
    P = J.shift(P, 2, 1); M = J.shift(M, 0, -1)
    P = turn(P, -phi); M = turn(M, -phi); g1 = sxh(P) + sxh(M)
    P = J.shift(P, 1, 1); M = J.shift(M, 1, -1); g2 = sxh(P) + sxh(M)
    P = turn(P, phi); M = turn(M, phi)
    P = J.shift(P, 0, 1); M = J.shift(M, 2, -1)
    P, M = J.flip(P, M, mu / 2); P, M = c * P - 1j * sg * sn * M, c * M - 1j * sg * sn * P; P, M = J.flip(P, M, mu / 2)
    return P, M, g1 - g2
even = (J.GX % 2 == 0); sgf = np.where(even, -1.0, 1.0)
def both_sublattices(p0, width, phi0):
    u, _ = A.spinor(p0, m, bg); P, M, kept = A.project(*A.packet(p0, (N // 2,) * 3, width, u), m, bg)
    Z = np.zeros((N,) * 3); P1, M1, _ = step(P, M, Z + phi0, +1)
    ph1 = -np.angle(np.vdot(P, P1) + np.vdot(M, M1)); P1, M1 = P1 * np.exp(1j * ph1), M1 * np.exp(1j * ph1)
    P = np.where(even, P, P1); M = np.where(even, M, M1); nrm = math.sqrt(float((np.abs(P) ** 2).sum() + (np.abs(M) ** 2).sum()))
    return P / nrm, M / nrm
mom = lambda P, M: J.mean_momentum(P, M)
p0 = (0.0, 0.3, 0.25)
# A: a fixed uniform tilt
res = {}
for phi0 in (0.09, 0.10, 0.11):
    P, M = both_sublattices(p0, 5.0, phi0); Z = np.zeros((N,) * 3) + phi0; Es = []; ws = []
    for t in range(20):
        Pn, Mn, a = step(P, M, Z, sgf); Es.append(-float(np.angle(np.vdot(P, Pn) + np.vdot(M, Mn)))); ws.append(float(a.sum())); P, M = Pn, Mn
    res[phi0] = (np.mean(Es[4:]), np.mean(ws[4:]), np.min(ws[4:]), np.max(ws[4:]))
slope = (res[0.11][0] - res[0.09][0]) / 0.02
print("A. uniform tilt 0.10: phase per step %.6f; slope of the phase in the tilt %+.5e; written per step %+.5e (between %+.4e and %+.4e); written over minus the slope: %.4f"
      % (res[0.10][0], slope, res[0.10][1], res[0.10][2], res[0.10][3], res[0.10][1] / -slope), flush=True)
OUT["A"] = dict(E=res[0.10][0], slope=slope, written=res[0.10][1])
# B: the tilt grown by the body itself
gphi = 0.4; P, M = both_sublattices(p0, 5.0, 0.0); pstart = mom(P, M)
phiold = np.zeros((N,) * 3); phicur = phiold.copy(); V = J.avg8(phicur); rec = []
for t in range(50):
    Vr = C(V); Pn, Mn, a = step(P, M, Vr, sgf); w = C(a)
    phinew = 2 * V - phiold + 2 * gphi * w; Vnew = J.avg8(phinew); P, M = Pn, Mn
    pb = mom(P, M); pf = np.array([-float((phinew * np.real(np.fft.ifftn(1j * KF.reshape(sh) * np.fft.fftn(V)))).sum()) / (2 * gphi) for sh in ((N, 1, 1), (1, N, 1), (1, 1, N))])
    rec.append(np.concatenate([pb, pf, [float(w.sum()), float(phinew[N // 2 + 6, N // 2, N // 2]), float(np.abs(phinew).max())]]))
    phiold, phicur, V = phicur, phinew, Vnew
rec = np.array(rec); tot = rec[:, :3] + rec[:, 3:6]; moved = np.abs(rec[:, :3] - pstart).max(axis=0); drift = np.abs(tot - tot[0]).max(axis=0)
print("B. the tilt grown by the body: the body's momentum changes by at most %s; body plus tilt field changes by at most %s" % (np.array2string(moved, precision=3), np.array2string(drift, precision=2)))
print("   written per step: mean %+.4e; the tilt 6 sites beside the body after 50 steps %+.4e; largest tilt anywhere %.3e" % (rec[10:, 6].mean(), rec[-1, 7], rec[-1, 8]), flush=True)
OUT["B"] = dict(moved=moved.tolist(), drift=drift.tolist(), written=float(rec[10:, 6].mean()), beside=float(rec[-1, 7]))
# C and D: a tilt given from outside
r2 = (J.GX - (N // 2 + 8)) ** 2 + (J.GY - N // 2) ** 2 + (J.GZ - N // 2) ** 2; bump = 0.05 * np.exp(-r2 / (2 * 8.0 ** 2)); dbump = Dx(bump)
for name, pp in (("C. passing, momentum (0, 0.3, 0.25)", p0), ("D. at rest", (0.0, 0.0, 0.0))):
    P, M = both_sublattices(pp, 5.0, 0.0); ps = mom(P, M); pred = 0.0; T = 30
    for t in range(T):
        rho = A.density(P, M); pred += -slope * float((rho * Dx(C(bump))).sum()) if pp[1] else 0.0
        P, M, a = step(P, M, C(bump), sgf)
    gain = mom(P, M) - ps
    print("%s: momentum gained in %d steps %s; expected along x from the slope of A: %+.4e (ratio %s)" % (name, T, np.array2string(gain, precision=4), pred, ("%.3f" % (gain[0] / pred)) if pred else "-"), flush=True)
    OUT[name[:1]] = dict(gain=gain.tolist(), pred=pred)
json.dump(OUT, open(os.path.join(HERE, "res_field.json"), "w"), indent=1)
