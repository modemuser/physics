"""Run 1090: all three tilts of the frame; the field reading them through its links (see lab_notes.md)."""
import os, sys, json, types, math, itertools
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); NN = 64
srcJ = open(os.path.join(HERE, "..", "run1014", "joined1014.py")).read().replace("N = 128", "N = %d" % NN)
J = types.ModuleType("joined1014"); J.__dict__["__file__"] = os.path.join(HERE, "..", "run1014", "joined1014.py"); J.__dict__["__name__"] = "joined1014"
exec(compile(srcJ, "joined1014.py", "exec"), J.__dict__); sys.modules["joined1014"] = J
sys.path.insert(0, os.path.join(HERE, "..", "run1023")); sys.argv = [sys.argv[0]]
import adopted1023 as A
N = A.N; bg, m = 0.02, 0.3; OUT = {}
KF = J.KF; D3 = [lambda f, sh=sh: np.real(np.fft.ifftn(1j * KF.reshape(sh) * np.fft.fftn(f))) for sh in ((N, 1, 1), (1, N, 1), (1, 1, N))]
C = lambda f: 0.5 * (f + J.avg8(f))
# ---------- the body with three tilts
def rx(a, ang): c, s = np.cos(ang / 2), np.sin(ang / 2); return np.stack([c * a[0] - 1j * s * a[1], c * a[1] - 1j * s * a[0]])
def ry(a, ang): c, s = np.cos(ang / 2), np.sin(ang / 2); return np.stack([c * a[0] - s * a[1], s * a[0] + c * a[1]])
def rz(a, ang): return np.stack([np.exp(-0.5j * ang) * a[0], np.exp(0.5j * ang) * a[1]])
sx = lambda a: np.real(np.conj(a[0]) * a[1]); sy = lambda a: np.imag(np.conj(a[0]) * a[1]); sz = lambda a: 0.5 * (np.abs(a[0]) ** 2 - np.abs(a[1]) ** 2)
PART = {0: (rz, sz), 1: (rx, sx), 2: (ry, sy)}        # axis of the move -> (turn that tilts it, spin about that turn's axis)
def tilted(a, axis, sign, phi):
    R, g = PART[axis]; a = R(a, -phi); g1 = g(a); a = J.shift(a, axis, sign); g2 = g(a); return R(a, phi), g1 - g2
def step(P, M, ph, sg):
    """ph = (phi1 for the x part, phi2 for the y part, phi3 for the z part); returns the three amounts written"""
    u = bg / 2; mu = m * (1 + u) ** 2; c = A.cl(bg); sn = math.sqrt(1 - c * c); am = [0.0, 0.0, 0.0]
    for ax in (2, 1, 0):
        P, d = tilted(P, ax, 1, ph[ax]); am[ax] = am[ax] + d
    for ax in (0, 1, 2):
        M, d = tilted(M, ax, -1, ph[ax]); am[ax] = am[ax] + d
    P, M = J.flip(P, M, mu / 2); P, M = c * P - 1j * sg * sn * M, c * M - 1j * sg * sn * P; P, M = J.flip(P, M, mu / 2)
    return P, M, am
even = (J.GX % 2 == 0); sgf = np.where(even, -1.0, 1.0); Z = np.zeros((N,) * 3)
def both_sublattices(p0, width, ph0):
    u, _ = A.spinor(p0, m, bg); P, M, kept = A.project(*A.packet(p0, (N // 2,) * 3, width, u), m, bg)
    for _ in range(2):          # let the first steps carry it into the tilted step's own states
        pass
    P1, M1, _ = step(P, M, [Z + ph0[0], Z + ph0[1], Z + ph0[2]], +1)
    ph1 = -np.angle(np.vdot(P, P1) + np.vdot(M, M1)); P1, M1 = P1 * np.exp(1j * ph1), M1 * np.exp(1j * ph1)
    P = np.where(even, P, P1); M = np.where(even, M, M1); nrm = math.sqrt(float((np.abs(P) ** 2).sum() + (np.abs(M) ** 2).sum()))
    return P / nrm, M / nrm
# the law with a frame, for the averages
S0 = np.eye(2, dtype=complex); SIG = (np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]], complex), np.array([[1, 0], [0, -1]], complex))
def frame(ph): c, s = np.cos(ph), np.sin(ph); return np.array([[c[0], s[0], 0], [0, c[1], s[1]], [s[2], 0, c[2]]])
def law(p, ph):
    Nf = frame(np.array(ph)); w = S0
    for a in range(3): w = w @ (math.cos(p[a]) * S0 - 1j * math.sin(p[a]) * sum(Nf[a][i] * SIG[i] for i in range(3)))
    r = (np.trace(w) / 2).real; u = bg / 2; mu = m * (1 + u) ** 2
    return math.asin(A.cl(bg) * math.sqrt(1 - (math.cos(mu) * r) ** 2))
p0 = (0.2, 0.3, 0.25); ph0 = (0.08, -0.05, 0.06); wd = 5.0
rs = np.random.default_rng(1); ps = np.array(p0) + rs.standard_normal((3000, 3)) / (2 * wd); ps = np.concatenate([ps, 2 * np.array(p0) - ps]); h = 1e-5; avg = []
for k in range(3):
    dk = np.zeros(3); dk[k] = h; avg.append(-float(np.mean([(law(p, np.array(ph0) + dk) - law(p, np.array(ph0) - dk)) / (2 * h) for p in ps])))
P, M = both_sublattices(p0, wd, ph0); ws = []
for t in range(24):
    P, M, am = step(P, M, [Z + ph0[0], Z + ph0[1], Z + ph0[2]], sgf); ws.append([float(a.sum()) for a in am])
ws = np.array(ws)[4:].mean(axis=0)
print("B1. written per step into the three tilts %s; minus the slope averaged over the packet %s; ratios %s" % (np.array2string(ws, precision=5), np.array2string(np.array(avg), precision=5), np.array2string(ws / np.array(avg), precision=4)), flush=True)
OUT["B1"] = [ws.tolist(), avg]
gphi = 0.4; P, M = both_sublattices(p0, wd, (0.0, 0.0, 0.0)); ps0 = J.mean_momentum(P, M)
old = [Z.copy() for _ in range(3)]; cur = [Z.copy() for _ in range(3)]; V = [J.avg8(c_) for c_ in cur]; rec = []
for t in range(40):
    P, M, am = step(P, M, [C(v) for v in V], sgf); pf = np.zeros(3); new = []
    for k in range(3):
        nk = 2 * V[k] - old[k] + 2 * gphi * C(am[k]); new.append(nk); pf += np.array([-float((nk * D(V[k])).sum()) / (2 * gphi) for D in D3])
    rec.append(np.concatenate([J.mean_momentum(P, M), pf])); old, cur = cur, new; V = [J.avg8(c_) for c_ in cur]
rec = np.array(rec); tot = rec[:, :3] + rec[:, 3:]
print("B2. body's momentum changes by at most %s; body plus the three tilt fields by at most %s; largest tilt %.2e" % (np.array2string(np.abs(rec[:, :3] - ps0).max(axis=0), precision=2), np.array2string(np.abs(tot - tot[0]).max(axis=0), precision=2), max(np.abs(c_).max() for c_ in cur)), flush=True)
OUT["B2"] = [np.abs(rec[:, :3] - ps0).max(axis=0).tolist(), np.abs(tot - tot[0]).max(axis=0).tolist()]
# ---------- the field with weights on its links
LINKS = [np.array(e) for e in itertools.product((-1, 1), repeat=3)]; PAIRS = ((0, 1), (1, 2), (2, 0))      # the tilts: x-y, y-z, z-x
sh = lambda f, e: np.roll(f, shift=(-e[0], -e[1], -e[2]), axis=(0, 1, 2))                                  # the value at the other end of the link e
def mean_w(U, ph):
    out = np.zeros_like(U)
    for e in LINKS:
        w = np.ones_like(U)
        for k, (a, b) in enumerate(PAIRS): w = w + 0.5 * (ph[k] + sh(ph[k], e)) * e[a] * e[b]
        out += w * sh(U, e) / 8
    return out
def sigma(U, g):
    return [U * sum(e[a] * e[b] * sh(U, e) for e in LINKS) / (16 * g) for (a, b) in PAIRS]
print("F1. the field's law with uniform tilts, against k.K.k")
for ph in ((0.05, 0.0, 0.0), (0.08, -0.05, 0.06)):
    K = np.eye(3)
    for k, (a, b) in enumerate(PAIRS): K[a, b] = K[b, a] = ph[k]
    worst = 0.0
    for kk in (np.array([0.02, 0.01, -0.015]), np.array([0.01, 0.02, 0.02])):
        cw = sum((1 + sum(ph[k] * e[a] * e[b] for k, (a, b) in enumerate(PAIRS))) * math.cos(kk @ e) for e in LINKS) / 8
        worst = max(worst, abs(math.acos(cw) ** 2 / (kk @ K @ kk) - 1))
    print("   tilts %s: omega^2 over k.K.k differs from one by at most %.1e" % (ph, worst)); OUT["F1_%s" % (ph,)] = worst
g, gph = 0.3, 1.2
r2 = lambda c: (J.GX - c[0]) ** 2 + (J.GY - c[1]) ** 2 + (J.GZ - c[2]) ** 2
U0 = 0.3 * np.exp(-r2((30, 32, 32)) / (2 * 36.0)); U1 = 0.3 * np.exp(-r2((30.6, 32.3, 31.8)) / (2 * 36.0))      # a lump set moving
ph_old = [Z.copy() for _ in range(3)]; ph_cur = [Z.copy() for _ in range(3)]; rec = []
for t in range(40):
    U2 = 2 * mean_w(U1, ph_cur) - U0; sg_ = sigma(U1, g); new = [2 * J.avg8(ph_cur[k]) - ph_old[k] + 2 * gph * sg_[k] for k in range(3)]
    pU = np.array([-float((U2 * D(U1)).sum()) / (2 * g) for D in D3]); pT = sum(np.array([-float((new[k] * D(ph_cur[k])).sum()) / (2 * gph) for D in D3]) for k in range(3))
    rec.append(np.concatenate([pU, pT])); U0, U1 = U1, U2; ph_old, ph_cur = ph_cur, new
rec = np.array(rec); tot = rec[:, :3] + rec[:, 3:]
print("F2. the field's momentum %s at the start; it changes by at most %s; field plus the three tilts by at most %s; largest tilt %.2e" % (np.array2string(rec[0, :3], precision=4), np.array2string(np.abs(rec[:, :3] - rec[0, :3]).max(axis=0), precision=2), np.array2string(np.abs(tot - tot[0]).max(axis=0), precision=2), max(np.abs(c_).max() for c_ in ph_cur)), flush=True)
OUT["F2"] = [np.abs(rec[:, :3] - rec[0, :3]).max(axis=0).tolist(), np.abs(tot - tot[0]).max(axis=0).tolist()]
Us = 0.3 * np.exp(-r2((26, 30, 32)) / (2 * 49.0)) + 0.2 * np.exp(-r2((38, 35, 30)) / (2 * 36.0)); sg_ = sigma(Us, g); worst = []
for k, (a, b) in enumerate(PAIRS):
    want = Us * D3[a](D3[b](Us)) / (2 * g); big = np.abs(want) > 0.2 * np.abs(want).max()
    worst.append(float(np.abs(sg_[k][big] / want[big] - 1).max()))
print("F3. a field at rest: sigma_ab over U d_a d_b U / (2g), where that is at least a fifth of its largest: differs from one by at most %s" % np.round(worst, 4)); OUT["F3"] = worst
json.dump(OUT, open(os.path.join(HERE, "res_three.json"), "w"), indent=1)
