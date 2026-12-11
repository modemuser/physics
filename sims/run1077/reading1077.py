"""Run 1077: flips with a direction, signed by the parity of the site, as rulers by direction (see lab_notes.md)."""
import json, math, os, itertools
import numpy as np
from scipy.linalg import expm
HERE = os.path.dirname(os.path.abspath(__file__))
S0 = np.eye(2, dtype=complex); SX = np.array([[0, 1], [1, 0]], complex); SY = np.array([[0, -1j], [1j, 0]], complex); SZ = np.array([[1, 0], [0, -1]], complex)
SIG = dict(o=S0, x=SX, y=SY, z=SZ)
TS = lambda t, s: np.kron(SIG[t], SIG[s])          # tau (P, M) first, sigma second
def e(sig, q): return math.cos(q) * S0 - 1j * math.sin(q) * sig
def move(p):
    w = e(SX, p[0]) @ e(SY, p[1]) @ e(SZ, p[2]); Z = np.zeros((2, 2))
    return np.block([[w, Z], [Z, w.conj().T]])
def two_steps(p, mu, flips):
    """flips: function sign -> 4x4 unitary applied between the two half mass flips"""
    mh = expm(-1j * mu / 2 * TS("y", "o")); mv = move(p)
    W = lambda sg: mh @ flips(sg) @ mh @ mv
    return W(-1) @ W(+1)
def energies(p, mu, flips):
    ev = np.linalg.eigvals(two_steps(p, mu, flips)); E = np.sort(-np.angle(ev) / 2)
    return E[2:]                                     # the two positive ones
def gen(G):
    return lambda ang: (lambda sg: expm(-1j * sg * ang * G))
def metric(mu, flips, h=0.02):
    """rest energy, 3x3 matrix g with E^2 = M^2 + p.g.p at long waves (mean of the two spin states), and the largest splitting"""
    E0 = energies((0, 0, 0), mu, flips); M2 = float((E0 ** 2).mean()); g = np.zeros((3, 3)); split = abs(E0[1] - E0[0])
    f = lambda p: float((energies(p, mu, flips) ** 2).mean())
    I = np.eye(3)
    for i in range(3):
        g[i, i] = (f(h * I[i]) + f(-h * I[i]) - 2 * M2) / (2 * h * h)
    for i, j in ((0, 1), (0, 2), (1, 2)):
        pp, pm = h * (I[i] + I[j]), h * (I[i] - I[j])
        g[i, j] = g[j, i] = (f(pp) + f(-pp) - f(pm) - f(-pm)) / (8 * h * h)
    for d in itertools.product((-1, 0, 1), repeat=3):
        if any(d):
            Ed = energies(h * np.array(d, float), mu, flips); split = max(split, abs(Ed[1] - Ed[0]))
    return math.sqrt(M2), g, split
OUT = {}; mu = 0.3; th = 0.1
M0, g0, _ = metric(mu, lambda sg: np.eye(4))
print("no flip: rest energy %.6f; g diag %s" % (M0, np.round(np.diag(g0), 5)))
print("\nT1. the 16 flips, signed by parity, angle %.2f, mass angle %.2f; sin^2 = %.5f" % (th, mu, math.sin(th) ** 2))
OUT["T1"] = {}
for t in "oxyz":
    for s in "oxyz":
        if t == s == "o": continue
        M, g, sp = metric(mu, gen(TS(t, s))(th)); dg = g - g0
        OUT["T1"][t + s] = dict(rest=M, dg=dg.tolist(), split=sp)
        print("  tau_%s sigma_%s: rest energy %+.5f of its square; slowed (xx, yy, zz) %s over sin^2; off-diagonal largest %.1e; spin states differ by %.1e"
              % (t, s, M * M / (M0 * M0) - 1, np.round(-np.diag(dg) / math.sin(th) ** 2, 3), np.abs(dg - np.diag(np.diag(dg))).max(), sp))
print("\nT2. tau_y sigma.b for directions b")
rng = np.random.default_rng(7); OUT["T2"] = []
def Gb(b): return b[0] * TS("y", "x") + b[1] * TS("y", "y") + b[2] * TS("y", "z")
def Gu(u): return u[0] * TS("o", "x") + u[1] * TS("o", "y") + u[2] * TS("o", "z")
for b in ([0.1, 0, 0], [0.1, 0.1, 0], [0.07, -0.05, 0.09], [0.3, 0.2, -0.25]):
    b = np.array(b, float); nb = np.linalg.norm(b); fl = gen(Gb(b))(1.0)
    M, g, sp = metric(mu, fl); want = -math.sin(nb) ** 2 * np.outer(b, b) / nb ** 2
    big = max(abs(np.diff(energies(rng.uniform(-math.pi, math.pi, 3), mu, fl))[0]) for _ in range(400))
    OUT["T2"].append(dict(b=b.tolist(), rest=M / M0 - 1, err=float(np.abs(g - g0 - want).max()), split_long=sp, split_any=big))
    print("  b = %s: rest energy changes by %.1e; g - g0 against -sin^2|b| b^b^: largest difference %.1e (of %.1e); spin states differ by %.1e at long waves, by up to %.1e over 400 random momenta"
          % (b, M / M0 - 1, np.abs(g - g0 - want).max(), math.sin(nb) ** 2, sp, big))
print("\nT2b. the law for tau_y sigma.b at any momentum: candidates")
def qr(p):
    w = e(SX, p[0]) @ e(SY, p[1]) @ e(SZ, p[2]); r = w.trace().real / 2
    q = np.array([(1j * (w @ s).trace() / 2).real for s in (SX, SY, SZ)]); return r, q
errs = {"cosE = cos(mu) r, q along b times cos": 0.0, "sin^2E = sin^2E0 - sin^2|b| (q.b^)^2": 0.0, "sin^2E = sin^2E0 - sin^2|b| cos^2(mu)... (q.b^)^2 /": 0.0}
b = np.array([0.3, 0.2, -0.25]); nb = np.linalg.norm(b); bh = b / nb; fl = gen(Gb(b))(1.0); worst = [0, 0]
for _ in range(400):
    p = rng.uniform(-math.pi, math.pi, 3); E = energies(p, mu, fl).mean(); r, q = qr(p)
    s0 = 1 - (math.cos(mu) * r) ** 2
    worst[0] = max(worst[0], abs(math.sin(E) ** 2 - (s0 - math.sin(nb) ** 2 * (q @ bh) ** 2)))
    worst[1] = max(worst[1], abs(math.sin(E) ** 2 - (s0 - math.sin(nb) ** 2 * math.cos(mu) ** 2 * (q @ bh) ** 2)))
print("  sin^2 E = 1 - cos^2(mu) r^2 - sin^2|b| (q.b^)^2: largest difference %.1e;   with cos^2(mu) on the last term: %.1e" % tuple(worst))
OUT["T2b"] = worst
print("\nT3. two flips in one step: do the slowed parts add?")
OUT["T3"] = []
for (k1, v1), (k2, v2) in ((("b", [0.1, 0, 0]), ("b", [0, 0.08, 0])), (("b", [0.07, 0.03, 0]), ("b", [-0.02, 0.06, 0.05])), (("u", [0, 0, 0.1]), ("b", [0.06, 0, 0.05])), (("u", [0.05, 0.04, 0]), ("b", [0.05, 0.04, 0]))):
    G1 = (Gb if k1 == "b" else Gu)(np.array(v1)); G2 = (Gb if k2 == "b" else Gu)(np.array(v2))
    part = lambda k, v: (-np.outer(v, v) if k == "b" else -(np.dot(v, v) * np.eye(3) - np.outer(v, v)))
    want = part(k1, np.array(v1)) + part(k2, np.array(v2)); row = {}
    for name, fl in (("one flip, generators added", lambda sg: expm(-1j * sg * (G1 + G2))), ("one after the other", lambda sg: expm(-1j * sg * G1) @ expm(-1j * sg * G2))):
        M, g, sp = metric(mu, fl); row[name] = dict(err=float(np.abs(g - g0 - want).max()), split=sp, rest=M / M0 - 1)
        print("  %s%s + %s%s, %s: g - g0 against the sum: largest difference %.1e (of %.1e); spin states differ by %.1e; rest energy by %.1e" % (k1, v1, k2, v2, name, row[name]["err"], np.abs(want).max(), sp, M / M0 - 1))
    OUT["T3"].append(row)
print("\nT4. with the dwell (tau_x, angle a)")
OUT["T4"] = {}
a = 0.2; b = np.array([0.12, 0.0, 0.0])
Ma, ga, _ = metric(mu, gen(TS("x", "o"))(a))
for name, fl in (("one flip, added", lambda sg: expm(-1j * sg * (a * TS("x", "o") + Gb(b)))),
                 ("dwell then direction", lambda sg: expm(-1j * sg * Gb(b)) @ expm(-1j * sg * a * TS("x", "o"))),
                 ("direction then dwell", lambda sg: expm(-1j * sg * a * TS("x", "o")) @ expm(-1j * sg * Gb(b))),
                 ("half direction, dwell, half direction", lambda sg: expm(-1j * sg * Gb(b) / 2) @ expm(-1j * sg * a * TS("x", "o")) @ expm(-1j * sg * Gb(b) / 2)),
                 ("direction with the other sign of parity", lambda sg: expm(+1j * sg * Gb(b)) @ expm(-1j * sg * a * TS("x", "o")))):
    M, g, sp = metric(mu, fl); dg = g - ga
    OUT["T4"][name] = dict(rest=M / Ma - 1, dg=np.diag(dg).tolist(), split=sp)
    print("  %s: rest energy against the dwell alone %+.2e; slowed beyond the dwell (xx, yy, zz) %s, sin^2|b| = %.5f, times cos^2 a = %.5f; spin states differ by %.1e" %
          (name, M / Ma - 1, np.round(-np.diag(dg), 5), math.sin(0.12) ** 2, math.sin(0.12) ** 2 * math.cos(a) ** 2, sp))
print("\nT5. the field with the weight 1 + s(x) e.b on its links, on a torus of 16^3")
n = 16; G = np.meshgrid(np.arange(n), np.arange(n), np.arange(n), indexing="ij"); par = np.where((G[0] % 2) == 0, 1.0, -1.0)
OUT["T5"] = []
def mean_w(U, b):
    out = np.zeros_like(U)
    for ex, ey, ez in itertools.product((1, -1), repeat=3):
        out += (1 + par * (ex * b[0] + ey * b[1] + ez * b[2])) * np.roll(U, (-ex, -ey, -ez), axis=(0, 1, 2))
    return out / 8
for b, kk in (([0.2, 0, 0], (1, 0, 0)), ([0.2, 0, 0], (0, 1, 0)), ([0.15, -0.1, 0.05], (1, 2, 0)), ([0.15, -0.1, 0.05], (2, 1, 3))):
    b = np.array(b); k = 2 * math.pi * np.array(kk) / n
    # sites with all coordinates of one parity at even times, the other at odd times
    lat = ((G[0] + G[1]) % 2 == 0) & ((G[1] + G[2]) % 2 == 0)
    c3 = math.cos(k[0]) * math.cos(k[1]) * math.cos(k[2]); grad = np.array([-math.sin(k[0]) * math.cos(k[1]) * math.cos(k[2]), -math.cos(k[0]) * math.sin(k[1]) * math.cos(k[2]), -math.cos(k[0]) * math.cos(k[1]) * math.sin(k[2])])
    w = math.acos(math.sqrt(c3 ** 2 + (b @ grad) ** 2))
    wave = np.cos(k[0] * G[0] + k[1] * G[1] + k[2] * G[2]); U0 = wave.copy()
    # two-step map on the whole torus: U(t+2) + 2U(t) + U(t-2) = 4 A A U(t); check that the plane wave is an eigenvector of A A with cos^2 w
    AAU = mean_w(mean_w(U0, b), b)
    lam = float((AAU * U0).sum() / (U0 * U0).sum()); res = float(np.abs(AAU - lam * U0).max())
    OUT["T5"].append(dict(b=b.tolist(), k=list(kk), lam=lam, law=c3 ** 2 + (b @ grad) ** 2, res=res))
    print("  b = %s, wave %s: mean taken twice gives %.8f of the wave (residual %.1e); law ccc^2 + (b.grad ccc)^2 = %.8f; so w = %.6f against %.6f without b" % (b, kk, lam, res, c3 ** 2 + (b @ grad) ** 2, w, math.acos(abs(c3))))
json.dump(OUT, open(os.path.join(HERE, "res_reading.json"), "w"), indent=1)
