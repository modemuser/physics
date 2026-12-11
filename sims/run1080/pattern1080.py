"""Run 1080: one direction per site, varying from site to site with period four along x (see lab_notes.md)."""
import json, math, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
S0 = np.eye(2, dtype=complex); SX = np.array([[0, 1], [1, 0]], complex); SY = np.array([[0, -1j], [1j, 0]], complex); SZ = np.array([[1, 0], [0, -1]], complex)
I4 = np.eye(4, dtype=complex); SIGv = (SX, SY, SZ)
rot = lambda G, a: math.cos(a) * I4 - 1j * math.sin(a) * G
def e(sig, q): return math.cos(q) * S0 - 1j * math.sin(q) * sig
def expb(b, f):
    a = np.linalg.norm(b)
    if a == 0: return I4
    return rot(np.kron(SY, sum(b[i] * SIGv[i] for i in range(3)) / a), f * a)
L = 4; mu, dw = 0.3, 0.25; mh = rot(np.kron(SY, S0), mu / 2)
def step(p, bs):
    """16 x 16: sites 0..3 along x, four numbers each (P spin, M spin); wave exp(i p.r) taken out"""
    Pp = (S0 + SX) / 2; Pm = (S0 - SX) / 2; sh = np.roll(np.eye(L), 1, axis=0) * np.exp(-1j * p[0])      # site j -> j+1
    Xs = np.kron(sh, Pp) + np.kron(sh.conj().T, Pm); yz = e(SY, p[1]) @ e(SZ, p[2])
    movP = Xs @ np.kron(np.eye(L), yz); movM = np.kron(np.eye(L), yz.conj().T) @ Xs.conj().T
    Z = np.zeros((2 * L, 2 * L)); blk = np.block([[movP, Z], [Z, movM]])                      # ordering: all P, then all M
    idx = [2 * j + a for j in range(L) for a in range(2)] ; perm = []
    for j in range(L): perm += [2 * j, 2 * j + 1, 2 * L + 2 * j, 2 * L + 2 * j + 1]              # per site: P_j, M_j
    mv = blk[np.ix_(perm, perm)]; Fl = np.zeros((4 * L, 4 * L), complex)
    for j in range(L):
        s = 1 if j % 2 == 0 else -1; B = expb(np.array(bs[j], float), s / 2)
        Fl[4 * j:4 * j + 4, 4 * j:4 * j + 4] = mh @ B @ rot(np.kron(SX, S0), s * dw) @ B @ mh
    return Fl @ mv
def energies(p, bs, M0):
    w, v = np.linalg.eig(step(np.array(p, float), bs)); E = -np.angle(w); v = v.reshape(L, 4, -1)
    smooth = (np.abs(v.sum(axis=0)) ** 2).sum(axis=0) + (np.abs((v * np.array([1, -1, 1, -1])[:, None, None]).sum(axis=0)) ** 2).sum(axis=0)      # weight in the parts that do not change, or change with the parity, from site to site
    ok = np.nonzero((E > 0) & (E < 1.2))[0]; ok = ok[np.argsort(-smooth[ok])][:2]
    return np.sort(E[ok])
def metric(bs, h=0.01):
    M = float(energies(np.zeros(3), bs, 0).mean()); f = lambda p: float((energies(p, bs, M) ** 2).mean()); M2 = f((0, 0, 0)); g = np.zeros((3, 3)); I = np.eye(3)
    for i in range(3): g[i, i] = (f(h * I[i]) + f(-h * I[i]) - 2 * M2) / (2 * h * h)
    for i, j in ((0, 1), (0, 2), (1, 2)):
        g[i, j] = g[j, i] = (f(h * (I[i] + I[j])) + f(-h * (I[i] + I[j])) - f(h * (I[i] - I[j])) - f(-h * (I[i] - I[j]))) / (8 * h * h)
    return math.sqrt(M2), g
def split(bs, M, scale, n=200, seed=3):
    rng = np.random.default_rng(seed); w = 0.0
    for _ in range(n):
        E = energies(scale * rng.uniform(-1, 1, 3), bs, M); w = max(w, abs(E[1] - E[0]))
    return w
OUT = {}; z = np.zeros(3); M0, g0 = metric([z] * 4); print("dwell alone: rest energy %.6f, E^2 per p^2 %s" % (M0, np.round(np.diag(g0), 6)))
for b1, b2, name in ((np.array([0.2, 0, 0]), np.array([0, 0.15, 0]), "x and y"), (np.array([0, 0.2, 0]), np.array([0, 0, 0.15]), "y and z"), (np.array([0.2, 0, 0]), np.array([0.1, 0.1, 0.1]), "x and (1,1,1)"), (np.array([0.05, 0, 0]), np.array([0, 0.04, 0]), "x and y, small")):
    res = {}
    for label, bs in (("b1 alone", [b1] * 4), ("b2 alone", [b2] * 4), ("b1 + b2 at every site", [b1 + b2] * 4), ("b1 + eta b2, eta = + + - -", [b1 + b2, b1 + b2, b1 - b2, b1 - b2]), ("eta = + - - +", [b1 + b2, b1 - b2, b1 - b2, b1 + b2]), ("eta = the parity", [b1 + b2, b1 - b2, b1 + b2, b1 - b2])):
        M, g = metric(bs); res[label] = (M, g, split(bs, M, 0.02), split(bs, M, 0.3))
    want = res["b1 alone"][1] + res["b2 alone"][1] - 2 * g0
    print("\n%s:" % name)
    for label, (M, g, s1, s2) in res.items():
        d = g - g0
        print("  %-28s rest energy %+.1e; change of E^2 per p^2: xx yy zz %s, xy xz yz %s; off the sum of the two alone by %.1e; spin states differ by %.1e (long waves), %.1e (momenta to 0.3)"
              % (label, M - M0, np.round(np.diag(d), 5), np.round([d[0, 1], d[0, 2], d[1, 2]], 5), np.abs(d - want).max(), s1, s2))
    OUT[name] = {k: [v[0], v[1].tolist(), v[2], v[3]] for k, v in res.items()}
json.dump(OUT, open(os.path.join(HERE, "res_pattern.json"), "w"), indent=1)
