"""Run 1083: the direction the same at every site, changing in time (see lab_notes.md)."""
import json, math, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
S0 = np.eye(2, dtype=complex); SX = np.array([[0, 1], [1, 0]], complex); SY = np.array([[0, -1j], [1j, 0]], complex); SZ = np.array([[1, 0], [0, -1]], complex)
I4 = np.eye(4, dtype=complex); SIGv = (SX, SY, SZ); mu, dw = 0.3, 0.25
rot = lambda G, a: math.cos(a) * I4 - 1j * math.sin(a) * G
def e(sig, q): return math.cos(q) * S0 - 1j * math.sin(q) * sig
def move(p):
    w = e(SX, p[0]) @ e(SY, p[1]) @ e(SZ, p[2]); Z = np.zeros((2, 2)); return np.block([[w, Z], [Z, w.conj().T]])
mh = rot(np.kron(SY, S0), mu / 2)
def expb(b, f):
    a = np.linalg.norm(b)
    return I4 if a == 0 else rot(np.kron(SY, sum(b[i] * SIGv[i] for i in range(3)) / a), f * a)
def pair(p, b):
    mv = move(p); W = lambda s: mh @ expb(b, s / 2) @ rot(np.kron(SX, S0), s * dw) @ expb(b, s / 2) @ mh @ mv
    return W(-1) @ W(+1)
def loop(p, bs):
    F = I4
    for b in bs: F = pair(p, b) @ F
    return F
def energies(p, bs, near):
    E = -np.angle(np.linalg.eigvals(loop(np.array(p, float), bs))) / (2 * len(bs)); k = np.round((near - E) * len(bs) / math.pi); E = E + k * math.pi / len(bs)
    return np.sort(E[np.argsort(np.abs(E - near))][:2])
def metric(bs, h=0.01):
    z = np.zeros(3); M0 = float(np.sort(-np.angle(np.linalg.eigvals(pair(z, z))) / 2)[2:].mean()); M = float(energies(z, bs, M0).mean())
    f = lambda p: float((energies(p, bs, M + 0.45 * (np.array(p) @ np.array(p)) / M) ** 2).mean()); g = np.zeros((3, 3)); I = np.eye(3); M2 = f(z)
    for i in range(3): g[i, i] = (f(h * I[i]) + f(-h * I[i]) - 2 * M2) / (2 * h * h)
    for i, j in ((0, 1), (0, 2), (1, 2)):
        g[i, j] = g[j, i] = (f(h * (I[i] + I[j])) + f(-h * (I[i] + I[j])) - f(h * (I[i] - I[j])) - f(-h * (I[i] - I[j]))) / (8 * h * h)
    sp = max(abs(np.diff(energies(h * np.array(d, float), bs, M))[0]) for d in ((1, 0, 0), (0, 1, 0), (1, 1, 1), (1, -2, 0.5)))
    return M, g, sp
z = np.zeros(3); b1 = np.array([0.2, 0, 0]); b2 = np.array([0, 0.15, 0]); OUT = {}
M0, g0, _ = metric([z]); d1 = metric([b1])[1] - g0; d2 = metric([b2])[1] - g0
print("no direction: rest energy %.6f, E^2 per p^2 %.6f. b1 alone: xx %.5f; b2 alone: yy %.5f" % (M0, g0[0, 0], d1[0, 0], d2[1, 1]))
want_half = (d1 + d2) / 2
print("(a) sharp: b1 for m pairs of steps, then b2 for m. The mean of the two readings: xx %.5f, yy %.5f" % (want_half[0, 0], want_half[1, 1]))
for m in (1, 2, 4, 8, 16, 32):
    M, g, sp = metric([b1] * m + [b2] * m); d = g - g0
    print("   m %2d: xx yy zz %s, xy %.5f; off the mean by %.1e; rest energy %+.1e; spin states differ by %.0e" % (m, np.round(np.diag(d), 5), d[0, 1], np.abs(d - want_half).max(), M - M0, sp)); OUT["sharp_%d" % m] = [d.tolist(), M - M0, sp]
print("(b) smooth: b = sqrt2 (b1 cos + b2 sin). The two alone add to: xx %.5f, yy %.5f" % (d1[0, 0], d2[1, 1]))
for P in (4, 8, 16, 32, 64):
    bs = [math.sqrt(2) * (math.cos(2 * math.pi * (t + 0.5) / P) * b1 + math.sin(2 * math.pi * (t + 0.5) / P) * b2) for t in range(P)]
    M, g, sp = metric(bs); d = g - g0
    print("   P %2d: xx yy zz %s, xy %.5f; off the sum by %.1e; rest energy %+.1e; spin states differ by %.0e" % (P, np.round(np.diag(d), 5), d[0, 1], np.abs(d - d1 - d2).max(), M - M0, sp)); OUT["smooth_%d" % P] = [d.tolist(), M - M0, sp]
print("(c) by chance, 4000 pairs of steps, momentum (0.05, 0.03, 0)")
rng = np.random.default_rng(1); p = np.array([0.05, 0.03, 0.0]); r2 = math.sqrt(2)
for label, draw in (("b1 or b2 at each pair", lambda: r2 * (b1 if rng.random() < 0.5 else b2)), ("always the mean direction's two in turn (check)", None)):
    if draw is None: break
    w, v = np.linalg.eig(pair(p, z)); E = -np.angle(w) / 2; k = int(np.argmax(E)); psi = v[:, k] / np.linalg.norm(v[:, k]); ph = 0.0; keep = []
    Ea = energies(p, [r2 * b1], M0).mean(); Eb = energies(p, [r2 * b2], M0).mean(); E0 = energies(p, [z], M0).mean()
    for t in range(4000):
        new = pair(p, draw()) @ psi; ph += -np.angle(np.vdot(psi, new)); psi = new
        if t % 500 == 499:
            w2, v2 = np.linalg.eig(pair(p, z)); c = np.linalg.solve(v2, psi); pos = float((np.abs(c[(-np.angle(w2)) > 0]) ** 2).sum() / (np.abs(c) ** 2).sum()); keep.append(pos)
    Em = ph / (2 * 4000)
    print("   %s: mean phase per step %.7f; without direction %.7f; mean of the two laws %.7f; reading %.2e, off the mean of the laws by %.1e" % (label, Em, E0, (Ea + Eb) / 2, E0 - Em, Em - (Ea + Eb) / 2))
    print("   share of the state at positive energy, every 500 pairs: %s" % np.round(keep, 6)); OUT["chance"] = [Em, E0, (Ea + Eb) / 2, keep]
json.dump(OUT, open(os.path.join(HERE, "res_time.json"), "w"), indent=1)
