"""Run 1086: the three parts of the move along three directions that need not be at right angles (see lab_notes.md)."""
import json, math, os
import numpy as np
from scipy.optimize import least_squares
HERE = os.path.dirname(os.path.abspath(__file__))
S0 = np.eye(2, dtype=complex); SX = np.array([[0, 1], [1, 0]], complex); SY = np.array([[0, -1j], [1j, 0]], complex); SZ = np.array([[1, 0], [0, -1]], complex)
SIG = (SX, SY, SZ); I4 = np.eye(4, dtype=complex)
rot = lambda G, a: math.cos(a) * I4 - 1j * math.sin(a) * G
sd = lambda n: sum(n[i] * SIG[i] for i in range(3))
def wq(p, Nf):
    """the move's quaternion: 2x2 matrix, its real part r and vector part q"""
    w = S0
    for a in range(3): w = w @ (math.cos(p[a]) * S0 - 1j * math.sin(p[a]) * sd(Nf[a]))
    r = (np.trace(w) / 2).real; q = np.array([(np.trace(w @ SIG[i]) / 2 * 1j).real for i in range(3)])
    return w, r, q
def two_steps(p, mu, th, b, Nf):
    w, r, q = wq(p, Nf); Z = np.zeros((2, 2)); mv = np.block([[w, Z], [Z, w.conj().T]])
    mh = rot(np.kron(SY, S0), mu / 2); beta = np.linalg.norm(b)
    B = lambda s: (rot(np.kron(SY, sd(b / beta)), s * beta / 2) if beta > 0 else I4)
    W = lambda s: mh @ B(s) @ rot(np.kron(SX, S0), s * th) @ B(s) @ mh @ mv
    return W(-1) @ W(+1), r, q
def energies(p, mu, th, b, Nf):
    T, r, q = two_steps(p, mu, th, b, Nf); E = np.sort(-np.angle(np.linalg.eigvals(T)) / 2)[2:]
    return E, r, q
def law(mu, th, b, r, q):
    beta = np.linalg.norm(b); bh = b / beta if beta > 0 else b
    return math.asin(math.sqrt(max(0.0, math.cos(th) ** 2 * (math.sin(mu) ** 2 * r * r + q @ q - math.sin(beta) ** 2 * (q @ bh) ** 2))))
def frame(rng, tilt):
    Nf = np.eye(3) + tilt * rng.normal(size=(3, 3)); return Nf / np.linalg.norm(Nf, axis=1)[:, None]
def metric(mu, th, b, Nf, h=0.005):
    f = lambda p: float((energies(np.array(p, float), mu, th, b, Nf)[0] ** 2).mean()); M2 = f((0, 0, 0)); g = np.zeros((3, 3)); I = np.eye(3)
    for i in range(3): g[i, i] = (f(h * I[i]) + f(-h * I[i]) - 2 * M2) / (2 * h * h)
    for i, j in ((0, 1), (0, 2), (1, 2)):
        g[i, j] = g[j, i] = (f(h * (I[i] + I[j])) + f(-h * (I[i] + I[j])) - f(h * (I[i] - I[j])) - f(-h * (I[i] - I[j]))) / (8 * h * h)
    return math.sqrt(M2), g
def Kof(mu, th, b, Nf):
    """d(E^2)/d(p_a p_b) at p = 0 from the law: sin^2 E = sin^2 E_r + cos^2 th (cos^2 mu |q|^2 - sin^2 beta (q.b)^2)"""
    beta = np.linalg.norm(b); bh = b / beta if beta > 0 else b
    tab = math.cos(th) ** 2 * (math.cos(mu) ** 2 * Nf @ Nf.T - math.sin(beta) ** 2 * np.outer(Nf @ bh, Nf @ bh))
    Er = math.asin(math.cos(th) * math.sin(mu))
    return (2 * Er / math.sin(2 * Er) if Er > 1e-9 else 1.0) * tab
rng = np.random.default_rng(7); OUT = {}
w1 = w2 = 0.0
for _ in range(400):
    Nf = frame(rng, 0.4); mu = rng.uniform(0.05, 1.2); th = rng.uniform(0.0, 0.8); b = rng.normal(size=3) * rng.uniform(0, 0.5); p = rng.uniform(-math.pi, math.pi, 3)
    E, r, q = energies(p, mu, th, b, Nf); w1 = max(w1, abs(E.mean() - law(mu, th, b, r, q))); w2 = max(w2, E[1] - E[0])
print("J1. 400 random frames (tilts up to about 0.4), directions, masses, dwell, momenta over the whole zone:\n    phase against the law: at most %.1e; the two spin states differ by at most %.1e" % (w1, w2)); OUT["J1"] = [w1, w2]
w3 = 0.0; w4 = 0.0
for _ in range(40):
    Nf = frame(rng, 0.3); mu = rng.uniform(0.1, 0.8); th = rng.uniform(0.0, 0.5); b = rng.normal(size=3) * rng.uniform(0, 0.4)
    M, g = metric(mu, th, b, Nf); w3 = max(w3, np.abs(g - Kof(mu, th, b, Nf)).max()); w4 = max(w4, abs(M - math.asin(math.cos(th) * math.sin(mu))))
print("J2. 40 cases: E^2 per p^2 against cos^2(theta)(cos^2(mu) n_a.n_b - sin^2(beta)(n_a.b)(n_b.b)) with the law's factor: at most %.1e; rest energy against the law's: %.1e" % (w3, w4)); OUT["J2"] = [w3, w4]
print("J3. rulers drawn at random, solved for dwell, frame and direction")
worst = 0.0; fails = 0
for trial in range(20):
    R, _ = np.linalg.qr(rng.normal(size=(3, 3))); slow = rng.uniform(0.02, 0.2, 3); Kt = R @ np.diag(1 - slow) @ R.T          # the table wanted: 1 - slowings about tilted axes
    def unpack(v):
        th = v[0]; b = v[1:4]; a = v[4:7]
        Nf = np.array([[1, 0, 0], [math.sin(a[0]), math.cos(a[0]), 0], [math.sin(a[1]) * math.cos(a[2]), math.sin(a[1]) * math.sin(a[2]), math.cos(a[1])]])
        Nf = Nf @ np.eye(3); return th, b, Nf
    def res(v):
        th, b, Nf = unpack(v); beta = np.linalg.norm(b) + 1e-12; bh = b / beta
        tab = math.cos(th) ** 2 * (Nf @ Nf.T - math.sin(beta) ** 2 * np.outer(Nf @ bh, Nf @ bh))
        return (tab - Kt)[np.triu_indices(3)]
    best = None
    for st in range(12):
        v0 = np.concatenate([[rng.uniform(0.05, 0.4)], rng.normal(size=3) * 0.3, [0.0, math.pi / 2, math.pi / 2] + 0.1 * rng.normal(size=3)])
        sol = least_squares(res, v0, xtol=1e-15, ftol=1e-15, gtol=1e-15)
        if best is None or np.abs(sol.fun).max() < np.abs(best.fun).max(): best = sol
    th, b, Nf = unpack(best.x)
    if np.abs(best.fun).max() > 1e-9: fails += 1; continue
    M, g = metric(0.0, th, b, Nf)          # light: E^2 = p.K.p
    worst = max(worst, np.abs(g - Kt).max())
print("    %d of 20 rulers solved (table matched to 1e-9); light on the walk shows the ruler wanted to %.1e" % (20 - fails, worst)); OUT["J3"] = [20 - fails, worst]
json.dump(OUT, open(os.path.join(HERE, "res_frame.json"), "w"), indent=1)
