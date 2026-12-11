"""Run 1097 part 1: the cell's direction swinging in time (see lab_notes.md)."""
import math, json
import numpy as np
S0 = np.eye(2, dtype=complex); SX = np.array([[0, 1], [1, 0]], complex); SY = np.array([[0, -1j], [1j, 0]], complex); SZ = np.array([[1, 0], [0, -1]], complex)
SIG = (SX, SY, SZ); I4 = np.eye(4, dtype=complex); Z2 = np.zeros((2, 2)); TH = 0.25
rot = lambda G, a: math.cos(a) * I4 - 1j * math.sin(a) * G
part = lambda p, a: math.cos(p) * S0 - 1j * math.sin(p) * SIG[a]
def run(p, bs):
    w = part(p[0], 0) @ part(p[1], 1) @ part(p[2], 2); mv = np.block([[w, Z2], [Z2, w.conj().T]]); U = I4
    for t, b in enumerate(bs):
        s = 1 if t % 2 == 0 else -1; be = np.linalg.norm(b); B = rot(np.kron(SY, sum(b[i] * SIG[i] for i in range(3)) / be), s * be / 2) if be > 0 else I4
        U = B @ rot(np.kron(SX, S0), s * TH) @ B @ mv @ U
    return U
def energies(p, bs): E = -np.angle(np.linalg.eigvals(run(p, bs))) / len(bs); return np.sort(E)[2:]
def table(bs, h=None):
    h = h or 0.2 / len(bs); f = lambda p: float((energies(np.array(p, float), bs) ** 2).mean()); g = np.zeros((3, 3)); I = np.eye(3); M2 = f((0, 0, 0))
    for i in range(3): g[i, i] = (f(h * I[i]) + f(-h * I[i]) - 2 * M2) / (2 * h * h)
    for i, j in ((0, 1), (0, 2), (1, 2)): g[i, j] = g[j, i] = (f(h * (I[i] + I[j])) + f(-h * (I[i] + I[j])) - f(h * (I[i] - I[j])) - f(-h * (I[i] - I[j]))) / (8 * h * h)
    return g
rng = np.random.default_rng(8)
def split(bs): 
    L = len(bs); return max((lambda E: E[1] - E[0])(energies(0.5 / L * rng.uniform(-1, 1, 3), bs)) * L for _ in range(20))     # relative to the size of the energies probed
r1 = lambda b: math.sin(np.linalg.norm(b)) ** 2 * np.outer(b, b) / (b @ b)
def want(bs): return math.cos(TH) ** 2 * (np.eye(3) - sum(r1(b) for b in bs if b @ b > 0) / len(bs))
g0 = table([np.zeros(3)] * 2); print("no direction: table %s (cos^2 dwell = %.5f)" % (np.round(np.diag(g0), 5), math.cos(TH) ** 2)); OUT = {}
d = [0.2 * np.array([0.8, 0.5, -0.3]) / np.linalg.norm([0.8, 0.5, -0.3]), 0.22 * np.array([-0.3, 0.7, 0.6]) / np.linalg.norm([-0.3, 0.7, 0.6]), 0.18 * np.array([0.4, -0.5, 0.75]) / np.linalg.norm([0.4, -0.5, 0.75])]
cs = lambda T, t, ph=0.0: math.sqrt(2) * math.cos(2 * math.pi * (t + 0.5) / T + ph)
print("P1/P3. three parts at different rates")
for Ts in ((64, 32, 16), (128, 64, 32), (256, 128, 64), (16, 8, 4), (8, 4, 2)):
    L = max(Ts); bs = [sum(cs(Ts[k], t) * d[k] for k in range(3)) for t in range(L)]; g = table(bs); W = want(bs); sep = math.cos(TH) ** 2 * (np.eye(3) - sum(np.outer(x, x) for x in d))
    print("   periods %-14s table off the time-mean of the single tables by %.1e; off the three parts added (second order) by %.1e; parts are %.1e; spin states apart by %.0e (relative)" % (Ts, np.abs(g - W).max(), np.abs(g - sep).max(), 0.04, split(bs)), flush=True)
    OUT["P1_%s" % (Ts,)] = [float(np.abs(g - W).max()), float(np.abs(g - sep).max())]
print("P2. two parts at the same rate (period 64), phase apart")
for ph in (0.0, math.pi / 4, math.pi / 2, math.pi):
    bs = [cs(64, t) * d[0] + cs(64, t, ph) * d[1] for t in range(64)]; g = table(bs); sep = math.cos(TH) ** 2 * (np.eye(3) - np.outer(d[0], d[0]) - np.outer(d[1], d[1])); cross = -math.cos(TH) ** 2 * math.cos(ph) * (np.outer(d[0], d[1]) + np.outer(d[1], d[0]))
    print("   phase %.2f: off the two parts added by %.1e; off that plus cos(phase) x cross term by %.1e; time-mean of the single tables %.1e" % (ph, np.abs(g - sep).max(), np.abs(g - sep - cross).max(), np.abs(g - want(bs)).max()))
    OUT["P2_%.2f" % ph] = [float(np.abs(g - sep).max()), float(np.abs(g - sep - cross).max())]
json.dump(OUT, open("res_time.json", "w"), indent=1)
