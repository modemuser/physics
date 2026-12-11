"""Run 1087: the frame of the move changing from site to site along x (see lab_notes.md)."""
import json, math, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
S0 = np.eye(2, dtype=complex); SX = np.array([[0, 1], [1, 0]], complex); SY = np.array([[0, -1j], [1j, 0]], complex); SZ = np.array([[1, 0], [0, -1]], complex)
SIG = (SX, SY, SZ); I4 = np.eye(4, dtype=complex); mu, dw = 0.3, 0.25
rot4 = lambda G, a: math.cos(a) * I4 - 1j * math.sin(a) * G
sd = lambda n: sum(n[i] * SIG[i] for i in range(3))
ex = lambda n, q: math.cos(q) * S0 - 1j * math.sin(q) * sd(n)
def turn_to(n):
    """the turn of the spin that takes sigma_x to n.sigma"""
    n = np.array(n, float); k = np.cross([1.0, 0, 0], n); s = np.linalg.norm(k)
    if s < 1e-14: return S0
    a = math.atan2(s, n[0]); k = k / s
    return math.cos(a / 2) * S0 - 1j * math.sin(a / 2) * sd(k)
def step(p, frames):
    """frames[j]: 3 x 3, rows the directions of the x, y and z parts of the move at site j"""
    L = len(frames); Pp = (S0 + SX) / 2; Pm = (S0 - SX) / 2; sh = np.roll(np.eye(L), 1, axis=0) * np.exp(-1j * p[0])
    Xs = np.kron(sh, Pp) + np.kron(sh.conj().T, Pm)
    R = np.zeros((2 * L, 2 * L), complex); Aj = np.zeros((2 * L, 2 * L), complex)
    for j in range(L):
        R[2 * j:2 * j + 2, 2 * j:2 * j + 2] = turn_to(frames[j][0])
        Aj[2 * j:2 * j + 2, 2 * j:2 * j + 2] = ex(frames[j][1], p[1]) @ ex(frames[j][2], p[2])
    movP = R @ Xs @ R.conj().T @ Aj; movM = movP.conj().T
    Z = np.zeros((2 * L, 2 * L)); blk = np.block([[movP, Z], [Z, movM]]); perm = []
    for j in range(L): perm += [2 * j, 2 * j + 1, 2 * L + 2 * j, 2 * L + 2 * j + 1]
    mv = blk[np.ix_(perm, perm)]; mh = rot4(np.kron(SY, S0), mu / 2); Fl = np.zeros((4 * L, 4 * L), complex)
    for j in range(L):
        s = 1 if j % 2 == 0 else -1
        Fl[4 * j:4 * j + 4, 4 * j:4 * j + 4] = mh @ rot4(np.kron(SX, S0), s * dw) @ mh
    return Fl @ mv
def energies(p, frames):
    L = len(frames); w, v = np.linalg.eig(step(np.array(p, float), frames)); E = -np.angle(w); v = v.reshape(L, 4, -1)
    smooth = (np.abs(v.sum(axis=0)) ** 2).sum(axis=0) + (np.abs((v * np.array([1, -1] * (L // 2))[:, None, None]).sum(axis=0)) ** 2).sum(axis=0)
    ok = np.nonzero((E > 0) & (E < 1.2))[0]; ok = ok[np.argsort(-smooth[ok])][:2]
    return np.sort(E[ok])
def metric(frames, h):
    f = lambda p: float((energies(p, frames) ** 2).mean()); M2 = f((0, 0, 0)); g = np.zeros((3, 3)); I = np.eye(3)
    for i in range(3): g[i, i] = (f(h * I[i]) + f(-h * I[i]) - 2 * M2) / (2 * h * h)
    for i, j in ((0, 1), (0, 2), (1, 2)):
        g[i, j] = g[j, i] = (f(h * (I[i] + I[j])) + f(-h * (I[i] + I[j])) - f(h * (I[i] - I[j])) - f(-h * (I[i] - I[j]))) / (8 * h * h)
    sp = max(abs(np.diff(energies(h * np.array(d, float), frames))[0]) for d in ((1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1), (1, -2, 0.5)))
    return math.sqrt(M2), g, sp
Er = math.asin(math.cos(dw) * math.sin(mu)); FAC = 2 * Er * math.cos(dw) ** 2 * math.cos(mu) ** 2 / math.sin(2 * Er); OUT = {}
def law(p, Nf):
    w = S0
    for a in range(3): w = w @ ex(Nf[a], p[a])
    r = (np.trace(w) / 2).real
    return math.asin(math.cos(dw) * math.sqrt(1 - (math.cos(mu) * r) ** 2))
rng = np.random.default_rng(3)
# V0
w0 = 0.0
for _ in range(20):
    Nf = np.eye(3) + 0.3 * rng.normal(size=(3, 3)); Nf /= np.linalg.norm(Nf, axis=1)[:, None]; p = rng.uniform(-0.6, 0.6, 3)
    w0 = max(w0, abs(energies(p, [Nf] * 4).mean() - law(p, Nf)))
print("V0. the same frame at every site, 20 random frames and momenta: phase against the law, at most %.1e" % w0); OUT["V0"] = w0
# V3
frames = []
for j in range(8):
    Nf = np.eye(3) + 0.5 * rng.normal(size=(3, 3)); frames.append(Nf / np.linalg.norm(Nf, axis=1)[:, None])
U = step(rng.uniform(-1, 1, 3), frames); print("V3. a random frame at each of 8 sites: step times its adjoint, less one: %.1e" % np.abs(U.conj().T @ U - np.eye(32)).max()); OUT["V3"] = float(np.abs(U.conj().T @ U - np.eye(32)).max())
M0, g0, _ = metric([np.eye(3)] * 4, 0.01)
print("no tilt: rest energy %.6f, E^2 per p^2 %.6f (the law's factor %.6f)" % (M0, g0[0, 0], FAC))
phi0, phi1 = 0.2, 0.15
for name, which in (("V1. y towards z", "yz"), ("V2. x towards y", "xy")):
    print("%s, angle %.2f + %.2f cos(2 pi x / L)" % (name, phi0, phi1))
    for Lp in (4, 8, 16, 32):
        frames = []; ms = 0.0
        for j in range(Lp):
            ph = phi0 + phi1 * math.cos(2 * math.pi * (j + 0.5) / Lp); Nf = np.eye(3); ms += math.sin(ph) / Lp
            if which == "yz": Nf[1] = [0, math.cos(ph), math.sin(ph)]
            else: Nf[0] = [math.cos(ph), math.sin(ph), 0]
            frames.append(Nf)
        M, g, sp = metric(frames, min(0.01, 0.04 / Lp)); i, j = (1, 2) if which == "yz" else (0, 1); d = g - g0; rest = d.copy(); rest[i, j] = rest[j, i] = 0
        print("   L %2d: that part of E^2 per p^2 %.5f; mean of sin(angle) x factor %.5f (ratio %.4f); largest other change %.1e; rest energy %+.1e; spin states differ by %.1e"
              % (Lp, g[i, j], FAC * ms, g[i, j] / (FAC * ms), np.abs(rest).max(), M - M0, sp), flush=True)
        OUT["%s_%d" % (which, Lp)] = [float(g[i, j]), FAC * ms, float(np.abs(rest).max()), M - M0, float(sp)]
# W: what a body writes into a uniform tilt
print("W. minus the slope of the energy in the angle (uniform tilt y towards z), against -F p_y p_z cos(angle)/E")
ww = 0.0
for _ in range(6):
    ph = rng.uniform(-0.3, 0.3); p = 0.05 * rng.normal(size=3); hh = 1e-5
    fr = lambda a: [np.array([[1, 0, 0], [0, math.cos(a), math.sin(a)], [0, 0, 1.0]])] * 4
    E0 = energies(p, fr(ph)).mean(); slope = (energies(p, fr(ph + hh)).mean() - energies(p, fr(ph - hh)).mean()) / (2 * hh); pred = FAC * p[1] * p[2] * math.cos(ph) / E0
    ww = max(ww, abs(slope / pred - 1)); print("   angle %+.3f, p %s: slope %+.4e, by hand %+.4e" % (ph, np.round(p, 3), slope, pred))
print("   largest relative difference %.1e (long waves: the difference is of the order of p^2)" % ww); OUT["W"] = ww
json.dump(OUT, open(os.path.join(HERE, "res_vary.json"), "w"), indent=1)
