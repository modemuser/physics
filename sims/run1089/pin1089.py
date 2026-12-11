"""Run 1089: the sizes of run 1088 against the law averaged over the packet and against rays (see lab_notes.md)."""
import json, math, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
S0 = np.eye(2, dtype=complex); SX = np.array([[0, 1], [1, 0]], complex); SY = np.array([[0, -1j], [1j, 0]], complex); SZ = np.array([[1, 0], [0, -1]], complex)
I4 = np.eye(4, dtype=complex); bg, m = 0.02, 0.3; u = bg / 2; mu = m * (1 + u) ** 2; cth = (1 - u) / (1 + u) / (1 + u) ** 2; th = math.acos(cth)
rot4 = lambda G, a: math.cos(a) * I4 - 1j * math.sin(a) * G
e = lambda sig, q: math.cos(q) * S0 - 1j * math.sin(q) * sig
def blk(a, b): Z = np.zeros((2, 2)); return np.block([[a, Z], [Z, b]])
G = np.kron(S0, SX) / 2
def parts(p, phi):
    S1 = blk(e(SZ, p[2]), e(SX, p[0]).conj().T); S2 = blk(e(SY, p[1]), e(SY, p[1]).conj().T); S3 = blk(e(SX, p[0]), e(SZ, p[2]).conj().T)
    R = rot4(np.kron(S0, SX), phi / 2); mh = rot4(np.kron(SY, S0), mu / 2)
    Fl = lambda s: mh @ rot4(np.kron(SX, S0), s * th) @ mh
    return S1, S2, S3, R, Fl
def W(p, phi, s):
    S1, S2, S3, R, Fl = parts(p, phi); return Fl(s) @ S3 @ R @ S2 @ R.conj().T @ S1
def state(p, phi):
    T = W(p, phi, -1) @ W(p, phi, +1); w, v = np.linalg.eig(T); E = -np.angle(w) / 2
    return E, v
def Epos(p, phi):
    E, v = state(p, phi); return float(E[E > 0].mean())
def written(p, phi, uvec):
    S1, S2, S3, R, Fl = parts(p, phi); out = []; psi = uvec
    for s in (+1, -1):
        a = R.conj().T @ S1 @ psi; b = S2 @ a
        out.append(float(np.real(np.vdot(a, G @ a) - np.vdot(b, G @ b)))); psi = W(p, phi, s) @ psi
    return out
rng = np.random.default_rng(0); OUT = {}
# P1
worst = 0.0; wob = 0.0
for _ in range(200):
    p = rng.uniform(-1.2, 1.2, 3); phi = rng.uniform(-0.3, 0.3); E, v = state(p, phi); k = int(np.argmax(E)); uvec = v[:, k] / np.linalg.norm(v[:, k])
    a = written(p, phi, uvec); h = 1e-6; slope = (Epos(p, phi + h) - Epos(p, phi - h)) / (2 * h)
    worst = max(worst, abs((a[0] + a[1]) / 2 + slope)); wob = max(wob, abs(a[0] - a[1]) / (abs(slope) + 1e-12))
print("P1. 200 single waves: mean of what is written at the two steps plus the slope of the phase: at most %.1e; the two steps differ by up to %.2f of the slope" % (worst, wob)); OUT["P1"] = [worst, wob]
# the slope as a function of momentum, and the packet's average
def slope_of(p, phi, h=1e-5): return (Epos(p, phi + h) - Epos(p, phi - h)) / (2 * h)
p0 = np.array([0.0, 0.3, 0.25]); wd = 5.0; sp = 1 / (2 * wd)
def packet_mean(f, n=4000, seed=1):
    r = np.random.default_rng(seed); ps = p0 + sp * r.standard_normal((n // 2, 3)); ps = np.concatenate([ps, 2 * p0 - ps])
    return float(np.mean([f(p) for p in ps]))
for phi, lat in ((0.10, -0.12349), (0.0, -0.12822)):
    avg = packet_mean(lambda p: -slope_of(p, phi)); one = -slope_of(p0, phi)
    print("P2. tilt %.2f: minus the slope at the central momentum %+.5f; averaged over the packet %+.5f; run 1088 wrote %+.5f (over the average: %.4f)" % (phi, one, avg, lat, lat / avg))
    OUT["P2_%g" % phi] = [one, avg, lat]
# P3, P4: rays
def vel(p, h=1e-5):
    return np.array([(Epos(p + h * np.eye(3)[i], 0.0) - Epos(p - h * np.eye(3)[i], 0.0)) / (2 * h) for i in range(3)])
def rays(pc, cen, T=30, n=4000, seed=2):
    r = np.random.default_rng(seed); dx = wd * r.standard_normal((n // 2, 3)); dp = sp * r.standard_normal((n // 2, 3))
    X = np.concatenate([dx, -dx, dx, -dx]); Pm = np.concatenate([pc + dp, pc - dp, pc - dp, pc + dp]); P0 = Pm.copy(); w2 = 64.5; cen = np.array(cen, float)
    V = np.array([vel(p) for p in Pm]); S = np.array([slope_of(p, 0.0) for p in Pm])
    for t in range(T):
        d = X - cen; phi = 0.05 * np.exp(-(d ** 2).sum(axis=1) / (2 * w2)); grad = -d / w2 * phi[:, None]
        Pm = Pm - S[:, None] * grad; X = X + V
    return (Pm - P0).mean(axis=0)
for name, cen, lat in (("bump beside along x", (8, 0, 0), (0.00322, 0.00267)), ("bump ahead and to the side", (0, -2, 10), (0.00446, -0.00245))):
    gn = rays(p0, cen)
    print("P3. %s: rays gain %s; run 1088's body gained y %+.5f z %+.5f; lattice over rays: y %.3f z %.3f" % (name, np.array2string(gn, precision=5), lat[0], lat[1], lat[0] / gn[1], lat[1] / gn[2]), flush=True)
    OUT["P3_" + name] = [gn.tolist(), list(lat)]
gn = rays(np.zeros(3), (8, 0, 0)); print("P4. a body at rest, bump beside along x: rays gain %s; run 1088's body gained (1.25e-05, 1.69e-05, 4.2e-07)" % np.array2string(gn, precision=7)); OUT["P4"] = gn.tolist()
json.dump(OUT, open(os.path.join(HERE, "res_pin.json"), "w"), indent=1)
