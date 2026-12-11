"""Run 1040: the tetrahedra as a quaternion (see lab_notes.md)."""
import itertools, json, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}
STEPS = list(itertools.product((1, -1), repeat=3)); E8 = np.array(STEPS, float); chi = E8[:, 0] * E8[:, 1] * E8[:, 2]


def qmul(a, b):
    w1, x1, y1, z1 = a; w2, x2, y2, z2 = b
    return np.array([w1 * w2 - x1 * x2 - y1 * y2 - z1 * z2, w1 * x2 + x1 * w2 + y1 * z2 - z1 * y2, w1 * y2 - x1 * z2 + y1 * w2 + z1 * x2, w1 * z2 + x1 * y2 - y1 * x2 + z1 * w2])


key = lambda q: tuple(np.round(q * 2).astype(int))
qe = {e: np.array([1, *e]) / 2 for e in STEPS}
group = [np.array(v, float) for v in ([s * np.eye(4)[i] for i in range(4) for s in (1, -1)])] + [s * q for q in qe.values() for s in (1, -1)]
keys = {key(g) for g in group}
closed = all(key(qmul(a, b)) in keys for a in group for b in group)
back = max(np.abs(qmul(qe[e], qe[tuple(-c for c in e)]) - np.array([1, 0, 0, 0])).max() for e in STEPS)
conj = lambda q: q * np.array([1, -1, -1, -1])
cls_ok = True; cls_sizes = set()
for e in STEPS:
    orbit = {key(qmul(qmul(g, qe[e]), conj(g))) for g in group}
    cls_sizes.add(len(orbit)); cls_ok &= all(k[0] == 1 and k[1] * k[2] * k[3] == chi[STEPS.index(e)] for k in orbit)
third = max(np.abs(qmul(qmul(qe[e], qe[e]), qe[e]) + np.array([1, 0, 0, 0])).max() for e in STEPS)
OUT["Q1"] = dict(n=len(keys), closed=bool(closed), back=float(back), classes=bool(cls_ok), sizes=sorted(cls_sizes), cube=float(third))
print("Q1: %d elements, closed: %s; q_e q_{-e} = 1: %.1e; q_e^3 = -1: %.1e; turning a link by the 24 stays in its four: %s (class sizes %s)" % (len(keys), closed, back, third, cls_ok, sorted(cls_sizes)))

# Q2, Q3 on the link amplitudes
R8 = np.zeros((8, 8))
for i, e in enumerate(STEPS):
    R8[i, STEPS.index(tuple(-c for c in e))] = 1
X = np.diag(chi).astype(complex); I8 = np.eye(8); P0 = np.full((8, 8), 1 / 8); P3 = np.outer(chi, chi) / 8; G = 2 * (P0 + P3) - I8
rng = np.random.default_rng(41); w2 = 0.0; w3 = 0.0; w3b = 0.0
for _ in range(300):
    p = rng.uniform(-1.5, 1.5, 3); A = np.diag(np.exp(1j * E8 @ p)) @ R8
    i_, j_, k_ = 1j * X, 1j * A, X @ A
    w2 = max(w2, *(np.abs(u @ u + I8).max() for u in (i_, j_, k_)), np.abs(i_ @ j_ + k_).max(), np.abs(i_ @ j_ + j_ @ i_).max(), np.abs(j_ @ k_ + k_ @ j_).max(), np.abs(i_ @ k_ + k_ @ i_).max(),
             np.abs(j_ @ k_ + i_).max(), np.abs(k_ @ i_ + j_).max())
    q = rng.standard_normal(4); q /= np.linalg.norm(q); Q = q[0] * I8 - q[1] * i_ - q[2] * j_ + q[3] * k_
    ev = np.linalg.eigvals(A @ G @ Q); w3b = max(w3b, np.abs(np.abs(ev) - 1).max()); ph = np.angle(ev)
    c = np.cos(p).prod(); s = np.sin(p).prod(); sn2 = 1 - (c * c + s * s); E = np.arcsin(np.sqrt((q[0] ** 2 + q[1] ** 2) * sn2 + q[2] ** 2))
    w3 = max(w3, min(np.abs(np.abs(np.sin(ph)) - np.sin(E))))
OUT["Q2"] = float(w2); OUT["Q3"] = float(w3)
print("Q2: iX, iA, XA: squares -1, anticommute, products in a circle (with the signs (iX)(iA) = -XA, (iA)(XA) = -iX, (XA)(iX) = -iA): %.1e" % w2)
print("Q3: step = A Gamma Q, random unit Q: |sin E| against sqrt((q0^2 + qX^2) sin^2 nu0 + qA^2): %.1e; sizes kept %.1e" % (w3, w3b))

# Q4: the body's move as three axis moves with thirds of a turn
SX = np.array([[0, 1], [1, 0]], complex); SY = np.array([[0, -1j], [1j, 0]], complex); SZ = np.array([[1, 0], [0, -1]], complex); I2 = np.eye(2)
ex = lambda sg, a: np.cos(a) * I2 - 1j * np.sin(a) * sg
qd = (I2 - 1j * (SX + SY + SZ)) / 2                                   # the link (1,1,1) as a turn: a third about the body diagonal
print("Q4: q sigma_x q^-1 = sigma_y? %.1e  (and y -> z, z -> x: %.1e %.1e)" % (np.abs(qd @ SX @ qd.conj().T - SY).max(), np.abs(qd @ SY @ qd.conj().T - SZ).max(), np.abs(qd @ SZ @ qd.conj().T - SX).max()))
best = {}
for name, turn in (("q", qd), ("q^-1", qd.conj().T)):
    for ax_name, ax in (("x", SX), ("y", SY), ("z", SZ)):
        for sign in (1, -1):
            w = 0.0; wm = 0.0
            for _ in range(50):
                p = rng.uniform(-np.pi, np.pi, 3)
                W = ex(SX, p[0]) @ ex(SY, p[1]) @ ex(SZ, p[2]); Wm = ex(SZ, p[2]) @ ex(SY, p[1]) @ ex(SX, p[0])
                for order in itertools.permutations(range(3)):
                    pass
                T = sign * ex(ax, p[0]) @ turn @ ex(ax, p[1]) @ turn @ ex(ax, p[2]) @ turn
                w = max(w, np.abs(T - W).max()); wm = max(wm, np.abs(T - Wm).max())
            best[f"{sign:+d} M_{ax_name}(px) {name} M_{ax_name}(py) {name} M_{ax_name}(pz) {name}"] = (float(w), float(wm))
for k, (a, b) in best.items():
    if min(a, b) < 1e-10:
        print("   %s = %s: %.1e" % (k, "the body's move" if a < b else "the mirror image's move", min(a, b)))
# with the momenta in other orders
found = []
for name, turn in (("q", qd), ("q^-1", qd.conj().T)):
    for ax_name, ax in (("x", SX), ("y", SY), ("z", SZ)):
        for order in itertools.permutations(range(3)):
            for sign in (1, -1):
                w = wm = 0.0
                for _ in range(30):
                    p = rng.uniform(-np.pi, np.pi, 3); W = ex(SX, p[0]) @ ex(SY, p[1]) @ ex(SZ, p[2]); Wm = ex(SZ, p[2]) @ ex(SY, p[1]) @ ex(SX, p[0])
                    T = sign * ex(ax, p[order[0]]) @ turn @ ex(ax, p[order[1]]) @ turn @ ex(ax, p[order[2]]) @ turn
                    w = max(w, np.abs(T - W).max()); wm = max(wm, np.abs(T - Wm).max())
                if min(w, wm) < 1e-10:
                    found.append((sign, ax_name, name, "xyz"[order[0]] + "xyz"[order[1]] + "xyz"[order[2]], "body" if w < wm else "mirror", float(min(w, wm))))
for f in found:
    print("   %+d x [M_%s(p_%s) %s] [M_%s(p_%s) %s] [M_%s(p_%s) %s] = the %s's move (%.1e)" % (f[0], f[1], f[3][0], f[2], f[1], f[3][1], f[2], f[1], f[3][2], f[2], f[4], f[5]))
OUT["Q4"] = found
json.dump(OUT, open(os.path.join(HERE, "res_quat.json"), "w"), indent=1)
