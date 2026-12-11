"""Run 1086: the scan of run 1080 with two more places, between the three axis moves. usage: inside1086.py 1|2"""
import itertools, json, math, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); order = int(sys.argv[1])
S0 = np.eye(2, dtype=complex); SX = np.array([[0, 1], [1, 0]], complex); SY = np.array([[0, -1j], [1j, 0]], complex); SZ = np.array([[1, 0], [0, -1]], complex)
SIG = dict(o=S0, x=SX, y=SY, z=SZ); I4 = np.eye(4, dtype=complex)
GEN = [(t + s, np.kron(SIG[t], SIG[s])) for t in "oxyz" for s in "oxyz" if t + s != "oo"]
rot = lambda G, a: math.cos(a) * I4 - 1j * math.sin(a) * G
mu, dw = 0.3, 0.25; ANG = (0.2, 0.13, 0.31); SIGNS = ("par", "-par", "+", "-")
mh = rot(np.kron(SY, S0), mu / 2); DW = {s: rot(np.kron(SX, S0), s * dw) for s in (1, -1)}
def e(sig, q): return math.cos(q) * S0 - 1j * math.sin(q) * sig
def blk(w, v):
    Z = np.zeros((2, 2)); return np.block([[w, Z], [Z, v.conj().T]])
def move(p):
    ex, ey, ez = e(SX, p[0]), e(SY, p[1]), e(SZ, p[2])
    # the first half goes z, y, x; the second half x, y, z: third, second, first part of the move
    return (blk(ex, ez), blk(ey, ey), blk(ez, ex))
sgn = lambda kind, s: {"par": s, "-par": -s, "+": 1, "-": -1}[kind]
TURN = {}
for gi, (nm, G) in enumerate(GEN):
    for ai, a in enumerate(ANG):
        for f in (1, -1): TURN[gi, ai, f] = rot(G, f * a)
def W(turns, s, mv):
    """turns: list of (gen, place, sign kind), in order; the k-th has angle ANG[k]"""
    sl = [I4, I4, I4, I4, I4, I4]
    for (gi, pl, kind, ai) in turns: sl[pl] = TURN[gi, ai, sgn(kind, s)] @ sl[pl]
    Mx, My, Mz = mv
    # place 5: after the first part of the move (one half has gone z, the other x); place 4: after the second (y)
    return sl[3] @ mh @ sl[2] @ DW[s] @ sl[1] @ mh @ sl[0] @ Mx @ sl[4] @ My @ sl[5] @ Mz
def energies(turns, p):
    mv = move(p); ev = np.linalg.eigvals(W(turns, -1, mv) @ W(turns, 1, mv)); return np.sort(-np.angle(ev) / 2)[2:]
rng = np.random.default_rng(5); PS = rng.uniform(-1, 1, (3, 3))
def alike(turns):
    for p in PS:
        E = energies(turns, p)
        if abs(E[1] - E[0]) > 1e-9: return False
    for i in range(3):
        d = np.zeros(3); d[i] = 0.01
        if abs(energies(turns, d) - energies(turns, -d)).max() > 1e-9: return False
    return True
from scipy.optimize import minimize
def metric(turns, h=0.003):
    """momentum of least energy, the energy there, and the second slopes of E^2 there"""
    p0 = np.zeros(3)
    f = lambda d: float((energies(turns, p0 + np.array(d, float)) ** 2).mean()); M2 = f((0, 0, 0)); g = np.zeros((3, 3)); I = np.eye(3)
    for i in range(3): g[i, i] = (f(h * I[i]) + f(-h * I[i]) - 2 * M2) / (2 * h * h)
    for i, j in ((0, 1), (0, 2), (1, 2)):
        g[i, j] = g[j, i] = (f(h * (I[i] + I[j])) + f(-h * (I[i] + I[j])) - f(h * (I[i] - I[j])) - f(-h * (I[i] - I[j]))) / (8 * h * h)
    return math.sqrt(M2), g, p0
M0, g0, _ = metric([]); print("dwell alone: rest energy %.6f, E^2 per p^2 %s" % (M0, np.round(np.diag(g0), 6)), flush=True)
single = [(gi, pl, kind, 0) for gi in range(15) for pl in range(6) for kind in SIGNS]
second = single + [(gi, pl, kind, 1) for gi in range(15) for pl in range(6) for kind in SIGNS]
def combos():
    if order == 1:
        for a in single: yield [a]
    elif order == 2:
        for a in single:
            for b in second:
                if (a[:3] < b[:3] or a[1] == b[1]) and (a[1] >= 4 or b[1] >= 4): yield [a, b]
    elif order == 4:      # two pairs that each keep the spin states alike and change the ruler, one after the other
        good = []
        for a in single:
            for b in second:
                if (a[:3] < b[:3] or a[1] == b[1]) and alike([a, b]):
                    M, g, _ = metric([a, b])
                    if np.abs(g - g0).max() > 3e-5 or abs(M - M0) > 3e-5: good.append([a, b])
        print("pairs kept for order 4: %d" % len(good), flush=True)
        for A_ in good:
            for B_ in good: yield A_ + [(gi, pl, kind, ai + 1) for gi, pl, kind, ai in B_]
    else:
        base = [t[:3] for t in single if t[2] in ("par", "+")]
        for c in itertools.combinations_with_replacement(base, 3):
            for ang in ((0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0), (0, 1, 2)): yield [c[i] + (ang[i],) for i in range(3)]
n = 0; sig = {}; tol = 3e-5
show = lambda turns: " | ".join("%s place %d sign %s angle %.2f" % (GEN[a][0], b, c, ANG[d]) for a, b, c, d in turns)
for turns in combos():
    n += 1
    if not alike(turns): continue
    M, g, p0 = metric(turns); ev = np.linalg.eigvalsh(g - g0); gaps = np.diff(ev)
    kind = "nothing" if np.abs(ev).max() < tol else "alike in all" if gaps.max() < tol else "one direction" if gaps.min() < tol else "SEVERAL"
    key = (kind, tuple(np.round(ev, 4)), round(M - M0, 4), round(float(np.linalg.norm(p0)), 3))
    sig.setdefault(key, []).append(turns)
cnt = {}
for k, v in sig.items(): cnt[k[0]] = cnt.get(k[0], 0) + len(v)
print("order %d: %d combinations; both spin states alike in %d: %s" % (order, n, sum(cnt.values()), cnt))
for k in sorted(sig, key=lambda k: (k[0], -len(sig[k]))):
    if k[0] in ("SEVERAL", "one direction"):
        print("%s x%d: principal changes %s, least energy %+.4f, at momentum of size %.3f; e.g. %s" % (k[0], len(sig[k]), k[1], k[2], k[3], show(sig[k][0])))
json.dump(dict(n=n, counts=cnt, classes=[(list(map(str, k)), len(v), v[:6]) for k, v in sig.items() if k[0] != "nothing"]), open(os.path.join(HERE, "res_scan%d.json" % order), "w"))
