"""Run 1094: two directions at one site: the dwell's and the middle part's (see lab_notes.md)."""
import math, json
import numpy as np
from scipy.optimize import least_squares
S0 = np.eye(2, dtype=complex); SX = np.array([[0, 1], [1, 0]], complex); SY = np.array([[0, -1j], [1j, 0]], complex); SZ = np.array([[1, 0], [0, -1]], complex)
SIG = (SX, SY, SZ); I4 = np.eye(4, dtype=complex); Z2 = np.zeros((2, 2))
rot = lambda G, a: math.cos(a) * I4 - 1j * math.sin(a) * G
part = lambda p, a: math.cos(p) * S0 - 1j * math.sin(p) * SIG[a]
Yk = lambda v: sum(v[i] * np.kron(SY, SIG[i]) for i in range(3))
def two_steps(p, mu, th, b, b2, fy):
    """b: the dwell's direction (3 numbers); b2: (x, z) of the middle part's direction; fy: y's own turn"""
    A = [np.block([[part(p[2], 2), Z2], [Z2, part(p[0], 0).conj().T]]), np.block([[part(p[1], 1), Z2], [Z2, part(p[1], 1).conj().T]]), np.block([[part(p[0], 0), Z2], [Z2, part(p[2], 2).conj().T]])]
    mh = rot(np.kron(SY, S0), mu / 2); be = np.linalg.norm(b); be2 = np.linalg.norm(b2)
    B = lambda s: rot(Yk(b / be), s * be / 2) if be > 0 else I4
    G2 = Yk(np.array([b2[0], 0, b2[1]]) / be2) if be2 > 0 else None; Gy = Yk(np.array([0, 1.0, 0]))
    R2 = lambda s: rot(G2, s * be2) if be2 > 0 else I4
    W = lambda s: mh @ B(s) @ rot(np.kron(SX, S0), s * th) @ B(s) @ mh @ A[2] @ R2(s) @ rot(Gy, -s * fy) @ A[1] @ rot(Gy, s * fy) @ R2(s) @ A[0]
    return W(-1) @ W(+1)
def energies(p, *a): return np.sort(-np.angle(np.linalg.eigvals(two_steps(p, *a))) / 2)[2:]
def table(*a, h=0.004):
    f = lambda p: float((energies(np.array(p, float), *a) ** 2).mean()); M2 = f((0, 0, 0)); g = np.zeros((3, 3)); I = np.eye(3)
    for i in range(3): g[i, i] = (f(h * I[i]) + f(-h * I[i]) - 2 * M2) / (2 * h * h)
    for i, j in ((0, 1), (0, 2), (1, 2)): g[i, j] = g[j, i] = (f(h * (I[i] + I[j])) + f(-h * (I[i] + I[j])) - f(h * (I[i] - I[j])) - f(-h * (I[i] - I[j]))) / (8 * h * h)
    return math.sqrt(max(M2, 0)), g
rng = np.random.default_rng(6); PS = rng.uniform(-1, 1, (20, 3)); split = lambda *a: max((lambda E: E[1] - E[0])(energies(p, *a)) for p in PS); OUT = {}
print("U1/U2. both directions on")
for sc in (0.05, 0.1, 0.2, 0.4):
    b = sc * np.array([0.6, 0.9, -0.5]); b2 = sc * np.array([0.5, 0.7]); th = 0.2; be = np.linalg.norm(b); be2 = np.linalg.norm(b2); v2 = np.array([b2[0], 0, b2[1]]) / be2
    M, g = table(0.0, th, b, b2, 0.0); want = math.cos(th) ** 2 * (np.eye(3) - math.sin(be) ** 2 * np.outer(b, b) / be ** 2 - math.sin(2 * be2) ** 2 * np.outer(v2, v2))
    print("   angles x %.2f: table against the sum of the two rank-one parts: at most %.1e (the parts are %.1e); split light %.0e, mass 0.3 %.0e" % (sc, np.abs(g - want).max(), max(math.sin(be) ** 2, math.sin(2 * be2) ** 2), split(0.0, th, b, b2, 0.0), split(0.3, th, b, b2, 0.0)))
    OUT["U1_%s" % sc] = [float(np.abs(g - want).max()), float(split(0.0, th, b, b2, 0.0)), float(split(0.3, th, b, b2, 0.0))]
print("U3. random slowing rulers, no frame")
ok = 0; worst = 0.0; ws = 0.0
for trial in range(10):
    R, _ = np.linalg.qr(rng.normal(size=(3, 3))); Kt = R @ np.diag(1 - rng.uniform(0.02, 0.2, 3)) @ R.T
    res = lambda v: (table(0.0, v[0], v[1:4], v[4:6], v[6], h=0.01)[1] - Kt)[np.triu_indices(3)]
    best = None
    for st in range(8):
        v0 = np.concatenate([[rng.uniform(0.1, 0.4)], rng.normal(size=3) * 0.3, rng.normal(size=2) * 0.15, [rng.normal() * 0.1]])
        sol = least_squares(res, v0, xtol=1e-14, ftol=1e-14, gtol=1e-14)
        if best is None or np.abs(sol.fun).max() < np.abs(best.fun).max(): best = sol
        if np.abs(best.fun).max() < 1e-9: break
    v = best.x; err = np.abs(table(0.0, v[0], v[1:4], v[4:6], v[6])[1] - Kt).max(); sp = max(split(0.0, v[0], v[1:4], v[4:6], v[6]), split(0.3, v[0], v[1:4], v[4:6], v[6]))
    ok += err < 1e-5; worst = max(worst, err) if err < 1e-5 else worst; ws = max(ws, sp)
    print("   ruler %d: table matched to %.1e; split (light or mass 0.3) %.0e; dwell %.3f, |b| %.3f, |b'| %.3f, y's turn %.3f" % (trial, err, sp, v[0], np.linalg.norm(v[1:4]), np.linalg.norm(v[4:6]), v[6]), flush=True)
print("   %d of 10 solved; worst match among those %.1e; largest split %.0e" % (ok, worst, ws)); OUT["U3"] = [int(ok), worst, ws]
json.dump(OUT, open("res.json", "w"), indent=1)
