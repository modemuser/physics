"""Run 1092: a share for each part of the step: field and body on single waves (see lab_notes.md)."""
import math, json, itertools
import numpy as np
S0 = np.eye(2, dtype=complex); SX = np.array([[0, 1], [1, 0]], complex); SY = np.array([[0, -1j], [1j, 0]], complex); SZ = np.array([[1, 0], [0, -1]], complex)
SIG = (SX, SY, SZ); I4 = np.eye(4, dtype=complex); Z2 = np.zeros((2, 2))
rot = lambda G, a: math.cos(a) * I4 - 1j * math.sin(a) * G
OUT = {}
# ---- field
worst = 0.0
for om in ((0.9, 0.8, 1.0), (0.7, 0.95, 0.85)):
    for k in (np.array([0.02, 0.01, -0.015]), np.array([0.01, 0.02, 0.02])):
        c = np.prod([(1 - om[a]) + om[a] * math.cos(k[a]) for a in range(3)]); worst = max(worst, abs(math.acos(c) ** 2 / sum(om[a] * k[a] ** 2 for a in range(3)) - 1))
print("F1. field with three shares: omega^2 over the sum of omega_a k_a^2 differs from one by at most %.1e" % worst); OUT["F1"] = worst
# ---- body
def part(p, a): return math.cos(p) * S0 - 1j * math.sin(p) * SIG[a]
def two_steps(p, mu, th0, th, pat):
    A = [np.block([[part(p[2], 2), Z2], [Z2, part(p[0], 0).conj().T]]), np.block([[part(p[1], 1), Z2], [Z2, part(p[1], 1).conj().T]]), np.block([[part(p[0], 0), Z2], [Z2, part(p[2], 2).conj().T]])]
    mh = rot(np.kron(SY, S0), mu / 2); X = np.kron(SX, S0)
    def W(s):
        m = I4
        for k in range(3): m = rot(X, s * pat[k] * th[k]) @ A[k] @ m
        return mh @ rot(X, s * th0) @ mh @ m
    return W(-1) @ W(+1)
def energies(p, mu, th0, th, pat): return np.sort(-np.angle(np.linalg.eigvals(two_steps(p, mu, th0, th, pat))) / 2)[2:]
def table(mu, th0, th, pat, h=0.004):
    f = lambda p: float((energies(np.array(p, float), mu, th0, th, pat) ** 2).mean()); M2 = f((0, 0, 0)); g = np.zeros((3, 3)); I = np.eye(3)
    for i in range(3): g[i, i] = (f(h * I[i]) + f(-h * I[i]) - 2 * M2) / (2 * h * h)
    for i, j in ((0, 1), (0, 2), (1, 2)): g[i, j] = g[j, i] = (f(h * (I[i] + I[j])) + f(-h * (I[i] + I[j])) - f(h * (I[i] - I[j])) - f(-h * (I[i] - I[j]))) / (8 * h * h)
    return math.sqrt(M2), g
rng = np.random.default_rng(5)
for pat in ((1, 1, 1), (1, -1, 1), (1, 1, -1), (-1, 1, 1)):
    print("sign pattern %s" % (pat,))
    for mu in (0.0, 0.3):
        for th in ((0.3, 0.0, 0.0), (0.0, 0.3, 0.0), (0.0, 0.0, 0.3), (0.3, 0.0, 0.3), (0.3, 0.2, 0.1)):
            M, g = table(mu, 0.0, th, pat); split = max((lambda E: E[1] - E[0])(energies(rng.uniform(-1, 1, 3), mu, 0.0, th, pat)) for _ in range(20))
            off = max(abs(g[0, 1]), abs(g[0, 2]), abs(g[1, 2]))
            print("   mass %.1f dwells %s: rest %.5f; lengths x,y,z %s; largest off-diagonal %.1e; spin states split by %.1e" % (mu, th, M, np.round(np.diag(g), 5), off, split))
            OUT["%s_%s_%s" % (pat, mu, th)] = [M, np.diag(g).tolist(), off, split]
json.dump(OUT, open("res.json", "w"), indent=1)
