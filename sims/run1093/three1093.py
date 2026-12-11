"""Run 1093 follow-up: three turns of the direction's kind round the middle part of the move."""
import math, itertools, json
import numpy as np
S0 = np.eye(2, dtype=complex); SX = np.array([[0, 1], [1, 0]], complex); SY = np.array([[0, -1j], [1j, 0]], complex); SZ = np.array([[1, 0], [0, -1]], complex)
SIG = (SX, SY, SZ); I4 = np.eye(4, dtype=complex); Z2 = np.zeros((2, 2))
rot = lambda G, a: math.cos(a) * I4 - 1j * math.sin(a) * G
part = lambda p, a: math.cos(p) * S0 - 1j * math.sin(p) * SIG[a]
Y = lambda a: np.kron(SY, SIG[a])
def two_steps(p, mu, pre, post, th=0.0):
    A = [np.block([[part(p[2], 2), Z2], [Z2, part(p[0], 0).conj().T]]), np.block([[part(p[1], 1), Z2], [Z2, part(p[1], 1).conj().T]]), np.block([[part(p[0], 0), Z2], [Z2, part(p[2], 2).conj().T]])]
    mh = rot(np.kron(SY, S0), mu / 2)
    W = lambda s: mh @ rot(np.kron(SX, S0), s * th) @ mh @ A[2] @ post(s) @ A[1] @ pre(s) @ A[0]
    return W(-1) @ W(+1)
def energies(p, mu, pre, post, th=0.0): return np.sort(-np.angle(np.linalg.eigvals(two_steps(p, mu, pre, post, th))) / 2)[2:]
def table(mu, pre, post, th=0.0, h=0.004):
    f = lambda p: float((energies(np.array(p, float), mu, pre, post, th) ** 2).mean()); M2 = f((0, 0, 0)); g = np.zeros((3, 3)); I = np.eye(3)
    for i in range(3): g[i, i] = (f(h * I[i]) + f(-h * I[i]) - 2 * M2) / (2 * h * h)
    for i, j in ((0, 1), (0, 2), (1, 2)): g[i, j] = g[j, i] = (f(h * (I[i] + I[j])) + f(-h * (I[i] + I[j])) - f(h * (I[i] - I[j])) - f(-h * (I[i] - I[j]))) / (8 * h * h)
    return math.sqrt(max(M2, 0)), g
rng = np.random.default_rng(4); PS = rng.uniform(-1, 1, (20, 3)); split = lambda mu, pre, post, th=0.0: max((lambda E: E[1] - E[0])(energies(p, mu, pre, post, th)) for p in PS)
print("T1. one turn about a general direction")
for b in (np.array([0.2, 0.1, -0.15]), np.array([0.25, 0.0, 0.2])):
    beta = np.linalg.norm(b); bh = b / beta; G1 = sum(bh[i] * Y(i) for i in range(3)); bf = bh * np.array([1, -1, 1]); G2 = sum(bf[i] * Y(i) for i in range(3))
    pre = lambda s: rot(G1, s * beta); post = lambda s: rot(G2, s * beta); M, g = table(0.0, pre, post); want = np.eye(3) - math.sin(2 * beta) ** 2 * np.outer(bh, bh)
    print("   b = %s: table\n%s\n   against 1 - sin^2(2 beta) b b^T: at most %.1e; split light %.0e, mass 0.3 %.0e" % (b, np.round(g, 5), np.abs(g - want).max(), split(0.0, pre, post), split(0.3, pre, post)))
print("T2. three turns in a row (x, y, z kinds), every order")
ang = (0.2, 0.1, 0.15); want = np.array([math.cos(2 * a) ** 2 for a in ang])
for order in itertools.permutations(range(3)):
    def pre(s, order=order):
        m = I4
        for a in order: m = rot(Y(a), s * ang[a]) @ m
        return m
    def post(s, order=order):
        m = I4
        for a in reversed(order): m = rot(Y(a), s * ang[a] * (-1 if a == 1 else 1)) @ m
        return m
    M, g = table(0.0, pre, post); off = max(abs(g[0, 1]), abs(g[0, 2]), abs(g[1, 2])); M3, g3 = table(0.3, pre, post)
    print("   order %s: lengths %s (wanted %s); off-diagonal %.1e; split light %.0e, mass %.0e; rest with mass %.5f" % (order, np.round(np.diag(g), 5), np.round(want, 5), off, split(0.0, pre, post), split(0.3, pre, post), M3))
