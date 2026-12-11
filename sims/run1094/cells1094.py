"""Run 1094, second follow-up: one direction per step of the pair."""
import math, numpy as np
src = open("two1094.py").read().split('print("U1/U2')[0]; exec(src)
def pair(p, mu, th, b1, b2):
    A = np.block([[part(p[0], 0) @ part(p[1], 1) @ part(p[2], 2), Z2], [Z2, (part(p[0], 0) @ part(p[1], 1) @ part(p[2], 2)).conj().T]]); mh = rot(np.kron(SY, S0), mu / 2)
    def W(s, b):
        be = np.linalg.norm(b); B = rot(Yk(b / be), s * be / 2) if be > 0 else I4
        return mh @ B @ rot(np.kron(SX, S0), s * th) @ B @ mh @ A
    return W(-1, b1) @ W(+1, b2)
en = lambda p, *a: np.sort(-np.angle(np.linalg.eigvals(pair(p, *a))) / 2)[2:]
def tab(*a, h=0.004):
    f = lambda p: float((en(np.array(p, float), *a) ** 2).mean()); M2 = f((0, 0, 0)); g = np.zeros((3, 3)); I = np.eye(3)
    for i in range(3): g[i, i] = (f(h * I[i]) + f(-h * I[i]) - 2 * M2) / (2 * h * h)
    for i, j in ((0, 1), (0, 2), (1, 2)): g[i, j] = g[j, i] = (f(h * (I[i] + I[j])) + f(-h * (I[i] + I[j])) - f(h * (I[i] - I[j])) - f(-h * (I[i] - I[j]))) / (8 * h * h)
    return g
sp = lambda *a: max((lambda E: E[1] - E[0])(en(p, *a)) for p in PS)
for sc in (0.1, 0.2, 0.4, 0.8):
    b1 = sc * np.array([0.6, 0.9, -0.5]); b2 = sc * np.array([-0.4, 0.3, 0.8]); r1 = lambda b: math.sin(np.linalg.norm(b)) ** 2 * np.outer(b, b) / (b @ b)
    for th in (0.0, 0.2):
        for mu in (0.0, 0.3):
            g = tab(mu, th, b1, b2); want = math.cos(th) ** 2 * (np.eye(3) - 0.5 * r1(b1) - 0.5 * r1(b2)); f = g[1, 1] / want[1, 1] if mu else 1.0
            print("angles x %.1f, dwell %.1f, mass %.1f: table against the mean of the two cells: at most %.1e (parts %.1e)%s; split %.0e" % (sc, th, mu, np.abs(g - (want if not mu else g)).max(), math.sin(np.linalg.norm(b1)) ** 2, "" if not mu else " [mass: not compared]", sp(mu, th, b1, b2)))
