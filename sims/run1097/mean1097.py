"""Run 1097 part 1 again: compare with the time-mean of the RATE, sqrt(p.K(t).p), not of the table."""
import math, numpy as np
exec(open("time1097.py").read().split("g0 = table(")[0])
d = [0.2 * np.array([0.8, 0.5, -0.3]) / np.linalg.norm([0.8, 0.5, -0.3]), 0.22 * np.array([-0.3, 0.7, 0.6]) / np.linalg.norm([-0.3, 0.7, 0.6]), 0.18 * np.array([0.4, -0.5, 0.75]) / np.linalg.norm([0.4, -0.5, 0.75])]
cs = lambda T, t, ph=0.0: math.sqrt(2) * math.cos(2 * math.pi * (t + 0.5) / T + ph)
def rate_table(bs, h=1e-3):
    Ks = [math.cos(TH) ** 2 * (np.eye(3) - (r1(b) if b @ b > 0 else 0)) for b in bs]; f = lambda p: float(np.mean([math.sqrt(max(np.array(p) @ K @ np.array(p), 0)) for K in Ks])) ** 2; g = np.zeros((3, 3)); I = np.eye(3)
    for i in range(3): g[i, i] = (f(h * I[i]) + f(-h * I[i])) / (2 * h * h)
    for i, j in ((0, 1), (0, 2), (1, 2)): g[i, j] = g[j, i] = (f(h * (I[i] + I[j])) + f(-h * (I[i] + I[j])) - f(h * (I[i] - I[j])) - f(-h * (I[i] - I[j]))) / (8 * h * h)
    return g
for scale in (1.0, 0.5):
    for Ts in ((64, 32, 16), (256, 128, 64), (16, 8, 4)):
        L = max(Ts); bs = [scale * sum(cs(Ts[k], t) * d[k] for k in range(3)) for t in range(L)]; g = table(bs)
        print("sizes x %.1f, periods %-14s: off the time-mean of the tables %.1e; off the time-mean of the rates %.1e; parts %.1e" % (scale, Ts, np.abs(g - want(bs)).max(), np.abs(g - rate_table(bs)).max(), 0.04 * scale ** 2))
