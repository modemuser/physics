import itertools, numpy as np
n = 32; c = n // 2
def avg(f): return sum(np.roll(f, s, axis=(0, 1, 2)) for s in itertools.product((-1, 1), repeat=3)) / 8
G = np.indices((n,) * 3); inset = ((G[0] + G[1]) % 2 == 0) & ((G[1] + G[2]) % 2 == 0); rr = np.sqrt(sum((G[i] - c) ** 2 for i in range(3)))
shell = (np.abs(G - c).max(axis=0) >= c - 2); inner = inset & ~shell
for R in (4.0, 6.0):
    ball = inset & (rr <= R); k = np.where(ball, 1.0, 0.0); tau = np.full((n,) * 3, 0.5); eta = np.full((n,) * 3, 0.5)
    for t in range(10000):
        a = avg(tau); tau, eta = (1 - k) * a, avg(eta) + k * a; tau[shell] = 0.5; eta[shell] = 0.5
    heat = float((k * avg(tau)).sum()); fit = inner & (rr >= R + 2) & (rr <= R + 6)
    A, B = np.linalg.lstsq(np.stack([1 / rr[fit], np.ones(fit.sum())], axis=1), (eta - tau)[fit], rcond=None)[0]
    print("ball r <= %g (%d cells): whole heat %.5f; fit eta - tau = %.4f/r %+.4f; pi A/4 = %.5f; ratio %.4f" % (R, ball.sum(), heat, A, B, np.pi * A / 4, heat / (np.pi * A / 4)))
