import itertools, numpy as np
n = 32; c = n // 2; S = list(itertools.product((-1, 1), repeat=3))
def avg(f): return sum(np.roll(f, s, axis=(0, 1, 2)) for s in S) / 8
def vec(f): return np.stack([sum(s[i] * np.roll(f, s, axis=(0, 1, 2)) for s in S) / 8 for i in range(3)])   # links times what arrives along them
G = np.indices((n,) * 3); inset = ((G[0] + G[1]) % 2 == 0) & ((G[1] + G[2]) % 2 == 0); rr = np.sqrt(sum((G[i] - c) ** 2 for i in range(3)))
shell = (np.abs(G - c).max(axis=0) >= c - 2); inner = inset & ~shell
k = (inset & (rr <= 3)).astype(float); tau = np.full((n,) * 3, 0.5); eta = np.full((n,) * 3, 0.5)
for t in range(10000):
    a, b = avg(tau), avg(eta); heat = k * a; tau, eta = a - heat, b + heat; tau[shell] = 0.5; eta[shell] = 0.5
fit = inner & (rr >= 5) & (rr <= 10); A, B = np.linalg.lstsq(np.stack([1 / rr[fit], np.ones(fit.sum())], axis=1), (eta - tau)[fit], rcond=None)[0]
pt, pe = vec(tau) / avg(tau), vec(eta) / avg(eta); pull = pt - pe
print("fit eta - tau = %.4f/r %+.4f; whole heat %.5f (pi A/4 = %.5f)" % (A, B, float(heat.sum()), np.pi * A / 4))
for name, d in (("axis", (2, 0, 0)), ("face diagonal", (1, 1, 0)), ("body diagonal", (1, 1, 1))):
    d = np.array(d); out = []
    for m in range(1, 12):
        x = c + m * d; r = float(np.linalg.norm(m * d))
        if r < 5 or r > 10 or not inset[tuple(x)]: continue
        p = pull[:, x[0], x[1], x[2]]; rad = -float(p @ d) / float(np.linalg.norm(d)); across = float(np.linalg.norm(p + rad * d / np.linalg.norm(d)))
        u = float((eta - tau)[tuple(x)]); pr = -float(pt[:, x[0], x[1], x[2]] @ d); er = float(pe[:, x[0], x[1], x[2]] @ d)
        out.append("r %.2f: pull r^2 (1-u^2)/2A = %.4f, across %.1e of it, ticks' part over bits' %.4f (omega/alpha %.4f)" % (r, rad * r * r * (1 - u * u) / (2 * A), across / rad, pr / er, float((eta / tau)[tuple(x)])))
    print(name); print("   " + "\n   ".join(out))
