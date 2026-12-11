import itertools, numpy as np
n = 32; c = n // 2
def avg(f): return sum(np.roll(f, s, axis=(0, 1, 2)) for s in itertools.product((-1, 1), repeat=3)) / 8
G = np.indices((n,) * 3); inset = ((G[0] + G[1]) % 2 == 0) & ((G[1] + G[2]) % 2 == 0)
shell = (np.abs(G - c).max(axis=0) >= c - 2)
def ball(cx, R): return inset & (np.sqrt((G[0] - cx) ** 2 + (G[1] - c) ** 2 + (G[2] - c) ** 2) <= R)
def step(tau, eta, k):
    a, b = avg(tau), avg(eta); heat = k * a; tau, eta = a - heat, b + heat; tau[shell] = 0.5; eta[shell] = 0.5
    return tau, eta, heat, a, b
for R in (2.0, 4.0, 6.0):
    k = ball(c, R).astype(float); tau = np.full((n,) * 3, 0.5); eta = np.full((n,) * 3, 0.5)
    for t in range(8000): tau, eta, heat, a, b = step(tau, eta, k)
    m = k > 0; w = float((heat[m] * a[m] / b[m]).sum() / heat[m].sum())
    print("A. ball r <= %g at rest: whole heat %.5f; share that counts far away %.4f; times r: %.3f" % (R, float(heat.sum()), w, w * R))
R = 3.0; k = ball(c - 5, R).astype(float); tau = np.full((n,) * 3, 0.5); eta = np.full((n,) * 3, 0.5)
for t in range(8000): tau, eta, heat, a, b = step(tau, eta, k)
rest = float(heat.sum()); t0, e0 = tau.copy(), eta.copy()
front0 = float(heat[(G[0] > c - 5) & (k > 0)].sum()); back0 = float(heat[(G[0] < c - 5) & (k > 0)].sum())
print("B. ball r <= 3 at rest: whole heat %.5f; front half %.5f, back half %.5f" % (rest, front0, back0))
for P in (20, 40):
    tau, eta = t0.copy(), e0.copy(); cx = c - 5; fr = bk = tot = 0.0; cnt = 0
    for mv in range(5):
        cx += 2; k = ball(cx, R).astype(float)
        for t in range(P):
            tau, eta, heat, a, b = step(tau, eta, k)
            if mv >= 3: fr += float(heat[(G[0] > cx) & (k > 0)].sum()); bk += float(heat[(G[0] < cx) & (k > 0)].sum()); tot += float(heat.sum()); cnt += 1
    f = eta - tau
    print("   moved at %.3f of a cell a tick: front %.5f, back %.5f (front over back %.4f); whole heat over rest %.4f; field 7 ahead %.5f, 7 behind %.5f; least heat in any cell at the end %.1e" % (2 / P, fr / cnt, bk / cnt, fr / bk, tot / cnt / rest, float(f[cx + 7, c, c]), float(f[cx - 7, c, c]), float(heat.min())))
