import itertools, numpy as np
n = 32; c = n // 2; S = list(itertools.product((-1, 1), repeat=3))
def avg(f): return sum(np.roll(f, s, axis=(0, 1, 2)) for s in S) / 8
def avgw(f, fx): return sum(np.roll(f * (1 + fx * s[0]), s, axis=(0, 1, 2)) for s in S) / 8
G = np.indices((n,) * 3); inset = ((G[0] + G[1]) % 2 == 0) & ((G[1] + G[2]) % 2 == 0)
shell = (np.abs(G - c).max(axis=0) >= c - 2)
def ball(cx, R): return inset & (np.sqrt((G[0] - cx) ** 2 + (G[1] - c) ** 2 + (G[2] - c) ** 2) <= R)
R = 3.0; k = ball(c - 5, R).astype(float); tau = np.full((n,) * 3, 0.5); eta = np.full((n,) * 3, 0.5)
for t in range(8000):
    a, b = avg(tau), avg(eta); heat = k * a; tau, eta = a - heat, b + heat; tau[shell] = 0.5; eta[shell] = 0.5
rest = float(heat.sum()); t0, e0 = tau.copy(), eta.copy()
P = 20; V = 2 / P
for drag in (False, True):
    tau, eta = t0.copy(), e0.copy(); cx = c - 5; fr = bk = tot = 0.0; cnt = 0; wb = 0.0
    for mv in range(5):
        cx += 2; k = ball(cx, R).astype(float)
        for t in range(P):
            B = tau + eta; al = tau / B; om = eta / B
            fx = V * (1 - (al / om) ** 2 / (2 * om) ** 4) if drag else 0.0 * tau
            a, b = avgw(tau, fx), avgw(eta, fx); heat = k * a; tau, eta = a - heat, b + heat; tau[shell] = 0.5; eta[shell] = 0.5
            if mv >= 3:
                fr += float(heat[(G[0] > cx) & (k > 0)].sum()); bk += float(heat[(G[0] < cx) & (k > 0)].sum()); tot += float(heat.sum()); cnt += 1
                Bn = (tau + eta)[inset & ~shell]; wb = max(wb, float(np.abs(Bn - 1).max()))
    f = eta - tau
    print("%s: front %.5f, back %.5f (front over back %.4f); whole heat over rest %.4f; budget off one by at most %.3f; field 7 ahead %.5f, 7 behind %.5f" % ("things carried by 1 - (light's speed)^2" if drag else "even hop (run 1170)", fr / cnt, bk / cnt, fr / bk, tot / cnt / rest, wb, float(f[cx + 7, c, c]), float(f[cx - 7, c, c])))
