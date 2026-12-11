import itertools, math, numpy as np
n = 32; c = n // 2
def avg(f): return sum(np.roll(f, s, axis=(0, 1, 2)) for s in itertools.product((-1, 1), repeat=3)) / 8
G = np.indices((n,) * 3); inset = ((G[0] + G[1]) % 2 == 0) & ((G[1] + G[2]) % 2 == 0); rr = np.sqrt(sum((G[i] - c) ** 2 for i in range(3)))
shell = (np.abs(G - c).max(axis=0) >= c - 2); inner = inset & ~shell; kk = 0.5; k = np.zeros((n,) * 3); k[c, c, c] = kk
tau = np.full((n,) * 3, 0.5); eta = np.full((n,) * 3, 0.5)
for t in range(6000):
    a = avg(tau); tau, eta = (1 - k) * a, avg(eta) + k * a; tau[shell] = 0.5; eta[shell] = 0.5
t0, e0 = tau.copy(), eta.copy(); inv0 = (e0 - t0) * (e0 + t0); N0 = t0 / e0
def hop(f, B): return f - f / B * avg(1 / B) + avg(f / B) / B
h = 0.005; ch, sh = math.cosh(h), math.sinh(h); near = inner & (rr > 2.5) & (rr < 5); nomat = inner & (rr > 0.5); M = (c, c, c)
for kind in ("boosted with the rest", "left at (k, 0)"):
    tau, eta = t0.copy(), e0.copy(); phi = 0.0; mt, me = kk, 0.0; wi = wc = wh = 0.0
    for t in range(400):
        B = tau + eta; at = avg(tau / B) / B; ae = avg(eta / B) / B
        heat = np.zeros_like(tau); heat[M] = (at[M] * mt - ae[M] * me) / B[M]
        tn = hop(tau, B) - heat; en = hop(eta, B) + heat; tnew, enew = ch * tn + sh * en, sh * tn + ch * en; phi += h
        wh = max(wh, float(np.abs((enew - ch * eta) / (sh * tau) - 1)[nomat].max()))
        tau, eta = tnew, enew; tau[shell] = math.exp(phi) / 2; eta[shell] = math.exp(phi) / 2
        if kind.startswith("boosted"): mt, me = ch * mt + sh * me, sh * mt + ch * me
        inv = (eta - tau) * (eta + tau); wi = max(wi, float(np.abs(inv - inv0)[inner].max() / np.abs(inv0)[inner].max())); v = math.tanh(phi); wc = max(wc, float(np.abs(tau / eta - (N0 + v) / (1 + v * N0))[inner].max()))
    print("matter's pair %s: eta^2 - tau^2 departs by at most %.1e of its largest (near the matter, end over start: %.4f); clock off the formula by %.1e; rate of making bits off by %.1e" % (kind, wi, float((inv[near] / inv0[near]).mean()), wc, wh))
    print("   matter's pair at the end: ticks %.6f, bits %.6f, bits over ticks %.6f (tanh 2 = %.6f), size %.12f" % (mt, me, me / mt, math.tanh(2.0), math.sqrt(mt * mt - me * me)))
