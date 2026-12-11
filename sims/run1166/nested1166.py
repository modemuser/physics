import itertools, numpy as np
n = 32; c = n // 2
def avg(f): return sum(np.roll(f, s, axis=(0, 1, 2)) for s in itertools.product((-1, 1), repeat=3)) / 8
G = np.indices((n,) * 3); inset = ((G[0] + G[1]) % 2 == 0) & ((G[1] + G[2]) % 2 == 0); rr = np.sqrt(sum((G[i] - c) ** 2 for i in range(3)))
shell = (np.abs(G - c).max(axis=0) >= c - 2); inner = inset & ~shell; M = (c, c, c)
def settle(k, steps=8000, hold=None, start=None):
    tau = np.full((n,) * 3, 0.5) if start is None else start[0].copy(); eta = np.full((n,) * 3, 0.5) if start is None else start[1].copy()
    for t in range(steps):
        a = avg(tau); tau, eta = (1 - k) * a, avg(eta) + k * a; tau[shell] = 0.5; eta[shell] = 0.5
        if hold is not None: tau[hold[0]] = hold[1]; eta[hold[0]] = hold[2]
    return tau, eta, k * avg(tau)
def one(kv):
    k = np.zeros((n,) * 3); k[M] = kv; return float(settle(k)[2][M])
h1 = one(1.0); G0 = 1 / h1
print("heat with k = 1: %.10f; G0 = %.8f" % (h1, G0))
for b in (2, 3, 5, 10):
    kv = 1 / (1 + G0 * (b - 1)); r = one(kv) / h1
    print("A. drawn %2d times larger: k = %.6f; heat over the heat at k = 1: %.10f (1/b = %.10f, off by %.1e)" % (b, kv, r, 1 / b, abs(r - 1 / b)))
k2 = 1 / (1 + G0); s = 3 * (1 / k2 - 1) + G0 * 2; k6 = 1 / (1 + s); r = one(k6) / h1
print("B. drawn twice, 2 then 3: k = %.6f then %.6f; heat ratio %.10f (1/6 = %.10f, off by %.1e)" % (k2, k6, r, 1 / 6, abs(r - 1 / 6)))
k = np.zeros((n,) * 3); k[c - 2, c, c] = 0.5; k[c + 2, c, c] = 0.5
t0, e0, _ = settle(k); mem = inset & (rr > 5) & (rr <= 7); out = inner & (rr > 7); ins = inset & (rr <= 5)
t1, e1, _ = settle(np.zeros((n,) * 3), hold=(mem, t0[mem], e0[mem]), start=(t0, e0))
print("C. membrane drawn in plain space (%d cells), matter taken out: outside changes by at most %.1e (field there up to %.4f); inside by up to %.4f (field there up to %.4f)" % (mem.sum(), float(np.abs((e1 - t1) - (e0 - t0))[out].max()), float((e0 - t0)[out].max()), float(np.abs((e1 - t1) - (e0 - t0))[ins].max()), float((e0 - t0)[ins].max())))
