import itertools, math, numpy as np
n = 32; c = n // 2
def avg(f): return sum(np.roll(f, s, axis=(0, 1, 2)) for s in itertools.product((-1, 1), repeat=3)) / 8
G = np.indices((n,) * 3); inset = ((G[0] + G[1]) % 2 == 0) & ((G[1] + G[2]) % 2 == 0); rr = np.sqrt(sum((G[i] - c) ** 2 for i in range(3)))
shell = (np.abs(G - c).max(axis=0) >= c - 2); inner = inset & ~shell; out = inner & (rr > 4)
ball = inset & (rr <= 4); wall = inset & (rr > 2) & (rr <= 4); cavity = inset & (rr <= 2); bm = ball.astype(float)
k = np.where(ball, 1.0, 0.0); tau = np.full((n,) * 3, 0.5); eta = np.full((n,) * 3, 0.5)
for t in range(8000):
    a = avg(tau); tau, eta = (1 - k) * a, avg(eta) + k * a; tau[shell] = 0.5; eta[shell] = 0.5
t0, e0 = tau.copy(), eta.copy(); inv0 = (e0 - t0) * (e0 + t0); N0 = t0 / e0
def hop(f, B): return f - f / B * avg(1 / B) + avg(f / B) / B
h = 0.005; ch, sh = math.cosh(h), math.sinh(h)
for kind in ("wall cells read the inside", "wall cells left as plain cells"):
    tau, eta = t0.copy(), e0.copy(); phi = 0.0; wi = wc = win = 0.0
    for t in range(400):
        B = tau + eta; tn, en = hop(tau, B), hop(eta, B)
        if kind.startswith("wall cells read"):
            w = avg(bm * eta / B) / np.maximum(avg(bm), 1e-300); nb = tn + en
            tn = np.where(wall, nb * (1 - w), tn); en = np.where(wall, nb * w, en)
        tau, eta = ch * tn + sh * en, sh * tn + ch * en; phi += h
        tau[shell] = math.exp(phi) / 2; eta[shell] = math.exp(phi) / 2
        inv = (eta - tau) * (eta + tau); v = math.tanh(phi)
        wi = max(wi, float(np.abs(inv - inv0)[out].max() / np.abs(inv0)[out].max())); wc = max(wc, float(np.abs(tau / eta - (N0 + v) / (1 + v * N0))[out].max()))
        win = max(win, float(np.abs(tau / eta - v)[cavity].max()))
    print("%s: outside, eta^2 - tau^2 departs by at most %.1e of its largest, clock off the formula by %.1e; inside, ticks over bits off tanh(phi) by %.1e (tanh at the end %.6f)" % (kind, wi, wc, win, v))
