import itertools, math, numpy as np
n = 32; c = n // 2
def avg(f): return sum(np.roll(f, s, axis=(0, 1, 2)) for s in itertools.product((-1, 1), repeat=3)) / 8
G = np.indices((n,) * 3); inset = ((G[0] + G[1]) % 2 == 0) & ((G[1] + G[2]) % 2 == 0); rr = np.sqrt(sum((G[i] - c) ** 2 for i in range(3)))
shell = (np.abs(G - c).max(axis=0) >= c - 2); inner = inset & ~shell; kk = 0.5; k = np.zeros((n,) * 3); k[c, c, c] = kk; M = (c, c, c)
tau = np.full((n,) * 3, 0.5); eta = np.full((n,) * 3, 0.5)
for t in range(6000):
    a = avg(tau); tau, eta = (1 - k) * a, avg(eta) + k * a; tau[shell] = 0.5; eta[shell] = 0.5
t0, e0 = tau.copy(), eta.copy(); inv0 = (e0 - t0) * (e0 + t0); am = float(t0[M]); near = inner & (rr > 2.5) & (rr < 5)
print("tick share on the matter cell in paper one's steady state: %.6f" % am)
def hop(f, B): return f - f / B * avg(1 / B) + avg(f / B) / B
# A at rest
K = 2000.0; tau, eta = t0.copy(), e0.copy(); mt, me = 0.0, K; ex = []
for t in range(3001):
    ex.append(me / (mt + me) - 0.5)
    at, ae = avg(tau), avg(eta); heat = kk / K * (at[M] * me - ae[M] * mt) / (at[M] + ae[M])
    tau, eta = at, ae; tau[M] -= heat; eta[M] += heat; mt += heat; me -= heat; tau[shell] = 0.5; eta[shell] = 0.5
ex = np.array(ex); rate = -np.polyfit(np.arange(1000, 3001), np.log(ex[1000:]), 1)[0]; want = 2 * am * kk / K
print("A. at rest, K = %g: the store's excess of bits falls at %.4e a step; 2 alpha_m k/K = %.4e; ratio %.4f; left after 3000 steps %.4f of the start" % (K, rate, want, rate / want, ex[-1] / ex[0]))
# B swelling
h = 0.005; ch, sh = math.cosh(h), math.sinh(h); prev = None
for K in (1e2, 1e4, 1e6):
    tau, eta = t0.copy(), e0.copy(); phi = 0.0; mt, me = 0.0, K; wi = 0.0
    for t in range(400):
        B = tau + eta; at = avg(tau / B) / B; ae = avg(eta / B) / B
        heat = kk / K * (at[M] * me - ae[M] * mt) / B[M]
        tn = hop(tau, B); en = hop(eta, B); tn[M] -= heat; en[M] += heat; mt += heat; me -= heat
        tau, eta = ch * tn + sh * en, sh * tn + ch * en; mt, me = ch * mt + sh * me, sh * mt + ch * me; phi += h
        tau[shell] = math.exp(phi) / 2; eta[shell] = math.exp(phi) / 2
        inv = (eta - tau) * (eta + tau); wi = max(wi, float(np.abs(inv - inv0)[inner].max() / np.abs(inv0)[inner].max()))
    print("B. swelling, K = %g: eta^2 - tau^2 departs by at most %.3e of its largest%s; near the body, end over start %.5f; store's size over K %.6f" % (K, wi, "" if prev is None else " (%.1f times less)" % (prev / wi), float((inv[near] / inv0[near]).mean()), math.sqrt(me * me - mt * mt) / K)); prev = wi
