import itertools, math, numpy as np
n = 32; c = n // 2
def avg(f): return sum(np.roll(f, s, axis=(0, 1, 2)) for s in itertools.product((-1, 1), repeat=3)) / 8
G = np.indices((n,) * 3); inset = ((G[0] + G[1]) % 2 == 0) & ((G[1] + G[2]) % 2 == 0); rr = np.sqrt(sum((G[i] - c) ** 2 for i in range(3)))
shell = (np.abs(G - c).max(axis=0) >= c - 2); inner = inset & ~shell; k = np.zeros((n,) * 3); k[c, c, c] = 0.5
tau = np.full((n,) * 3, 0.5); eta = np.full((n,) * 3, 0.5)
for t in range(6000):
    a = avg(tau); tau, eta = (1 - k) * a, avg(eta) + k * a; tau[shell] = 0.5; eta[shell] = 0.5
t0, e0 = tau.copy(), eta.copy()
def hop(f, B): return f - f / B * avg(1 / B) + avg(f / B) / B
h = 0.005; ch, sh = math.cosh(h), math.sinh(h)
near = inner & (rr > 2.5) & (rr < 5); far = inner & (rr >= 9) & (rr <= 12); nomat = inner & (rr > 0.5)
for kind in ("marks the ticks that were there", "marks every tick that arrives"):
    tau, eta = t0.copy(), e0.copy(); phi = 0.0; worst = 0.0; wb = 0.0; rows = []
    for t in range(400):
        B = tau + eta; at = avg(tau / B) / B; ae = avg(eta / B) / B
        heat = k / 2 * ((at + ae) / B ** 2 - (ae - at)) if kind.startswith("marks the") else k * at
        tn = hop(tau, B) - heat; en = hop(eta, B) + heat; tnew, enew = ch * tn + sh * en, sh * tn + ch * en; phi += h
        hx = (enew - ch * eta) / (sh * tau)
        worst = max(worst, float(np.abs(hx - 1)[nomat].max()))
        if t in (0, 99, 199, 399): rows.append((t + 1, float(hx[near].mean() - 1), float(hx[far].mean() - 1), float(hx[c, c, c] - 1)))
        tau, eta = tnew, enew; tau[shell] = math.exp(phi) / 2; eta[shell] = math.exp(phi) / 2
        Bn = (tau + eta)[inner]; wb = max(wb, float(Bn.max() / Bn.min() - 1))
    print("matter that %s: budget unlike by at most %.1e; h_x off 1 by at most %.1e outside the matter cell" % (kind, wb, worst))
    for r in rows: print("   step %3d: h_x - 1 at 2.5 to 5 cells %+.3e, at 9 to 12 cells %+.3e, at the matter cell %+.3e" % r)
