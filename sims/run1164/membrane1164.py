import itertools, numpy as np
n = 32; c = n // 2
def avg(f): return sum(np.roll(f, s, axis=(0, 1, 2)) for s in itertools.product((-1, 1), repeat=3)) / 8
G = np.indices((n,) * 3); inset = ((G[0] + G[1]) % 2 == 0) & ((G[1] + G[2]) % 2 == 0); rr = np.sqrt(sum((G[i] - c) ** 2 for i in range(3)))
shell = (np.abs(G - c).max(axis=0) >= c - 2); inner = inset & ~shell; out = inner & (rr > 4); farz = inner & (rr >= 8) & (rr <= 11)
ball = inset & (rr <= 4); hollow = inset & (rr > 2) & (rr <= 4); cavity = inset & (rr <= 2)
edge = ball & (avg((~ball).astype(float)) > 0)                      # matter cells with a neighbour outside the ball
def settle(mask, kv, steps=12000):
    k = np.where(mask, kv, 0.0); tau = np.full((n,) * 3, 0.5); eta = np.full((n,) * 3, 0.5)
    for t in range(steps):
        a = avg(tau); tau, eta = (1 - k) * a, avg(eta) + k * a; tau[shell] = 0.5; eta[shell] = 0.5
    return tau, eta, k * avg(tau)
print("cells: ball %d, hollow %d, inside the hollow %d, ball cells with a neighbour outside %d" % (ball.sum(), hollow.sum(), cavity.sum(), edge.sum()))
for kv in (1.0, 0.9):
    ts, es, hs = settle(ball, kv); th, eh, hh = settle(hollow, kv)
    fs = float(((es - ts) * rr)[farz].mean()); fh = float(((eh - th) * rr)[farz].mean())
    print("k = %.1f: field outside, hollow against solid: largest difference %.2e (field there up to %.3f); far field solid %.6f, hollow %.6f, ratio %.6f" % (kv, float(np.abs((eh - th) - (es - ts))[out].max()), float((es - ts)[out].max()), fs, fh, fh / fs))
    print("        inside the hollow: share of ticks at most %.2e; whole heat solid %.6f, hollow %.6f" % (float((th / (th + eh))[cavity].max()), float(hs.sum()), float(hh.sum())))
    print("        solid: heat made in cells with a neighbour outside %.6f of the whole; the largest heat of any other matter cell %.2e of the whole" % (float(hs[edge].sum() / hs.sum()), float(hs[ball & ~edge].max() / hs.sum())))
