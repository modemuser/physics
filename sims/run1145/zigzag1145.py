"""Run 1145: the sum over zigzags between two events against mu J_0(mu s), s the link's length."""
import numpy as np, json, os
from scipy.special import j0
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}
def walk(mu, n):
    W = 2 * n + 5; P = np.zeros(W); M = np.zeros(W); P[n + 2] = 1.0; c, s = np.cos(mu), np.sin(mu); snaps = {}
    for t in range(1, n + 1):
        P = np.roll(P, 1); M = np.roll(M, -1); P, M = c * P - s * M, s * P + c * M
        snaps[t] = M.copy() if t in (n, int(0.75 * n)) else None
    return {t: v for t, v in snaps.items() if v is not None}, n + 2
for mu, n in ((0.05, 400), (0.025, 800), (0.0125, 1600)):
    snaps, o = walk(mu, n); M = snaps[n]; xs = np.arange(len(M)) - o; sel = (np.abs(xs) <= 0.8 * n) & (np.abs(M) > 0)
    best = None
    for shift in (-1, 0, 1):
        s = np.sqrt(np.maximum(n * n - (xs[sel] + shift) ** 2, 0)); dev = np.abs(M[sel] / mu - j0(mu * s)).max()
        if best is None or dev < best[0]: best = (dev, shift)
    print("mu = %.4f, n = %d: largest |amplitude/mu - J_0(mu s)| over |x| <= 0.8 n: %.4f (cell offset %+d); largest J_0 there %.3f" % (mu, n, best[0], best[1], np.abs(j0(mu * np.sqrt(n * n - xs[sel] ** 2))).max()), flush=True)
    OUT["%s" % mu] = best[0]
    if mu == 0.05:
        sh = best[1]; n2 = int(0.75 * n); M2 = snaps[n2]
        # same length s, different (x, n): s^2 = n2^2 - x2^2 = n^2 - x1^2
        x2 = 40; s = np.sqrt(n2 * n2 - (x2 + sh) ** 2); x1 = int(round(np.sqrt(n * n - s * s))) - sh
        x1 += (x1 + n + 1) % 2 if M[x1 + o] == 0 else 0
        s1 = np.sqrt(n * n - (x1 + sh) ** 2)
        print("P2. same length: (x, n) = (%d, %d), s = %.2f: amplitude/mu %.4f; (x, n) = (%d, %d), s = %.2f: %.4f; J_0: %.4f, %.4f" % (x2, n2, s, M2[x2 + o] / mu, x1, n, s1, M[x1 + o] / mu, j0(mu * s), j0(mu * s1)))
        xa = x2 + (0 if M[x2 + o] != 0 else 1)
        print("    same n = %d, x = %d against x = %d: amplitude/mu %.4f against %.4f" % (n, xa, x1, M[xa + o] / mu, M[x1 + o] / mu))
json.dump(OUT, open(os.path.join(HERE, "res.json"), "w"))
