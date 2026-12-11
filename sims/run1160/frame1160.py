import math, numpy as np
m = 10; q = 2 * np.pi * np.arange(m) / m; cq = np.cos(q / 2)
C = (cq.reshape(m, 1, 1) * cq.reshape(1, m, 1) * cq.reshape(1, 1, m)) ** 2; LAM = C - 1.0
def solve(rhs):
    F = np.fft.fftn(rhs); out = np.zeros_like(F); ok = np.abs(LAM) > 1e-12; out[ok] = F[ok] / LAM[ok]; return np.real(np.fft.ifftn(out))
masses = {(2, 3, 5): 0.02, (7, 1, 8): 0.03, (5, 6, 2): 0.01, (8, 8, 4): 0.025, (1, 7, 9): 0.015}
cells = list(masses)
def heat(rule, K, eta, B):
    out = {}
    for c in cells:
        e = eta[c]; t = B - e
        out[c] = masses[c] / B if rule == "0" else (K[c] * (1 - (e * e - t * t)) / (2 * B) if rule == "I" else K[c] * t / B ** 2)
    return out
def state(B, rule, K, tol=1e-12):
    eta = np.full((m,) * 3, B / 2)
    for it in range(500):
        src = np.zeros((m,) * 3)
        for c, s in heat(rule, K, eta, B).items(): src[c] = s
        h2 = src.sum() / (48 * (eta ** 5).sum()); rhs = 48 * eta ** 5 * h2 - src
        new = B / 2 + solve(rhs - rhs.mean()); new += B / 2 - new.mean()
        d = np.abs(new - eta).max(); eta = 0.5 * eta + 0.5 * new
        if d < tol: break
    return eta, h2, src, d
det = lambda eta, B: np.array([(2 * eta[c] - B) * B for c in cells])
e1, _, _, _ = state(1.0, "0", None)
K = {"I": {c: 2 * masses[c] / (1 - (2 * e1[c] - 1)) for c in cells}, "T": {c: masses[c] / (1 - e1[c]) for c in cells}}
print("F1. run 1155's world, eta^2 - tau^2 at the masses:")
ref = None
for B in (1.0, 2.0, 4.0):
    eta, h2, src, d = state(B, "0", None); dd = det(eta, B); ref = dd if ref is None else ref
    print("   budget %.0f: %s  against budget 1: %s" % (B, np.round(dd, 6), np.round(dd / ref, 5)))
for rule in ("I", "T"):
    print("rule", rule)
    ref = None
    for B in (1.0, 2.0, 4.0):
        eta, h2, src, d = state(B, rule, K[rule]); sb = np.array([src[c] * B for c in cells]); ref = sb if ref is None else ref
        print("   budget %.0f (settled to %.0e): S B = %s  against budget 1: %s" % (B, d, np.round(sb, 6), np.round(sb / ref, 5)))
    B = 1.0; hist = []
    for t in range(3001):
        hist.append(B); eta, h2, src, d = state(B, rule, K[rule], 1e-10); B *= 1 + math.sqrt(h2)
    B3 = np.array(hist) ** 3; s1 = (B3[500] - B3[0]) / 500; s2 = (B3[3000] - B3[2500]) / 500
    print("   B^3: slope first 500 steps %.6e, last 500 %.6e (change %+.2f%%); budget at the end %.4f" % (s1, s2, 100 * (s2 / s1 - 1), hist[-1]))
