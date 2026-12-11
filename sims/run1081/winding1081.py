"""Run 1081: the direction at a site from the winding of hands on its eight links (see lab_notes.md)."""
import io, contextlib, itertools, json, math, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "..", "run1080", "long1080.py")).read().split("OUT = {}")[0]
exec(src); HERE = os.path.dirname(os.path.abspath(__file__))
LINKS = [np.array(e, float) for e in itertools.product((-1, 1), repeat=3)]
z = np.zeros(3); M0, g0 = metric([z] * 4); OUT = {}
s01 = (metric([np.array([0.1, 0, 0])] * 4)[1] - g0)[0, 0]; sing = lambda b: s01 * math.sin(np.linalg.norm(b)) ** 2 / math.sin(0.1) ** 2      # change along one direction of size |b|
def directions(hand, Lp, lam, way):
    bs = []; rho = np.mean([abs(hand(np.array([j, 0, 0.]))) ** 2 for j in range(Lp)])
    for j in range(Lp):
        r = np.array([j, 0, 0.]); b = np.zeros(3)
        for e in LINKS:
            w = np.conj(hand(r)) * hand(r + e); b += e * (np.angle(w) if way == "angle" else w.imag / rho if way == "current" else np.angle(w) * abs(hand(r)) / math.sqrt(rho))
        bs.append(lam * b / 8)
    return bs
def mean_reading(bs):
    out = np.zeros((3, 3))
    for b in bs:
        n = np.linalg.norm(b)
        if n > 0: out += sing(b) * np.outer(b, b) / n ** 2
    return out / len(bs)
print("W1. one winding")
for k in ((0.05, 0.0, 0.0), (0.02, 0.03, -0.04), (0.3, -0.2, 0.1)):
    k = np.array(k); lam = 0.2 / np.linalg.norm(k); bs = directions(lambda r: np.exp(1j * (k @ r)), 4, lam, "angle"); M, g = metric(bs); d = g - g0
    print("  k %s: direction at the sites %s (lambda k = %s); change of the ruler off the one direction's by %.1e; rest energy %+.0e; spin states differ by %.0e"
          % (k, np.round(bs[0], 5), np.round(lam * k, 5), np.abs(d - mean_reading(bs)).max(), M - M0, split(bs, M, 0.3, n=50)))
print("W2 to W4. two windings laid over each other")
for a2 in (0.3, 0.6, 0.9):
    for Lp in (16, 64):
        kx = math.pi / Lp; ky = 0.6 * kx; k1 = np.array([kx, ky, 0.5 * kx]); k2 = np.array([-kx, ky, 0.5 * kx]); lam = 0.15 / kx
        hand = lambda r: np.exp(1j * (k1 @ r)) + a2 * np.exp(1j * (k2 @ r))
        streams = lam ** 2 * (np.outer(k1, k1) + a2 ** 2 * np.outer(k2, k2)) / (1 + a2 ** 2)
        for way in ("angle", "current", "size x angle"):
            bs = directions(hand, Lp, lam, way); mean_bb = sum(np.outer(b, b) for b in bs) / Lp
            M, g = metric(bs, h=0.02 / Lp); d = g - g0; mr = mean_reading(bs); sp = split(bs, M, 0.2 / Lp, n=30)
            sc = s01 / math.sin(0.1) ** 2      # reading per unit of b b^T at small angles
            print("  a2 %.2f, period %2d, %-12s: largest |b| %.3f; wave reads: off the mean of the sites' readings by %.1e (reading %.1e); rest energy %+.0e; spin states differ by %.0e\n"
                  "       mean of b b^T (xx yy zz xy xz yz) %s\n       two streams                       %s"
                  % (a2, Lp, way, max(np.linalg.norm(b) for b in bs), np.abs(d - mr).max(), np.abs(d).max(), M - M0, sp,
                     np.round([mean_bb[i, j] for i, j in ((0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2))], 5), np.round([streams[i, j] for i, j in ((0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2))], 5)), flush=True)
            OUT["%g_%d_%s" % (a2, Lp, way)] = dict(d=d.tolist(), mean_reading=mr.tolist(), mean_bb=mean_bb.tolist(), streams=streams.tolist(), rest=M - M0, split=sp)
json.dump(OUT, open(os.path.join(HERE, "res_winding.json"), "w"), indent=1)
