"""Run 1101, third pass: how the part alike for both spin states scales."""
import os, json, math
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
exec(open(os.path.join(HERE, "travel2_1101.py")).read().split("p0 = 3 * m")[0])
def drift(q, size, p):
    Ep, _, sp = listing(p, q, size); Em, _, sm = listing(-p, q, size); a = Ep[Ep > 0]; b = Em[Em > 0]; an = Ep[Ep < 0]; bn = Em[Em < 0]
    return (a.mean() - b.mean()) / (2 * p), (an.mean() - bn.mean()) / (2 * p), max(np.ptp(a), np.ptp(b)), listing(0.0, q, size)[0].max()
OUT = {}
print("flow-like part w = [E(+p) - E(-p)] / 2p, upper and lower branch; spread within a branch (both spin states); rest energy")
for size in (0.5, 0.25):
    for q in (2, 4, 6, 8, -4):
        for p in (0.037, 0.074):
            wu, wl, spread, rest = drift(q, size, p); k = 2 * math.pi * q / L; om = 2 * math.pi / N
            print("   size %.2f q %+d p %.3f: w upper %+.3e, lower %+.3e; spread %.0e; rest energy %.4e; w / (k size^4) = %.3f, w / (k^3 size^4) = %.3f" % (size, q, p, wu, wl, spread, rest, wu / (k * size ** 4), wu / (k ** 3 * size ** 4)), flush=True)
            OUT["%s_%d_%s" % (size, q, p)] = [wu, wl, spread, rest]
json.dump(OUT, open(os.path.join(HERE, "res3.json"), "w"), indent=1)
