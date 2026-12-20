"""Run 2440: interference point by point: the cross term 2 Re psi_A conj(psi_B) at every screen point (slit planes
x = -d and +d at tick TS, screen at tick N); the share of it that is destructive. Control: the turn factor 1."""
import importlib.util, sys
from collections import defaultdict
import numpy as np
spec = importlib.util.spec_from_file_location("pr", sys.argv[1]); pr = importlib.util.module_from_spec(spec)
src = open(spec.origin).read().split("LIGHT = float")[0]; exec(src, pr.__dict__)
from physics import e8, particles as P
from physics.e8 import Root


def prop(g, version, n, slits, ts, turn):
    amp = {((0, 0, 0, 0), 0): 1.0}                     # start on one link (an even start cancels under C4)
    for t in range(n):
        new = defaultdict(complex)
        for (c, last), a in amp.items():
            for j in range(4):
                if j != last and version == "P" and g[t] == 0:
                    continue
                f = 1.0 if j == last else (1j ** ((last - j) % 4) if turn == "C4" else turn)
                step = g[t] if version == "S" else 1
                c2 = list(c); c2[j] += step
                new[(tuple(c2), j)] += a * f * 0.5
        amp = new
        if t + 1 == ts:
            amp = {k: v for k, v in amp.items() if round(float(pr.XS @ np.array(k[0])), 6) in slits}
    pts = defaultdict(complex)
    for (c, last), a in amp.items():
        pts[c] += a
    return pts


N, TS, D = 14, 5, 0.5
kinds = {}
for r in e8.ROOTS:
    kinds.setdefault(P.particle(Root(r)).name, r)
print("root   omega | destructive share of the cross term: S (C4), P (C4), P (i), P (1: control); start on link 0")
for nm, r in sorted(kinds.items()):
    g = pr.bits(r, 30); omega = sum(1 for v in g if v) / 30
    out = []
    for version, turn in (("S", "C4"), ("P", "C4"), ("P", 1j), ("P", 1.0)):
        A = prop(g, version, N, {-D}, TS, turn); B = prop(g, version, N, {D}, TS, turn)
        cr = np.array([2 * (A.get(c, 0) * np.conj(B.get(c, 0))).real for c in set(A) | set(B)])
        tot = np.abs(cr).sum()
        out.append("none" if tot < 1e-12 else f"{(-cr[cr < 0]).sum() / tot:.3f}")
    print(f"{nm:6s} {omega:.3f} | {'  '.join(out)}")
