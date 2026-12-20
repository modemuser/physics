"""Run 2427, part 2: where the exchange chronons go, what they add up to, and the quarks' flips."""
from collections import Counter
import numpy as np
from physics import particles as P
from physics.e8 import Root
from physics.machine import world
from physics.nuclei import seesaws as S

K0 = S.all_slots()[0]
qqq = [t for t in S.quark_triples(K0, "p") if all(P.particle(q).name == "Q" for q in t)][0]
w = Root(S.w())
W = world.World(exchange=(w, -w))
W.add(qqq, tag="p")
flips = []
for t in range(600):
    W.step(1)
    if t < 6:
        q = [c for c in W.alive if not c.exchange]
        flips.append(tuple(str(P.particle(Root(int(v) for v in np.linalg.matrix_power(W.W_inv, W.t) @ np.array(c.root))).charge) for c in q))
q = [c for c in W.alive if not c.exchange]
centre = np.mean([c.c for c in q], axis=0)
xs = [c for c in W.alive if c.exchange]
r0 = lambda c: Root(int(v) for v in np.linalg.matrix_power(W.W_inv, W.t) @ np.array(c.root))
print("quark charges, ticks 1..6:", flips)
print("after 5 years: quark spread", max(max(abs(a - b) for a, b in zip(x.c, y.c)) for x in q for y in q),
      "quark centre", tuple(centre))
print("exchange alive", len(xs), "by root:", Counter("+w" if r0(c) == w else "-w" if r0(c) == -w else "other" for c in xs))
d = [max(abs(a - b) for a, b in zip(c.c, centre)) for c in xs]
print("exchange distance from the quarks: min", min(d), "max", max(d), "median", float(np.median(d)))
places = Counter(tuple(c.c) for c in xs)
print("exchange places:", len(places), "most crowded", places.most_common(3))
print("quarks' sum is the proton root:", sum((r0(c) for c in q), Root((0,) * 8)) == Root(S.proton(K0)))
