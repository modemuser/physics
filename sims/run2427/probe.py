"""Run 2427: a QQQ proton on E12's tick with and without exchange of +-w."""
from collections import Counter
import numpy as np
from physics import particles as P
from physics.e8 import Root
from physics.machine import world
from physics.nuclei import seesaws as S

K0 = S.all_slots()[0]
qqq = [t for t in S.quark_triples(K0, "p") if all(P.particle(q).name == "Q" for q in t)][0]
w = Root(S.w())

def total_disp(W):
    return tuple(int(v) for v in np.sum([c.c for c in W.chronons if c.died is None], axis=0)) if W.alive else None

for name, X in (("none", ()), ("+-w", (w, -w))):
    W = world.World(exchange=X)
    W.add(qqq, tag="p")
    rows = []
    for t in range(1, 121):
        W.step(1)
        if t in (1, 2, 3, 4, 10, 30, 60, 120):
            q = [c for c in W.alive if not c.exchange]
            places = [tuple(c.c) for c in q]
            spread = max(max(abs(a - b) for a, b in zip(x, y)) for x in places for y in places)
            names = Counter(P.particle(Root(int(v) for v in np.linalg.matrix_power(W.W_inv, W.t) @ np.array(c.root))).name for c in q)
            xs = sum(1 for c in W.alive if c.exchange)
            kinds = Counter(e[1] for e in W.events)
            rows.append((t, spread, len(q), dict(names), xs, dict(kinds)))
    for r in rows:
        print(name, "tick %3d  quark spread %3d  quarks %d %s  exchange alive %3d  events %s" % r)
    # conservation: total root in the tick-0 frame
    tot = sum((np.linalg.matrix_power(W.W_inv, W.t) @ np.array(c.root) for c in W.alive), np.zeros(8, int))
    print(name, "total root (tick-0 frame) = proton root:", Root(int(v) for v in tot) == Root(S.proton(K0)))
    n = W.t
    W.unstep(n)
    print(name, "unstep exact:", W.t == 0 and len(W.chronons) == 3 and all(c.c == [0, 0, 0, 0] for c in W.chronons))
