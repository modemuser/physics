"""Run 2437: the kick of a hand-over at tick t: the path x_r[t, Y) the crossing root alone takes to the year's end,
in space (screen coordinates), for the W (between p and n) and the ring roots (between like charges)."""
from collections import Counter
import numpy as np
from physics import e8, particles as P
from physics.e8 import Root
from physics.machine import tick
from physics.machine.loop import YEAR
from physics.modem import links as L
from physics.modem.modem import SCREEN_LINKS
from physics.nuclei import seesaws as S

Wm = tick.tick_matrix()
ROW = np.array(e8.THETA) @ np.array(e8.CARTAN)


def rest_of_year(r, t0):
    c = np.zeros(4, dtype=np.int64)
    x = np.linalg.matrix_power(Wm, t0) @ np.array(r, dtype=np.int64)       # the root as it is at tick t0
    for t in range(t0, YEAR):
        x = Wm @ x
        c[L.link(t)] += int(ROW @ x)
    return c


def show(name, roots):
    sp = Counter(); light = Counter()
    for r in roots:
        for t in range(YEAR):
            c = rest_of_year(r, t)
            x = SCREEN_LINKS @ c
            sp[round(float(np.linalg.norm(x[1:])), 3)] += 1
            s = c.sum(); q = int((c * c).sum() - s * s)
            light["rest" if not c.any() else "time only" if (c == c[0]).all() else "light" if q == 0 else "body" if q < 0 else "space"] += 1
    print(f"{name}: |kick in space| over all start ticks {dict(sorted(sp.items()))}")
    print(f"   reading of the kick (the link vector): {dict(light)}")


K0 = S.all_slots()[0]
W = Root(S.proton(K0)) - sum((Root(q) for q in S.quark_triples(K0, 'n')[0]), Root((0,) * 8))
assert P.particle(W).name == "W"
show("W (p - n)", [W])
SL = S.all_slots()
rings = {Root(S.proton(a)) - Root(S.proton(b)) for a in SL for b in SL if a != b and Root(S.proton(a)) @ Root(S.proton(b)) == 1}
show(f"ring roots between two positrons ({len(rings)})", sorted(rings))
