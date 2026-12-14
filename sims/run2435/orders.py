"""Run 2435: how a lone root moves under different link orders (which link the modem lays tick t's bit on)."""
from collections import Counter
from math import lcm
import numpy as np
from physics import e8, particles as P
from physics.e8 import Root
from physics.machine import tick

W = tick.tick_matrix()
ROW = [np.array(e8.THETA) @ np.array(e8.CARTAN) @ np.linalg.matrix_power(W, s + 1) for s in range(480)]
ORDERS = {
    "t mod 4": [0, 1, 2, 3],
    "forward then mirror (8)": [0, 1, 2, 3, 1, 0, 3, 2],
    "shifted (16)": [(t + t // 4) % 4 for t in range(16)],
}


def reading(c):
    s = sum(c); q = sum(x * x for x in c) - s * s
    if not any(c):
        return "rest"
    return "time only" if all(x == c[0] for x in c) else ("light" if q == 0 else "body" if q < 0 else "space")


for name, order in ORDERS.items():
    T = lcm(30, len(order))
    out = Counter(); speed = {}
    for r in e8.ROOTS:
        c = [0, 0, 0, 0]
        for t in range(T):
            c[order[t % len(order)]] += int(ROW[t] @ np.array(r))
        k = (P.particle(Root(r)).name, reading(c))
        out[k] += 1
    by = Counter()
    for (nm, rd), n in out.items():
        by[rd] += n
    print(f"{name}: realign after {T} ticks; readings {dict(by)}")
    print("   by name:", dict(sorted((nm, rd) for (nm, rd) in out)))
