"""Run 2435: every link order of period 1, 2, 4 or 8 (all 4^8 sequences of eight links): what each root's motion over
a realignment (120 ticks) is: at rest, time only, light-like, a body (time-like), or space-like (faster than light)."""
from collections import Counter
from itertools import product
import numpy as np
from physics import e8, particles as P
from physics.e8 import Root
from physics.machine import tick

W = tick.tick_matrix()
G = np.array([[int(np.array(e8.THETA) @ np.array(e8.CARTAN) @ np.linalg.matrix_power(W, s + 1) @ np.array(r))
               for s in range(120)] for r in e8.ROOTS])
H = np.stack([G[:, k::8].sum(axis=1) for k in range(8)], axis=1)          # 240 x 8: bits summed by t mod 8
NAMES = [P.particle(Root(r)).name for r in e8.ROOTS]


def readings(order):
    I = np.zeros((8, 4), dtype=np.int64); I[np.arange(8), order] = 1
    C = H @ I
    s = C.sum(1); q = (C * C).sum(1) - s * s
    rest = ~C.any(1); timeonly = (C == C[:, :1]).all(1) & ~rest
    out = np.where(rest, 0, np.where(timeonly, 1, np.where(q == 0, 2, np.where(q < 0, 3, 4))))
    return out


LABEL = ["rest", "time only", "light", "body", "space-like"]
kinds = Counter(); examples = {}
for order in product(range(4), repeat=8):
    r = readings(np.array(order))
    key = tuple(sorted(Counter(LABEL[x] for x in r).items()))
    kinds[key] += 1
    examples.setdefault(key, order)
print(f"{len(kinds)} kinds of order among 4^8 = {4 ** 8}:")
for key, n in sorted(kinds.items(), key=lambda kv: -kv[1]):
    d = dict(key)
    flag = "  <- light, nothing faster" if d.get("light") and not d.get("space-like") else ""
    print(f"  {n:6d} orders  {d}  e.g. {examples[key]}{flag}")
good = [k for k in kinds if dict(k).get("light") and not dict(k).get("space-like")]
for k in good[:3]:
    o = np.array(examples[k]); r = readings(o)
    print("light in", examples[k], ":", Counter(NAMES[i] for i in range(240) if r[i] == 2))
