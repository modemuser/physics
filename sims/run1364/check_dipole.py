"""Exact check: for all pointers started at 0, the sum of exit points E = sum over places of P_{v mod 8},
P_m = sum of the first m steps of the order (integers). Whole numbers throughout."""
import sys, json
sys.path.insert(0, 'sims/run1364')
import run
import numpy as np
out = {}
for name in ('a_xyz', 'c_gray', 'd_rand1'):
    order = run.ORDERS[name]
    P = [(0, 0, 0)]
    for s in order:
        P.append(tuple(a + b for a, b in zip(P[-1], s)))
    mean_P = [sum(p[i] for p in P[:8]) / 8 for i in range(3)]
    R = 8; S = 2 * R + 1
    idx = lambda x, y, z: ((x + R) * S + (y + R)) * S + (z + R)
    dI = None
    visits = [0] * S ** 3; ptr = [0] * S ** 3; E = [0, 0, 0]
    for n in range(3000):
        x = y = z = 0
        while True:
            i = idx(x, y, z); visits[i] += 1; p = ptr[i]; ptr[i] = (p + 1) & 7
            sx, sy, sz = order[p]; x += sx; y += sy; z += sz
            if max(abs(x), abs(y), abs(z)) == R:
                E[0] += x; E[1] += y; E[2] += z; break
    pred = [0, 0, 0]
    for v in visits:
        m = v % 8
        for k in range(3): pred[k] += P[m][k]
    places = sum(1 for v in visits if v > 0)
    out[name] = dict(E=E, predicted=pred, equal=(E == pred), mean_partial_sum=mean_P, visited_places=places)
    print(name, out[name])
json.dump(out, open('sims/run1364/check_dipole.json', 'w'))
