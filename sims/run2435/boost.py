import numpy as np
from itertools import product
from physics import e8
from physics.machine import tick
W = tick.tick_matrix()
G = np.array([[int(np.array(e8.THETA) @ np.array(e8.CARTAN) @ np.linalg.matrix_power(W, s + 1) @ np.array(r)) for s in range(120)] for r in e8.ROOTS])
H = np.stack([G[:, k::8].sum(axis=1) for k in range(8)], axis=1)
f = G.sum(1)
bal = unbal_ok = 0; boost_ok = True; unbal_fast = True
for order in product(range(4), repeat=8):
    o = np.array(order); I = np.zeros((8, 4), int); I[np.arange(8), o] = 1
    N = I.sum(0); E = I[0::2].sum(0); O = I[1::2].sum(0)
    C = H @ I; s = C.sum(1); q = (C * C).sum(1) - s * s
    if (E == O).all():
        bal += 1
        boost_ok &= bool((C * 8 == np.outer(f, N)).all())
    else:
        unbal_fast &= bool((q > 0).any())
print("parity-balanced orders:", bal, "; in every one each root moves f/8 * (shares of the links):", boost_ok)
print("every parity-unbalanced order has a root faster than light:", unbal_fast)
