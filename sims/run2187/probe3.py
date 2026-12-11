"""run2187: how fast the 4-band Gamma-valley spinors lose the threefold turn at small momentum (overlap singular values)"""
import sys, math; sys.dont_write_bytecode = True
import numpy as np, bands as Bd
m = math.pi/4; R3 = np.array([[0, 1, 0], [0, 0, 1], [1, 0, 0]], float)
def B4(q): a, b, *_ = Bd.octet(q, m); return np.concatenate([a, b], 2)
rng = np.random.default_rng(7); d1 = rng.normal(size=(40, 3)); d2 = rng.normal(size=(40, 3))
d1 /= np.linalg.norm(d1, axis=1)[:, None]; d2 /= np.linalg.norm(d2, axis=1)[:, None]
for s in (0.05, 0.1, 0.2, 0.4, 0.8):
    q1, q2 = s * d1, s * d2; dd = 0
    for X in (np.eye(16), np.array(Bd.X16)):
        a1, a2, b1, b2 = B4(q1), B4(q2), B4(q1 @ R3.T), B4(q2 @ R3.T)
        for i in range(40):
            s1 = np.linalg.svd(a1[i].conj().T @ X @ a2[i], compute_uv=False); s2 = np.linalg.svd(b1[i].conj().T @ X @ b2[i], compute_uv=False)
            dd = max(dd, abs(s1 - s2).max())
    print(f"|q| = {s}: max change of overlap singular values under the threefold turn {dd:.3e}")
