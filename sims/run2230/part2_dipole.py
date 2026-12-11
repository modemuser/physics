"""Run 2230, part 2b: the dipole <2p_z| z |1s> of the machine's atom against the textbook 128 sqrt2/243 a_B = 0.74494 a_B.

1s from the sector eee, 2p_z from eeo (odd in z), both unit vectors over the whole periodic box (the weighted
coordinates of atomlib.Sector are orthonormal over the full box). The product 2p_z * z * 1s is even in x, y, z, so
the full-box sum is the octant sum of v_2p z v_1s over the sites both sectors share (z > 0; at z = 0 the factor z is 0).
Usage: part2_dipole.py aB L
"""
import sys, os, json, math
sys.dont_write_bytecode = True
import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from atomlib import Sector

aB = float(sys.argv[1]); L = int(sys.argv[2])
m = math.pi / 4; M = math.tan(m); g = math.pi / (M * aB); E1c = -1 / (2 * M * aB ** 2)
def lowest(par):
    S = Sector(L, g, m, par, keep_lam=False)
    ev, vec = eigsh(LinearOperator((S.n, S.n), matvec=S.H, dtype=float), k=1, which='SA', tol=1e-11, ncv=16,
                    v0=np.random.default_rng(2).normal(size=S.n))
    v = vec[:, 0]
    v = v * np.sign(np.sum(v * (S.z if par == 'eeo' else 1.0)))
    key = (S.x.astype(np.int64) * 100000 + S.y) * 100000 + S.z
    return float(ev[0]), v, key, S.z.astype(float), S.r
E1, v1, k1, z1, r1 = lowest('eee')
E2, v2, k2, z2, r2 = lowest('eeo')
common, i1, i2 = np.intersect1d(k1, k2, assume_unique=True, return_indices=True)
d = float(np.sum(v2[i2] * z2[i2] * v1[i1]))
r1m = float(np.sum(v1 * v1 * r1)); r2m = float(np.sum(v2 * v2 * r2))
out = dict(aB=aB, L=L, E1s_ratio=E1 / E1c, E2p_ratio=E2 / E1c, dip_links=d, dip_over_aB=d / aB,
           textbook=128 * math.sqrt(2) / 243, r1s_over_aB=r1m / aB, r2p_over_aB=r2m / aB)
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'res', f'dip_a{aB:g}_L{L}.json'), 'w'), indent=1)
print(f"a_B={aB:g} L={L}: E1s/E1c={E1/E1c:.5f} E2p/E1c={E2/E1c:.5f}  <2p_z|z|1s> = {d:.5f} links = {d/aB:.5f} a_B"
      f" (textbook 0.74494; ratio {d/aB/0.744936:.4f});  <r>_1s/a_B = {r1m/aB:.4f} (1.5), <r>_2p/a_B = {r2m/aB:.4f} (5)")
