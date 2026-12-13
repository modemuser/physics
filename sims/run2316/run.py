"""Run 2316: stillness signed and unsigned; both directions of every mass block; higher orders for H_d alone."""
from fractions import Fraction as Fr
import numpy as np
from physics import particles as P
from physics.e8 import INDEX, ROOTS
from physics.particles import feynman as F, masses as MS


from physics.tests.particles.test_masses import _six_orbits

ps = P.all_particles()
O = {n: _six_orbits([p.root for p in ps if p.name == n and p.charge == 0]) for n in ("L", "Lbar")}
sel = MS.select
blocks = {"e|L": (sel(lambda p: p.name == "e"), sel(lambda p: p.name == "L" and p.charge == -1)),
          "d|Qd": (sel(lambda p: p.name == "d"), sel(lambda p: p.name == "Q" and p.charge == Fr(-1, 3))),
          "u|Qu": (sel(lambda p: p.name == "u"), sel(lambda p: p.name == "Q" and p.charge == Fr(2, 3))),
          "ring|L0": (sel(lambda p: p.name == "ring"), sel(lambda p: p.name == "L" and p.charge == 0))}
sets = {"H_d (both L orbits)": O["L"][0] + O["L"][1], "H_u (both Lbar orbits)": O["Lbar"][0] + O["Lbar"][1]}
sets["H_d + H_u"] = sets["H_d (both L orbits)"] + sets["H_u (both Lbar orbits)"]
for name, U in sets.items():
    c = F.standing_amplitudes(U, 30, 6)
    Ms, Mu = F.corner_matrix_with(c, True), F.corner_matrix_with({h: 1 for h in U}, False)
    v = np.zeros(240); vu = np.zeros(240)
    for h, a in c.items():
        v[INDEX[h]] = a; vu[INDEX[h]] = 1
    print(f"\n== {name}: {len(U)} roots; stillness |M v| signed {np.abs(Ms @ v).sum():.0f}, unsigned {np.abs(Mu @ vu).sum():.0f}")
    D = MS.day(Ms).real
    for b, (R, C) in blocks.items():
        f = np.sort(np.linalg.svd(MS.block(D, R, C), compute_uv=False))[::-1]
        r = np.sort(np.linalg.svd(MS.block(D, C, R), compute_uv=False))[::-1]
        print(f"   {b:8s} forward (row {b.split('|')[0]}) {np.round(f, 4).tolist()}")
        print(f"   {'':8s} reverse                  {np.round(r, 4).tolist()}")
U = sets["H_d (both L orbits)"]
M = F.standing_corners(U).astype(float)
R, C = blocks["u|Qu"]
for n in (2, 3):
    Dn = MS.day(np.linalg.matrix_power(M, n)).real
    print(f"H_d order {n}: up forward max {np.abs(MS.block(Dn, R, C)).max():.3g}, reverse max {np.abs(MS.block(Dn, C, R)).max():.3g}")
