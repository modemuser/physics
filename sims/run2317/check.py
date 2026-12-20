"""Run 2317 check: does the same suppression hit the charged fields (then it is not neutrino-specific)?"""
from fractions import Fraction as Fr
import numpy as np
from physics import particles as P
from physics.particles import feynman as F, masses as MS
from physics.tests.particles.test_masses import _six_orbits

ps = P.all_particles()
R = _six_orbits([p.root for p in ps if p.name == "ring"])
DH = MS.day(F.standing_corners(MS.standing_higgs())).real
DR = MS.day(F.standing_corners(R[0])).real
sel = MS.select
tables = {"neutral nu+N": list(sel(lambda p: p.name == "L" and p.charge == 0)) + list(sel(lambda p: p.name == "ring")),
          "charged lepton e+L(-1)": list(sel(lambda p: p.name == "e")) + list(sel(lambda p: p.name == "L" and p.charge == -1)),
          "down d+Q(-1/3)": list(sel(lambda p: p.name == "d")) + list(sel(lambda p: p.name == "Q" and p.charge == Fr(-1, 3))),
          "up u+Q(2/3)": list(sel(lambda p: p.name == "u")) + list(sel(lambda p: p.name == "Q" and p.charge == Fr(2, 3)))}
for name, T in tables.items():
    print(f"\n{name} ({len(T)}): kernel of the ring's day {len(T) - np.linalg.matrix_rank(MS.block(DR, T, T), 1e-8)}")
    for G in (1, 10, 100, 1000):
        s = np.sort(np.linalg.svd(MS.block(DH + G * DR, T, T), compute_uv=False))
        light = s[s < 0.5 * G] if G > 1 else s[:10]
        print(f"   G={G:5d} below G/2: {len(s[s < 0.5 * G])}  values", np.round(light[:10], 5).tolist())
