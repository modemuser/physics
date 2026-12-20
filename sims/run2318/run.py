"""Run 2318: masses read by the hand (masses.is_mass, split), the doublet standing and a ring orbit at weight G."""
from fractions import Fraction as Fr
import numpy as np
from physics import particles as P
from physics.e8 import ROOTS
from physics.particles import feynman as F, masses as MS
from physics.tests.particles.test_masses import _six_orbits

ps = P.all_particles()
R = _six_orbits([p.root for p in ps if p.name == "ring"])
DH = MS.day(F.standing_corners(MS.standing_higgs())).real
DRs = [MS.day(F.standing_corners(o)).real for o in R]
sel = MS.select
fam = {"neutral L(0)+ring": [*sel(lambda p: p.name == "L" and p.charge == 0), *sel(lambda p: p.name == "ring")],
       "charged lepton e+L(-1)": [*sel(lambda p: p.name == "e"), *sel(lambda p: p.name == "L" and p.charge == -1)],
       "down d+Q(-1/3)": [*sel(lambda p: p.name == "d"), *sel(lambda p: p.name == "Q" and p.charge == Fr(-1, 3))],
       "up u+Q(2/3)": [*sel(lambda p: p.name == "u"), *sel(lambda p: p.name == "Q" and p.charge == Fr(2, 3))]}
nz = lambda A: float(np.abs(A).sum())
print("H1: what each standing set gives, split by the hand (sum |entries| in masses, hops)")
for name, T in fam.items():
    mH, hH = MS.split(DH, T); mR, hR = MS.split(DRs[0], T)
    print(f"   {name:24s} doublet: masses {nz(mH):8.1f} hops {nz(hH):6.1f}   ring orbit: masses {nz(mR):8.1f} hops {nz(hR):8.1f}")
for label, DR in (("one ring orbit", DRs[0]), ("all four ring orbits", sum(DRs))):
    print(f"\n== {label}")
    for name, T in fam.items():
        print(f"   {name}")
        for G in (0, 10, 100, 1000):
            m, h = MS.split(DH + G * DR, T)
            s = np.sort(np.linalg.svd(m, compute_uv=False))
            print(f"      G={G:5d} masses (smallest 12) {np.round(s[:12], 5).tolist()}  largest {s[-1]:.2f}")
# H3: do the hops commute with the masses? (charged lepton, G = 1, one orbit)
print("\nH3: mixing: |[M M^T, K]| / (|M M^T| |K|) for masses M and hops K on each charged table (ring orbit 0)")
for name, T in list(fam.items())[1:]:
    m, _ = MS.split(DH, T); _, k = MS.split(DRs[0], T)
    A = m @ m.T
    print(f"   {name:24s} {np.linalg.norm(A @ k - k @ A) / (np.linalg.norm(A) * np.linalg.norm(k)):.4f}")
