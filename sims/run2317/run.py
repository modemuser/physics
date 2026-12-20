"""Run 2317: the neutral spectrum (L(0) + ring) with the doublet and a ring orbit standing, as the ring's weight grows."""
import numpy as np
from physics import particles as P
from physics.particles import feynman as F, masses as MS
from physics.tests.particles.test_masses import _six_orbits

ps = P.all_particles()
H = MS.standing_higgs()
R = _six_orbits([p.root for p in ps if p.name == "ring"])
nu, N = MS.select(lambda p: p.name == "L" and p.charge == 0), MS.select(lambda p: p.name == "ring")
both = list(nu) + list(N)
DH = MS.day(F.standing_corners(H)).real
nrm = lambda D, A, B: float(np.linalg.norm(MS.block(D, A, B)))
print("doublet alone: |nu x nu| %.3g  |N x N| %.3g  |nu x N| %.3g  |N x nu| %.3g" % (nrm(DH, nu, nu), nrm(DH, N, N), nrm(DH, nu, N), nrm(DH, N, nu)))
for i, o in enumerate(R):
    DR = MS.day(F.standing_corners(o)).real
    c = F.standing_amplitudes(o, 30, 6)
    print(f"\nring orbit {i}: |nu x nu| {nrm(DR, nu, nu):.4g}  |N x N| {nrm(DR, N, N):.4g}  |nu x N| {nrm(DR, nu, N):.3g}  |N x nu| {nrm(DR, N, nu):.3g}")
    for nm in ("e", "L", "d", "u", "Q"):
        S = MS.select(lambda p, nm=nm: p.name == nm)
        print(f"   hops within {nm}: {nrm(DR, S, S):.4g}", end="")
    print()
    print("   G/g   singular values of the 30 x 30 neutral day (smallest 12)")
    for G in (1, 10, 100, 1000):
        s = np.sort(np.linalg.svd(MS.block(DH + G * DR, both, both), compute_uv=False))
        print(f"   {G:5d}", np.round(s[:12], 5).tolist(), " largest", round(s[-1], 2))
DR = sum(MS.day(F.standing_corners(o)).real for o in R)
print("\nall four ring orbits")
for G in (1, 10, 100, 1000):
    s = np.sort(np.linalg.svd(MS.block(DH + G * DR, both, both), compute_uv=False))
    print(f"   {G:5d}", np.round(s[:12], 5).tolist(), " largest", round(s[-1], 2))
