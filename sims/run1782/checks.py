"""Run 1782: lib.py against run 1781's mixlib (itself checked against run 1780's numlib)."""
import sys, numpy as np
sys.path.insert(0, '<local-path>')
import mixlib as ML
from lib import *
rng = np.random.default_rng(0); worst = 0
for _ in range(200):
    hu = 1 + 0.3*(rng.normal(size=3) + 1j*rng.normal(size=3)); hd = 1 + 0.3*(rng.normal(size=3) + 1j*rng.normal(size=3))
    a = ML.mixing(ML.table(*QU, hu), ML.table(*QD, hd)); b = mix(Mz(zhop(*QU, hu)), Mz(zhop(*QD, hd)))
    worst = max(worst, abs(a['Vus']-b['Vus']), abs(a['Vcb']-b['Vcb']), abs(a['Vub']-b['Vub']), abs(a['J']-b['J']),
                np.max(np.abs(a['su']**2 - b['mu'])), np.max(np.abs(a['sd']**2 - b['md'])))
    hr = 1 + 0.3*rng.normal(size=3)
    a = ML.mixing(ML.table(*QU, hr, True), ML.table(*QD, hr[::-1], True)); b = mix(Mwhole(*QU, hr), Mwhole(*QD, hr[::-1]))
    worst = max(worst, abs(a['Vus']-b['Vus']), abs(a['Vub']-b['Vub']), abs(a['J']-b['J']))
print("max difference lib vs mixlib (hop complex, whole real), 200 random:", worst)
r0 = mix(Mz(zhop(*QU, [1, 1, 1])), Mz(zhop(*QD, [1, 1, 1])))
print("quark fits unperturbed:", summary(r0))
print("Koide base: ratios", ratios(ME0), "Q", koideQ(ME0), "S, R =", S_E0, R_E0)
print("neutrino base: masses/m3", MN0/MN0[2], "S, R =", S_N0, R_N0,
      "splitting ratio (m2^2-m1^2)/(m3^2-m1^2) with m = sigma^2 read as mass:", (MN0[1]**2-MN0[0]**2)/(MN0[2]**2-MN0[0]**2))
print("uniform Z_E0 product |z0z1z2| =", abs(np.prod(Z_E0)), "cos(2/3)/(2 sqrt2) =", np.cos(2/3)/(2*np.sqrt(2)))
