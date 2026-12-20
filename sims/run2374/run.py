"""run2374: where the observed coupling equals the machine's 1/128 (measured values passed in, from memory)."""
import math
from fractions import Fraction
from physics.modem import screening as S, projection as P
ALPHA0 = 1 / 137.035999
LEPTONS = [(0.000510999, 1.0), (0.1056584, 1.0), (1.77686, 1.0)]          # GeV, N_c Q^2
TOP = (172.6, 3 * 4 / 9)
MZ, HAD_MZ, ALPHA_S = 91.1876, 0.0276, 0.118
LIGHT_QUARKS_C = 3 * (4 / 9 + 1 / 9 + 1 / 9 + 4 / 9 + 1 / 9)                # u d s c b: 11/3
had = lambda E: HAD_MZ + S.free_quark_running(E, MZ, LIGHT_QUARKS_C, ALPHA0, ALPHA_S)
machine = float(1 / P.fine_structure(Fraction(-1, 4)))
lep = sum(S.pair_screening(MZ ** 2, m, c, ALPHA0) for m, c in LEPTONS)
print(f"at M_Z: Delta alpha leptons (one loop) {lep:.5f} (0.03150 with higher loops), hadrons {HAD_MZ}, top {S.pair_screening(MZ**2, *TOP, ALPHA0):+.5f}")
print(f"1/alpha(M_Z) on-shell: {S.coupling_seen(MZ, ALPHA0, LEPTONS + [TOP], had(MZ)):.3f} (128.95 quoted)")
E = S.energy_where(machine, ALPHA0, LEPTONS + [TOP], had, 50, 2000)
print(f"1/alpha = {machine:.0f} at sqrt(s) = {E:.1f} GeV (on-shell, one loop leptons; v/sqrt2 = 174.1, m_t = 172.6, M_Z = 91.19)")
for dh in (0.0275, 0.0277):
    h2 = lambda E, dh=dh: dh + S.free_quark_running(E, MZ, LIGHT_QUARKS_C, ALPHA0, ALPHA_S)
    print(f"   with hadrons {dh}: {S.energy_where(machine, ALPHA0, LEPTONS + [TOP], h2, 50, 2000):.1f} GeV")
lep2 = lambda E: had(E) + 0.03150 - sum(S.pair_screening(MZ ** 2, m, c, ALPHA0) for m, c in LEPTONS)   # leptons' higher loops as a constant
print(f"   leptons' higher loops added (+{0.03150 - lep:.5f}): {S.energy_where(machine, ALPHA0, LEPTONS + [TOP], lep2, 50, 2000):.1f} GeV")
print("Mercator distances from the energy found to each charged pair's mass:",
      ", ".join(f"{n} {S.mercator_distance(E, m):.3f}" for n, m in (("e", 0.000510999), ("mu", 0.1056584), ("tau", 1.77686), ("t", 172.6))))
slope = 2 / (3 * math.pi) * (3 + LIGHT_QUARKS_C)
print(f"MS-bar: 1/alpha = 128 at {MZ * math.exp(-(128 - 127.951) / slope):.1f} GeV (slope {slope:.3f} per e-fold; W loops left out)")
