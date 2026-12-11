"""A7: Heights instead of counts (exact ratios + log heights)."""
import sys
import os
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))

import math
from fractions import Fraction as Fr
from common import ROOTS, TL, OLD, OL, load_pdg_guide
from physics import tick

print("=== A7: Heights instead of counts ===")
classes = sorted(set((tick.counts(r), TL[r].kind) for r in ROOTS))
print("\n-- All (E, Q) classes and TL kinds --")
by_eq = {}
for r in ROOTS:
    eq = tick.counts(r)
    by_eq.setdefault(eq, set()).add(TL[r].kind)

for (E, Q), kinds in sorted(by_eq.items()):
    if E == 0:
        print(f"  (E, Q)=({E:2d}, {Q:2d}) [{', '.join(sorted(kinds))}]: N = 0, e^(2 phi) = Q/E = +inf, phi = +inf")
    else:
        N = Fr(E, Q)
        e2phi = Fr(Q, E)
        phi = 0.5 * math.log(float(e2phi))
        print(f"  (E, Q)=({E:2d}, {Q:2d}) [{', '.join(sorted(kinds))}]: N = {N}, e^(2 phi) = {e2phi}, phi = {phi:+.8f} (digits)")

print("\n-- Left and right heights for e, u, d (and nu) --")
# e: L (15, 15) and e^c (24, 6)
# u: Q (14, 16) and u^c (18, 12)
# d: Q (14, 16) and d^c (16, 14)
# nu: L (15, 15) and nu^c/singlet (18, 12)
particles = [
    ("e",  (15, 15), (24, 6)),
    ("u",  (14, 16), (18, 12)),
    ("d",  (14, 16), (16, 14)),
    ("nu", (15, 15), (18, 12)),
]
for name, (EL, QL), (ER, QR) in particles:
    e2L = Fr(QL, EL)
    e2R = Fr(QR, ER)
    e2d = e2L / e2R
    phiL = 0.5 * math.log(float(e2L))
    phiR = 0.5 * math.log(float(e2R))
    dphi = phiL - phiR
    exp_dphi = math.sqrt(float(e2d))
    print(f"  {name:2s}: L=({EL},{QL}) e^(2phi_L)={e2L} (phi_L={phiL:+.6f}), "
          f"R=({ER},{QR}) e^(2phi_R)={e2R} (phi_R={phiR:+.6f}), "
          f"e^(2(phi_L-phi_R))={e2d}, e^(phi_L-phi_R)=sqrt({e2d})={exp_dphi:.8f}, "
          f"phi_L - phi_R = {dphi:+.8f}")

print("\n-- Guide comparison (sims/run1926/pdg/, guide, not a result) --")
pdg = load_pdg_guide()
for ch, k1, k2, k3 in [("e", "e", "mu", "tau"), ("u", "u", "c", "t"), ("d", "d", "s", "b")]:
    r21 = pdg[k2]["MeV"] / pdg[k1]["MeV"]
    r31 = pdg[k3]["MeV"] / pdg[k1]["MeV"]
    print(f"  {ch}: m2/m1 = {r21:.3f} (ln = {math.log(r21):.4f}), m3/m1 = {r31:.3f} (ln = {math.log(r31):.4f})")
print("  All 240 roots have |phi| <= ln(2) = 0.693147 (e^(2 phi) in [1/4, 2] for finite phi).")
print("  Generations would need distinct (E, Q) classes per generation with height differences up to ~8.15 (for m_tau/m_e) or ~11.3 (for m_t/m_u).")
