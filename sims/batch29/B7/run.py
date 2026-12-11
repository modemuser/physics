"""B7: The seven classes as seven heights (u = (Q-E)/30, rho/M = 1/(2u) from CRY-1700)."""
import sys
import os
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))

from fractions import Fraction as Fr
from common import ROOTS, TL, DAY
from physics import tick, hinge

print("=== B7: The seven classes as seven heights ===")
by_eq = {}
for r in ROOTS:
    eq = tick.counts(r)
    by_eq.setdefault(eq, set()).add(TL[r].kind)

print("Order of classes by u (decreasing) / rho/M (increasing for u > 0):")
rows = []
for (E, Q), kinds in sorted(by_eq.items(), key=lambda x: x[0][0]):
    u = Fr(Q - E, DAY)
    N = Fr(E, Q)
    psi2 = (1 + u) ** 2
    rho_M = Fr(1, 2) / u if u != 0 else None
    R_M = rho_M * psi2 if rho_M is not None else None
    rows.append((E, Q, sorted(kinds), u, N, psi2, rho_M, R_M))
    r_str = f"{rho_M} ({float(rho_M):+.4f})" if rho_M is not None else "+inf"
    R_str = f"{R_M} ({float(R_M):+.4f})" if R_M is not None else "+inf"
    print(f"  (E,Q)=({E:2d},{Q:2d}) {str(sorted(kinds)):36s}: u={str(u):6s} N={str(N):4s} psi^2={str(psi2):8s} rho/M={r_str:16s} R/M={R_str}")

print("\n-- Landmark radii in isotropic Schwarzschild (CRY-1700) --")
print("  Limit sphere (N=0, u=1):   rho/M = 1/2,  R/M = 2    <-- W (0, 30) sits here")
print("  Gluons (u=1/3, N=1/2):     rho/M = 3/2,  R/M = 8/3  <-- inside photon sphere R/M = 3")
print("  Photon sphere (R=3M):      rho/M = (1+sqrt(3))/2? (R = rho(1+M/(2rho))^2 = 3M -> rho/M = 1 + sqrt(3)/...)")
print("  ISCO (R=6M):               rho/M ~ 4.95")
print("  Q, Qbar (u=1/15, N=7/8):   rho/M = 15/2, R/M = 128/15 = 8.533 <-- outside ISCO")
print("  L, Lbar, X (u=0, N=1):     rho/M = inf,  R/M = inf  <-- asymptotic infinity")
print("  u < 0 (d^c, u^c, singlets, e^c): 120 roots have E > Q (clock rate N > 1, negative radial slope u = -|u|).")
