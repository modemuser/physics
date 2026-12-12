"""Run 2341: E8 as the icosians in the package (e8.icosian), and the screen as the Galois split."""
import numpy as np
from fractions import Fraction

from physics.e8 import CARTAN, ROOTS
from physics.e8 import icosian as I
from physics.machine.tick import tick_matrix, day_vector
from physics.modem import screen

R = np.array(ROOTS, dtype=np.int64)
G, D, orb = I.group_of_600(), I.binary_icosahedral(), I.orbits()
print("I1 group of 600:", len(G), " D:", len(D), " orbits:", [len(o) for o in orb])
Phi = I.phi_matrix()
print("I2 Phi integral, Phi^2 = Phi + 1:", bool(np.array_equal(Phi @ Phi, Phi + np.eye(8, dtype=np.int64))),
      " symmetric in the E8 form:", bool(np.array_equal(CARTAN @ Phi, (CARTAN @ Phi).T)))
ic = I.Icosians(unit=orb[0][0])
prods = {ic.mul(x, y) for x in R for y in R}
roots = {tuple(int(c) for c in r) for r in R}
O0 = {tuple(int(c) for c in R[i]) for i in orb[0]}
print("   products of two roots integral; of two units in the units:",
      all(ic.mul(x, y) in O0 for x in O0 for y in O0))
norms = {}
for i, r in enumerate(R):
    norms.setdefault(ic.norm(r), []).append(i)
print("   norms (a, b) = a + b phi of the roots:", {k: len(v) for k, v in norms.items()})
gram = [[ic.form(R_s, R_t) for R_t in np.eye(8, dtype=np.int64)] for R_s in np.eye(8, dtype=np.int64)]
print("   Tr((4 + 2 phi)/5 S(x y*)) on the basis equals the Cartan form:",
      all(gram[i][j] == CARTAN[i][j] for i in range(8) for j in range(8)))
x, y = R[orb[0][3]], R[orb[1][5]]
print("   one product:", tuple(int(c) for c in x), "*", tuple(int(c) for c in y), "=", ic.mul(x, y),
      " conj(x) =", ic.conj(x), " x * conj(x) =", ic.mul(x, ic.conj(x)), " unit =", tuple(int(c) for c in ic.e))

# I3: the five-part
W = tick_matrix()
W6 = np.linalg.matrix_power(W, 6)
W6i = np.linalg.matrix_power(W, 24)
P5 = np.array([[float(v) for v in r] for r in screen.P5()])
Pp, Pm = screen.P5_planes()
A = (np.eye(8) + W6 + W6i) @ P5
print("I3 Phi P5 = (1 + W^6 + W^-6) P5 exactly:", bool(np.allclose(Phi @ P5, A, atol=1e-12)),
      " integers:", np.array_equal(Phi @ (np.eye(8, dtype=np.int64)), Phi))
Gp, Gm = I.galois_halves()
print("   screen plane in the phi half:", bool(np.allclose(Gp @ Pp, Pp, atol=1e-9)),
      "  window plane in the -1/phi half:", bool(np.allclose(Gm @ Pm, Pm, atol=1e-9)))
F = np.eye(8) - P5                                      # what the clock of five fixes (b, u2, V3)
print("   halves on the fixed four: ranks", np.linalg.matrix_rank(Gp @ F, tol=1e-9), np.linalg.matrix_rank(Gm @ F, tol=1e-9),
      " Phi keeps it:", bool(np.allclose(Phi @ F, F @ Phi @ F, atol=1e-9)))
parts = {"b": screen.P1(), "u2": screen.P2(), "V3": screen.P3()}
for name, P in parts.items():
    P = np.array([[float(v) for v in r] for r in P])
    # share of the part in the phi half, in the E8 metric: trace(P Gp) / trace(P)
    share = np.trace(P @ Gp) / np.trace(P)
    keeps = np.allclose(Phi @ P, P @ Phi @ P, atol=1e-9)
    print(f"I4 {name}: share in the phi half {share:.6f}  (1/2 {0.5}, 1/phi^2 {1/I.PHI**2:.6f}, 1/sqrt5 {5**-0.5:.6f});"
          f" Phi keeps it: {keeps}")
# the 240 roots on the phi half: two shells?
sq = sorted({round(float(r @ CARTAN @ Gp @ r), 9) for r in R})
print("   squared lengths of the roots' images in the phi half:", sq,
      " ratio", round(sq[-1] / sq[0], 9) if len(sq) == 2 else None, " phi^2 =", round(I.PHI ** 2, 9))
print("   orbit 0 on the phi half:", sorted({round(float(R[i] @ CARTAN @ Gp @ R[i]), 9) for i in orb[0]}),
      " orbit 1:", sorted({round(float(R[i] @ CARTAN @ Gp @ R[i]), 9) for i in orb[1]}))
