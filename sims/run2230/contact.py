"""Run 2230: the net's contact constant for s states (a guide for the continuum extrapolation, by hand + numbers).

First order in the net's graininess, an s state of hydrogen sampled on the sites (site amplitude 2 psi_c: one site per
volume 4) sees, beside the continuum -alpha/r, a contact term  dE = -g C |psi_c(0)|^2  with
   C = lim_{Lam -> inf} [ 4 sum_sites K(x) exp(-r^2/Lam^2) - int d^3x exp(-r^2/Lam^2)/(pi r) ],  the integral = 2 Lam^2.
With g = pi/(M a_B), |psi_c(0)|^2 = 1/(pi n^3 a_B^3): relative to |E_n| = 1/(2 M n^2 a_B^2):  delta_pot(ns) = 2C/(n a_B^2).
The kinetic part (angular average of T = p^2/2M - (3/40M + 1/8M^3) p^4, from 4.1-4.2 of the notes):
   delta_kin(nl) = (3/20 + 1/4) * 2 * (4n/(l+1/2) - 3)/(n^2 a_B^2) * ... (M = 1)
"""
import sys, os, math
sys.dont_write_bytecode = True
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from atomlib import kernel_at

R = 110
ax = np.arange(-R, R + 1)
X, Y, Z = np.meshgrid(ax, ax, ax, indexing='ij')
sel = (X % 2 == Y % 2) & (Y % 2 == Z % 2)
x, y, z = np.abs(X[sel]), np.abs(Y[sel]), np.abs(Z[sel]); del X, Y, Z, sel
r = np.sqrt(x.astype(float) ** 2 + y ** 2 + z ** 2)
K = kernel_at(x.astype(np.int64), y.astype(np.int64), z.astype(np.int64))
lines = []
for Lam in (6, 8, 10, 12, 16, 20, 24, 28):
    w = np.exp(-(r / Lam) ** 2)
    C = 4 * np.sum(K * w) - 2 * Lam ** 2
    lines.append(f"Lam = {Lam:3d}: C = {C:.6f}")
    print(lines[-1])
Cf = float(C)
M = 1.0
for (n, l, nm) in ((1, 0, "1s"), (2, 0, "2s"), (2, 1, "2p"), (3, 2, "3d")):
    p4 = (4 * n / (l + 0.5) - 3) / n ** 4            # <p^4> a_B^4 for hydrogen
    dkin = (3 / 40 + 1 / 8) * p4 * 2 * n ** 2         # relative deepening * a_B^2  (M = 1)
    dpot = 2 * Cf / n if l == 0 else 0.0
    lines.append(f"{nm}: first-order relative deepening x a_B^2: kinetic {dkin:.4f} + contact {dpot:.4f} = {dkin + dpot:.4f}")
    print(lines[-1])
open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "out_contact.txt"), "w").write("\n".join(lines) + "\n")
