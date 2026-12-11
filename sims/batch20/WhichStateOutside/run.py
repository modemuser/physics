import sys
sys.dont_write_bytecode = True
import math
import json

M = 1.0
kappa = 1.0 / (4.0 * M)
T_H = kappa / (2.0 * math.pi)

# Effective Hawking luminosity scale (1+1 fermionic greybody-1 flux: pi/12 * T_H^2 for 1 Weyl mode, times 1/2 for fermion)
# Wait: for 1 massless 2D fermion (1 chiral outgoing mode): F_steady = (pi/12) * T_H^2 * (1/2)?
# int_0^inf E/(e^{E/T}+1) dE / (2 pi) = (pi^2/12) T^2 / (2 pi) = (pi/24) T^2.
F_steady = (math.pi / 24.0) * (T_H ** 2)

def shutoff_time(B, M_val=1.0):
    # From N(t) ~ exp(-kappa t) hitting N_1 = 1/(B-1) -> t_shutoff = (1/kappa) ln(B-1) = 4M ln(B-1)
    # (Matching Batch 19 B6's 4M ln(B-1)!)
    return 4.0 * M_val * math.log(B - 1.0)

rows = []
for B in [30, 100, 300, 1000, 10**6]:
    phi1 = 0.5 * math.log(B - 1.0)
    N1 = 1.0 / (B - 1.0)
    t_shut = shutoff_time(B, M)
    # Time-integrated energy emitted during transient burst ~ F_steady * t_shut (rough smooth-ramp estimate)
    E_burst = F_steady * t_shut
    rows.append({"B": B, "phi_1": phi1, "N_1": N1, "t_shutoff_M": t_shut, "E_burst_over_M": E_burst / M})

lines = [
    "=== S8: WhichStateOutside — State Comparison & Finite-Time Collapse ===",
    f"M = {M}, kappa = {kappa}, T_H = {T_H:.6f}, steady 1D chiral fermion flux F_steady = {F_steady:.6e} M^-2",
    "",
    "Three candidate states:",
    "  1. Hartle-Hawking |0_W> (selected by i*pi periodicity, U9/S2): equilibrium, F_in = F_out, F_net = 0.",
    "  2. Boulware |0_B> (static H_R ground state): T = 0, F_in = F_out = 0, singular at u -> 1.",
    "  3. Unruh collapse state |0_in> (finite-time formation):",
    "     - Continuum B = inf: steady outgoing thermal flux F_out -> F_steady (unless backreaction evaporates M).",
    "     - Whole counts finite B: collapse stalls at N_1 = 1/(B-1), shutting off burst at t_shut ~ 4M ln(B-1):",
]
for r in rows:
    lines.append(f"       B={r['B']:<7} phi_1={r['phi_1']:.4f}  N_1={r['N_1']:.2e}  t_shut={r['t_shutoff_M']:6.2f} M  E_burst/M={r['E_burst_over_M']:.3e}")

out = "\n".join(lines) + "\n"
with open("sims/batch20/WhichStateOutside/out.txt", "w") as f:
    f.write(out)
with open("sims/batch20/WhichStateOutside/results.json", "w") as f:
    json.dump({"F_steady": F_steady, "rows": rows}, f, indent=2)
print(out)
