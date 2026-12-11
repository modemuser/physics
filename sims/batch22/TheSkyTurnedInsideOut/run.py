#!/usr/bin/env python3
"""
Batch 22 — K6: TheSkyTurnedInsideOut
Apply CRY-1258's inversion (rho -> R^2/rho, u -> 1/u, N -> -N) to an observer inside a ball of empty space
whose limit surface approaches alpha = 0 (end) vs alpha = 1 (start):
  1) Show which pole corresponds to the inverted far sky surface (alpha = 0, u = 1 -> 1/u = 1, psi -> psi/u, N -> -N:
     the horizon/end surface u = 1 is the FIXED SPHERE of inversion, whereas the start alpha = 1 has u = -1,
     so u -> 1/u sends u = -1 to -1 as well, while the interior ball u < 1 of positive N maps to u' > 1 with N' < 0!).
     Specifically, an observer at rho_obs inside a static/expanding limit sphere sees the far limit surface
     at alpha = 0 (phi -> +inf, N -> 0, T_c -> -0), NOT alpha = 1 (because the black-sphere limit is omega -> 1, alpha -> 0)!
  2) Tabulate the observer's temperature T_obs associated with K1's rate c (T_dS/horizon = c/(2*pi), H(0)/(2*pi) = c/(2*pi),
     H(+inf)/(2*pi) = c/pi) alongside Batch 19 U7's stack turn temperatures ln(rho_n)/(2*pi) and ln(rho_n)/pi for E10..E13!
"""
import json
import math
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent


def coxeter_perron_rho(n):
    """Compute exact Perron-Frobenius boost eigenvalue rho_n > 1 of E_n Coxeter element (n=10..13)."""
    # Cartan matrix of E_n (branch at node 3 in 1-based; standard E8 + tail nodes 9..n)
    C = np.zeros((n, n), dtype=float)
    for i in range(n):
        C[i, i] = 2.0
    edges = [(0, 2), (1, 3), (2, 3)] + [(i, i + 1) for i in range(3, n - 1)]
    for i, j in edges:
        C[i, j] = C[j, i] = -1.0
    # Coxeter product of simple reflections s_i(v) = v - (C_i . v) e_i
    T = np.eye(n)
    for i in range(n):
        S = np.eye(n)
        S[i, :] -= C[i, :]
        T = S @ T
    ev = np.linalg.eigvals(T)
    return float(np.max(np.abs(ev)))


def main():
    lines = ["=== K6: TheSkyTurnedInsideOut ==="]
    lines.append("1. Inversion CRY-1258 (u -> 1/u, N -> -N, alpha' = -alpha/u, omega' = omega/u):")
    lines.append("   - In K1, empty space at 'now' is u = 0 (alpha = omega = 1/2, N = 1);")
    lines.append("     approaching the far end (heat death) has omega -> 1, alpha -> 0, u -> +1, N -> 0.")
    lines.append("   - The inversion sphere u = 1 is the BLACK-SPHERE / HEAT-DEATH END (alpha = 0), NOT the cold start (alpha = 1, u = -1)!")
    lines.append("   - Under u -> 1/u: the interior u in (0, 1) (N > 0) maps to u' in (1, +inf) (N' < 0, alpha' < 0),")
    lines.append("     while the cold-start half u in (-1, 0) maps to u' in (-inf, -1) (also N' < 0, omega' < 0).")

    lines.append("\n2. Observer Temperature T_obs Table (K1 rate c vs E10..E13 stack boost per turn):")
    lines.append("   System              | Perron rho_n   | kappa_eff = ln(rho) or c | T_obs = kappa/(2*pi) | T_obs_alt = kappa/pi")
    stack_rows = []
    for n in [10, 11, 12, 13]:
        rho = coxeter_perron_rho(n)
        lr = math.log(rho)
        t_2pi = lr / (2.0 * math.pi)
        t_pi = lr / math.pi
        stack_rows.append({"n": n, "rho": rho, "ln_rho": lr, "T_ln_rho_over_2pi": t_2pi, "T_ln_rho_over_pi": t_pi})
        lines.append(f"   E{n:2d} stack per turn  | {rho:14.8f} | {lr:24.8f} | {t_2pi:20.8f} | {t_pi:20.8f}")

    # K1 cosmic horizon / expansion rate in own time:
    # At t=0 (now): H(0) = c, dN/dt|_0 = -c, so kappa_K1(now) = c -> T_obs = c/(2*pi) (0.15915 * c)
    # At t->+inf (end): H(+inf) = 2c -> T_obs(end) = H/(2*pi) = c/pi (0.31831 * c)
    k1_rows = [
        {"epoch": "K1 now (t=0, u=0)", "H_over_c": 1.0, "T_obs_over_c": 1.0 / (2.0 * math.pi)},
        {"epoch": "K1 end (t->+inf, u->1)", "H_over_c": 2.0, "T_obs_over_c": 1.0 / math.pi},
    ]
    lines.append(f"   K1 now (H=c)        | —              | 1.0 * c                  | {1/(2*math.pi):.8f} * c         | {1/math.pi:.8f} * c")
    lines.append(f"   K1 end (H=2c)       | —              | 2.0 * c                  | {1/math.pi:.8f} * c         | {2/math.pi:.8f} * c")

    print("\n".join(lines))
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps({"stack_E10_13": stack_rows, "k1": k1_rows}, indent=2))


if __name__ == "__main__":
    main()
