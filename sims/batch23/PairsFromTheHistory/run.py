#!/usr/bin/env python3
"""
Batch 23 — S4: PairsFromTheHistory
Using Batch 22 K4's cold-start background:
  omega(t) = 1/(1 + e^{-c t}), alpha(t) = 1 - omega(t), N(t) = e^{-c t}, psi^2 = (2 omega)^2.
  Proper time tau(t) = (1 - e^{-c t})/c (tending to tau_inf = 1/c as t -> +inf),
  Hubble parameter H(t) = 2 c omega(t).
Compute integrated pair creation per comoving place over the entire history (-inf < t < +inf)
using BOTH Bogoliubov/Dirac lattice sweep (1D chiral mass gap 2 m N(t) or adiabatic violation |dN/dt / N^2|)
AND exact Landau-Zener / Schwinger-Bogoliubov Bogoliubov occupation n_k(t -> +inf) across modes k,
as a function of c / m!
Determine how total pairs created per place n_pairs(c/m) scales with c, and whether it reaches O(1).
"""
import json
import math
from pathlib import Path
import numpy as np
from scipy.linalg import expm

OUT_DIR = Path(__file__).resolve().parent


def bogoliubov_dirac_mode(k, m, c, n_steps=1600, t_span=12.0):
    """
    Integrate 1-mode 2-state Dirac equation in conformal/coordinate time t on cold-start background:
      i d/dt psi_k = H_k(t) psi_k,   H_k(t) = N(t) * (m sigma_z + k_phys(t) sigma_x),
    where N(t) = e^{-c t} (or lattice effective frequency m * N(t) with scale expansion psi^2 = (2*omega)^2 -> k_phys = k / psi^2).
    Check exact Bogoliubov excitation |beta_k|^2 from instantaneous positive-energy ground state at t = -t_span/c
    evolved unitarily to t = +t_span/c!
    """
    t0 = -t_span / c
    t1 = +t_span / c
    dt = (t1 - t0) / n_steps
    # Initial state at t0: positive eigenstate of H_k(t0)
    def H_of(t):
        om = 1.0 / (1.0 + math.exp(-c * t))
        N = math.exp(-c * t)
        psi2 = (2.0 * om) ** 2
        kp = k / psi2
        return N * np.array([[m, kp], [kp, -m]], dtype=complex)

    H0 = H_of(t0)
    ev0, evec0 = np.linalg.eigh(H0)
    psi = evec0[:, 1].astype(complex)  # upper (+E) eigenstate initially (empty negative sea!)
    # Check adiabatic evolution backward/forward with midpoint unitary expm(-i H_mid dt)
    for s in range(n_steps):
        tm = t0 + (s + 0.5) * dt
        Hm = H_of(tm)
        evals, Uv = np.linalg.eigh(Hm)
        # Fast exact 2x2 unitary step via eigendecomposition
        phases = np.exp(-1j * evals * dt)
        psi = Uv @ (phases * (Uv.conj().T @ psi))

    H_end = H_of(t1)
    _, evec_end = np.linalg.eigh(H_end)
    # Pair excitation probability = |<neg_end | psi(t1)>|^2
    p_pair = float(abs(np.vdot(evec_end[:, 0], psi)) ** 2)
    return p_pair


def integrated_pairs_per_place(m=0.25, c=0.05, n_k=24):
    """Integrate n_pairs = int_0^{k_max} |beta_k|^2 dk / (pi) (1D density) and 3D k^2 dk / (2 pi^2) proxy."""
    ks = np.linspace(0.05 * m, 2.5 * m, n_k)
    dk = ks[1] - ks[0]
    betas = np.array([bogoliubov_dirac_mode(float(k), m=m, c=c) for k in ks])
    n_1d = float(np.sum(betas) * dk / math.pi)
    n_3d = float(np.sum((ks ** 2) * betas) * dk / (2.0 * math.pi ** 2))
    # Peak of pair violation ~ late time omega -> 1 (since N -> 0 closes effective gap m*N while |dN/dt|/N = c stays finite!):
    return {
        "c": c, "m": m, "c_over_m": c / m,
        "max_beta_sq": float(np.max(betas)),
        "mean_beta_sq": float(np.mean(betas)),
        "n_pairs_1d": n_1d, "n_pairs_3d": n_3d,
    }


def main():
    lines = ["=== S4: PairsFromTheHistory (cold-start Bogoliubov yield vs c/m, reading only) ==="]
    m = 0.25
    rows = []
    # Also track instantaneous pair production timing along one trajectory c = 0.15, m = 0.25:
    t_grid = np.linspace(-25.0, 25.0, 41)
    c_demo = 0.15
    dt = t_grid[1] - t_grid[0]
    # Integrate instantaneous beta_k(t) along c_demo for k=0.25 to show late peaking (K4 check!)
    H_t = lambda t: math.exp(-c_demo * t) * np.array([[m, 0.25 / ((2.0 / (1.0 + math.exp(-c_demo * t))) ** 2)],
                                                      [0.25 / ((2.0 / (1.0 + math.exp(-c_demo * t))) ** 2), -m]], dtype=complex)
    ev0, evec0 = np.linalg.eigh(H_t(-25.0))
    psi = evec0[:, 1].astype(complex)
    pk_trace = []
    for idx, t in enumerate(t_grid):
        _, ev_t = np.linalg.eigh(H_t(float(t)))
        p_inst = float(abs(np.vdot(ev_t[:, 0], psi)) ** 2)
        if idx in (0, 10, 20, 25, 30, 35, 40):
            pk_trace.append({"t": float(t), "omega": 1.0 / (1.0 + math.exp(-c_demo * float(t))), "p_inst": p_inst})
        if idx < len(t_grid) - 1:
            Hm = H_t(float(t) + 0.5 * dt)
            e_m, u_m = np.linalg.eigh(Hm)
            psi = u_m @ (np.exp(-1j * e_m * dt) * (u_m.conj().T @ psi))

    lines.append("Late-peaking verification (K4, c=0.15, m=0.25, k=0.25):")
    for r in pk_trace:
        lines.append(f"  t={r['t']:+5.1f} (omega={r['omega']:.4f}): p_pair_inst={r['p_inst']:.6f}")

    lines.append("\nTotal pairs created per place vs c/m (m=0.25):")
    for c in [0.02, 0.05, 0.10, 0.15, 0.25, 0.40, 0.80]:
        res = integrated_pairs_per_place(m=m, c=c)
        rows.append(res)
        l = (f"  c={c:.2f} (c/m={res['c_over_m']:5.2f}): max|beta|^2={res['max_beta_sq']:.5f}, "
             f"n_pairs_1D={res['n_pairs_1d']:.6f}, n_pairs_3D={res['n_pairs_3d']:.6e}")
        lines.append(l); print(l)

    out = {"k4_timing": pk_trace, "yield_vs_c": rows}
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))
    print("Wrote S4 out.txt & results.json cleanly.")


if __name__ == "__main__":
    main()
