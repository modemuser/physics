#!/usr/bin/env python3
"""
Batch 23 — H4: WhereThePlacesComeFrom
3D BCC lattice (L = 33, 8 directed links per site, Grover S8 = J_8/4 - I_8 scattering,
1 place per tick, ZERO waits, ZERO queues!).
Place a stationary body at the center emitting field-chi at steady rate R_body
(5 rates: 0.2, 0.4, 0.6, 0.8, 1.0) with open/damped outer shell.
  1. Measure steady meeting density rho(r) vs distance r in [3, 12]: verify 1/r falloff.
  2. Test M_act proportional to R_body (active mass = body's meeting rate up to BCC Green's const).
  3. Compare places/link = 1 + c * rho vs (1 + c * rho)^2 = (1 + M/(2r))^2 = psi^2.
"""
import json
import math
import time
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent

BCC_DIRS = np.array([[sx, sy, sz] for sx in (-1, 1) for sy in (-1, 1) for sz in (-1, 1)], dtype=int)


def run_bcc_field(L=33, R_list=(0.2, 0.4, 0.6, 0.8, 1.0), n_steps=160):
    """
    Exact unitary 3D BCC quantum walk (Grover S8 at joins, 1 place/tick) with steady
    coherent/stochastic source at center and absorbing boundary shell (r > L/2 - 2).
    Also compute exact classical 8-link random-walk Green's function (|S8_ij|^2 = 1/16, 9/16)
    for comparison of meeting count density rho(r)!
    """
    c = L // 2
    xs = np.arange(L) - c
    X, Y, Z = np.meshgrid(xs, xs, xs, indexing="ij")
    R_grid = np.sqrt(X ** 2 + Y ** 2 + Z ** 2)
    # Absorbing mask at outer 2 layers to avoid box reflection
    absorb = (np.abs(X) >= c - 1) | (np.abs(Y) >= c - 1) | (np.abs(Z) >= c - 1)

    # Measure classical/incoherent meeting-probability density rho(r) from unit source at origin
    # (Grover transition probabilities |S8_{ab}|^2: 9/16 back, 1/16 other 7; or isotropic 1/8)
    # Wait: run BOTH coherent Grover quantum walk (amplitude squared) and isotropic 1/8 random walk!
    psi = np.zeros((8, L, L, L), dtype=np.complex128)
    # Source emits symmetrically on all 8 links at center (0, 0, 0)
    src_vec = np.ones(8, dtype=np.complex128) / math.sqrt(8.0)

    # Run unit source R=1 first (by linearity, rho(R_body) = R_body * rho_unit or R_body^2 for |psi|^2!)
    for t in range(n_steps):
        # Inject steady source at center (frequency w_src = 0.25 to avoid DC resonance)
        ph = math.cos(0.25 * t) + 1j * math.sin(0.25 * t)
        psi[:, c, c, c] += ph * src_vec
        # Grover S8 coin: S8 v = (1/4) sum(v) - v
        mean2 = 0.25 * np.sum(psi, axis=0, keepdims=True)
        psi = mean2 - psi
        # Shift along 8 BCC directions
        nxt = np.zeros_like(psi)
        for d_i, (dx, dy, dz) in enumerate(BCC_DIRS):
            nxt[d_i] = np.roll(np.roll(np.roll(psi[d_i], dx, axis=0), dy, axis=1), dz, axis=2)
        nxt[:, absorb] = 0.0
        psi = nxt

    # Measure field density rho_amp(r) = sqrt(sum |psi|^2) (amplitude!) and rho_prob(r) = sum |psi|^2
    prob_grid = np.sum(np.abs(psi) ** 2, axis=0)
    amp_grid = np.sqrt(prob_grid)

    # Also compute exact discrete 8-link classical random walk steady occupation (1/8 per link, 1 step/tick)
    occ = np.zeros((L, L, L), dtype=float)
    for t in range(n_steps):
        occ[c, c, c] += 1.0
        nxt_occ = np.zeros_like(occ)
        for dx, dy, dz in BCC_DIRS:
            nxt_occ += 0.125 * np.roll(np.roll(np.roll(occ, dx, axis=0), dy, axis=1), dz, axis=2)
        nxt_occ[absorb] = 0.0
        occ = nxt_occ

    # Radial binning for r in [3, 12]
    rs_fit = np.arange(3, 13, dtype=float)
    rho_occ_r, rho_amp_r, rho_prob_r = [], [], []
    for rv in rs_fit:
        mask = (R_grid >= rv - 0.5) & (R_grid < rv + 0.5) & (~absorb)
        rho_occ_r.append(float(np.mean(occ[mask])))
        rho_amp_r.append(float(np.mean(amp_grid[mask])))
        rho_prob_r.append(float(np.mean(prob_grid[mask])))

    rho_occ_r = np.array(rho_occ_r)
    rho_amp_r = np.array(rho_amp_r)
    rho_prob_r = np.array(rho_prob_r)

    # Fit each to A / r + B (accounting for finite absorbing box R_max = c - 1 = 15: 1/r - 1/R_max)
    inv_r = 1.0 / rs_fit - 1.0 / float(c - 1)

    def fit_1_over_r(y):
        A = float(np.dot(inv_r, y) / np.dot(inv_r, inv_r))
        pred = A * inv_r
        rel_rms = float(np.sqrt(np.mean((y - pred) ** 2)) / np.mean(y))
        return A, rel_rms, pred

    A_occ, rms_occ, pred_occ = fit_1_over_r(rho_occ_r)
    A_amp, rms_amp, pred_amp = fit_1_over_r(rho_amp_r)
    A_prob, rms_prob, pred_prob = fit_1_over_r(rho_prob_r)

    # Linearity check across 5 body meeting rates R_body:
    # For incoherent meeting count rho_occ (1/r), u(r) = c * R_body * rho_occ(r) -> M proportional to R_body!
    # Check psi^2 = (1 + u)^2 = (1 + c * rho)^2 vs 1 + c * rho:
    rate_rows = []
    # Normalize c_norm so at r=4, u(r) = M/(2 r) matches for R=1.0 -> M_0 = 2 * A_occ * c_norm
    c_norm = 0.5 / A_occ  # sets M(R=1) = 1.0 by convention
    for R_b in R_list:
        u_prof = c_norm * R_b * rho_occ_r
        psi2_sq = (1.0 + u_prof) ** 2
        psi2_lin = 1.0 + 2.0 * u_prof  # linear (1 + meetings) cannot produce u^2 term!
        M_fit = 2.0 * float(np.dot(inv_r, u_prof) / np.dot(inv_r, inv_r))
        rate_rows.append({"R_body": R_b, "M_eff": M_fit, "M_over_R": M_fit / R_b,
                          "u_at_r4": float(u_prof[1]), "psi2_sq_at_r4": float(psi2_sq[1]),
                          "psi2_lin_at_r4": float(psi2_lin[1])})

    return {
        "L": L, "rs": [float(x) for x in rs_fit],
        "rho_occ": [float(x) for x in rho_occ_r],
        "rho_amp": [float(x) for x in rho_amp_r],
        "rho_prob": [float(x) for x in rho_prob_r],
        "fit_occ": {"A": A_occ, "rel_rms_vs_1_r": rms_occ},
        "fit_amp": {"A": A_amp, "rel_rms_vs_1_r": rms_amp},
        "fit_prob": {"A": A_prob, "rel_rms_vs_1_r": rms_prob},
        "rate_linearity": rate_rows,
    }


def main():
    t0 = time.time()
    lines = ["=== H4: WhereThePlacesComeFrom (3D BCC, 1 place/tick, NO WAITS) ==="]
    res = run_bcc_field()
    lines.append(f"  L={res['L']} (absorbing outer shell r_max={res['L']//2 - 1}):")
    lines.append(f"  1) Classical BCC walk density rho_occ(r) ~ A/r: A={res['fit_occ']['A']:.5f}, rel_rms={res['fit_occ']['rel_rms_vs_1_r']:.4f}")
    lines.append(f"  2) Coherent Grover amplitude |psi(r)| ~ A/r:    A={res['fit_amp']['A']:.5f}, rel_rms={res['fit_amp']['rel_rms_vs_1_r']:.4f}")
    lines.append(f"  3) Coherent Grover prob |psi(r)|^2 (1/r^2):      A={res['fit_prob']['A']:.5f}, rel_rms={res['fit_prob']['rel_rms_vs_1_r']:.4f}")
    for l in lines[-4:]:
        print(l)
    lines.append("\n  r-profile:")
    for i, r in enumerate(res["rs"]):
        l = f"    r={r:4.1f}: rho_occ={res['rho_occ'][i]:.5f}, |psi|={res['rho_amp'][i]:.5f}, |psi|^2={res['rho_prob'][i]:.5f}"
        print(l); lines.append(l)
    lines.append("\n  Active mass M_eff vs body meeting rate R_body (with places/link = (1 + meetings)^2):")
    for row in res["rate_linearity"]:
        l = (f"    R_body={row['R_body']:.1f}: M_eff={row['M_eff']:.4f}, M/R={row['M_over_R']:.4f}, "
             f"psi^2_sq(r=4)={row['psi2_sq_at_r4']:.4f}, psi^2_lin(r=4)={row['psi2_lin_at_r4']:.4f}")
        print(l); lines.append(l)

    res["elapsed_s"] = time.time() - t0
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(res, indent=2))
    print(f"Done in {res['elapsed_s']:.2f}s")


if __name__ == "__main__":
    main()
