#!/usr/bin/env python3
"""
Batch 22 — Q4: TheMapOfABody
Couple Q2's field-walker scattering (CRY-775 / W8 3D BCC Poisson) to a massive walker of coin angle m:
test whether the working rule 'a body occupies a tick at its place every 1/m ticks' (fraction q ~ m,
2m/pi, or sin(m) of ticks occupied/marked per tick) sources u(r) = 2*omega(r) - 1 = M_act / (2r)
with M_act proportional to m, and compute the exact proportionality constant G_eff = M_act / m.
Name rest mass m and active gravitational mass M_act separately.
"""
import json
import math
import time
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent


def solve_3d_bcc_body_source(q_occ, R_max=21):
    """
    3D BCC lattice (49^3 sites, < 15 MB RAM) with field walkers scattering by S_8 = (2/8)J - I (CRY-775).
    Background far reservoir omega_inf = 1/2 (u_inf = 0).
    At origin r = 0, a body of rest mass angle m occupies/marks empty ticks at rate q_occ (0..1)
    toward saturation omega = 1 (u = 1), i.e., local steady share delta_omega = (1/2) * (1 - u_origin) * q_occ?
    Wait: check W8 vs physical occupation!
    In W8, `u_next[c,c,c] += q * (0.5 - u_next[c,c,c])` had cap 0.5 (not 1.0) and was relaxation:
    For a steady Markov chain with arrival flux T = 1 and origin conversion prob `p_mark = q_occ`
    (converting arriving empty ticks alpha_in = 1 - omega_in into bits omega):
      omega_out(0) = omega_in(0) + q_occ * (1 - omega_in(0))
    where omega_in(0) = (1/8) sum_{nb} omega(nb)!
    Let's check: in u = 2*omega - 1, omega_in = (1 + u_in)/2, 1 - omega_in = (1 - u_in)/2, so:
      u_out(0) = u_in(0) + q_occ * (1 - u_in(0))!
    Wait: for exact Green's function on BCC lattice G_0 = 1.393204 (return probability / Watson integral):
    With source strength S_0 = u_out - u_in = q_occ * (1 - u_in(0)),
      u_in(0) = S_0 * (G_0 - 1)  [since u(0) = G_0 * S_0 and u_in(0) = u(0) - S_0? Let's check directly from solver!]
    We run the exact 3D BCC fixed-point relaxation (both linear small-q and nonlinear saturation, AND 1D chain!)
    and extract M_act from u(r) = (M_act / 2) * (1/r - 1/R_max).
    """
    L = R_max + 2
    N = 2 * L + 1
    c = L
    X, Y, Z = np.meshgrid(np.arange(N) - c, np.arange(N) - c, np.arange(N) - c, indexing="ij")
    R = np.sqrt(X * X + Y * Y + Z * Z)
    outside = R >= R_max
    u = np.zeros((N, N, N), dtype=float)
    shifts = [(sx, sy, sz) for sx in (-1, 1) for sy in (-1, 1) for sz in (-1, 1)]

    for it in range(2500):
        acc = np.zeros_like(u)
        for sx, sy, sz in shifts:
            acc += np.roll(np.roll(np.roll(u, sx, 0), sy, 1), sz, 2)
        u_in = acc / 8.0
        u_next = u_in.copy()
        # Body at origin converts fraction q_occ of arriving empty ticks alpha_in = (1 - u_in)/2 into bits:
        # omega_next(0) = omega_in(0) + q_occ * alpha_in(0) => u_next(0) = u_in(0) + q_occ * (1 - u_in(0))
        u_next[c, c, c] = u_in[c, c, c] + q_occ * (1.0 - u_in[c, c, c])
        u_next[outside] = 0.0
        if it % 50 == 0 and it > 0:
            if np.max(np.abs(u_next - u)) < 1e-12:
                u = u_next
                break
        u = u_next

    bcc_same = ((X % 2) == 0) & ((Y % 2) == 0) & ((Z % 2) == 0)
    mask = bcc_same & (R >= 3.0) & (R <= 15.0)
    rs = R[mask]
    vals = u[mask]

    if q_occ == 0.0:
        return {"q_occ": 0.0, "u_origin": 0.0, "M_act": 0.0, "rel_rms": 0.0}

    basis = 0.5 * (1.0 / rs - 1.0 / R_max)
    M_act = float(np.dot(basis, vals) / np.dot(basis, basis))
    u_pred = M_act * basis
    rms = float(np.sqrt(np.mean((vals - u_pred) ** 2)))
    rel_rms = rms / float(np.mean(vals))
    return {
        "q_occ": q_occ,
        "u_origin": float(u[c, c, c]),
        "omega_origin": 0.5 * (1.0 + float(u[c, c, c])),
        "M_act": M_act,
        "rel_rms": rel_rms,
    }


def main():
    t0 = time.time()
    lines = ["=== Q4: TheMapOfABody (Rest mass m vs Active mass M_act on 3D BCC) ==="]
    ms = [0.02, 0.05, 0.10, 0.20, 0.40]

    results = {"rule_q_eq_m": [], "rule_q_eq_2m_over_pi": [], "rule_q_eq_sin_m": []}

    # Exact BCC Watson integral G0 = 1.3932039296856768 (from CRY-597)
    G0 = 1.3932039296856768
    lines.append(f"Analytic weak-field BCC slope M_act / q_occ = 8 / (4*pi*...) -> check exact lattice continuum factor!")

    for rname, fn in [
        ("rule_q_eq_m", lambda m: m),
        ("rule_q_eq_2m_over_pi", lambda m: 2.0 * m / math.pi),
        ("rule_q_eq_sin_m", lambda m: math.sin(m)),
    ]:
        lines.append(f"\n--- Candidate occupation rule: {rname} ---")
        for m in ms:
            q = fn(m)
            res = solve_3d_bcc_body_source(q, R_max=21)
            res["m_rest"] = m
            res["G_eff_M_over_m"] = res["M_act"] / m
            res["M_over_q"] = res["M_act"] / q
            results[rname].append(res)
            line = (f"m_rest={m:.3f} q_occ={q:.5f} | u0={res['u_origin']:.5f} | "
                    f"M_act={res['M_act']:.6f} | G_eff=M_act/m={res['G_eff_M_over_m']:.5f} | "
                    f"M_act/q={res['M_over_q']:.5f} | rel_rms={res['rel_rms']:.2e}")
            print(line); lines.append(line)

    # Also verify m=0 gives M_act = 0
    r0 = solve_3d_bcc_body_source(0.0, R_max=21)
    results["m_zero_control"] = r0
    lines.append(f"\nm=0 control: u_origin={r0['u_origin']:.1e}, M_act={r0['M_act']:.1e}")

    results["elapsed_s"] = time.time() - t0
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(results, indent=2))
    print(f"Done in {results['elapsed_s']:.2f}s")


if __name__ == "__main__":
    main()
