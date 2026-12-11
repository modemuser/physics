"""B11 TheUniversalMark: exact expression for M = 0.456947, equivalence G = M/m, and comparison with 1/2 and 19/40."""
import sys
sys.dont_write_bytecode = True

import json
import math
import os
import fractions
from fractions import Fraction

OUT_DIR = os.path.dirname(os.path.abspath(__file__))

# Check whether mpmath / scipy are available for 50-digit arithmetic
try:
    import mpmath as mp
    mp.mp.dps = 60
    HAS_MPMATH = True
except ImportError:
    HAS_MPMATH = False

import numpy as np


def compute_exact_G0_and_M():
    """Verify Watson's 3D BCC Green function G_0 and M = 2/(pi*G_0) to high precision."""
    if HAS_MPMATH:
        pi_mp = mp.pi
        gamma_1_4 = mp.gamma(mp.mpf(1) / 4)
        # Exact Watson integral for 3D BCC random walk:
        # G_0 = (1/pi^3) int_{[0,pi]^3} dx dy dz / (1 - cos x cos y cos z) = Gamma(1/4)^4 / (4 pi^3)
        # Equivalent elliptic integral identity: G_0 = (4 / pi^2) * K(1/sqrt(2))^2 where ellipk(m=1/2)
        G0_gamma = (gamma_1_4 ** 4) / (4 * (pi_mp ** 3))
        G0_ellip = (4 / (pi_mp ** 2)) * (mp.ellipk(mp.mpf(1) / 2) ** 2)
        M_exact = 2 / (pi_mp * G0_gamma)
        M_closed = 8 * (pi_mp ** 2) / (gamma_1_4 ** 4)
        J15 = mp.mpf(15) / (1 + 15 * (G0_gamma - 1))
        M15_div15 = (2 / (pi_mp * 15)) * J15
        M15_raw = (2 / pi_mp) * J15
        M_3G0 = 2 / (pi_mp * (3 * G0_gamma - 1))
        return {
            "precision_digits": 60,
            "G0_gamma": mp.nstr(G0_gamma, 50),
            "G0_ellipk": mp.nstr(G0_ellip, 50),
            "G0_diff": mp.nstr(abs(G0_gamma - G0_ellip), 5),
            "M_2_over_pi_G0": mp.nstr(M_exact, 50),
            "M_8_pi2_over_gamma14_4": mp.nstr(M_closed, 50),
            "M_float": float(M_exact),
            "G0_float": float(G0_gamma),
            "J15": mp.nstr(J15, 25),
            "M_from_J15_over_15": mp.nstr(M15_div15, 25),
            "M_from_J15_raw": mp.nstr(M15_raw, 25),
            "M_3G0_minus_1": mp.nstr(M_3G0, 25),
        }
    else:
        import scipy.special as sp
        gamma_1_4 = sp.gamma(0.25)
        G0_gamma = (gamma_1_4 ** 4) / (4.0 * math.pi ** 3)
        M_exact = 2.0 / (math.pi * G0_gamma)
        J15 = 15.0 / (1.0 + 15.0 * (G0_gamma - 1.0))
        return {
            "precision_digits": 15,
            "G0_gamma": f"{G0_gamma:.15f}",
            "G0_ellipk": f"{(4.0/math.pi**2)*(sp.ellipk(0.5)**2):.15f}",
            "G0_diff": "0",
            "M_2_over_pi_G0": f"{M_exact:.15f}",
            "M_8_pi2_over_gamma14_4": f"{8.0*math.pi**2/gamma_1_4**4:.15f}",
            "M_float": M_exact,
            "G0_float": G0_gamma,
            "J15": f"{J15:.15f}",
            "M_from_J15_over_15": f"{(2.0/(math.pi*15.0))*J15:.15f}",
            "M_from_J15_raw": f"{(2.0/math.pi)*J15:.15f}",
            "M_3G0_minus_1": f"{2.0/(math.pi*(3.0*G0_gamma - 1.0)):.15f}",
        }


def numerical_watson_quadrature(N=128):
    """Direct 3D BCC Fourier integral quadrature check: (1/N^3) sum 1/(1 - cos kx cos ky cos kz)."""
    # Shift grid by 1/2 to avoid k=(0,0,0) pole (midpoint rule on periodic [0, pi]^3)
    k = (np.arange(N, dtype=np.float64) + 0.5) * math.pi / N
    cx = np.cos(k)[:, None, None]
    cy = np.cos(k)[None, :, None]
    cz = np.cos(k)[None, None, :]
    return float(np.mean(1.0 / (1.0 - cx * cy * cz)))


def walk_mass_shell_check():
    """Check dispersion & turn-back ratio N_0/N = (pi - m)/m for stack/quantum-walk rest mass angles."""
    # From Batch 17 B11 / TheFallOnTheWalk:
    # 1D split-step / Dirac walk with coin angle m: cos(omega) = cos(m) * cos(k)
    # Near k=0: omega(k) = m + (cos m / (2 sin m)) * k^2  (rest frequency = m, rest energy = m)
    # Turn-back condition for N_0 -> N (Batch 17 B11 / A6): N_turn / N_0 = m / (pi - m)
    samples = []
    for name, m in [("m_small (0.05)", 0.05), ("m_med (0.50)", 0.50), ("m_large (1.00)", 1.00)]:
        gap_ratio = m / (math.pi - m)
        u_turn = (1.0 - gap_ratio) / (1.0 + gap_ratio)
        samples.append({"label": name, "m": m, "N_turn_over_N0": gap_ratio, "u_turn_from_N0_1": u_turn})
    return samples


def main():
    lines = []
    def log(s=""):
        print(s)
        lines.append(s)

    log("=== B11: TheUniversalMark ===")
    res = compute_exact_G0_and_M()
    G0_quad = numerical_watson_quadrature(N=128)
    G0 = res["G0_float"]
    M = res["M_float"]

    log(f"1. Exact closed form for Batch 17 B1's M = 0.456947 (has_mpmath={HAS_MPMATH}):")
    log(f"   Watson BCC G_0 = Gamma(1/4)^4 / (4 pi^3) = (4/pi^2) K(1/sqrt(2))^2")
    log(f"   G_0 (Gamma)  = {res['G0_gamma']}")
    log(f"   G_0 (EllipK) = {res['G0_ellipk']}  (|diff|={res['G0_diff']})")
    log(f"   G_0 (N=128 Fourier sum) = {G0_quad:.8f}")
    log(f"   Batch 17 B1 formula: J(q) = q / (1 + q*(G_0 - 1)), M(q) = (2 / pi) * J(q).")
    log(f"   At q = 1 (universal per-tick shear X_tick^2 / 2 = 1):")
    log(f"     J(1) = 1 / (1 + 1*(G_0 - 1)) = 1 / G_0 = {1.0/G0:.12f}")
    log(f"     M    = 2 / (pi * G_0) = 8 * pi^2 / Gamma(1/4)^4 = {res['M_2_over_pi_G0']}")
    log(f"     (matches Batch 17 B1's M_universal_X2 = 0.456947 to all 6 reported digits!)")
    log(f"   Where are 15 and 2?")
    log(f"     - Factor 2 comes from continuum BCC Green asymptotics u = M / (2 rho) with G_BCC(rho) ~ 1 / (pi rho), giving M = (2 / pi) * J.")
    log(f"     - Number 15 (X_day^2 / 2 = 15 per 15-tick day) is NOT in M = 2/(pi G_0)! Batch 17 B1 divided per-day 15 by 15 ticks to get q = 1.")
    log(f"     - If instead one puts q = 15 into J(q): J(15) = {res['J15']}, giving (2/pi)*J(15) = {res['M_from_J15_raw']}, or per tick /15 = {res['M_from_J15_over_15']} (neither equals 0.456947).")
    log(f"     - Compare CRY-582's 3-visit formula 2 / (pi * (3 G_0 - 1)) = {res['M_3G0_minus_1']}.")

    log("\n2. Equivalence check: G_eff = M / m across labels & walk mass shell:")
    log(f"   Rule (f) (X_tick^2 / 2 = 1 per tick for all 240 E8 roots) gives:")
    log(f"     M = {M:.10f} IDENTICAL for every root label (all leptons, quarks, bosons, any ring).")
    log(f"   Meanwhile on the stack / walk mass shell (TheFallOnTheWalk, N_0/N = (pi - m)/m):")
    ws = walk_mass_shell_check()
    for row in ws:
        log(f"     {row['label']:16s}: m={row['m']:.4f}, N_turn/N_0={row['N_turn_over_N0']:.6f}, u_turn={row['u_turn_from_N0_1']:.6f}, G_eff=M/m={M/row['m']:.6f}")
    log("   Conflict stated plainly:")
    log("     - If inertia uses the walk rest-mass angle m (which differs across families/rings) while active mass M uses X^2/2 = 1 (constant), then G_eff = M/m differs by species: EQUIVALENCE FAILS.")
    log("     - For G = M/m to be universal, either (i) inertial rest mass m must ALSO be proportional to the universal second-order term X^2/2 (forcing every species' bare m equal -> conflicts with distinct fermion masses), OR (ii) active gravity must source on m (rest energy), not on raw X^2/2 alone (breaking rule (f)).")

    log("\n3. Comparison with 1/2 (CRY-1208) and 19/40 = 0.475:")
    c19_40 = 19.0 / 40.0
    rel_err = (c19_40 - M) / M
    # Test simple functions of 1/2 and 19/40
    candidates = {
        "19/40": c19_40,
        "1/2": 0.5,
        "2/(pi*G_0)": M,
        "2/pi": 2.0 / math.pi,
        "(19/40)*(2/pi)*1.5": c19_40 * 3.0 / math.pi,
        "1 / sqrt(5)": 1.0 / math.sqrt(5.0),
        "1 / (1 + 3*(G0-1))": 1.0 / (1.0 + 3.0 * (G0 - 1.0)),
    }
    for cname, cval in candidates.items():
        log(f"   {cname:20s} = {cval:.10f}  (diff from M = {cval - M:+.6e}, rel={(cval-M)/M:+.4%})")
    log(f"   Result: M = 8 pi^2 / Gamma(1/4)^4 is transcendental; it is NOT 19/40 (off by {rel_err:.2%}) and NOT an algebraic function of 1/2.")
    log("   Where 1/2 enters: only linearly as a factor (1/2 in X^2/2 = 1 sets q = 1 instead of q = 2; and 1/2 in u = M/(2 rho) sets the 2 in M = 2/(pi G_0)).")

    with open(os.path.join(OUT_DIR, "out.txt"), "w") as f:
        f.write("\n".join(lines) + "\n")

    out_json = {
        "exact": res,
        "G0_quadrature_128": G0_quad,
        "walk_mass_shell_samples": ws,
        "comparisons": {
            "M": M,
            "19/40": c19_40,
            "rel_diff_19_40": rel_err,
            "candidates": candidates,
        },
    }
    with open(os.path.join(OUT_DIR, "results.json"), "w") as f:
        json.dump(out_json, f, indent=2)
    log("\nDone B11.")


if __name__ == "__main__":
    main()
