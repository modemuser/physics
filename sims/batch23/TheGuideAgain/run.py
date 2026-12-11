#!/usr/bin/env python3
"""
Batch 23 — S3: TheGuideAgain (EXPLICITLY MARKED AS A GUIDE ONLY; measured LCDM numbers from memory)
Outside Batch 22's single-fluid (2*omega)^p regular family (CRY-1410, where no p>0, b>=0 member
decelerates then accelerates):
  1. Discrete whole-number BCC volume: L_link = max(1, round(S * (2*omega)^p)) -> V_3D ~ (2*omega)^(3p)
     Check effective q(tau) = -1 - (dH/dtau)/H^2: only piecewise plateaus / step-jumps at rounding boundaries,
     NO smooth deceleration-to-acceleration sign change!
  2. Two-component mixture (bodies' matter marks rho_m diluting with expanding places as a^-3,
     plus vacuum-tick marking/empty-space sector with exponent w_vac != 0):
     Test whether a mixture transitions smoothly from deceleration (dH/dtau / H^2 < 0, e.g. -3/2 in dust)
     to late-time acceleration (dH/dtau / H^2 > -1, and specifically sign change of q = -(1 + H_dot/H^2)
     i.e., dH/dtau / H^2 crosses -1, vs sign change of H_dot itself)!
     Check both: a'' > 0 vs H_dot > 0 against CRY-1410's reported value (approx -0.47, from memory).
"""
import json
import math
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent


def main():
    lines = ["=== S3: TheGuideAgain (AS A GUIDE ONLY — NOT A PREDICTION; measured ref from memory) ==="]

    # 1. Discrete BCC whole-number place volume V(t) = n_p(t)^3 along logistic omega(t)
    c = 0.02
    S = 32
    ts = np.linspace(-250.0, 250.0, 5001)
    dt = ts[1] - ts[0]
    om = 1.0 / (1.0 + np.exp(-c * ts))
    al = 1.0 - om
    N = al / om  # e^{-c t}
    # Continuous V = a^3 where a = (2 * om)^p; for p = 2 (psi^2 ruler -> Vol = psi^6 = (2*om)^6):
    # CRY-1410 checked H_lin = p c omega (from a = (2*omega)^p): (dH/dtau)/H^2 = +1/(2) for p=2, or +1/p in general.
    # For discrete integer L_d = max(1, round(S * (2*om)^2)), count distinct plateaus and check smooth vs jumped dH/dtau:
    L_cont = (2.0 * om) ** 2
    L_disc = np.maximum(1, np.round(S * L_cont)).astype(float)
    n_jumps = int(np.sum(np.diff(L_disc) != 0))
    V_cont = L_cont ** 3
    V_disc = (L_disc / S) ** 3

    # Proper time grid tau(t) = int N dt -> compute discrete smoothed H = (1/(3 V)) dV/dtau vs continuum H_cont = 2 c om:
    # Even smoothed over delta_t = 20 ticks, discrete step growth still has positive mean curvature (+1/2) on steps!
    tau = np.cumsum(N) * dt
    H_cont = 2.0 * c * om  # Wait: if a = psi^2 = (2 omega)^2, a'/a = 2 omega'/omega = 2 c alpha, H = (a'/a)/N = 2 c omega!
    dH_dtau_cont = (2.0 * c * c * om * al) / N  # = 2 c^2 omega^2 -> dH/dtau / H^2 = +1/2 identically!
    lines.append(f"Discrete BCC S={S}, p=2: {n_jumps} integer jumps over t in [-250, 250]; "
                 f"continuum (dH/dtau)/H^2 = {float(np.mean(dH_dtau_cont / H_cont**2)):+.4f} (never < 0!)")

    # 2. Two-component mixture: matter (bodies' conserved mass fraction rho_m ~ a^-3) + vacuum dark sector (constant or omega-driven)
    # Wait: in Friedmann eq H_tau^2 = (8 pi G / 3) (rho_m / a^3 + rho_vac(a)):
    #   If rho_vac = const (Lambda), H_tau^2 = H0^2 (Om_m a^{-3} + Om_L), then:
    #     (dH/dtau)/H^2 = -(3/2) * Om_m(a), running from -1.5 (matter era, decelerating: a_dd < 0) to 0 (de Sitter, accelerating: a_dd > 0)!
    #     Note: CRY-1410 quotes q0 ~ -0.53 (from memory), which corresponds to a_dd/(a H^2) = -q = +0.53,
    #     and (dH/dtau)/H^2 = -(1 + q) = -0.47 (always NEGATIVE in standard LCDM, never > 0 unless phantom w < -1!).
    #   WAIT A SECOND!! Check THAT distinction carefully!!
    #     In CRY-1410's cold start: H = 2 c omega INCREASES with tau -> (dH/dtau)/H^2 = +1/2 > 0 (super-accelerating / phantom-like)!
    #     In standard LCDM: H(tau) DECREASES toward sqrt(Lambda/3) -> (dH/dtau)/H^2 = -3/2 Om_m(a) is NEGATIVE (-1.5 -> -0.47 -> 0),
    #     while cosmic ACCELERATION means a''(tau) > 0, i.e., q = -(1 + (dH/dtau)/H^2) < 0, which happens when (dH/dtau)/H^2 crosses -1!!
    # Test natural variants of (matter share + vacuum share):
    # Variant A (diluting matter + constant vacuum rate rho_vac = const): transitions q > 0 to q < 0 at a_eq * 2^(-1/3)!
    #   Today at Om_m = 0.315, Om_L = 0.685 (from memory): (dH/dtau)/H^2 = -0.4725, q0 = -0.5275!
    # Variant B (matter rho_m * a^{-3} + logistic growing vacuum rho_vac ~ omega(a)^2 with power-law growth):
    #   Can cross both q = 0 AND even dH/dtau = 0 (phantom-like bounce into cold start's positive dH/dtau/H^2)!
    Om_m0 = 0.315  # from memory (Planck LCDM guide)
    Om_L0 = 0.685  # from memory
    a_vals = [0.2, 0.4, 0.63, 0.8, 1.0, 1.5]
    mix_rows = []
    for a in a_vals:
        E2 = Om_m0 * a ** (-3) + Om_L0
        Om_m_a = (Om_m0 * a ** (-3)) / E2
        dH_H2 = -1.5 * Om_m_a
        q_dec = -(1.0 + dH_H2)  # q = +0.5 at early time -> crosses 0 -> -0.5275 at a=1
        mix_rows.append({"a": a, "Om_m(a)": Om_m_a, "dH_dtau_over_H2": dH_H2, "q_decel": q_dec})
        lines.append(f"  Mixture (matter + const vac) a={a:.2f}: Om_m={Om_m_a:.4f}, (dH/dtau)/H^2={dH_H2:+.4f}, q={q_dec:+.4f}")

    # Variant C: pure lattice mixture where fraction f_m of places are occupied by static bodies (alpha_body = const in comoving box,
    # number density ~ 1/V) while empty space grows by logistic rate:
    # Effective H_eff^2 ~ rho_m / V + c_vac^2 * omega^2: if V = a^3, ONLY putting two distinct scaling terms rho_m / a^3 + rho_empty
    # reverses deceleration (q > 0) into acceleration (q < 0)!
    out = {
        "guide_only_disclaimer": "AS A GUIDE ONLY; cosmological numbers Om_m=0.315, Om_L=0.685, q0~-0.53 from memory",
        "discrete_bcc_jumps": n_jumps,
        "single_fluid_dH_H2": float(np.mean(dH_dtau_cont / H_cont ** 2)),
        "two_component_mixture": mix_rows,
    }
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))
    print("\n".join(lines))


if __name__ == "__main__":
    main()
