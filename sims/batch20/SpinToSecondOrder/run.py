import sys
sys.dont_write_bytecode = True

import json
import math
from pathlib import Path
import numpy as np
from scipy.optimize import brentq

OUT_DIR = Path(__file__).resolve().parent


def kerr_exact(chi: float):
    """Exact dimensionless (M=1) Kerr horizon, ergosphere, R_ph^-, R_ph^+, ISCO^-, ISCO^+, oblateness."""
    rp = 1.0 + math.sqrt(max(0.0, 1.0 - chi * chi))
    r_erg_eq = 2.0
    r_erg_pole = rp
    if chi == 0.0:
        r_ph_m = 3.0
        r_ph_p = 3.0
        r_isco_m = 6.0
        r_isco_p = 6.0
    else:
        r_ph_m = 2.0 * (1.0 + math.cos((2.0 / 3.0) * math.acos(-chi)))
        r_ph_p = 2.0 * (1.0 + math.cos((2.0 / 3.0) * math.acos(+chi)))
        z1 = 1.0 + ((1.0 - chi * chi) ** (1.0 / 3.0)) * (
            ((1.0 + chi) ** (1.0 / 3.0)) + ((1.0 - chi) ** (1.0 / 3.0))
        )
        z2 = math.sqrt(3.0 * chi * chi + z1 * z1)
        r_isco_m = 3.0 + z2 - math.sqrt(max(0.0, (3.0 - z1) * (3.0 + z1 + 2.0 * z2)))
        r_isco_p = 3.0 + z2 + math.sqrt(max(0.0, (3.0 - z1) * (3.0 + z1 + 2.0 * z2)))

    # Horizon Gaussian curvature K_eq vs K_pole on (theta, phi)
    a2 = chi * chi
    K_eq = (rp * rp + a2) / (rp ** 4)
    K_pole = (rp * rp - 3.0 * a2) / ((rp * rp + a2) ** 2)
    return {
        "chi": chi,
        "r_plus": rp,
        "r_erg_eq": r_erg_eq,
        "ergo_width_eq": r_erg_eq - rp,
        "r_ph_pro": r_ph_m,
        "r_ph_retro": r_ph_p,
        "r_isco_pro": r_isco_m,
        "r_isco_retro": r_isco_p,
        "K_pole_over_K_eq": K_pole / K_eq,
    }


def linear_mark_current_orbits(chi: float):
    """
    Present model: static two-rules diagonal (g_00 = -(1 - 2/R), g_RR = (1 - 2/R)^-1, R^2 dOmega^2)
    PLUS Batch 19 O(J) solenoidal mark current g_{0 phi} = -2 * chi / R (M=1).
    Compute exact equatorial null (R_ph^+-) and timelike circular ISCO (R_isco^+-).
    """
    # For ds^2 = -f(R) dt^2 - 2 w(R) dt dphi + f(R)^-1 dR^2 + R^2 dphi^2,
    # where f(R) = 1 - 2/R and w(R) = 2 * chi / R:
    # Determinant D(R) = f * R^2 + w^2.
    # For radial motion: f^-1 Rdot^2 = (R^2 E^2 - 2 w E L - f L^2) / D(R) - kappa,
    # Wait: E = -p_t = f tdot + w phidot, L = p_phi = -w tdot + R^2 phidot.
    # Inverting: tdot = (R^2 E - w L)/D, phidot = (w E + f L)/D.
    # Norm condition -f tdot^2 - 2 w tdot phidot + f^-1 Rdot^2 + R^2 phidot^2 = -kappa:
    # Simplifies identically to f^-1 Rdot^2 = (R^2 E^2 - 2 w E L - f L^2) / D - kappa!
    # Multiplying by f: Rdot^2 = f * [(R^2 E^2 - 2 w E L - f L^2)/D - kappa].
    # For null (kappa = 0): circular photon orbit requires W(R, b) = 0 and dW/dR = 0 for impact param b = L/E,
    # where W(R, b) = R^2 - 2 w b - f b^2 = R^2 - (4 chi / R) b - (1 - 2/R) b^2!
    # Wait: even simpler! For prograde (b > 0) and retrograde (b < 0), W = 0 gives quadratic in b:
    # (1 - 2/R) b^2 + (4 chi / R) b - R^2 = 0 => b_+- (R) = (-2 chi/R +- sqrt(4 chi^2/R^2 + R^2 - 2R)) / (1 - 2/R)!
    # Photon sphere sits at the extremum d b_+ / dR = 0 (prograde) and d b_- / dR = 0 (retrograde)!
    def find_r_ph(sign: int):
        # Exact polynomial from null circular conditions g_00 + 2 g_0phi Om + R^2 Om^2 = 0 and d/dR = 0:
        # Prograde (R <= 3): R (3 - R) = 2*sqrt(3)*chi -> max LHS is 9/4 at R=1.5, equals 2.0 at R=2 (horizon chi = 1/sqrt(3) = 0.57735).
        # Retrograde (R >= 3): R (R - 3) = 2*sqrt(3)*chi -> exact closed-form root!
        c2 = 2.0 * math.sqrt(3.0) * chi
        if sign == -1:
            return 0.5 * (3.0 + math.sqrt(9.0 + 4.0 * c2))
        disc = 9.0 - 4.0 * c2
        if disc < 0.0:
            return None  # prograde circular photon orbit disappears completely for chi > 3*sqrt(3)/8 = 0.6495!
        r_root = 0.5 * (3.0 + math.sqrt(disc))
        return r_root if r_root > 2.0 else None

    def E_circ(R: float, sign: int):
        Om = (-chi + sign * math.sqrt(chi * chi + R ** 3)) / (R ** 3)
        f = 1.0 - 2.0 / R
        w = 2.0 * chi / R
        norm2 = f + 2.0 * w * Om - R * R * Om * Om
        if norm2 <= 0.0:
            return None
        return (f + w * Om) / math.sqrt(norm2)

    def find_r_isco(sign: int):
        rs = np.linspace(2.02, 10.5, 420)
        vals = []
        valid_rs = []
        for rv in rs:
            ec = E_circ(float(rv), sign)
            if ec is not None:
                valid_rs.append(float(rv))
                vals.append(ec)
        if len(vals) < 3:
            return None
        idx_min = int(np.argmin(vals))
        if idx_min == 0:
            return None  # minimum pushed inside R = 2.02 static horizon (unstable down to R=2!)
        r_lo = valid_rs[max(0, idx_min - 1)]
        r_hi = valid_rs[min(len(valid_rs) - 1, idx_min + 1)]
        def dE(R):
            h = 1e-4
            ep = E_circ(R + h, sign)
            em = E_circ(R - h, sign)
            return (ep - em) / (2.0 * h)
        if dE(r_lo) * dE(r_hi) < 0:
            return brentq(dE, r_lo, r_hi)
        return valid_rs[idx_min]

    r_ph_pro = find_r_ph(+1)
    r_ph_ret = find_r_ph(-1)
    r_isco_pro = find_r_isco(+1)
    r_isco_ret = find_r_isco(-1)
    return {
        "r_plus_model": 2.0,     # g_00 = 0 sits at u = 1 (R = 2M)
        "ergo_width_model": 0.0, # no ergosphere distinct from N = 0!
        "r_ph_pro_model": r_ph_pro,
        "r_ph_retro_model": r_ph_ret,
        "r_isco_pro_model": r_isco_pro,
        "r_isco_retro_model": r_isco_ret,
        "K_pole_over_K_eq_model": 1.0,  # conformally flat spatial slice -> spherical!
    }


def fmt_opt(val, fmt="{:5.3f}"):
    return fmt.format(val) if val is not None else " none"


def main():
    chis = [0.0, 0.1, 0.3, 0.5, 0.7, 0.9]
    rows = []
    lines = [
        "J4 SpinToSecondOrder (Two scalar rules + O(J) linear mark current vs Exact Kerr O(a^2))",
        "=" * 92,
        "Comparing M=1 dimensionless Kerr vs scalar two-rules + g_{0phi} = -2*chi/R (spatial psi^4 flat):",
        "",
        "  chi   r+(Kerr)  erg_w(Kerr|Mod)  Rph-(Kerr|Mod)   Rph+(Kerr|Mod)   RISCO-(Kerr|Mod)  RISCO+(Kerr|Mod)  Kp/Kq(Kerr|Mod)",
    ]
    for chi in chis:
        ke = kerr_exact(chi)
        mo = linear_mark_current_orbits(chi)
        merged = {**ke, **mo}
        rows.append(merged)
        lines.append(
            f"  {chi:3.1f}    {ke['r_plus']:6.4f}     {ke['ergo_width_eq']:5.3f}|{mo['ergo_width_model']:5.3f}     "
            f"{ke['r_ph_pro']:5.3f}|{fmt_opt(mo['r_ph_pro_model'])}     {ke['r_ph_retro']:5.3f}|{fmt_opt(mo['r_ph_retro_model'])}     "
            f"{ke['r_isco_pro']:5.3f}|{fmt_opt(mo['r_isco_pro_model'])}      {ke['r_isco_retro']:5.3f}|{fmt_opt(mo['r_isco_retro_model'])}    "
            f"{ke['K_pole_over_K_eq']:+6.3f}|{mo['K_pole_over_K_eq_model']:+5.2f}"
        )

    # Check O(a) linear Taylor slope at chi = 0.01 vs Kerr exact linear term
    chi_eps = 0.01
    ke_e = kerr_exact(chi_eps)
    mo_e = linear_mark_current_orbits(chi_eps)
    slope_ph_kerr = (ke_e["r_ph_retro"] - ke_e["r_ph_pro"]) / (2.0 * chi_eps)
    slope_ph_mod = (mo_e["r_ph_retro_model"] - mo_e["r_ph_pro_model"]) / (2.0 * chi_eps)
    exact_O1_slope = 2.0 / math.sqrt(3.0)

    lines.extend([
        "",
        f"First-order O(a) light-ring splitting slope dR_ph/d(chi) at chi={chi_eps}:",
        f"  Exact Kerr = {slope_ph_kerr:.6f} | Model (g_0phi = -2 chi/R) = {slope_ph_mod:.6f} | 2/sqrt(3) = {exact_O1_slope:.6f}",
        f"Second-order O(a^2) deficit at chi = 0.7 (note model's prograde R_ph^- crosses R=2 static limit at chi = 1/sqrt(3) = 0.5774!):",
    ])
    r07 = [r for r in rows if r["chi"] == 0.7][0]
    r05 = [r for r in rows if r["chi"] == 0.5][0]
    lines.extend([
        f"  Ergosphere width (R_erg - r_+): Kerr(0.7) = {r07['ergo_width_eq']:.4f} M vs Model = 0.0000 M  [NOT FOUND]",
        f"  Oblateness K_pole / K_eq:       Kerr(0.7) = {r07['K_pole_over_K_eq']:+.4f} vs Model = +1.0000    [NOT FOUND]",
        f"  Prograde R_ph^- at chi=0.5:     Kerr = {r05['r_ph_pro']:.4f} M vs Model = {r05['r_ph_pro_model']:.4f} M (err = {(r05['r_ph_pro_model']-r05['r_ph_pro'])/r05['r_ph_pro']*100:+.1f}%); at chi=0.7: Kerr = {r07['r_ph_pro']:.4f} M vs Model = NONE",
        f"  Prograde R_ISCO^- at chi=0.7:   Kerr = {r07['r_isco_pro']:.4f} M vs Model = {fmt_opt(r07['r_isco_pro_model'], '{:.4f}')} M",
    ])

    out_txt = "\n".join(lines) + "\n"
    (OUT_DIR / "out.txt").write_text(out_txt)
    (OUT_DIR / "results.json").write_text(json.dumps({"rows": rows}, indent=2))
    print(out_txt)


if __name__ == "__main__":
    main()
