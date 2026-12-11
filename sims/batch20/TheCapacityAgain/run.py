import sys
sys.dont_write_bytecode = True

import json
import math
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parent


def main():
    a_cube = 2.2870          # CRY-582 cube side in l_P
    c0_w = 0.192170          # S6 Wilson r=0.5 per 2-comp mode
    a_dirac = 1.2399         # S6 1 Dirac matches 1/(4 l_P^2)
    a_16w = 3.5070           # S6 16 Weyl matches 1/(4 l_P^2)
    t_Msun_s = 4.92549e-6    # G M_sun / c^3 (from memory)
    Msun_over_MPl = 1.9885e38 / 2.17643  # M_sun / M_Pl ~ 9.1365e37 (from memory)

    masses = [
        ("micro_10", 10.0),
        ("meso_1e5", 1.0e5),
        ("solar_1Msun", Msun_over_MPl),
        ("SgrA_4e6Msun", 4.0e6 * Msun_over_MPl),
    ]

    def b_models(M_over_MPl):
        Ma = M_over_MPl / a_cube
        return {
            "const_B30": 30.0,
            "linear_M_over_a": max(2.0, Ma),
            "M_ln_M": max(2.0, Ma * math.log(max(2.0, Ma))),
            "area_M_sq": max(2.0, 4.0 * math.pi * (M_over_MPl ** 2)),
        }

    lines = [
        "J3 TheCapacityAgain (Testing B ~ const, M/a, M ln M, M^2 vs S1+S6, B6 shutoff, CRY-582)",
        "=" * 88,
        f"Scale anchors: CRY-582 a_cube = {a_cube:.4f} l_P; S6 planar c0 = {c0_w:.6f} (a_1Dirac={a_dirac:.4f}, a_16Weyl={a_16w:.4f} l_P).",
        "Isotropic full-ball scales: N_shell ~ 16 pi (M/a)^2, N_full ~ (pi/3) (M/a)^3, S_BH = 4 pi (M/M_Pl)^2.",
        "",
    ]

    all_rows = []
    for name, M in masses:
        Ma = M / a_cube
        S_BH = 4.0 * math.pi * (M ** 2)
        N_shell = 16.0 * math.pi * (Ma ** 2)
        N_full = (math.pi / 3.0) * (Ma ** 3)
        S_S6_16W = 16.0 * c0_w * N_shell  # at crystal spacing a_cube (or exact S_BH at a_16w)
        t_M_s = M * (t_Msun_s / Msun_over_MPl)

        lines.append(f"[{name}] M/M_Pl = {M:.4e} | M/a = {Ma:.4e} | S_BH = {S_BH:.4e} | N_shell = {N_shell:.4e} | N_full = {N_full:.4e}")
        lines.append(f"  S6 shell entanglement (16 Weyl @ a_cube): {S_S6_16W:.4e} ({S_S6_16W/S_BH:.3f} S_BH; exact 1.000 @ a={a_16w} l_P)")
        lines.append("  model             B              t_shut/M    t_shut(s)       B*N_shell/S_BH   B*N_full/S_BH")

        bm = b_models(M)
        for mname, Bval in bm.items():
            t_shut_M = 4.0 * math.log(Bval - 1.0)
            t_shut_s = t_shut_M * t_M_s
            ratio_shell = (Bval * N_shell) / S_BH
            ratio_full = (Bval * N_full) / S_BH
            row = {
                "mass_label": name,
                "M_over_MPl": M,
                "model": mname,
                "B": Bval,
                "t_shut_over_M": t_shut_M,
                "t_shut_s": t_shut_s,
                "B_Nshell_over_SBH": ratio_shell,
                "B_Nfull_over_SBH": ratio_full,
            }
            all_rows.append(row)
            lines.append(
                f"  {mname:16s}  {Bval:12.4e}   {t_shut_M:8.2f}    {t_shut_s:11.4e}     {ratio_shell:12.4e}     {ratio_full:12.4e}"
            )
        lines.append("")

    lines.extend([
        "Synthesis against the three constraints:",
        "  1. S1+S6 Entanglement Area Law (c_0 = 0.192170/mode): already yields S ~ M^2 from O(1) bit per",
        "     shell link (B_local = 2 for Weyl pair -> B_Nshell ~ M^2 ~ S_BH). Any B growing with M makes",
        "     core bit capacity B*N_full scale as M^4 (B ~ M/a), M^4 ln M, or M^5 (B ~ M^2), exceeding S_BH by",
        "     factors ~ 10^{37} .. 10^{114} at solar mass unless core bits are inert / traced out (see J6).",
        "  2. Batch 19 B6 / S8 last-bit shutoff t_shut = 4M ln(B - 1):",
        "     - const B=30 gives t_shut = 13.47 M (~0.066 ms at 1 M_sun), sub-logarithmic in M (no M ln M).",
        "     - B ~ M/a gives t_shut = 4M ln(M/a) ~ 347 M at 1 M_sun (~1.71 ms, matches fast scrambling ~ 2M ln S_BH / 1!).",
        "     - B ~ M^2 gives t_shut = 8M ln(M/a) ~ 707 M at 1 M_sun (~3.48 ms, twice the 4M ln(M/a) scale).",
        "  3. Tension: B ~ O(1) matches S_BH = A/4 via S6 without excess interior entropy, but gives O(M) shutoff;",
        "     B ~ M/a matches 4M ln(M/a) scrambling/return timescales (~2 ms at 1 M_sun, matching B5 proton scale),",
        "     but overfills N_full unless interior omega=1 sites decouple (pure product state H(1)=0, J6).",
    ])

    out_txt = "\n".join(lines) + "\n"
    (OUT_DIR / "out.txt").write_text(out_txt)
    (OUT_DIR / "results.json").write_text(json.dumps({"rows": all_rows}, indent=2))
    print(out_txt)


if __name__ == "__main__":
    main()
