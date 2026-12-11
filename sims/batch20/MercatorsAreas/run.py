import sys
sys.dont_write_bytecode = True

import json
import math
from pathlib import Path
import sympy as sp

OUT_DIR = Path(__file__).resolve().parent


def symbolic_checks():
    phi, u, M = sp.symbols("phi u M", positive=True)
    alpha = (1 - sp.tanh(phi)) / 2
    omega = (1 + sp.tanh(phi)) / 2
    th_cos = sp.sech(phi)
    sec2 = 1 / (th_cos ** 2)
    inv_4ao = 1 / (4 * alpha * omega)
    res_sec2 = sp.simplify((sec2 - inv_4ao).rewrite(sp.exp))

    psi = 2 * omega
    psi4 = psi ** 4
    rho = M / (2 * sp.tanh(phi))
    R_ar = rho * psi ** 2
    R_phi = 2 * M / (1 - sp.exp(-4 * phi))
    res_R = sp.simplify((R_ar - R_phi).rewrite(sp.exp))
    # Sphere area vs Mercator flat strip area factor:
    # Physical area = 4 pi R^2 = 16 pi M^2 / (1 - e^{-4 phi})^2
    # Ratio psi^4 / sec^2(theta) = 64 alpha omega^5
    res_ratio = sp.simplify((psi4 / sec2 - 64 * alpha * omega ** 5).rewrite(sp.exp))
    # sec^2(theta) * N = 1 / (4 omega^2) = 1 / psi^2
    N = alpha / omega
    res_N_sec2 = sp.simplify((sec2 * N - 1 / (4 * omega ** 2)).rewrite(sp.exp))
    return {
        "res_sec2_eq_1_4ao": str(res_sec2),
        "res_R_areal_phi": str(res_R),
        "res_psi4_over_sec2": str(res_ratio),
        "res_sec2_times_N": str(res_N_sec2),
    }


def main():
    sym = symbolic_checks()
    # Evaluate across phi = [0.05, 0.25, 0.5, 1.0, 1.5, 2.0, 3.0, 5.0] (M = 1)
    phis = [0.05, 0.25, 0.5, 1.0, 1.5, 2.0, 3.0, 5.0]
    rows = []
    lines = [
        "K1 MercatorsAreas (sec^2 theta = 1/(4 alpha omega) vs psi^4 = 16 omega^4 & WAL-194)",
        "=" * 92,
        f"SymPy exact identity residuals: {sym}",
        "",
        "  phi    u=sin th   alpha     omega     sec^2(th)   psi^4=16w^4   R_ar/M    A_phys/(16piM^2)  s_prop/M   A_Merc_band",
    ]
    for phi in phis:
        u = math.tanh(phi)
        alpha = 0.5 * (1.0 - u)
        omega = 0.5 * (1.0 + u)
        sec2 = 1.0 / (4.0 * alpha * omega)
        psi4 = 16.0 * (omega ** 4)
        R_M = 2.0 / (1.0 - math.exp(-4.0 * phi))
        A_norm = 1.0 / ((1.0 - math.exp(-4.0 * phi)) ** 2)
        s_prop = 1.0 / math.sinh(2.0 * phi) - math.log(u)
        # Integrated Mercator strip area relative to 2 pi phi_step vs sphere cap area 2 pi * u:
        # On unit cylinder of circumference 2 pi, strip height [0, phi] has flat area 2 pi * phi,
        # while sphere zone has area 2 pi * sin(theta) = 2 pi * tanh(phi) (stays <= 2 pi)!
        A_merc_over_sph = phi / u
        row = {
            "phi": phi, "u": u, "alpha": alpha, "omega": omega,
            "sec2_theta": sec2, "psi4": psi4, "R_over_M": R_M,
            "A_phys_over_16piM2": A_norm, "s_prop_over_M": s_prop,
            "flat_strip_over_sphere_area": A_merc_over_sph,
        }
        rows.append(row)
        lines.append(
            f"  {phi:4.2f}   {u:7.5f}  {alpha:7.5f}  {omega:7.5f}   {sec2:9.4f}   {psi4:9.4f}    "
            f"{R_M:6.4f}       {A_norm:9.4f}       {s_prop:7.4f}     {A_merc_over_sph:7.4f}"
        )

    lines.extend([
        "",
        "Three-way area & volume comparison:",
        "  1. Mercator map factor sec^2(theta) = 1/(4 alpha omega) = cosh^2(phi): diverges as (1/4) e^{2 phi}",
        "     because a flat cylinder keeps azimuthal circumference 2 pi constant while spherical parallels shrink as cos(theta).",
        "  2. Batch 18 3D spatial metric factor psi^4 = 16 omega^4: bounded in [1, 16] (reaches 16 at phi -> +inf),",
        "     leaving areal area 4 pi rho^2 psi^4 = 16 pi M^2 / (1 - e^{-4 phi})^2 finite (16 pi M^2) at the pole.",
        "  3. WAL-194 proper volume vs area near the limit: because rho = M/(2 tanh phi) -> M/2 and proper distance",
        "     s(phi) ~ 4 M e^{-2 phi} -> 0, spherical shell volume V(s) ~ 16 pi M^2 s stays finite and proportional",
        "     to horizon area A * s (zero exponential blowup inside proper isotropic shells).",
        "  4. Conformal identity connecting them: sec^2(theta) * N = 1/(4 omega^2) = 1/psi^2 -> 1/4 at the limit.",
    ])

    out_txt = "\n".join(lines) + "\n"
    (OUT_DIR / "out.txt").write_text(out_txt)
    (OUT_DIR / "results.json").write_text(json.dumps({"symbolic": sym, "rows": rows}, indent=2))
    print(out_txt)


if __name__ == "__main__":
    main()
