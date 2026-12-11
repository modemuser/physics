import sys
sys.dont_write_bytecode = True

import json
import math
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parent


def binary_entropy(w: float) -> float:
    a = 1.0 - w
    s = 0.0
    if w > 1e-15:
        s -= w * math.log(w)
    if a > 1e-15:
        s -= a * math.log(a)
    return s


def main():
    t8 = json.load(open("sims/batch19/TheSameMapOnTheStack/results.json"))
    t_steps = [0, 1, 5, 10, 20, 30, 50]

    lines = [
        "K5 TheSkyAgain (E10..E13 boost wall: S1 pair entropy H(omega_stack(t)) & factor-of-2 temperature check)",
        "=" * 98,
        "1) Formal horizon temperature under BOTH factor-of-2 conventions (batch19-draft-notes U7/T8/CRY-1270):",
        "   - With u_stack = tanh(t ln rho_n + phi_0) (H11: phi = t ln rho_n => N_stack = exp(-2 phi) = rho_n^{-2t}):",
        "     Analogue kappa_H11 = 2 ln rho_n; T3 i*pi periodicity gives Delta t_E = i*pi / ln rho_n => T_H11 = ln(rho_n) / pi,",
        "     OR 2*i*pi full-circle periodicity gives T_2pi = ln(rho_n) / (2 pi) (identical numerically to CRY-1270 kappa=ln rho_n!).",
        "",
        "   n   rho_n        ln(rho_n)    T(i*pi)=ln(rho)/pi   T(2pi)=ln(rho)/(2pi)  M_n(H11)=1/(8 ln r)  M_n(CRY1270)=1/(4 ln r)",
    ]

    summary_rows = []
    for r in t8["summary"]:
        n = r["n"]
        rho = r["rho"]
        lr = r["ln_rho"]
        T_ipi = lr / math.pi
        T_2pi = lr / (2.0 * math.pi)
        Mn_H11 = 1.0 / (8.0 * lr)
        Mn_1270 = 1.0 / (4.0 * lr)
        summary_rows.append({
            "n": n, "rho": rho, "ln_rho": lr,
            "T_ipi": T_ipi, "T_2pi": T_2pi,
            "Mn_H11": Mn_H11, "Mn_CRY1270": Mn_1270,
        })
        lines.append(
            f"  {n:2d}  {rho:.10f}  {lr:.8f}     {T_ipi:.8f}          {T_2pi:.8f}           {Mn_H11:.4f}               {Mn_1270:.4f}"
        )

    lines.extend([
        "",
        "2) S1 Reduced pair state along boost wall phi_stack(t) = t * ln(rho_n) (phi_0 = 0):",
        "   t     n=10: u      H(om)      purity    |  n=12: u      lam(rad)   H(om)      purity     N_stack",
    ])
    rho10 = [r["rho"] for r in summary_rows if r["n"] == 10][0]
    rho12 = [r["rho"] for r in summary_rows if r["n"] == 12][0]

    traj_rows = []
    for t in t_steps:
        p10 = t * math.log(rho10)
        u10 = math.tanh(p10)
        w10 = 0.5 * (1.0 + u10)
        H10 = binary_entropy(w10)
        pur10 = 1.0 - 2.0 * w10 * (1.0 - w10)

        p12 = t * math.log(rho12)
        u12 = math.tanh(p12)
        w12 = 0.5 * (1.0 + u12)
        lam12 = math.asin(math.sqrt(w12))
        H12 = binary_entropy(w12)
        pur12 = 1.0 - 2.0 * w12 * (1.0 - w12)
        N12 = math.exp(-2.0 * p12)

        traj_rows.append({
            "t": t, "n10_u": u10, "n10_H": H10, "n10_pur": pur10,
            "n12_u": u12, "n12_lam": lam12, "n12_H": H12, "n12_pur": pur12, "n12_N": N12,
        })
        lines.append(
            f"  {t:2d}   {u10:.6f}   {H10:.6f}   {pur10:.6f}  |  {u12:.6f}   {lam12:.5f}   {H12:.6f}   {pur12:.6f}   {N12:.3e}"
        )

    lines.extend([
        "",
        "Verdict:",
        "  1. Under E12 (rho_12 = 1.261231), H(omega_stack(t)) decays exponentially from ln 2 = 0.69315 at t=0",
        f"     to {traj_rows[3]['n12_H']:.5f} at t=10, {traj_rows[4]['n12_H']:.6f} at t=20, and {traj_rows[5]['n12_H']:.6f} at t=30: modes saturate rapidly to pure |11>.",
        "  2. Factor-of-2 settled: u_stack = tanh(t ln rho_n) sets N_stack = rho_n^{-2t}, giving analogue kappa = 2 ln rho_n",
        "     so i*pi-periodic T_H11 = ln(rho_n)/pi (M_11 = 0.6029, NO 1% match to 15/(4 pi) = 1.1937), whereas",
        "     CRY-1270's 1.2053 uses kappa = ln rho_n (equivalent to full-circle 2*i*pi period ln(rho_n)/(2 pi)).",
        "  3. Pair-across-wall status (S1+S2): kinematical Hinge map holds identically (H11), but no boost-plane",
        "     field Hamiltonian or Bunch-Davies state selection exists, so T_n stays strictly a [reading].",
    ])

    out_txt = "\n".join(lines) + "\n"
    (OUT_DIR / "out.txt").write_text(out_txt)
    (OUT_DIR / "results.json").write_text(json.dumps({"summary": summary_rows, "trajectory": traj_rows}, indent=2))
    print(out_txt)


if __name__ == "__main__":
    main()
