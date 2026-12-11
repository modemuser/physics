#!/usr/bin/env python3
"""
Batch 22 — K7: GravityChapterAtFirstOrderInC
The gravity chapter assumes empty space at exactly omega_inf = 1/2 (u_inf = 0, N_inf = 1, psi_inf = 1).
With K1's cosmic drift of rate c around t = 0: omega_inf(t) = 1/2 + (c/4)*t + O(c^2), phi_inf(t) = c*t/2,
compute exact first-order-in-c changes under two natural ways to superpose a body of mass M onto the drifting background:
  Composition A (Additive height on Hinge): phi(rho, t) = c*t/2 + artanh(M/(2 rho))
  Composition B (Additive share u): u(rho, t) = tanh(c*t/2) + M/(2 rho) = c*t/2 + u_0(rho) + O(c^2)
"""
import json
from pathlib import Path
import sympy as sp

OUT_DIR = Path(__file__).resolve().parent


def main():
    c, t, M, rho = sp.symbols("c t M rho", real=True, positive=True)
    u0 = M / (2 * rho)
    phi0 = sp.atanh(u0)

    # Far background to O(c):
    N_inf = sp.series(sp.exp(-c * t), c, 0, 2).removeO()
    psi2_inf = sp.series((2 / (1 + sp.exp(-c * t))) ** 2, c, 0, 2).removeO()

    # Composition A: phi(rho, t) = c*t/2 + artanh(u0)
    phi_A = c * t / 2 + phi0
    u_A = sp.tanh(phi_A)
    N_A = sp.exp(-2 * phi_A)
    psi2_A = (1 + u_A) ** 2
    c_light_A = N_A / psi2_A

    N_A_ser = sp.simplify(sp.series(N_A, c, 0, 2).removeO())
    psi2_A_ser = sp.simplify(sp.series(psi2_A, c, 0, 2).removeO())
    c_A_ser = sp.simplify(sp.series(c_light_A, c, 0, 2).removeO())
    # Check fall: proper acceleration d(ln N_A)/d rho is EXACTLY independent of t (since N_A = e^{-ct} N_0(rho)!)
    grad_lnN_A = sp.simplify(sp.diff(sp.log(N_A), rho) - sp.diff(sp.log((1 - u0) / (1 + u0)), rho))

    # Composition B: u(rho, t) = tanh(c*t/2) + u0
    u_B = sp.tanh(c * t / 2) + u0
    N_B = (1 - u_B) / (1 + u_B)
    psi2_B = (1 + u_B) ** 2
    c_light_B = N_B / psi2_B

    N_B_ser = sp.simplify(sp.series(N_B, c, 0, 2).removeO())
    psi2_B_ser = sp.simplify(sp.series(psi2_B, c, 0, 2).removeO())
    c_B_ser = sp.simplify(sp.series(c_light_B, c, 0, 2).removeO())
    grad_lnN_B_shift = sp.simplify(sp.series(sp.diff(sp.log(N_B), rho), c, 0, 2).removeO() - sp.diff(sp.log((1 - u0) / (1 + u0)), rho))

    lines = [
        "=== K7: GravityChapterAtFirstOrderInC (SymPy exact O(c)) ===",
        f"Far background (M=0): N_inf = {N_inf}, psi2_inf = {psi2_inf}",
        "\n--- Composition A: Additive height phi = c*t/2 + artanh(M/(2*rho)) ---",
        f"  N_A(rho, t)   = {N_A_ser}  [exact factorization: exp(-c*t) * N_Schw(rho)]",
        f"  psi2_A(rho,t) = {psi2_A_ser}",
        f"  c_A(rho, t)   = {c_A_ser}",
        f"  d(ln N_A)/d rho - d(ln N_0)/d rho = {grad_lnN_A}  (spatial force shape UNCHANGED!)",
        "  Note: u_A -> 1 at rho = M/2 regardless of t (horizon location rho_H = M/2 stays FIXED!).",
        "\n--- Composition B: Additive share u = c*t/2 + M/(2*rho) ---",
        f"  N_B(rho, t)   = {N_B_ser}",
        f"  psi2_B(rho,t) = {psi2_B_ser}",
        f"  c_B(rho, t)   = {c_B_ser}",
        f"  O(c) shift in d(ln N_B)/d rho = {grad_lnN_B_shift}",
        "  Note: horizon u_B = 1 shifts inward/outward with time: rho_H(t) = M / (2*(1 - tanh(ct/2))).",
    ]
    print("\n".join(lines))
    out = {
        "N_inf": str(N_inf), "psi2_inf": str(psi2_inf),
        "A": {"N": str(N_A_ser), "psi2": str(psi2_A_ser), "c": str(c_A_ser), "grad_lnN_shift": str(grad_lnN_A)},
        "B": {"N": str(N_B_ser), "psi2": str(psi2_B_ser), "c": str(c_B_ser), "grad_lnN_shift": str(grad_lnN_B_shift)},
    }
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
