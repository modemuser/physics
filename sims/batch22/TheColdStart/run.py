#!/usr/bin/env python3
"""
Batch 22 — K1: TheColdStart
Verify symbolically (SymPy) and numerically every formula of the cold start from:
  d omega / dt = c * alpha * omega,  omega(0) = 1/2,  alpha = 1 - omega.
"""
import json
import math
from pathlib import Path
import sympy as sp

OUT_DIR = Path(__file__).resolve().parent


def main():
    c, t = sp.symbols("c t", real=True, positive=True)
    omega = 1 / (1 + sp.exp(-c * t))
    alpha = 1 - omega
    u = sp.simplify(omega - alpha)
    phi = sp.simplify(sp.Rational(1, 2) * sp.log(omega / alpha))
    N = sp.simplify(alpha / omega)
    psi2 = sp.simplify((2 * omega) ** 2)

    # 1. Logistic ODE
    domega_dt = sp.simplify(sp.diff(omega, t) - c * alpha * omega)
    # 2. Hyperbolic & Hinge identities
    u_tanh = sp.simplify((u - sp.tanh(c * t / 2)).rewrite(sp.exp))
    phi_ct = sp.simplify(phi - c * t / 2)
    N_exp = sp.simplify(N - sp.exp(-c * t))
    psi2_u = sp.simplify((psi2 - (1 + u) ** 2).rewrite(sp.exp))

    # 3. Own time tau(t) = int_0^t N(s) ds = (1 - exp(-c*t)) / c
    tau = (1 - sp.exp(-c * t)) / c
    dtau_dt = sp.simplify(sp.diff(tau, t) - N)
    # Time left from t=0 to t=+inf: tau_left = lim_{t->inf} tau(t) = 1/c
    tau_left = sp.limit(tau, t, sp.oo)
    # Proper-time H(t) = (1/psi^2) * d(psi^2)/d tau = (1/(psi^2 * N)) * d(psi^2)/dt
    H = sp.simplify(sp.diff(psi2, t) / (psi2 * N))
    H_target = sp.simplify(c * (1 + u))
    H_diff = sp.simplify((H - H_target).rewrite(sp.exp))
    H_2cw = sp.simplify((H - 2 * c * omega).rewrite(sp.exp))

    # 4. Exact identity (dH / d tau) / H^2 = +1/2 at ALL times!
    dH_dtau = sp.simplify(sp.diff(H, t) / N)
    ratio_dH = sp.simplify((dH_dtau / (H ** 2) - sp.Rational(1, 2)).rewrite(sp.exp))

    checks = {
        "domega_dt - c*alpha*omega": str(domega_dt),
        "u - tanh(c*t/2)": str(u_tanh),
        "phi - c*t/2": str(phi_ct),
        "N - exp(-c*t)": str(N_exp),
        "psi2 - (1+u)^2": str(psi2_u),
        "dtau_dt - N": str(dtau_dt),
        "tau_left": str(tau_left),
        "H - c*(1+u)": str(H_diff),
        "H - 2*c*omega": str(H_2cw),
        "(dH/dtau)/H^2 - 1/2": str(ratio_dH),
    }
    for k, v in checks.items():
        assert v == "0" or k == "tau_left", f"Failed {k}: {v}"

    # Numerical trajectory table across c*t in [-6, -2, 0, +2, +6]
    traj = []
    for ct in [-6.0, -2.0, -1.0, 0.0, 1.0, 2.0, 6.0]:
        om = 1.0 / (1.0 + math.exp(-ct))
        al = 1.0 - om
        uv = om - al
        ph = 0.5 * ct
        Nv = math.exp(-ct)
        p2 = (2.0 * om) ** 2
        th = math.asin(uv)
        lam = math.atan(math.exp(ph))
        tau_c = 1.0 - math.exp(-ct)  # c * tau
        H_c = 1.0 + uv               # H / c
        traj.append({
            "ct": ct, "alpha": al, "omega": om, "u": uv, "phi": ph,
            "theta": th, "lambda": lam, "N": Nv, "psi2": p2,
            "c_tau": tau_c, "H_over_c": H_c,
        })

    lines = ["=== K1: TheColdStart (SymPy exact + numeric) ==="]
    for k, v in checks.items():
        lines.append(f"  {k:30s} = {v}")
    lines.append("\nct     | alpha   | omega   | phi    | theta   | N       | psi2    | c*tau   | H/c")
    for r in traj:
        lines.append(f"{r['ct']:+5.1f}  | {r['alpha']:.5f} | {r['omega']:.5f} | {r['phi']:+6.2f} | "
                     f"{r['theta']:+7.4f} | {r['N']:7.4f} | {r['psi2']:.5f} | {r['c_tau']:+7.4f} | {r['H_over_c']:.5f}")
    print("\n".join(lines))
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps({"checks": checks, "traj": traj}, indent=2))


if __name__ == "__main__":
    main()
