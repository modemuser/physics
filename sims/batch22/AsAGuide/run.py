#!/usr/bin/env python3
"""
Batch 22 — K8: AsAGuide (MARKED AS A GUIDE ONLY)
Compare K1's (dH / d tau) / H^2 = +1/2 against standard LCDM today (from memory, no network in sandbox):
  Omega_m ~ 0.315, Omega_Lambda ~ 0.685 => q_0 = Omega_m/2 - Omega_Lambda ~ -0.528 =>
  (dH / d tau) / H^2 = -(1 + q_0) ~ -0.472 (SEEDS notes 'near -0.45 from memory').
Derive and check the entire (p, a, b) family:
  lengths L(t) = (2 * omega)^p,  rate law d omega / dt = c * alpha^a * omega^b,  clock N = alpha / omega.
Find exact symbolic formula for (dH / d tau) / H^2 and classify which (p, a, b), if any, gives
a decelerating-then-accelerating history!
"""
import json
from pathlib import Path
import sympy as sp

OUT_DIR = Path(__file__).resolve().parent


def main():
    p, a, b, c, om = sp.symbols("p a b c omega", real=True, positive=True)
    al = 1 - om
    N = al / om
    L = (2 * om) ** p
    domega_dt = c * (al ** a) * (om ** b)
    domega_dtau = domega_dt / N

    # Expansion rate H = (1/L) * (dL/d tau) = (p / omega) * domega_dtau = p * c * alpha^{a-1} * omega^b
    H = sp.simplify((sp.diff(L, om) / L) * domega_dtau)
    H_expected = p * c * (al ** (a - 1)) * (om ** b)
    assert sp.simplify(H - H_expected) == 0

    # Acceleration ratio R := (dH / d tau) / H^2
    dH_dtau = sp.diff(H, om) * domega_dtau
    R = sp.simplify(sp.powsimp(dH_dtau / (H ** 2), force=True))
    R_expected = (b - (a - 1) * (om / al)) / p
    assert sp.simplify(sp.powsimp(R - R_expected, force=True)) == 0

    # Deceleration parameter q := -1 - R
    q = sp.simplify(-1 - R)

    # Check K1 values (p=2, a=1, b=1):
    R_k1 = R.subs({p: 2, a: 1, b: 1})
    H_k1 = H.subs({p: 2, a: 1, b: 1})

    # Classify regimes as omega runs from 0 (start, omega/alpha -> 0) to 1 (end, omega/alpha -> +inf):
    # Note: d^2 L / d tau^2 > 0 (accelerating expansion!) iff q < 0 iff R > -1 iff (b - (a-1)*r)/p > -1 where r = omega/alpha in (0, +inf)!
    # Case 1 (a = 1, K1's rate d omega/dt = c*alpha*omega^b): R = b/p = const!
    #   For p=2, b=1: R = +1/2 > -1 ALWAYS (super-accelerating, q = -3/2 at all times, never decelerates!).
    # Case 2 (p > 0, b >= 0, a != 1):
    #   - If a > 1: R starts at b/p >= 0 (> -1, accelerating!) and decreases to -inf as r -> +inf (accelerating-then-decelerating: OPPOSITE of standard!).
    #   - If a < 1: -(a-1) > 0, so R starts at b/p at r=0 and GROWS to +inf as r -> +inf!
    #     To be DECELERATING (R < -1) at early times (r -> 0), we MUST have b/p < -1 (i.e. b < 0 for p > 0, SINGULAR rate at omega = 0!)
    #     OR p < 0 (lengths shrinking with omega, contracting universe!).
    # Conclusion: NO natural non-singular (p > 0, b >= 0) member of this (p, a, b) family gives decelerating-then-accelerating!

    lines = [
        "=== K8: AsAGuide (MARKED AS A GUIDE ONLY; no network -> measured value from memory) ===",
        "Measured today (from memory, LCDM Omega_m~0.315, Omega_Lambda~0.685): q_0 ~ -0.53 => (dH/d tau)/H^2 = -(1+q_0) ~ -0.47 (SEEDS: ~ -0.45).",
        f"K1 toy (p=2, a=1, b=1): H = {H_k1}, (dH/d tau)/H^2 = +{R_k1} (q = {-1 - R_k1}), opposite sign to measurement!",
        "",
        "Exact theorem for the (p, a, b) family (L = (2*omega)^p, d omega/dt = c*alpha^a*omega^b, N = alpha/omega):",
        f"  H(omega)          = {H_expected}",
        f"  (dH/d tau) / H^2  = {R_expected}  (where omega/alpha runs from 0 at start to +inf at end)",
        "  Acceleration condition d^2L/d tau^2 > 0  <==>  (dH/d tau)/H^2 > -1.",
        "",
        "Classification (for expanding p > 0):",
        "  1. a = 1 (K1): (dH/d tau)/H^2 = b/p = constant (+1/2 for p=2, b=1: super-accelerating at all times).",
        "     Why +1/2? Two causes: (i) a = 1 kills the -(a-1)*(omega/alpha) deceleration term, (ii) b = 1, p = 2 fixes b/p = +1/2.",
        "  2. a > 1, b >= 0: starts at b/p >= 0 (accelerating) and crosses below -1 later (accelerating -> decelerating: WRONG order).",
        "  3. a < 1: starts at b/p and grows toward +inf (crossing -1 from below ONLY if b/p < -1, i.e., b < -p < 0: singular rate at omega = 0!).",
        "  Verdict: NO regular (p > 0, b >= 0) member of the (p, a, b) family gives a decelerating-then-accelerating expansion history.",
    ]
    print("\n".join(lines))
    out = {
        "guide_only": True,
        "measured_from_memory": -0.47,
        "k1_R": float(R_k1),
        "H_formula": str(H_expected),
        "R_formula": str(R_expected),
        "natural_decel_then_accel_exists": False,
    }
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
