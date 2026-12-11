#!/usr/bin/env python3
"""
W7 TheStepAsASquareRoot:
Check:
  (1) Is symmetric Strang step U_strang(p, m) = V^2 for a step V in W6's list?
  (2) Is fixed-order step F_z F_y F_x a product of 3 half-steps / third-steps?
  (3) Isotropy (O(p^2) spread across (100), (110), (111), (-1,-1,-1)) of root vs square.
"""
import json
import math
import time
from pathlib import Path
import numpy as np
from scipy.linalg import fractional_matrix_power

OUT_DIR = Path(__file__).resolve().parent


def paulis():
    I2 = np.eye(2, dtype=np.complex128)
    X = np.array([[0, 1], [1, 0]], dtype=np.complex128)
    Y = np.array([[0, -1j], [1j, 0]], dtype=np.complex128)
    Z = np.array([[1, 0], [0, -1]], dtype=np.complex128)
    return I2, X, Y, Z


def qa(ang, mat):
    I2 = np.eye(2, dtype=np.complex128)
    return math.cos(ang) * I2 - 1j * math.sin(ang) * mat


def W_fixed(p):
    _, X, Y, Z = paulis()
    return qa(p[0], X) @ qa(p[1], Y) @ qa(p[2], Z)


def W_rev(p):
    _, X, Y, Z = paulis()
    return qa(p[2], Z) @ qa(p[1], Y) @ qa(p[0], X)


def W_strang(p):
    _, X, Y, Z = paulis()
    return qa(p[0] / 2, X) @ qa(p[1] / 2, Y) @ qa(p[2], Z) @ qa(p[1] / 2, Y) @ qa(p[0] / 2, X)


def lift_4d(U_L, m, m_split="full"):
    """Lift 2x2 Weyl move U_L onto C^2_hand x C^2_spin with Dirac mass coin Cm."""
    I2, X, _, _ = paulis()
    W4 = np.zeros((4, 4), dtype=np.complex128)
    W4[:2, :2] = U_L
    W4[2:, 2:] = U_L.conj().T
    Cm = np.kron(math.cos(m) * I2 - 1j * math.sin(m) * X, I2)
    if m_split == "full":
        return Cm @ W4
    elif m_split == "strang":
        Cm2 = np.kron(math.cos(m / 2) * I2 - 1j * math.sin(m / 2) * X, I2)
        return Cm2 @ W4 @ Cm2
    return W4


def aniso_Op2(U_fn, q_mag=0.005, m=0.05):
    """Relative O(q^2) anisotropy across (100), (110), (111), (-1,-1,-1) matching CRY-1338 convention."""
    dirs = [
        np.array([1.0, 0.0, 0.0]),
        np.array([1.0, 1.0, 0.0]) / math.sqrt(2.0),
        np.array([1.0, 1.0, 1.0]) / math.sqrt(3.0),
        np.array([-1.0, -1.0, -1.0]) / math.sqrt(3.0),
    ]
    c2_vals = []
    for d in dirs:
        p = q_mag * d
        ev = np.linalg.eigvals(U_fn(p))
        w = np.abs(np.angle(ev))
        c2 = (w ** 2 - m ** 2) / (q_mag ** 2)
        c2_vals.extend(c2.tolist())
    mean_c2 = float(np.mean(c2_vals))
    return float((max(c2_vals) - min(c2_vals)) / max(1e-30, mean_c2)), c2_vals


def main():
    t0 = time.time()
    m = 0.05
    qs = [0.005, 0.02, 0.05]

    # 1. Check U_strang(p, m) vs squares V^2 and palindromic V_rev * V_fwd
    sq_checks = []
    for q in qs:
        p = np.array([q, 0.7 * q, 0.4 * q])
        U_strang = lift_4d(W_strang(p), m, m_split="strang")
        U_fixed_half_sq = lift_4d(W_fixed(p / 2), m / 2, m_split="full") @ lift_4d(W_fixed(p / 2), m / 2, m_split="full")
        U_strang_half_sq = lift_4d(W_strang(p / 2), m / 2, m_split="strang") @ lift_4d(W_strang(p / 2), m / 2, m_split="strang")
        # Palindromic half-pair: C(m/2) W_rev(p/2) W_fixed(p/2) C(m/2) ... wait:
        # Note W_fixed(p/2) = qx(p0/2) qy(p1/2) qz(p2/2), so W_fixed(p/2) @ W_rev(p/2) = W_strang(p)!
        U_pair_palin = lift_4d(W_fixed(p / 2) @ W_rev(p / 2), m, m_split="strang")
        # Also test non-symmetric fixed^(1/3) cubed: (lift(W_fixed(p/3), m/3))^3 vs lift(W_fixed(p), m)
        U_fixed = lift_4d(W_fixed(p), m, m_split="full")
        U_third = lift_4d(W_fixed(p / 3), m / 3, m_split="full")
        U_third_cubed = U_third @ U_third @ U_third

        sq_checks.append({
            "q": q,
            "err_strang_vs_Vfixed_half_sq": float(np.linalg.norm(U_strang - U_fixed_half_sq)),
            "err_strang_vs_Vstrang_half_sq": float(np.linalg.norm(U_strang - U_strang_half_sq)),
            "err_strang_vs_palindromic_Wfixed_Wrev": float(np.linalg.norm(U_strang - U_pair_palin)),
            "err_fixed_vs_Vfixed_third_cubed": float(np.linalg.norm(U_fixed - U_third_cubed)),
        })

    # 2. Check anisotropy across q = 0.005, 0.02, 0.05 for:
    #    - U_fixed (whole step)
    #    - V_fixed(p/2) (fixed half-step root)
    #    - U_strang = V_fixed(p/2) * V_rev(p/2) (palindromic square-like composition)
    #    - V_strang_half = U_strang(p/2, m/2)
    #    - Exact spectral square root U_strang^{1/2}
    iso_table = []
    for q in qs:
        a_fixed, _ = aniso_Op2(lambda p: lift_4d(W_fixed(p), m, "full"), q, m)
        a_fixed_half, _ = aniso_Op2(lambda p: lift_4d(W_fixed(p / 2), m / 2, "full"), q, m / 2)
        a_third_cubed, _ = aniso_Op2(lambda p: np.linalg.matrix_power(lift_4d(W_fixed(p / 3), m / 3, "full"), 3), q, m)
        a_strang, _ = aniso_Op2(lambda p: lift_4d(W_strang(p), m, "strang"), q, m)
        a_strang_half_sq, _ = aniso_Op2(lambda p: np.linalg.matrix_power(lift_4d(W_strang(p / 2), m / 2, "strang"), 2), q, m)
        a_spec_sqrt, _ = aniso_Op2(lambda p: fractional_matrix_power(lift_4d(W_strang(p), m, "strang"), 0.5), q, m / 2)
        iso_table.append({
            "q": q,
            "aniso_U_fixed": a_fixed,
            "aniso_V_fixed_half": a_fixed_half,
            "aniso_V_third_cubed": a_third_cubed,
            "aniso_U_strang": a_strang,
            "aniso_V_strang_half_sq": a_strang_half_sq,
            "aniso_spec_sqrt": a_spec_sqrt,
        })

    out = {"m": m, "square_checks": sq_checks, "isotropy_table": iso_table, "elapsed_s": time.time() - t0}
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))

    lines = [
        "=== 1. SQUARE-ROOT & THIRD-STEP ALGEBRAIC CHECKS (m = 0.05) ===",
        "  q     | ||U_strang - V_fix^2|| | ||U_strang - V_str^2|| | ||U_strang - W_fix(p/2)W_rev(p/2)|| | ||U_fix - V_fix(p/3)^3||",
        "-" * 115,
    ]
    for r in sq_checks:
        lines.append(
            f"  {r['q']:.3f} | {r['err_strang_vs_Vfixed_half_sq']:22.3e} | {r['err_strang_vs_Vstrang_half_sq']:22.3e} | "
            f"{r['err_strang_vs_palindromic_Wfixed_Wrev']:35.3e} | {r['err_fixed_vs_Vfixed_third_cubed']:24.3e}"
        )
    lines += [
        "",
        "=== 2. O(p^2) ANISOTROPY: ROOT VS SQUARE (m = 0.05) ===",
        "  q     | U_fixed   | V_fix(p/2) | V_fix(p/3)^3 | U_strang  | V_str(p/2)^2 | spec_sqrt(U_strang)",
        "-" * 100,
    ]
    for r in iso_table:
        lines.append(
            f"  {r['q']:.3f} | {r['aniso_U_fixed']:.3e} | {r['aniso_V_fixed_half']:.4e} | {r['aniso_V_third_cubed']:.4e} | "
            f"{r['aniso_U_strang']:.3e} | {r['aniso_V_strang_half_sq']:.4e} | {r['aniso_spec_sqrt']:.3e}"
        )
    lines.append(f"\nElapsed: {out['elapsed_s']:.3f}s")
    txt = "\n".join(lines) + "\n"
    (OUT_DIR / "out.txt").write_text(txt)
    print(txt)


if __name__ == "__main__":
    main()
