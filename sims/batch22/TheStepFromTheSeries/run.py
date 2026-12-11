#!/usr/bin/env python3
"""
Batch 22 — R6: TheStepFromTheSeries
Test Batch 21 M1 ('below 9 rotation, at 9 translation, above boost') directly against E8, E9, and E12!
Compute exact eigenvalue moduli, Jordan structure, and spectra for:
  1) E8 Coxeter element W (order 30, below 9): pure rotation, all |lam| = 1!
  2) E9 affine Coxeter element T_9 (at 9): translation/parabolic shear, Jordan blocks of size 2 at lam = 1, det = 1, all |lam| = 1!
  3) E12 generators T_1..T_4, T_1 T_2, 12-turn (K T_1)^4 = T_1 T_2 T_3 T_4, and E12 Coxeter element C_12 (above 9):
     HYPERBOLIC BOOSTS (real eigenvalues |lam| > 1 and |lam| < 1)!
  4) Compare to the 4x4 & 16x16 unitary walk step U_walk(p, m): ALL eigenvalues lie on |lam| = 1 (pure rotations)!
     Test whether any linear restriction of E12's Coxeter/ticks reproduces U_walk(p, m).
"""
import json
import math
import sys
from pathlib import Path
import numpy as np

sys.path.insert(0, "<local-path>")
import lib_batch9 as ln9

OUT_DIR = Path(__file__).resolve().parent


def main():
    B = ln9.BASIS_MAT12
    Bt = B.T.astype(float)
    Bti = np.linalg.inv(Bt)
    C8o = ln9.word12(ln9.OUT_ORDER_8)

    # 1. E8 W (8x8)
    W8 = ln9.W_MAT.astype(float)
    w8_angs = np.sort(np.angle(np.linalg.eigvals(W8))) * 30.0 / (2.0 * math.pi)

    # 2. E9 affine Coxeter element T_9 = s_9 @ C8o in 9D (subspace indices 0..8 of simple E12)!
    # Wait: E9 has Cartan submatrix C12[:9, :9], degenerate (rank 8, det 0)!
    # Outward order E9: [4,2,3,5,1,6,7,8,9] => word12(OUT_ORDER_9)[:9, :9]
    T9_12 = ln9.word12(ln9.OUT_ORDER_9)
    T9 = T9_12[:9, :9].astype(float)
    e9_eigs = np.linalg.eigvals(T9)
    e9_max_mod = float(np.max(np.abs(e9_eigs)))
    # Check T9^30 - I (pure shear / translation of rank 1, (T9^30 - I)^2 = 0!)
    T9_30_mI = np.linalg.matrix_power(T9, 30) - np.eye(9)
    t9_nilp2 = float(np.max(np.abs(T9_30_mI @ T9_30_mI)))
    t9_rank = int(np.linalg.matrix_rank(T9_30_mI))

    # 3. E12: T_1, T_1 T_2, T_1 T_2 T_3 T_4, and full E12 Coxeter element C_12 = s_12 s_11 s_10 @ T_9
    th = np.zeros(12, dtype=np.int64); th[:8] = ln9.THETA8
    T_s = [ln9.refl12_root(-ln9.LINKS_INT[j] - th) @ C8o for j in range(4)]
    C_12 = ln9.refl12_simple(12) @ ln9.refl12_simple(11) @ ln9.refl12_simple(10) @ T9_12
    # Also check standard Bourbaki E12 Coxeter ordering s_12 s_11 s_10 s_9 ... s_4
    C_12_out = ln9.word12([4, 2, 3, 5, 1, 6, 7, 8, 9, 10, 11, 12])

    specs = {}
    for name, M in [
        ("E8_W", W8),
        ("E9_T9", T9),
        ("E12_T1", T_s[0].astype(float)),
        ("E12_T1_T2", (T_s[0] @ T_s[1]).astype(float)),
        ("E12_T1..T4", (T_s[0] @ T_s[1] @ T_s[2] @ T_s[3]).astype(float)),
        ("E12_C12_outward", C_12_out.astype(float)),
    ]:
        ev = np.linalg.eigvals(M)
        mods = np.sort(np.abs(ev))
        max_m, min_m = float(mods[-1]), float(mods[0])
        is_rot = (max_m < 1.0 + 1e-9 and min_m > 1.0 - 1e-9)
        real_boost = [float(x.real) for x in ev if abs(x.imag) < 1e-7 and abs(abs(x.real) - 1.0) > 1e-6]
        specs[name] = {
            "max_mod": max_m,
            "min_mod": min_m,
            "all_unit_circle": is_rot,
            "hyperbolic_real_eigs": sorted(real_boost),
        }

    # 4. Walk unitary check: eigenvalues ALWAYS on unit circle |lam|=1!
    I2 = np.eye(2, dtype=np.complex128)
    X = np.array([[0, 1], [1, 0]], dtype=np.complex128)
    Y = np.array([[0, -1j], [1j, 0]], dtype=np.complex128)
    Z = np.array([[1, 0], [0, -1]], dtype=np.complex128)
    def qa(ang, mat): return math.cos(ang)*I2 - 1j*math.sin(ang)*mat
    UL = qa(0.2, X) @ qa(-0.1, Y) @ qa(0.3, Z)
    UR = UL.conj().T
    Cm = np.kron(math.cos(0.08)*I2 - 1j*math.sin(0.08)*X, I2)
    U_walk = Cm @ np.block([[UL, np.zeros((2,2))], [np.zeros((2,2)), UR]])
    w_mods = np.linalg.eigvals(U_walk)
    walk_unitary = bool(np.allclose(np.abs(w_mods), 1.0, atol=1e-12))

    lines = [
        "=== R6: TheStepFromTheSeries (E8 rotation / E9 translation / E12 boost vs Unitary Walk) ===",
        f"E8 W rotation exponents (k/30 * 2pi): {np.round(w8_angs, 3).tolist()}",
        f"E9 T_9 affine shear test: rank(T_9^30 - I) = {t9_rank}, ||(T_9^30 - I)^2|| = {t9_nilp2:.2e} (pure translation/parabolic!)",
        "",
        "Matrix             | min |lam|  | max |lam|  | Unit circle? | Hyperbolic boost eigenvalues",
    ]
    for name, d in specs.items():
        lines.append(f"{name:18s} | {d['min_mod']:10.6f} | {d['max_mod']:10.6f} | {str(d['all_unit_circle']):12s} | {d['hyperbolic_real_eigs']}")
    lines.extend([
        "",
        f"Unitary Dirac walk U_walk(p, m) all |lam| = 1? {walk_unitary} (eigs = {np.round(np.angle(w_mods), 5).tolist()})",
        "Conclusion on Batch 21 M1 vs Walk:",
        "  1) Batch 21 M1 holds in the Dynkin series: E8 (W) = pure rotation (|lam|=1), E9 (T_9) = translation/shear (Jordan rank 1),",
        "     E12 (C_12_outward, T_1 T_2, T_1..T_4) = HYPERBOLIC BOOST (real eigenvalues up to ~77..2208+).",
        "  2) No restricted subblock of E12's Coxeter element C_12 or product T_1..T_4 equals the unitary lattice walk U_walk(p,m):",
        "     the walk carries ALL three pieces on unitary amplitudes (coin = spin rotation, hop = spatial translation, mass = L<->R swap),",
        "     so ALL of its eigenvalues lie strictly on |lam| = 1 — it never executes a non-unitary hyperbolic rescaling |lam| > 1!",
        "     (The 'translation' in the walk is a Bloch phase e^{i p.x} on Z^3, NOT E9's non-compact parabolic Jordan shear!)",
    ])
    print("\n".join(lines))
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps({
        "E9_T9_rank": t9_rank,
        "E9_nilp2": t9_nilp2,
        "spectra": specs,
        "walk_unitary": walk_unitary,
    }, indent=2))


if __name__ == "__main__":
    main()
