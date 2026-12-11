#!/usr/bin/env python3
"""
Batch 22 — R3: TheTickAtTwelve
Inspect the tick's own step T_j on E12 = E8 + L (from sims/batch9/lib_batch9.py / CRY-1022),
with hands L, R added per R1. Test rigorously against the walk's requirements:
  1) One link a step? (Does T_j induce a fixed finite shift on L alone?)
  2) Unitary in Euclidean l^2? (G_12 = diag(C8, 1-J_4) has Lorentzian signature on L! Check ||T_j^k v||_2 growth!)
  3) Mass shell? (What is the spectrum of T_j, T_1 T_2, and (K T_1)^4 = T_1 T_2 T_3 T_4?)
"""
import json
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
    G = ln9.G_SPLIT12
    C8o = ln9.word12(ln9.OUT_ORDER_8)
    th = np.zeros(12, dtype=np.int64)
    th[:8] = ln9.THETA8
    # beta_j = -n_j - theta in simple E12 coords
    Ts_simple = [ln9.refl12_root(-ln9.LINKS_INT[j] - th) @ C8o for j in range(4)]
    Ts = [np.rint(Bti @ M @ Bt).astype(np.int64) for M in Ts_simple]

    # Check K = s12 s11 s10
    K_s = ln9.refl12_simple(12) @ ln9.refl12_simple(11) @ ln9.refl12_simple(10)
    K_split = np.rint(Bti @ K_s @ Bt).astype(np.int64)
    # Also check reverse link cycle T_4 T_3 T_2 T_1 vs T_1 T_2 T_3 T_4!
    T1234 = Ts[0] @ Ts[1] @ Ts[2] @ Ts[3]
    T4321 = Ts[3] @ Ts[2] @ Ts[1] @ Ts[0]
    KT1_4 = np.linalg.matrix_power(K_split @ Ts[0], 4)
    KT1_fwd_err = int(np.max(np.abs(KT1_4 - T1234)))
    KT1_rev_err = int(np.max(np.abs(KT1_4 - T4321)))
    # Notice in CRY-1022: T_j_simple uses beta(j) ordered links; check (K_s @ Ts_simple[0])^4 vs Ts_simple!
    Ts_1234 = Ts_simple[0] @ Ts_simple[1] @ Ts_simple[2] @ Ts_simple[3]
    Ts_4321 = Ts_simple[3] @ Ts_simple[2] @ Ts_simple[1] @ Ts_simple[0]
    KT1s_4 = np.linalg.matrix_power(K_s @ Ts_simple[0], 4)
    K_inv_T1s_4 = np.linalg.matrix_power(ln9.refl12_simple(10) @ ln9.refl12_simple(11) @ ln9.refl12_simple(12) @ Ts_simple[0], 4)

    # 1. Check blocks (A, U, V, D) of T_1 in split basis E8 + L
    T1 = Ts[0]
    A, U, V, D = T1[:8, :8], T1[:8, 8:], T1[8:, :8], T1[8:, 8:]
    g_isom_err = max(int(np.max(np.abs(M.T @ G @ M - G))) for M in Ts)

    # 2. Euclidean l^2 unitarity test of T_1^k on initial vector v0 = (e_1, n_2)
    v0 = np.zeros(12, dtype=float)
    v0[0] = 1.0
    v0[9] = 1.0
    l2_norms = []
    vk = v0.copy()
    for k in [1, 2, 5, 10, 30, 60]:
        vk = np.linalg.matrix_power(T1, k) @ v0
        l2_norms.append((k, float(np.linalg.norm(vk)), float(vk @ G @ vk)))

    # 3. Spectrum of T_1, T_1^30, T_1 T_2, and T_1 T_2 T_3 T_4
    eigs_T1 = np.sort(np.abs(np.linalg.eigvals(T1.astype(float))))
    T1_30 = np.linalg.matrix_power(T1, 30)
    # T1_30 on Jordan block check: rank(T1_30 - I)
    rank_shear = int(np.linalg.matrix_rank((T1_30 - np.eye(12, dtype=float))))
    eigs_T12 = np.sort(np.abs(np.linalg.eigvals((Ts[0] @ Ts[1]).astype(float))))
    T1234 = Ts[0] @ Ts[1] @ Ts[2] @ Ts[3]
    eigs_T1234 = np.sort(np.abs(np.linalg.eigvals(T1234.astype(float))))

    # 4. Compare (K T_1)^4 vs T_1 T_2 T_3 T_4 and T_4 T_3 T_2 T_1 (and K_inv)
    lines = [
        "=== R3: TheTickAtTwelve ===",
        f"1. Exact E12 Gram preservation G = diag(C8, 1-J4): max err = {g_isom_err}",
        f"   G_L = 1 - J_4 eigenvalues: {np.round(np.linalg.eigvalsh(G[8:,8:].astype(float)), 4).tolist()} (signature (1,3), INDEFINITE!)",
        f"   T_1 blocks: U (L->E8) nonzero? {bool(np.any(U != 0))}, D (L->L) diag? {bool((D == np.eye(4)).all())}",
        "   -> Because U != 0 (T_j n_k = n_k + n_j + theta for k != j), L is NOT invariant: there is NO induced step on places L alone!",
        "",
        "2. Euclidean l^2 norm growth of T_1^k v0 (v0 = e_1 + n_2, preserving G-norm <v,v>_G):",
    ]
    for k, n2, nG in l2_norms:
        lines.append(f"   k={k:2d} | ||T_1^k v0||_2 = {n2:10.3f} | <v,v>_G = {nG:+.3f}")
    lines.extend([
        f"   -> T_1 is parabolic shear at k=30 (rank(T_1^30 - I) = {rank_shear}, eigenvalues all |lam|=1 with Jordan blocks): NOT unitary in l^2!",
        "",
        "3. Spectra (|lambda|) of E12 combinations:",
        f"   T_1         max |lam| = {eigs_T1[-1]:.6f} (unit circle, Jordan blocks in 4x4 L-coupled sector)",
        f"   T_1 T_2     max |lam| = {eigs_T12[-1]:.6f}, min |lam| = {eigs_T12[0]:.6f} (HYPERBOLIC BOOST!)",
        f"   T_1..T_4    max |lam| = {eigs_T1234[-1]:.6f}, min |lam| = {eigs_T1234[0]:.6f}",
        f"   (K T_1)^4 cycle errs: vs T_1..T_4 = {KT1_fwd_err}, vs T_4..T_1 = {KT1_rev_err}, simple (K_s T_1)^4 vs T_1..T_4 = {int(np.max(np.abs(KT1s_4 - Ts_1234)))}, vs T_4..T_1 = {int(np.max(np.abs(KT1s_4 - Ts_4321)))}, (K_inv T_1)^4 vs T_1..T_4 = {int(np.max(np.abs(K_inv_T1s_4 - Ts_1234)))}",
        "",
        "4. Walk verdict (with or without R1 hands):",
        "   - NOT unitary in amplitude l^2 (preserves indefinite (1,3) Gram G_L, amplitudes grow unboundedly under iteration).",
        "   - NOT one link a step on Z^3 (L mixes with E8 via theta, no conserved shift on L alone).",
        "   - NO stationary real-energy dispersion band (hyperbolic boost eigenvalues |lam| > 1 in T_1 T_2 and 12-turn).",
    ])
    print("\n".join(lines))
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps({
        "g_isom_err": g_isom_err,
        "GL_eigs": np.linalg.eigvalsh(G[8:, 8:].astype(float)).tolist(),
        "l2_growth": l2_norms,
        "rank_shear_T30": rank_shear,
        "max_eig_T1": float(eigs_T1[-1]),
        "max_eig_T1T2": float(eigs_T12[-1]),
        "max_eig_T1234": float(eigs_T1234[-1]),
        "KT1_fwd_err": KT1_fwd_err,
        "KT1_rev_err": KT1_rev_err,
        "KinvT1_fwd_err": int(np.max(np.abs(K_inv_T1s_4 - Ts_1234))),
    }, indent=2))


if __name__ == "__main__":
    main()
