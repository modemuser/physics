"""Part 3c (fixed): Exact dense-K3 / 8-divisible 3D band structure analysis for:
- 3D BCC Weyl walk (q = 2, 3, 4, 5, 6, 8), including local touching check at 1/3 and 1/5,
- 3D BCC Dirac4 walk (m = 0.35),
- 3D BCC V* walk,
- 3D BCC Scattering walk flat-band protection T(A)^dag = T(A), T(A)^2 = I, Tr(T(A)) = 0.
"""
import json
import numpy as np
from lib_bcc_mag import mag_bloch_weyl, mag_bloch_dirac4, mag_bloch_Vstar, mag_bloch_scattering, S8


def scan_3d_dense(builder, p, q, nk_xy, nk_z, **kwargs):
    """Collect all eigenvalues on an nk_xy x nk_xy x nk_z grid (dense along K3),
    and compute the largest spectral gap on S^1 (resolution-limited by 2*pi/nk_z).
    """
    k1s = np.linspace(0, 2 * np.pi, nk_xy, endpoint=False)
    k2s = np.linspace(0, 2 * np.pi, nk_xy, endpoint=False)
    k3s = np.linspace(0, 2 * np.pi, nk_z, endpoint=False)
    eigs = []
    for K1 in k1s:
        for K2 in k2s:
            for K3 in k3s:
                M = builder(p, q, K1, K2, K3, **kwargs)
                eigs.append(np.angle(np.linalg.eigvals(M)) % (2 * np.pi))
    eigs = np.array(eigs)
    dim = eigs.shape[1]
    all_ang = np.sort(eigs.ravel())
    diffs = np.append(np.diff(all_ang), (all_ang[0] + 2 * np.pi) - all_ang[-1])
    sorted_gaps = np.sort(diffs)[::-1]
    tol = max(0.015, 2.0 * np.pi / nk_z * 1.5)
    real_gaps = [round(float(g), 5) for g in sorted_gaps if g > tol]
    n_global = max(1, len(real_gaps))
    return {
        "dim": dim,
        "grid": [nk_xy, nk_xy, nk_z],
        "gap_tol": round(tol, 5),
        "n_gapped_bands_3d": n_global,
        "largest_5_spacings": [round(float(g), 6) for g in sorted_gaps[:5]],
        "real_global_gaps": real_gaps,
    }


def check_local_3d_weyl_touchings():
    """Verify local sheet touchings in 3D Weyl at 1/3 and 1/5 (missed by coarse nk=16)."""
    # At 1/3: check K=(0,0,17*pi/12) and dense 24^3
    e_exact = np.sort(np.angle(np.linalg.eigvals(mag_bloch_weyl(1, 3, 0.0, 0.0, 17 * np.pi / 12))) % (2 * np.pi))
    d_exact = float(np.min(np.diff(e_exact)))

    out = {"1/3_at_0_0_17pi_12": {"eigs": [round(float(x), 6) for x in e_exact], "min_diff": d_exact}}
    for q, nk in [(3, 24), (5, 20)]:
        ks = np.linspace(0, 2 * np.pi, nk, endpoint=False)
        min_d = 10.0
        for K1 in ks:
            for K2 in ks:
                for K3 in ks:
                    a = np.sort(np.angle(np.linalg.eigvals(mag_bloch_weyl(1, q, K1, K2, K3))) % (2 * np.pi))
                    d = float(np.min(np.append(np.diff(a), a[0] + 2 * np.pi - a[-1])))
                    if d < min_d:
                        min_d = d
        out[f"1/{q}_nk{nk}"] = min_d
        print(f"  Local min spacing 3D Weyl 1/{q} (nk={nk}): {min_d:.3e}")
    return out


def check_scat_3d_flat_protection():
    """Verify T(A)^dag = T(A), T(A)^2 = I_{8q}, Tr(T(A)) = 0, and exact (3q, 3q) flat bands at (0, pi)."""
    res = {}
    for q in [2, 3, 4, 5, 6, 8]:
        Ws, _ = mag_bloch_scattering(1, q, 0.37, 1.13, 0.79)
        S_blk = np.kron(np.eye(q, dtype=complex), S8)
        T = Ws @ S_blk  # since S8^2 = I
        herm_err = float(np.max(np.abs(T - T.conj().T)))
        inv_err = float(np.max(np.abs(T @ T - np.eye(8 * q))))
        tr_T = float(np.abs(np.trace(T)))
        ev = np.linalg.eigvals(Ws)
        n0 = int(np.sum(np.abs(ev - 1.0) < 1e-9))
        npi = int(np.sum(np.abs(ev + 1.0) < 1e-9))
        res[q] = {"T_herm_err": herm_err, "T_sq_err": inv_err, "abs_tr_T": tr_T, "flat_0": n0, "flat_pi": npi}
        print(f"  Scat3D q={q}: T_herm={herm_err:.2e}, T^2=I err={inv_err:.2e}, |Tr(T)|={tr_T:.2e}, flat(0,pi)=({n0},{npi})")
    return res


def main():
    out = {}
    print("=== 3D Weyl local touching check (1/3, 1/5) ===")
    out["local_touchings"] = check_local_3d_weyl_touchings()

    print("\n=== 3D Scattering flat-band algebraic protection ===")
    out["scat_flat_protection"] = check_scat_3d_flat_protection()

    print("\n=== 3D Dense-K3 Global Band Counts ===")
    dense_3d = {}
    for q in [2, 3, 4, 5, 6, 8]:
        nk_xy = 8 if q in (4, 8) else 6
        rw = scan_3d_dense(mag_bloch_weyl, 1, q, nk_xy=nk_xy, nk_z=720)
        rd = scan_3d_dense(lambda pp, qq, k1, k2, k3: mag_bloch_dirac4(pp, qq, 0.35, k1, k2, k3),
                           1, q, nk_xy=nk_xy, nk_z=720)
        rv = scan_3d_dense(mag_bloch_Vstar, 1, q, nk_xy=8, nk_z=360)
        dense_3d[f"1/{q}"] = {"weyl3d": rw, "dirac4_3d": rd, "Vstar_3d": rv}
        print(f"1/{q}: Weyl3D({nk_xy}x{nk_xy}x720) bands={rw['n_gapped_bands_3d']} max_gap={rw['largest_5_spacings'][0]} | "
              f"Dirac3D bands={rd['n_gapped_bands_3d']} gaps={rd['real_global_gaps']} (next={rd['largest_5_spacings'][2]}) | "
              f"V*3D(8x8x360) bands={rv['n_gapped_bands_3d']} max_gap={rv['largest_5_spacings'][0]}")

    out["dense_3d"] = dense_3d
    with open("<local-path>", "w") as f:
        json.dump(out, f, indent=2)


if __name__ == "__main__":
    main()
