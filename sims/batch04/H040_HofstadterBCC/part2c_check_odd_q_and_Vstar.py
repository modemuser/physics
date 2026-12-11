"""Part 2c (fixed):
1. Odd-q Dirac touchings distinguishing odd-p (at +-pi/2) vs even-p (at 0, pi), plus 4*pi periodicity in Phi.
2. Converged 16-divisible / q-commensurate 2D V* and 2D Dirac4 band counts (nk=96 for q=2,3,4,6,8,12; nk=80 for q=5).
3. Exact R8 = S8 (O (+) O) symmetry mechanism for 2D vs 3D V* flat bands.
"""
import json
import numpy as np
from scipy.optimize import minimize
from lib_bcc_mag import L_MATS, S8, mag_bloch_weyl, mag_bloch_Vstar
from part2_bands_and_butterfly import (
    mag_bloch_weyl_2d, mag_bloch_dirac4_2d, mag_bloch_Vstar_2d,
)


def circle_hausdorff(a, b):
    z1 = np.exp(1j * a)
    z2 = np.exp(1j * b)
    return float(max(
        np.max(np.min(np.abs(z1[:, None] - z2[None, :]), axis=1)),
        np.max(np.min(np.abs(z2[:, None] - z1[None, :]), axis=1)),
    ))


def min_gap_at_target_angle(p, q, target):
    """Find minimum gap between the two sheets straddling `target` (e.g. pi/2 or 0 or pi)."""
    nk = max(84, q * 8)
    k1s = np.linspace(0, 2 * np.pi, nk, endpoint=False)
    k2s = np.linspace(0, 2 * np.pi, nk, endpoint=False)
    best_d = 10.0
    best_k = (0.0, 0.0)

    def gap_at(K1, K2):
        M = mag_bloch_weyl_2d(p, q, K1, K2)
        # Shift branch cut away from target by pi
        cut = (target + np.pi) % (2 * np.pi)
        ang = np.sort(((np.angle(np.linalg.eigvals(M)) - cut) % (2 * np.pi)) + cut)
        # Find the two closest eigenvalues bracketing (cut + pi) = target + 2*pi*k
        t_shifted = cut + np.pi
        idx = int(np.searchsorted(ang, t_shifted))
        # Closest pair across t_shifted
        cand = []
        if 0 < idx < len(ang):
            cand.append(float(ang[idx] - ang[idx - 1]))
        # Also check nearest pair around t_shifted
        order = np.argsort(np.abs(ang - t_shifted))
        cand.append(float(abs(ang[order[1]] - ang[order[0]])))
        return min(cand)

    for K1 in k1s:
        for K2 in k2s:
            d = gap_at(K1, K2)
            if d < best_d:
                best_d = d
                best_k = (K1, K2)

    res = minimize(lambda x: gap_at(x[0], x[1]), best_k, method="Nelder-Mead",
                   options={"xatol": 1e-12, "fatol": 1e-12})
    return best_d, float(res.fun), [float(res.x[0]), float(res.x[1])]


def track_any_2d_exact(builder, p, q, nk=96, **kwargs):
    k1s = np.linspace(0, 2 * np.pi, nk, endpoint=False)
    k2s = np.linspace(0, 2 * np.pi, nk, endpoint=False)
    eigs = []
    for K1 in k1s:
        for K2 in k2s:
            M = builder(p, q, K1, K2, **kwargs)
            eigs.append(np.angle(np.linalg.eigvals(M)) % (2 * np.pi))
    eigs = np.array(eigs)
    dim = eigs.shape[1]
    all_ang = np.sort(eigs.ravel())
    diffs = np.append(np.diff(all_ang), (all_ang[0] + 2 * np.pi) - all_ang[-1])
    imax = int(np.argmax(diffs))
    cut = (all_ang[imax] + 0.5 * diffs[imax]) % (2 * np.pi)
    shifted = np.sort(((eigs - cut) % (2 * np.pi)) + cut, axis=1)
    mins = shifted.min(axis=0)
    maxs = shifted.max(axis=0)
    gaps = [float(mins[j + 1] - maxs[j]) for j in range(dim - 1)]
    gaps.append(float((mins[0] + 2 * np.pi) - maxs[-1]))
    n_gapped = sum(1 for g in gaps if g > 1e-4)
    pos_gaps = sorted([g for g in gaps if g > 1e-4])
    return {
        "dim": dim, "nk": nk, "n_gapped_bands": n_gapped,
        "min_pos_gap": round(pos_gaps[0], 6) if pos_gaps else 0.0,
        "nonzero_gaps": [round(g, 5) for g in gaps if g > 1e-4],
    }


def check_4pi_periodicity():
    """Verify Phi -> Phi + 2*pi (p -> p + q) shifts Weyl quasi-energy spectrum by pi/2."""
    # 2D: 1/3 vs 4/3 (and 2/3 is -1/3 shifted by pi/2)
    k1s = np.linspace(0, 2 * np.pi, 16, endpoint=False)
    k2s = np.linspace(0, 2 * np.pi, 16, endpoint=False)
    e1 = np.concatenate([np.angle(np.linalg.eigvals(mag_bloch_weyl_2d(1, 3, K1, K2))) for K1 in k1s for K2 in k2s])
    e2 = np.concatenate([np.angle(np.linalg.eigvals(mag_bloch_weyl_2d(2, 3, K1, K2))) for K1 in k1s for K2 in k2s])
    diff_2d = circle_hausdorff(e1, e2 + 0.5 * np.pi)

    # 3D: 1/3 vs 4/3 at (K1, K2, K3)
    k3s = np.linspace(0, 2 * np.pi, 16, endpoint=False)
    e3_1 = np.concatenate([np.angle(np.linalg.eigvals(mag_bloch_weyl(1, 3, K1, K2, K3)))
                           for K1 in k1s[:8] for K2 in k2s[:8] for K3 in k3s])
    e3_4 = np.concatenate([np.angle(np.linalg.eigvals(mag_bloch_weyl(4, 3, K1, K2, K3)))
                           for K1 in k1s[:8] for K2 in k2s[:8] for K3 in k3s])
    diff_3d = circle_hausdorff(e3_1, e3_4 + 0.5 * np.pi)
    print(f"4*pi flux shift check: 2D (1/3 vs 2/3+pi/2) = {diff_2d:.3e}, 3D (1/3 vs 4/3+pi/2) = {diff_3d:.3e}")
    return {"diff_2d_1_3_vs_2_3_pi2": diff_2d, "diff_3d_1_3_vs_4_3_pi2": diff_3d}


def check_R8_flat_band_mechanism():
    """Construct R8 = S8 (O (+) O) where O in O(4) fixes w4 = (1,1,1,1)/2,
    flips L_x, L_y, and preserves L_z, and verify its protection of (q, q) flat bands in 2D
    and breaking when k_z != 0 in 3D.
    """
    w4 = 0.5 * np.ones(4)
    basis = np.column_stack([w4, L_MATS[0] @ w4, L_MATS[1] @ w4, L_MATS[2] @ w4])
    assert np.allclose(basis.T @ basis, np.eye(4), atol=1e-14)
    O = basis @ np.diag([1.0, -1.0, -1.0, 1.0]) @ basis.T
    assert np.allclose(O @ O.T, np.eye(4), atol=1e-14)
    assert np.allclose(O @ w4, w4, atol=1e-14)
    assert np.allclose(O @ L_MATS[0] @ O, -L_MATS[0], atol=1e-14)
    assert np.allclose(O @ L_MATS[1] @ O, -L_MATS[1], atol=1e-14)
    assert np.allclose(O @ L_MATS[2] @ O, +L_MATS[2], atol=1e-14)

    O8 = np.kron(np.eye(2, dtype=complex), O.astype(complex))
    R8 = S8 @ O8
    assert np.allclose(R8 @ R8, np.eye(8), atol=1e-14)
    assert np.allclose(R8, R8.conj().T, atol=1e-14)
    tr_R8 = float(np.real(np.trace(R8)))

    res_2d = {}
    for q in [2, 3, 4, 5, 6, 8]:
        V2 = mag_bloch_Vstar_2d(1, q, 0.37, 1.13)
        Rq = np.kron(np.eye(q, dtype=complex), R8)
        sym_err = float(np.max(np.abs(Rq @ V2 @ Rq - V2.conj().T)))
        tr_RV = float(np.abs(np.trace(Rq @ V2)))
        vals, vecs = np.linalg.eig(V2)
        p_idx = np.where(np.abs(vals - 1.0) < 1e-9)[0]
        m_idx = np.where(np.abs(vals + 1.0) < 1e-9)[0]
        Vp, Vm = vecs[:, p_idx], vecs[:, m_idx]
        # Orthonormalize eigenbases just in case
        Qp, _ = np.linalg.qr(Vp)
        Qm, _ = np.linalg.qr(Vm)
        tr_p = float(np.real(np.trace(Qp.conj().T @ Rq @ Qp)))
        tr_m = float(np.real(np.trace(Qm.conj().T @ Rq @ Qm)))
        res_2d[q] = {
            "sym_err": sym_err, "tr_RV": tr_RV,
            "dim_E+1": len(p_idx), "dim_E-1": len(m_idx),
            "tr_R_E+1": tr_p, "tr_R_E-1": tr_m,
        }
        print(f"  2D V* q={q}: ||R V* R - V*^dag||={sym_err:.2e}, |Tr(R V*)|={tr_RV:.2e}, "
              f"dim(E+1,E-1)=({len(p_idx)},{len(m_idx)}), Tr(R|_E+1, E-1)=({tr_p:.2f}, {tr_m:.2f})")

    # 3D breaking check at q=2 across kz (via K3 = K2_2d + kz/2):
    # At kz = 0 (K3 = K2_2d), V3 == V2; for kz != 0, R V3 R != V3^dag
    beta = np.pi * 1 / 2
    K1, K2_2d = 0.37, 1.13
    Rq2 = np.kron(np.eye(2, dtype=complex), R8)
    res_3d = {}
    for kz in [0.0, 0.2, np.pi]:
        K3 = K2_2d + 0.5 * kz
        V3 = mag_bloch_Vstar(1, 2, K1, 2 * K2_2d - beta, K3)
        err3 = float(np.max(np.abs(Rq2 @ V3 @ Rq2 - V3.conj().T)))
        e3 = np.sort(np.abs(np.angle(np.linalg.eigvals(V3))))
        n0 = int(np.sum(e3 < 1e-9))
        npi = int(np.sum(np.abs(e3 - np.pi) < 1e-9))
        res_3d[f"kz={kz:.3f}"] = {"sym_err": err3, "flat_0": n0, "flat_pi": npi, "smallest_abs_ang": [round(float(x), 6) for x in e3[:4]]}
        print(f"  3D V* q=2 kz={kz:.3f}: ||R V* R - V*^dag||={err3:.4f}, flat(0,pi)=({n0},{npi}), smallest |ang|={np.round(e3[:4], 6)}")

    return {"tr_R8": tr_R8, "2d": res_2d, "3d_kz_sweep": res_3d}


def main():
    out = {}
    out["periodicity_4pi"] = check_4pi_periodicity()

    print("\n=== Odd-q, ODD-p touchings near +-pi/2 ===")
    odd_p_touchings = {}
    for p, q in [(1, 3), (1, 5), (3, 5), (1, 7), (1, 9), (1, 11)]:
        gd, md, mk = min_gap_at_target_angle(p, q, 0.5 * np.pi)
        odd_p_touchings[f"{p}/{q}"] = {"grid_min": gd, "opt_min": md, "opt_K": mk}
        print(f"  {p}/{q:2d} (at pi/2): grid_min={gd:.3e}, opt_min={md:.3e} at K={np.round(mk, 5)}")

    print("\n=== Odd-q, EVEN-p touchings near 0 and pi ===")
    even_p_touchings = {}
    for p, q in [(2, 3), (2, 5), (4, 5), (2, 7), (2, 9), (2, 11), (2, 19)]:
        gd0, md0, mk0 = min_gap_at_target_angle(p, q, 0.0)
        gdp, mdp, mkp = min_gap_at_target_angle(p, q, np.pi)
        even_p_touchings[f"{p}/{q}"] = {"at_0": md0, "at_pi": mdp, "K0": mk0}
        print(f"  {p}/{q:2d} (at 0, pi): opt_min(0)={md0:.3e}, opt_min(pi)={mdp:.3e} at K={np.round(mk0, 5)}")

    print("\n=== Converged 16-divisible 2D V* & Dirac4 (m=0.35) band counts ===")
    dirac_2d = {}
    vstar_2d = {}
    for p, q in [(1, 2), (1, 3), (1, 4), (1, 5), (2, 5), (1, 6), (1, 8), (1, 12)]:
        nk = 80 if q == 5 else 96  # 16 | nk and q | nk
        rd = track_any_2d_exact(mag_bloch_dirac4_2d, p, q, nk=nk, m_angle=0.35)
        rv = track_any_2d_exact(mag_bloch_Vstar_2d, p, q, nk=nk)
        dirac_2d[f"{p}/{q}"] = rd
        vstar_2d[f"{p}/{q}"] = rv
        print(f"  {p}/{q:2d} (nk={nk}): Dirac4={rd['n_gapped_bands']:2d}/{rd['dim']:2d} | "
              f"V*={rv['n_gapped_bands']:2d}/{rv['dim']:2d} (min_pos_gap={rv['min_pos_gap']})")

    print("\n=== R8 = S8 (O (+) O) flat-band symmetry mechanism ===")
    r8_res = check_R8_flat_band_mechanism()

    out["odd_p_touchings_pi2"] = odd_p_touchings
    out["even_p_touchings_0_pi"] = even_p_touchings
    out["dirac_2d"] = dirac_2d
    out["vstar_2d"] = vstar_2d
    out["R8_mechanism"] = r8_res
    with open("<local-path>", "w") as f:
        json.dump(out, f, indent=2)


if __name__ == "__main__":
    main()
