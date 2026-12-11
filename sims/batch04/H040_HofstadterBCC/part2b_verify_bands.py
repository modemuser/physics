"""Part 2b (fixed): High-resolution verification of:
1. Exact 2D Weyl band counts and gap sizes for q odd (odd-p & even-p) vs q even,
2. Exact 3D H_BCC (scattering walk dispersive parent) on dense 8-divisible grids (closing the spurious 1/8 E=0 gap).
"""
import json
import numpy as np
from lib_bcc_mag import mag_bloch_scattering
from part2_bands_and_butterfly import mag_bloch_weyl_2d


def track_weyl_2d_exact(p, q, nk=100):
    k1s = np.linspace(0, 2 * np.pi, nk, endpoint=False)
    k2s = np.linspace(0, 2 * np.pi, nk, endpoint=False)
    eigs = []
    for K1 in k1s:
        for K2 in k2s:
            M = mag_bloch_weyl_2d(p, q, K1, K2)
            eigs.append(np.angle(np.linalg.eigvals(M)) % (2 * np.pi))
    eigs = np.array(eigs)
    all_ang = np.sort(eigs.ravel())
    diffs = np.append(np.diff(all_ang), (all_ang[0] + 2 * np.pi) - all_ang[-1])
    imax = int(np.argmax(diffs))
    cut = (all_ang[imax] + 0.5 * diffs[imax]) % (2 * np.pi)

    shifted = np.sort(((eigs - cut) % (2 * np.pi)) + cut, axis=1)
    mins = shifted.min(axis=0)
    maxs = shifted.max(axis=0)
    sheet_gaps = [float(mins[j + 1] - maxs[j]) for j in range(2 * q - 1)]
    wrap_gap = float((mins[0] + 2 * np.pi) - maxs[-1])
    all_gaps = sheet_gaps + [wrap_gap]
    local_min = [float(np.min(shifted[:, j + 1] - shifted[:, j])) for j in range(2 * q - 1)]
    local_min.append(float(np.min((shifted[:, 0] + 2 * np.pi) - shifted[:, -1])))
    return {
        "p": p, "q": q, "2q": 2 * q, "nk": nk,
        "cut": round(float(cut), 5),
        "n_nonzero_gaps_gt_1e-4": sum(1 for g in all_gaps if g > 1e-4),
        "sheet_gaps": [round(g, 6) for g in all_gaps],
        "local_min_diffs": [round(g, 6) for g in local_min],
    }


def check_H_BCC_3d(p, q, nk_xy=8, nk_z=360):
    """Exact Hermitian BCC magnetic adjacency operator H_BCC (q x q) on dense K3 & 8-divisible 3D grid."""
    k1s = np.linspace(0, 2 * np.pi, nk_xy, endpoint=False)
    k2s = np.linspace(0, 2 * np.pi, nk_xy, endpoint=False)
    k3s = np.linspace(0, 2 * np.pi, nk_z, endpoint=False)
    Hs = []
    for K1 in k1s:
        for K2 in k2s:
            for K3 in k3s:
                _, H = mag_bloch_scattering(p, q, K1, K2, K3)
                Hs.append(np.sort(np.linalg.eigvalsh(H)))
    Hs = np.array(Hs)
    mins = Hs.min(axis=0)
    maxs = Hs.max(axis=0)
    gaps = [round(float(mins[j + 1] - maxs[j]), 6) for j in range(q - 1)]
    local_min = [round(float(np.min(Hs[:, j + 1] - Hs[:, j])), 6) for j in range(q - 1)]
    min_abs_E = float(np.min(np.abs(Hs)))
    return {
        "q": q, "grid": [nk_xy, nk_xy, nk_z],
        "n_gapped_bands": 1 + sum(1 for g in gaps if g > 1e-4),
        "min_abs_E": min_abs_E,
        "sheet_gaps": gaps,
        "local_min_diffs": local_min,
        "ranges": [(round(float(mins[j]), 5), round(float(maxs[j]), 5)) for j in range(q)],
    }


def main():
    print("=== 2D Weyl exact sheet-tracked gaps (q-commensurate grids) ===")
    weyl_2d = {}
    cases = [(1, 2), (1, 3), (2, 3), (1, 4), (1, 5), (2, 5), (1, 6), (1, 7), (1, 8), (3, 8), (1, 12)]
    for p, q in cases:
        nk = 96 if q in (2, 3, 4, 6, 8, 12) else (100 if q == 5 else 84)
        res = track_weyl_2d_exact(p, q, nk=nk)
        weyl_2d[f"{p}/{q}"] = res
        print(f"p/q={p}/{q:2d} (nk={nk:3d}): 2q={2*q:2d}, gapped(>1e-4)={res['n_nonzero_gaps_gt_1e-4']:2d}, "
              f"gaps={res['sheet_gaps']}")

    print("\n=== 3D H_BCC (scattering walk dispersive parent) on dense K3 grid ===")
    hbcc = {}
    for q in [2, 3, 4, 5, 6, 8]:
        nk_xy = 6 if q in (3, 5, 6) else 8
        r = check_H_BCC_3d(1, q, nk_xy=nk_xy, nk_z=360)
        hbcc[f"1/{q}"] = r
        print(f"H_BCC 1/{q} ({nk_xy}x{nk_xy}x360): gapped={r['n_gapped_bands']}/{q}, "
              f"min|E|={r['min_abs_E']:.3e}, gaps={r['sheet_gaps']}")

    with open("<local-path>", "w") as f:
        json.dump({"weyl_2d": weyl_2d, "hbcc_3d": hbcc}, f, indent=2)


if __name__ == "__main__":
    main()
