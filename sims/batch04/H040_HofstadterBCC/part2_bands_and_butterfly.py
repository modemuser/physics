"""Part 2: Exact band counts, flat bands, touching analysis (q odd vs q even),
and Hofstadter butterfly across all four walks:
1. 2-component Weyl walk (2D k_z = 0 section and full 3D BCC),
2. 4-component Dirac walk (m = 0.35),
3. 8-link combined walk V*,
4. 8-link scattering (Grover) walk W_scat + BCC adjacency Harper-Hofstadter operator.
"""
import json
import numpy as np
from math import gcd
from lib_bcc_mag import (
    PI2_P, PI2_M, PI4L_P, PI4L_M, S8,
    mag_bloch_weyl, mag_bloch_dirac4, mag_bloch_Vstar, mag_bloch_scattering,
)


def mag_bloch_weyl_2d(p, q, K1, K2_2d):
    """Exact 2q x 2q magnetic Bloch unitary for the 2D Weyl section (F_z = I2, i.e. k_z = 0)
    on Lambda_2D = {(X, Y) in Z^2 : X = Y mod 2}, using generators U1^q = (2q, 0) and U_2d = (1, 1).
    """
    beta = np.pi * p / q
    U = np.zeros((2 * q, 2 * q), dtype=complex)
    for m_src in range(q):
        X0, Y0 = 2 * m_src, 0
        for sx in (-1, 1):
            for sy in (-1, 1):
                X1, Y1 = X0 + sx, Y0 + sy
                r2 = Y1
                diff = (X1 - Y1) // 2
                m_dst = diff % q
                r1 = (diff - m_dst) // q
                geom = beta * (r2 * (r2 + 1) // 2)
                bloch_ph = np.exp(1j * (K1 * r1 + K2_2d * r2 + geom))
                link_ph = np.exp(1j * sy * beta * X1)
                Px = PI2_P[0] if sx == 1 else PI2_M[0]
                Py = PI2_P[1] if sy == 1 else PI2_M[1]
                U[2*m_dst:2*m_dst+2, 2*m_src:2*m_src+2] += np.conj(bloch_ph) * link_ph * (Py @ Px)
    return U


def mag_bloch_dirac4_2d(p, q, K1, K2_2d, m_angle=0.35):
    WL = mag_bloch_weyl_2d(p, q, K1, K2_2d)
    WR = WL.conj().T
    I = np.eye(2 * q, dtype=complex)
    c, s = np.cos(m_angle), np.sin(m_angle)
    return np.block([[c * WL, 1j * s * I], [1j * s * I, c * WR]])


def mag_bloch_Vstar_2d(p, q, K1, K2_2d):
    """Exact 8q x 8q magnetic Bloch unitary for V* at F_z = I4 (k_z = 0) on Lambda_2D."""
    beta = np.pi * p / q
    n = 4 * q
    A = np.zeros((n, n), dtype=complex)
    B = np.zeros((n, n), dtype=complex)
    for m_src in range(q):
        X0, Y0 = 2 * m_src, 0
        for sx in (-1, 1):
            for sy in (-1, 1):
                X1, Y1 = X0 + sx, Y0 + sy
                r2 = Y1
                diff = (X1 - Y1) // 2
                m_dst = diff % q
                r1 = (diff - m_dst) // q
                geom = beta * (r2 * (r2 + 1) // 2)
                bloch_ph = np.exp(1j * (K1 * r1 + K2_2d * r2 + geom))
                link_A = np.exp(1j * sy * beta * X1)
                link_B = np.exp(1j * sy * beta * X0)
                Px = PI4L_P[0] if sx == 1 else PI4L_M[0]
                Py = PI4L_P[1] if sy == 1 else PI4L_M[1]
                A[4*m_dst:4*m_dst+4, 4*m_src:4*m_src+4] += np.conj(bloch_ph) * link_A * (Py @ Px)
                B[4*m_dst:4*m_dst+4, 4*m_src:4*m_src+4] += np.conj(bloch_ph) * link_B * (Px @ Py)
    S_blk = np.kron(np.eye(q, dtype=complex), S8)
    idx_fwd = np.concatenate([np.arange(8*m, 8*m+4) for m in range(q)])
    idx_bwd = np.concatenate([np.arange(8*m+4, 8*m+8) for m in range(q)])
    RD = np.zeros((8*q, 8*q), dtype=complex)
    RD[np.ix_(idx_bwd, idx_fwd)] = A
    RD[np.ix_(idx_fwd, idx_bwd)] = B
    return RD @ S_blk


def analyze_unitary_spectrum(eigs_per_k, gap_tol=5e-3):
    """Wrap-free analysis of eigenvalues on the unit circle across BZ samples."""
    M_k, dim = eigs_per_k.shape
    angles = np.angle(eigs_per_k) % (2 * np.pi)

    n_at_0 = int(np.min(np.sum(np.abs(eigs_per_k - 1.0) < 1e-9, axis=1)))
    n_at_pi = int(np.min(np.sum(np.abs(eigs_per_k + 1.0) < 1e-9, axis=1)))

    all_ang = np.sort(angles.ravel())
    diffs = np.diff(all_ang)
    wrap_diff = (all_ang[0] + 2 * np.pi) - all_ang[-1]
    all_diffs = np.append(diffs, wrap_diff)

    gap_idx = np.where(all_diffs > gap_tol)[0]
    n_gaps = len(gap_idx)
    if n_gaps == 0:
        intervals = [(0.0, round(2 * np.pi, 5))]
        n_connected = 1
    else:
        n_connected = n_gaps
        intervals = []
        for g in range(n_gaps):
            start_idx = (gap_idx[g] + 1) % len(all_ang)
            end_idx = gap_idx[(g + 1) % n_gaps]
            a = float(all_ang[start_idx])
            b = float(all_ang[end_idx])
            if b < a:
                b += 2 * np.pi
            intervals.append((round(a, 5), round(b, 5)))
        intervals.sort()

    return {
        "n_sheets": dim,
        "n_flat_0": n_at_0,
        "n_flat_pi": n_at_pi,
        "n_gapped_bands": n_connected,
        "gap_sizes": sorted([round(float(all_diffs[i]), 5) for i in gap_idx]),
        "intervals": intervals,
    }


def analyze_real_spectrum(H_eigs_per_k, gap_tol=5e-3):
    dim = H_eigs_per_k.shape[1]
    all_e = np.sort(H_eigs_per_k.ravel())
    diffs = np.diff(all_e)
    gap_idx = np.where(diffs > gap_tol)[0]
    n_connected = len(gap_idx) + 1
    mins = H_eigs_per_k.min(axis=0)
    maxs = H_eigs_per_k.max(axis=0)
    sheet_gaps = [round(float(mins[j+1] - maxs[j]), 5) for j in range(dim - 1)]
    local_min_diffs = [round(float(np.min(H_eigs_per_k[:, j+1] - H_eigs_per_k[:, j])), 5) for j in range(dim - 1)]
    return {
        "n_sheets": dim,
        "n_gapped_bands": n_connected,
        "sheet_gaps": sheet_gaps,
        "local_min_diffs": local_min_diffs,
    }


def scan_2d(builder, p, q, nk=32, **kwargs):
    k1s = np.linspace(0, 2 * np.pi, nk, endpoint=False)
    k2s = np.linspace(0, 2 * np.pi, nk, endpoint=False)
    eigs = []
    for K1 in k1s:
        for K2 in k2s:
            M = builder(p, q, K1, K2, **kwargs)
            eigs.append(np.linalg.eigvals(M))
    return analyze_unitary_spectrum(np.array(eigs), gap_tol=0.02 if nk <= 20 else 0.01)


def scan_3d(builder, p, q, nk=12, is_scat=False, **kwargs):
    k1s = np.linspace(0, 2 * np.pi, nk, endpoint=False)
    k2s = np.linspace(0, 2 * np.pi, nk, endpoint=False)
    k3s = np.linspace(0, 2 * np.pi, nk, endpoint=False)
    eigs = []
    Hs = []
    for K1 in k1s:
        for K2 in k2s:
            for K3 in k3s:
                if is_scat:
                    M, H = builder(p, q, K1, K2, K3)
                    Hs.append(np.sort(np.linalg.eigvalsh(H)))
                else:
                    M = builder(p, q, K1, K2, K3, **kwargs)
                eigs.append(np.linalg.eigvals(M))
    res = analyze_unitary_spectrum(np.array(eigs), gap_tol=0.02)
    if is_scat:
        res["H_bcc"] = analyze_real_spectrum(np.array(Hs), gap_tol=0.01)
    return res


def main():
    out = {}
    cases_2d = [(1, 2), (1, 3), (1, 4), (1, 5), (2, 5), (1, 6), (1, 8), (3, 8), (1, 12), (5, 12)]
    results_2d = {}
    print("=== 2D Section (k_z = 0, F_z = I) Band Counts ===")
    for p, q in cases_2d:
        nk = 36 if q <= 6 else 24
        rw = scan_2d(mag_bloch_weyl_2d, p, q, nk=nk)
        rd = scan_2d(mag_bloch_dirac4_2d, p, q, nk=nk, m_angle=0.35)
        rv = scan_2d(mag_bloch_Vstar_2d, p, q, nk=nk)
        key = f"{p}/{q}"
        results_2d[key] = {"weyl": rw, "dirac4": rd, "Vstar": rv}
        print(f"p/q={key:4s} (q {'even' if q%2==0 else 'odd '}): "
              f"Weyl: {rw['n_sheets']:2d} sheets, {rw['n_gapped_bands']:2d} gapped bands | "
              f"Dirac4(m=0.35): {rd['n_sheets']:2d} sheets, {rd['n_gapped_bands']:2d} gapped | "
              f"V*: {rv['n_sheets']:2d} sheets, flat(0,pi)=({rv['n_flat_0']},{rv['n_flat_pi']}), gapped={rv['n_gapped_bands']:2d}")

    print("\n=== 3D BCC Walk Band Counts (full 3D BZ) ===")
    results_3d = {}
    for p, q in [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 8), (1, 12)]:
        nk = 14 if q <= 6 else 10
        rw3 = scan_3d(mag_bloch_weyl, p, q, nk=nk)
        rd3 = scan_3d(lambda pp, qq, k1, k2, k3: mag_bloch_dirac4(pp, qq, 0.35, k1, k2, k3), p, q, nk=nk)
        rv3 = scan_3d(mag_bloch_Vstar, p, q, nk=nk)
        rs3 = scan_3d(mag_bloch_scattering, p, q, nk=nk, is_scat=True)
        key = f"{p}/{q}"
        results_3d[key] = {"weyl": rw3, "dirac4": rd3, "Vstar": rv3, "scat": rs3}
        print(f"p/q={key:4s} (q {'even' if q%2==0 else 'odd '}): "
              f"Weyl3D gapped={rw3['n_gapped_bands']:2d} | "
              f"Dirac3D gapped={rd3['n_gapped_bands']:2d} | "
              f"V*3D flat(0,pi)=({rv3['n_flat_0']},{rv3['n_flat_pi']}), gapped={rv3['n_gapped_bands']:2d} | "
              f"Scat3D flat(0,pi)=({rs3['n_flat_0']},{rs3['n_flat_pi']}), H_BCC bands={rs3['H_bcc']['n_gapped_bands']}/{rs3['H_bcc']['n_sheets']}")

    print("\n=== High-res 2D Weyl intervals ===")
    for p, q in [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 8), (1, 12)]:
        rw = scan_2d(mag_bloch_weyl_2d, p, q, nk=48)
        print(f"1/{q:2d}: n_gapped={rw['n_gapped_bands']:2d}, intervals={rw['intervals']}")

    print("\n=== Dirac4 (2D) gapped bands vs mass m ===")
    for m_val in [0.05, 0.2, 0.35, 0.6]:
        counts = {}
        for p, q in [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6)]:
            rd = scan_2d(mag_bloch_dirac4_2d, p, q, nk=32, m_angle=m_val)
            counts[f"{p}/{q}"] = rd["n_gapped_bands"]
        print(f"m={m_val:.2f}: {counts}")

    butterfly = []
    for q_b in list(range(1, 21)) + [24]:
        for p_b in range(0, q_b + 1):
            if p_b == 0 and q_b > 1:
                continue
            if p_b > 0 and gcd(p_b, q_b) != 1:
                continue
            nk = 24 if q_b <= 8 else (16 if q_b <= 14 else 12)
            rw = scan_2d(mag_bloch_weyl_2d, p_b, q_b, nk=nk)
            butterfly.append({
                "p": p_b, "q": q_b, "phi_over_2pi": p_b / q_b,
                "n_gapped_bands": rw["n_gapped_bands"],
                "intervals": rw["intervals"],
            })

    out["2d_results"] = results_2d
    out["3d_results"] = results_3d
    out["butterfly"] = butterfly
    with open("<local-path>", "w") as f:
        json.dump(out, f, indent=2)


if __name__ == "__main__":
    main()
