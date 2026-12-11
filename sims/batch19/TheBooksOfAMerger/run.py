import sys
sys.dont_write_bytecode = True

import json
import math
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent


def build_bcc(L: int):
    half = L // 2
    idx = np.arange(L, dtype=np.float64)
    ii, jj, kk = np.meshgrid(idx, idx, idx, indexing="ij")
    X0, Y0, Z0 = ii - half, jj - half, kk - half
    X1, Y1, Z1 = X0 + 0.5, Y0 + 0.5, Z0 + 0.5
    X = np.stack([X0, X1], axis=0)
    Y = np.stack([Y0, Y1], axis=0)
    Z = np.stack([Z0, Z1], axis=0)
    R = np.sqrt(X * X + Y * Y + Z * Z)
    return X, Y, Z, R


def mean_neighbors(F: np.ndarray) -> np.ndarray:
    m0 = np.zeros_like(F[1])
    m1 = np.zeros_like(F[0])
    for bx in (0, 1):
        for by in (0, 1):
            for bz in (0, 1):
                m0 += np.roll(np.roll(np.roll(F[1], bx, axis=0), by, axis=1), bz, axis=2)
                m1 += np.roll(np.roll(np.roll(F[0], -bx, axis=0), -by, axis=1), -bz, axis=2)
    out = np.empty_like(F)
    out[0] = 0.125 * m0
    out[1] = 0.125 * m1
    return out


def count_boundary_faces(mask: np.ndarray) -> int:
    """Count BCC neighbor links crossing from full mask to ~mask."""
    faces = 0
    for bx in (0, 1):
        for by in (0, 1):
            for bz in (0, 1):
                nbr1 = np.roll(np.roll(np.roll(mask[1], bx, axis=0), by, axis=1), bz, axis=2)
                faces += int(np.sum(mask[0] & (~nbr1)))
    return faces


def solve_two_bodies(L=32, B=30, R_src=3.5, M_each=3.8, seps=(12.0, 8.0, 5.0, 3.0, 0.0), n_iter=360):
    X, Y, Z, R = build_bcc(L)
    R_bound = L / 2.0 - 1.5
    outer_mask = R >= R_bound
    r_fit_mask = (R >= 10.5) & (R <= 13.5)
    near_full_thresh = 1.0 - 2.0 / B  # 0.9333 for B=30 (Q >= B-1)

    # Continuum two-point Dirichlet boundary condition at R >= R_bound
    def solve_case(d: float, mode: str):
        z1, z2 = -0.5 * d, 0.5 * d
        r1 = np.sqrt(X * X + Y * Y + (Z - z1) ** 2)
        r2 = np.sqrt(X * X + Y * Y + (Z - z2) ** 2)
        u_bc = 0.5 * M_each * ((1.0 / np.maximum(r1, 0.5)) + (1.0 / np.maximum(r2, 0.5)))

        # Uniform spherical source of density M_each / ((4/3) pi R_src^3) -> harmonic Laplacian source
        # From discrete BCC Poisson: u_t - mean(u) = (1/8) * 4*pi*rho*(0.5) = (pi/4) rho_cont
        # Check exact single-body continuum factor: Poisson nabla^2 u = -2 pi rho -> mean(u) - u = -(1/8)*2*pi*rho = -(pi/4)*rho!
        # Let's normalize exact source amplitude so exterior u(r) = M_each/(2r) in linear regime:
        vol_sph = (4.0 / 3.0) * math.pi * (R_src ** 3)
        s1 = (r1 <= R_src).astype(np.float64)
        s2 = (r2 <= R_src).astype(np.float64)
        # Normalize using grid density (2 vertices per unit cube -> volume per vertex = 0.5)
        s1 *= (2.0 * M_each / np.sum(s1)) * (math.pi / 4.0)
        s2 *= (2.0 * M_each / np.sum(s2)) * (math.pi / 4.0)
        src = s1 + s2

        u = u_bc.copy()
        over = np.zeros_like(u)

        for _ in range(n_iter):
            if mode == "linear":
                u = mean_neighbors(u) + src
            elif mode == "pass_on":
                # Flux-conserving overflow redistribution
                u_tot = mean_neighbors(u + over) + src
                over = np.maximum(0.0, u_tot - 1.0)
                u = np.minimum(u_tot, 1.0)
            elif mode == "clip":
                u = np.minimum(mean_neighbors(u) + src, 1.0)
            elif mode == "refuse":
                # Neighbor hops rejected into full sites -> damped relaxation preserving u <= 1 without pass-through
                m_nbr = mean_neighbors(u)
                u_cand = m_nbr + src
                # Full sites keep u=1; non-full reject overshoot
                u_new = np.where(u >= 0.999999, 1.0, np.minimum(1.0, u_cand))
                u = 0.5 * u + 0.5 * u_new
            u[outer_mask] = u_bc[outer_mask]

        # Measure far mass using dipole-corrected spherical average or multipole fit against u_bc template
        # Best unbiased far-field ratio: M_far / (2 * M_each) = mean(u[r_fit]) / mean(u_bc[r_fit])!
        M_far = float(2.0 * M_each * np.mean(u[r_fit_mask]) / np.mean(u_bc[r_fit_mask]))
        # Books inside u >= near_full_thresh
        core_mask = u >= near_full_thresh
        n_full = int(np.sum(core_mask))
        # Count surface places (full sites having >=1 non-full neighbor)
        nbr_full = np.ones_like(core_mask)
        for bx in (0, 1):
            for by in (0, 1):
                for bz in (0, 1):
                    n1 = np.roll(np.roll(np.roll(core_mask[1], bx, axis=0), by, axis=1), bz, axis=2)
                    n0 = np.roll(np.roll(np.roll(core_mask[0], -bx, axis=0), -by, axis=1), -bz, axis=2)
                    nbr_full[0] &= n1
                    nbr_full[1] &= n0
        shell_mask = core_mask & (~nbr_full)
        n_shell_places = int(np.sum(shell_mask))
        n_links_crossed = count_boundary_faces(core_mask)
        # Crofton area on BCC: A_coord = n_links_crossed / (2 sqrt 3)? Wait: Batch 18 B2/B8:
        # 8 links of length sqrt(3)/2 cross unit area at flux 2*sqrt(3)/a^2 -> check B8 formula: A_coord = n_links_crossed / 4.0?
        # Even simpler: track exact n_links_crossed & n_shell_places & n_full directly!
        # Also record interior bits (= n_full * (B/2) excess bits or n_full * B total bits)
        excess_bits = float(np.sum(u[core_mask]) * (B / 2.0))
        return {
            "sep": float(d),
            "mode": mode,
            "M_far": M_far,
            "M_sum": 2.0 * M_each,
            "dM_frac": (M_far - 2.0 * M_each) / (2.0 * M_each),
            "n_full": n_full,
            "n_shell_places": n_shell_places,
            "n_links_crossed": n_links_crossed,
            "excess_bits_in_core": excess_bits,
            "total_bits_in_core": float(n_full * B),
        }

    # First calibrate single isolated body (one source at origin with d=0 and single M_each)
    # Run each mode across seps
    all_rows = []
    for mode in ("pass_on", "clip", "refuse"):
        for d in seps:
            all_rows.append(solve_case(d, mode))
    return all_rows, M_each, B


def main():
    rows, M_each, B = solve_two_bodies()
    lines = []
    lines.append(f"B3 TheBooksOfAMerger (3D BCC L=32, B={B}, M1=M2={M_each}, R_src=3.5, M1+M2={2*M_each:.2f})")
    lines.append("=" * 84)
    lines.append("  mode      sep     M_far    dM/M_sum    n_full   n_shell_pl   links_cross   core_bits(B*n)")
    for r in rows:
        lines.append(
            f"  {r['mode']:7s}  {r['sep']:4.1f}   {r['M_far']:6.3f}   {r['dM_frac']:+7.4f}    "
            f"{r['n_full']:6d}     {r['n_shell_places']:6d}       {r['n_links_crossed']:7d}       {int(r['total_bits_in_core']):8d}"
        )

    # Analytical radiative-merger comparison (f_rad = 0.046 as in GW150914 ~ 3/65, marked from memory in note)
    lines.append("\nContinuum three-book check under radiative mass loss f_rad = 0.046 (M_f = 0.954 * (M1+M2)):")
    m_ratio = 2.0 * (1.0 - 0.046)
    lines.append(f"  1) Surface places / Area (S ~ M^2): A_f / (A1 + A2) = {m_ratio**2 / 2.0:.4f} (> 1.0 -> GROWS, zero un-writing needed)")
    lines.append(f"  2) Interior bits (B_int ~ M^3):     V_f / (V1 + V2) = {m_ratio**3 / 2.0:.4f} (> 1.0 -> GROWS, zero un-writing needed)")
    lines.append(f"  3) Marks fed / mass (M_marks ~ M):  M_f / (M1 + M2) = {m_ratio / 2.0:.4f} (< 1.0 -> shrinks by 4.6%; MUST un-write or radiate 4.6% of marks)")

    out_text = "\n".join(lines) + "\n"
    (OUT_DIR / "out.txt").write_text(out_text)
    (OUT_DIR / "results.json").write_text(json.dumps({"rows": rows}, indent=2))
    print(out_text)


if __name__ == "__main__":
    main()
