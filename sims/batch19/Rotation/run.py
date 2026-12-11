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


def solve_frame_dragging_bcc(L: int = 26, sigma_m: float = 1.6, J_tot: float = 1.0):
    """
    Build a smooth steady solenoidal loop of directional mark current J_mark = curl(m_z e_z)
    on 3D BCC lattice (div J_mark = 0 exactly), solve Box A_i = -4 pi J_i -> nabla^2 A_i = -4 pi J_i,
    and compare g_{0i} = -4 A_i (w = -4, EIN-077) against exact Lense-Thirring Omega = 2 J / r^3.
    Check: For localized dipole magnetization m_z(r) with int m_z dV = mu:
      J = curl(m_z e_z) = (dm_z/dy, -dm_z/dx, 0) => spin L_z = int (x J_y - y J_x) dV = 2 * mu!
      Wait: verify: int (-x dm_z/dx - y dm_z/dy) dV = +2 * int m_z dV = 2 * mu!
      So choosing int m_z dV = 0.5 * J_tot gives exact spin angular momentum J_tot!
      And nabla^2 A = -4 pi curl(m_z e_z) => A = curl(phi_m e_z) where nabla^2 phi_m = -4 pi m_z => phi_m ~ mu / r!
      Thus A ~ - (mu e_z x grad(1/r))?Wait: curl( (mu/r) e_z ) = (mu/r^3) (-y, x, 0) = (J_tot / (2 r^3)) * (e_z x r)!
      Then g_{0i} = -4 A_i = - (2 J_tot / r^3) (e_z x r)_i = (2 J_tot / r^3) (y, -x, 0)!
      Wait: ZAMO angular velocity omega_LT = - g_{0 phi} / g_{phi phi} = -(x g_{0y} - y g_{0x}) / (x^2 + y^2) = +2 J_tot / r^3!!
    """
    X, Y, Z, R = build_bcc(L)
    R_bound = L / 2.0 - 1.5
    outer = R >= R_bound

    # Gaussian magnetization density m_z with int m_z dV = 0.5 * J_tot (remember vol/site = 0.5 on BCC)
    mz = np.exp(-0.5 * (R ** 2) / (sigma_m ** 2))
    mz *= (J_tot) / np.sum(mz)  # since 0.5 * sum(mz) = 0.5 * J_tot => sum(mz) = J_tot
    # Analytical curl of Gaussian magnetization gives continuum divergence-free current J = (dmz/dy, -dmz/dx, 0)
    Jx = -(Y / (sigma_m ** 2)) * mz
    Jy = +(X / (sigma_m ** 2)) * mz
    # Verify exact spin moment L_z = 0.5 * sum(x Jy - y Jx)
    Lz_meas = 0.5 * float(np.sum(X * Jy - Y * Jx))

    # Boundary dipole potential A_bc = (J_tot / (2 r^3)) * (-Y, X, 0)
    R_safe = np.maximum(R, 0.5)
    Ax_bc = (0.5 * J_tot / (R_safe ** 3)) * (-Y)
    Ay_bc = (0.5 * J_tot / (R_safe ** 3)) * (+X)

    # Poisson BCC solve: 8*(mean(A) - A) = -4 pi J => A = mean(A) + 0.5*pi*J
    Ax = Ax_bc.copy()
    Ay = Ay_bc.copy()
    src_x = 0.5 * math.pi * Jx
    src_y = 0.5 * math.pi * Jy
    for _ in range(900):
        Ax = mean_neighbors(Ax) + src_x
        Ay = mean_neighbors(Ay) + src_y
        Ax[outer] = Ax_bc[outer]
        Ay[outer] = Ay_bc[outer]

    # g_{0i} = -4 A_i
    g0x = -4.0 * Ax
    g0y = -4.0 * Ay

    # 1) Equatorial plane Z == 0 on integer sublattice 0: ZAMO Omega = -(x g0y - y g0x)/(x^2 + y^2) vs 2 J / r^3
    half = L // 2
    eq_rows = []
    for rad in (4, 5, 6, 7, 8, 9):
        # Average over 4 axis points (+-rad, 0, 0) and (0, +-rad, 0) on z=0 (k=half)
        vals = []
        for ix, iy in ((half + rad, half), (half - rad, half), (half, half + rad), (half, half - rad)):
            xv, yv = X[0, ix, iy, half], Y[0, ix, iy, half]
            om_meas = -(xv * g0y[0, ix, iy, half] - yv * g0x[0, ix, iy, half]) / (xv * xv + yv * yv)
            vals.append(om_meas)
        om_m = float(np.mean(vals))
        om_exact = 2.0 * J_tot / (rad ** 3)
        eq_rows.append({
            "r": rad,
            "Omega_ZAMO": om_m,
            "Omega_exact": om_exact,
            "rel_err": (om_m - om_exact) / om_exact,
        })

    # 2) Spin-axis Z (0, 0, z): curl(g_0)_z = d_x g0y - d_y g0x => inertial frame drag rate Omega_ax = -0.5 * (d_x g0y - d_y g0x) vs 2 J / z^3
    ax_rows = []
    for z_idx in (4, 5, 6, 7, 8, 9):
        k = half + z_idx
        dg0y_dx = 0.5 * (g0y[0, half + 1, half, k] - g0y[0, half - 1, half, k])
        dg0x_dy = 0.5 * (g0x[0, half, half + 1, k] - g0x[0, half, half - 1, k])
        om_ax = -0.5 * (dg0y_dx - dg0x_dy)
        om_exact = 2.0 * J_tot / (z_idx ** 3)
        ax_rows.append({
            "z": z_idx,
            "Omega_axis": float(om_ax),
            "Omega_exact": om_exact,
            "rel_err": float((om_ax - om_exact) / om_exact),
        })

    # Fit radial power-law exponent on axis & equator over r = 4..9
    rs = np.array([row["r"] for row in eq_rows], dtype=float)
    slope_eq = float(np.polyfit(np.log(rs), np.log([row["Omega_ZAMO"] for row in eq_rows]), 1)[0])
    slope_ax = float(np.polyfit(np.log(rs), np.log([row["Omega_axis"] for row in ax_rows]), 1)[0])

    return Lz_meas, eq_rows, ax_rows, slope_eq, slope_ax


def main():
    Lz, eq_rows, ax_rows, s_eq, s_ax = solve_frame_dragging_bcc(L=26, sigma_m=1.4, J_tot=1.0)
    lines = []
    lines.append("B9 Rotation (Solenoidal BCC mark current J_mark -> weak-field O(J) Lense-Thirring)")
    lines.append("=" * 80)
    lines.append(f"Total angular momentum of current loop: L_z = {Lz:.5f} (target 1.00000)")
    lines.append("\n1) Equatorial ZAMO frame dragging Omega_ZAMO = -(x g_0y - y g_0x)/r^2 vs 2 J / r^3:")
    for r in eq_rows:
        lines.append(f"   r={r['r']:2d}: Omega={r['Omega_ZAMO']:.6f}, exact={r['Omega_exact']:.6f}, err={r['rel_err']*100:+6.2f}%")
    lines.append(f"   -> Equator power-law exponent = {s_eq:.3f} (exact -3.000)")

    lines.append("\n2) Polar spin-axis inertial dragging Omega_ax = -(1/2)(curl g_0)_z vs 2 J / z^3:")
    for r in ax_rows:
        lines.append(f"   z={r['z']:2d}: Omega={r['Omega_axis']:.6f}, exact={r['Omega_exact']:.6f}, err={r['rel_err']*100:+6.2f}%")
    lines.append(f"   -> Axis power-law exponent    = {s_ax:.3f} (exact -3.000)")

    lines.append("\n3) Strong-field O(a^2) Kerr features under current two rules:")
    lines.append("   - Ergosphere distinct from N=0:   NOT FOUND (scalar u fixes g_00 = -N^2 + O(a^2) missing)")
    lines.append("   - Oblate horizon A != const:      NOT FOUND (spatial metric psi^4 delta_ij is conformally flat)")
    lines.append("   - Asymmetric light rings R_ph+-:  NOT FOUND (isotropic n = psi^2/N keeps single R_ph = 3M)")

    out_text = "\n".join(lines) + "\n"
    (OUT_DIR / "out.txt").write_text(out_text)
    (OUT_DIR / "results.json").write_text(
        json.dumps(
            {
                "Lz_measured": Lz,
                "equator": eq_rows,
                "axis": ax_rows,
                "slope_eq": s_eq,
                "slope_ax": s_ax,
                "strong_field_kerr_O2": "not found",
            },
            indent=2,
        )
    )
    print(out_text)


if __name__ == "__main__":
    main()
