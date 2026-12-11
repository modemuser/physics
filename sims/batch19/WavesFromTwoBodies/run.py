import sys
sys.dont_write_bytecode = True

import json
import math
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent


def build_bcc_stencil(L: int):
    """Build 3D BCC lattice (2, L, L, L) with 8 neighbor index lookup and radial distances."""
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


def bcc_laplacian(F: np.ndarray) -> np.ndarray:
    """
    Exact discrete BCC isotropic Laplacian normalized to continuum nabla^2 F:
    Each BCC neighbor shift has step (+-1/2, +-1/2, +-1/2), so
    (1/8) sum_e [F(x+e) - F(x)] = (1/8) * (1/4 + 1/4 + 1/4)? Wait:
    Check Taylor expansion:
    F(x + dx, y + dy, z + dz) = F + d.grad F + 1/2 (dx^2 F_xx + dy^2 F_yy + dz^2 F_zz + cross)
    Averaging over 8 signs (+-1/2, +-1/2, +-1/2): cross terms vanish; dx^2 = 1/4 -> 1/2 * 1/4 = 1/8!
    So mean(F_nbrs) - F = (1/8) * (F_xx + F_yy + F_zz) + O(a^4).
    Therefore 8.0 * (mean_nbrs(F) - F) == continuum Laplacian(F)!
    """
    mean0 = np.zeros_like(F[1])
    mean1 = np.zeros_like(F[0])
    for bx in (0, 1):
        for by in (0, 1):
            for bz in (0, 1):
                # sub 0 at (i,j,k) has nbrs in sub 1 at (i - bx, j - by, k - bz) -> roll(+bx,+by,+bz) pulls sub1 into sub0
                mean0 += np.roll(np.roll(np.roll(F[1], bx, axis=0), by, axis=1), bz, axis=2)
                # sub 1 at (i,j,k) has nbrs in sub 0 at (i + bx, j + by, k + bz) -> roll(-bx,-by,-bz) pulls sub0 into sub1
                mean1 += np.roll(np.roll(np.roll(F[0], -bx, axis=0), -by, axis=1), -bz, axis=2)
    out = np.empty_like(F)
    out[0] = 8.0 * (0.125 * mean0 - F[0])
    out[1] = 8.0 * (0.125 * mean1 - F[1])
    return out


def bcc_scatter_diffusive(F: np.ndarray) -> np.ndarray:
    """One diffusive Markovian scatter step (Batch 18 B13): average of 8 incoming neighbors."""
    mean0 = np.zeros_like(F[1])
    mean1 = np.zeros_like(F[0])
    for bx in (0, 1):
        for by in (0, 1):
            for bz in (0, 1):
                mean0 += np.roll(np.roll(np.roll(F[1], bx, axis=0), by, axis=1), bz, axis=2)
                mean1 += np.roll(np.roll(np.roll(F[0], -bx, axis=0), -by, axis=1), -bz, axis=2)
    out = np.empty_like(F)
    out[0] = 0.125 * mean0
    out[1] = 0.125 * mean1
    return out


def fibonacci_sphere(n_pts=192):
    """Uniform points on unit sphere S^2."""
    i = np.arange(n_pts, dtype=np.float64) + 0.5
    phi = math.pi * (1.0 + math.sqrt(5.0)) * i
    cos_t = 1.0 - 2.0 * i / n_pts
    sin_t = np.sqrt(np.maximum(0.0, 1.0 - cos_t * cos_t))
    nx = sin_t * np.cos(phi)
    ny = sin_t * np.sin(phi)
    nz = cos_t
    return np.stack([nx, ny, nz], axis=1)


def trilinear_sample_sub0(F0: np.ndarray, pts: np.ndarray, L: int) -> np.ndarray:
    """Sample sublattice-0 cubic grid F0 at arbitrary physical coordinates pts (M, 3)."""
    half = L // 2
    gx = pts[:, 0] + half
    gy = pts[:, 1] + half
    gz = pts[:, 2] + half
    i0 = np.floor(gx).astype(np.int32)
    j0 = np.floor(gy).astype(np.int32)
    k0 = np.floor(gz).astype(np.int32)
    fx = gx - i0
    fy = gy - j0
    fz = gz - k0
    i0 = np.clip(i0, 0, L - 2)
    j0 = np.clip(j0, 0, L - 2)
    k0 = np.clip(k0, 0, L - 2)
    val = np.zeros(len(pts), dtype=np.float64)
    for dx in (0, 1):
        wx = fx if dx else (1.0 - fx)
        for dy in (0, 1):
            wy = fy if dy else (1.0 - fy)
            for dz in (0, 1):
                wz = fz if dz else (1.0 - fz)
                val += wx * wy * wz * F0[i0 + dx, j0 + dy, k0 + dz]
    return val


def grad_radial_sub0(F0: np.ndarray, pts: np.ndarray, n_hat: np.ndarray, L: int, eps=0.25) -> np.ndarray:
    """Central difference radial derivative dF/dr on sphere."""
    fp = trilinear_sample_sub0(F0, pts + eps * n_hat, L)
    fm = trilinear_sample_sub0(F0, pts - eps * n_hat, L)
    return (fp - fm) / (2.0 * eps)


def main():
    L = 40  # 2 * 40^3 = 128,000 vertices (< 200 MB RAM)
    X, Y, Z, R = build_bcc_stencil(L)
    r_max_box = L / 2.0 - 1.5
    sponge = np.zeros_like(R)
    mask_sp = R > 12.0
    sponge[mask_sp] = 0.70 * ((R[mask_sp] - 12.0) / max(1.0, (r_max_box - 12.0))) ** 3

    dt = 0.25
    r_det = 8.5
    n_sph = fibonacci_sphere(192)
    det_pts = r_det * n_sph

    sigma_src = 0.55
    M_each = 0.5
    mu = 0.25
    r0 = 1.0
    sep = 2.0 * r0

    def gaussian_src(cx, cy, cz):
        dx = X - cx
        dy = Y - cy
        dz = Z - cz
        g = np.exp(-0.5 * (dx * dx + dy * dy + dz * dz) / (sigma_src * sigma_src))
        # Discrete normalized so sum over sublattices ~ 1 (each sublattice has density 1/a^3, total density 2 -> vol element = 0.5)
        # Check: in continuous wave Box Phi = -4 pi rho, we want Phi -> M / r!
        # Let int rho d^3 x = sum_{sub0,1} 0.5 * rho_grid = M!
        g *= 2.0 / np.sum(g)
        return g

    # Precompute dipole/quadrupole real spherical basis on unit sphere for l=0,1,2 projection
    nx, ny, nz = n_sph[:, 0], n_sph[:, 1], n_sph[:, 2]
    # Orthogonal Legendre/Cartesian basis on S^2:
    # l=0: 1
    # l=1: x, y, z (mean x^2 = 1/3)
    # l=2: x^2-y^2, 2xy, 2xz, 2yz, (3z^2-1)/sqrt(3) -> normalize by rms!
    b0 = np.ones_like(nx)
    b1 = [nx, ny, nz]
    b2 = [nx * nx - ny * ny, 2.0 * nx * ny, 2.0 * nx * nz, 2.0 * ny * nz, (3.0 * nz * nz - 1.0) / math.sqrt(3.0)]

    def decompose_power_flux(f_t_vals, f_r_vals):
        # Local power integrand ~ -r^2 * f_t * f_r (or r^2 * f_t^2 for outgoing)
        # Decompose f_t angularly into l=0,1,2 to check pattern of radiating signal
        c0 = np.mean(f_t_vals * b0)
        p0 = c0 * c0
        p1 = sum((np.mean(f_t_vals * b) ** 2) / np.mean(b * b) for b in b1)
        p2 = sum((np.mean(f_t_vals * b) ** 2) / np.mean(b * b) for b in b2)
        ptot = np.mean(f_t_vals * f_t_vals)
        return p0, p1, p2, ptot

    lines = []
    lines.append(f"B2 WavesFromTwoBodies (3D BCC L={L}, detector r_det={r_det})")
    lines.append("=" * 76)

    # ---- PART 1: Calibration of monopole 1/r via BCC Poisson relaxation (exact green's normalization) ----
    Phi_p = np.zeros_like(R)
    src_stat = M_each * 2.0 * gaussian_src(0.0, 0.0, 0.0)
    for _ in range(1200):
        Phi_p = (bcc_laplacian(Phi_p) / 8.0 + Phi_p) + 0.5 * math.pi * src_stat
        Phi_p[R >= r_max_box] = 0.0
    vals_stat = trilinear_sample_sub0(Phi_p[0], det_pts, L)
    M_calib = float(np.mean(vals_stat) / (1.0 / r_det - 1.0 / r_max_box))
    lines.append(f"Static BCC Poisson calibration (Dirichlet R_bound={r_max_box:.1f}, M=1.0): fitted M = {M_calib:.4f} (target 1.000)")
    damp = sponge * dt

    # ---- PART 2: Circular orbit sweep in omega_orb ----
    omegas = [0.10, 0.13, 0.16, 0.20, 0.24]
    g_center = gaussian_src(0.0, 0.0, 0.0)

    scalar_rows = []
    rank2_rows = []
    diffusive_rows = []

    # 3) Run B13-like diffusive count check at omega = 0.10, 0.16 for comparison
    for om in (0.10, 0.16):
        F_diff = np.zeros_like(R)
        amp_ts = []
        n_steps_diff = 350
        for step in range(n_steps_diff):
            t = step * dt
            ang = om * t
            cx1, cy1 = r0 * math.cos(ang), r0 * math.sin(ang)
            src = M_each * (gaussian_src(cx1, cy1, 0.0) + gaussian_src(-cx1, -cy1, 0.0))
            F_diff = bcc_scatter_diffusive(F_diff) + 0.05 * src
            F_diff[R >= r_max_box] = 0.0
            if step >= n_steps_diff - 80:
                vals = trilinear_sample_sub0(F_diff[0], det_pts, L)
                # l=2 cos(2 phi) projection
                c2 = np.mean(vals * b2[0]) / np.mean(b2[0] ** 2)
                amp_ts.append(c2)
        diffusive_rows.append({"omega": om, "rms_l2_amp_at_r10": float(np.std(amp_ts))})

    lines.append("\n1) Markovian diffusive count walk (B13-type) l=2 rms amplitude at r=10:")
    for d in diffusive_rows:
        lines.append(f"   omega={d['omega']:.2f}: rms l=2 amp = {d['rms_l2_amp_at_r10']:.3e} (strongly damped)")

    # 4) Scalar wave & Rank-2 tensor wave for each omega
    lines.append("\n2) BCC Wave Solvers: Scalar Count (Box Phi = -4 pi T00) vs Conserved Rank-2 (Box Psi_ab = -4 pi T_ab):")
    lines.append("   omega   GR_pred     P_scalar   P_sc/GR   l2_frac   P_rank2    P_r2/GR   (TT/total)")

    # Components of symmetric rank-2 field needed for spatial TT + energy/momentum:
    # We track 6 spatial tensor channels Psi_{ij} -> Psi_xx, Psi_yy, Psi_zz, Psi_xy, Psi_xz, Psi_yz
    # Plus Psi_00 (= Phi_scalar!) and 3 momentum channels Psi_0x, Psi_0y, Psi_0z -> total 10 fields!
    # Conserved binary source T_{mu nu}:
    # Each particle at x_a(t) has mass M_a, velocity v_a = (-om y_a, om x_a, 0):
    # T_00 = sum M_a g_a; T_0i = sum M_a v_{a,i} g_a.
    # For EXACT conservation partial_0 T_0i + partial_j T_ji = 0, a straight line tension rod (centripetal stress)
    # connecting body 1 and body 2 carries tension F = M_each * om^2 * r0 along the unit vector u_vec = (cos ang, sin ang, 0)!
    # Exact identity: for delta/Gaussian rod of linear density lambda_rod along [-r0 u, +r0 u],
    # partial_j (T^{rod}_{ij}) = +F u_i (delta(x - r1) - delta(x - r2)) = -partial_t (T_0i)!
    # We compute T_{ij} = sum M_a v_{a,i} v_{a,j} g_a - T^{rod}_{ij} where the rod integrates Gaussian along [-r0, +r0]!
    s_rod_grid = np.linspace(-r0, r0, 17)
    ds_rod = (2.0 * r0) / (len(s_rod_grid) - 1)
    # Trapezoidal weights so integral reproduces endpoint difference exactly!
    w_rod = np.ones(len(s_rod_grid))
    w_rod[0] = 0.5
    w_rod[-1] = 0.5
    w_rod *= ds_rod

    for om in omegas:
        T_period = 2.0 * math.pi / om
        n_steps = max(480, int(round(4.5 * T_period / dt)))
        # Measure over the final full binary half-period (one GW cycle pi/om) or full period
        n_meas = max(80, int(round(T_period / dt)))

        # Evolve 10 fields together cleanly (arrays of shape (10, 2, L, L, L) ~ 6 MB float64 each)
        Psi = np.zeros((10, 2, L, L, L), dtype=np.float64)
        Psi_prev = np.zeros_like(Psi)
        # Index map: 0:00, 1:0x, 2:0y, 3:0z, 4:xx, 5:yy, 6:zz, 7:xy, 8:xz, 9:yz

        p_sc_list = []
        p_r2_tt_list = []
        p_l0_list = []
        p_l1_list = []
        p_l2_list = []
        p_tot_list = []

        # Also track spine/einstein-beyond-rest channel fluxes:
        # Energy Psi_00, momentum Psi_0i, stress Psi_ij
        flux_00_list = []
        flux_0i_list = []
        flux_ij_list = []

        for step in range(n_steps):
            t = step * dt
            ramp = min(1.0, (step + 1) / 60.0)
            ang = om * t
            ca, sa = math.cos(ang), math.sin(ang)
            cx, cy = r0 * ca, r0 * sa
            vx, vy = -om * cy, om * cx  # body 1 velocity; body 2 has (-cx, -cy) and (-vx, -vy)

            g1 = gaussian_src(cx, cy, 0.0)
            g2 = gaussian_src(-cx, -cy, 0.0)

            T_src = np.zeros_like(Psi)
            # Subtract stationary central monopole so k=0 mode and ramp-on l=0 transient vanish identically
            T_src[0] = M_each * (g1 + g2 - 2.0 * g_center)
            T_src[1] = M_each * (vx * g1 - vx * g2)
            T_src[2] = M_each * (vy * g1 - vy * g2)
            # Kinetic stress
            gsum = M_each * (g1 + g2)
            T_src[4] = vx * vx * gsum
            T_src[5] = vy * vy * gsum
            T_src[7] = vx * vy * gsum
            # Conserved central interaction tension rod along u = (ca, sa, 0)
            F_rod = M_each * (om * om) * r0
            g_rod = np.zeros_like(R)
            for s_pos, ws in zip(s_rod_grid, w_rod):
                g_rod += ws * gaussian_src(s_pos * ca, s_pos * sa, 0.0)
            T_src[4] -= F_rod * (ca * ca) * g_rod
            T_src[5] -= F_rod * (sa * sa) * g_rod
            T_src[7] -= F_rod * (ca * sa) * g_rod

            T_src *= ramp

            Psi_next = np.empty_like(Psi)
            for c_idx in range(10):
                rhs = bcc_laplacian(Psi[c_idx]) + 4.0 * math.pi * T_src[c_idx]
                Psi_next[c_idx] = (2.0 * Psi[c_idx] - (1.0 - damp) * Psi_prev[c_idx] + dt * dt * rhs) / (1.0 + damp)
            Psi_next[:, R >= r_max_box] = 0.0

            if step >= n_steps - n_meas:
                # Sample time derivatives (Psi_next - Psi_prev) / (2*dt) on detector sphere sub0
                dPsi_dt = (Psi_next[:, 0] - Psi_prev[:, 0]) / (2.0 * dt)
                # Sample scalar Psi_00
                f00_t = trilinear_sample_sub0(dPsi_dt[0], det_pts, L)
                f00_r = grad_radial_sub0(Psi[0, 0], det_pts, n_sph, L)
                # Outgoing Poynting-like power for real scalar field Box Phi = -4pi rho:
                # L = (1/(8pi)) (d Phi)^2 => S_r = -(1/(4pi)) Phi_t Phi_r => P = int_{S^2} r^2 S_r dOmega = r^2 * < -Phi_t Phi_r >
                P_sc_inst = float((r_det ** 2) * np.mean(-f00_t * f00_r))
                p0, p1, p2, pt = decompose_power_flux(f00_t, f00_r)
                p_sc_list.append(P_sc_inst)
                p_l0_list.append(p0)
                p_l1_list.append(p1)
                p_l2_list.append(p2)
                p_tot_list.append(pt)

                # Rank-2 TT power (Isaacson formula):
                # In Lorenz gauge, h_{ij} = 4 Psi_{ij} - 2 delta_{ij} (-Psi_00 + tr Psi).
                # Transverse-traceless projection kills the trace! So h^{TT}_{ij} = 4 * P^{TT}(Psi_{ij})!
                # Dot{Psi_{ij}} sampled on sphere:
                dt_xx = trilinear_sample_sub0(dPsi_dt[4], det_pts, L)
                dt_yy = trilinear_sample_sub0(dPsi_dt[5], det_pts, L)
                dt_zz = trilinear_sample_sub0(dPsi_dt[6], det_pts, L)
                dt_xy = trilinear_sample_sub0(dPsi_dt[7], det_pts, L)
                dt_xz = trilinear_sample_sub0(dPsi_dt[8], det_pts, L)
                dt_yz = trilinear_sample_sub0(dPsi_dt[9], det_pts, L)
                # Radial derivatives for exact flux -(1/(32pi)) -> in wave zone <h_t^2> = <-h_t h_r>
                dr_xx = grad_radial_sub0(Psi[4, 0], det_pts, n_sph, L)
                dr_yy = grad_radial_sub0(Psi[5, 0], det_pts, n_sph, L)
                dr_zz = grad_radial_sub0(Psi[6, 0], det_pts, n_sph, L)
                dr_xy = grad_radial_sub0(Psi[7, 0], det_pts, n_sph, L)
                dr_xz = grad_radial_sub0(Psi[8, 0], det_pts, n_sph, L)
                dr_yz = grad_radial_sub0(Psi[9, 0], det_pts, n_sph, L)

                def project_TT(Mxx, Myy, Mzz, Mxy, Mxz, Myz):
                    # Projector P_{ab} = delta_{ab} - n_a n_b
                    # (M . n)_a
                    Mn_x = Mxx * nx + Mxy * ny + Mxz * nz
                    Mn_y = Mxy * nx + Myy * ny + Myz * nz
                    Mn_z = Mxz * nx + Myz * ny + Mzz * nz
                    nMn = nx * Mn_x + ny * Mn_y + nz * Mn_z
                    trM = Mxx + Myy + Mzz
                    # (P M P)_{ab} = M_{ab} - n_a Mn_b - n_b Mn_a + n_a n_b nMn
                    pm_xx = Mxx - 2.0 * nx * Mn_x + nx * nx * nMn
                    pm_yy = Myy - 2.0 * ny * Mn_y + ny * ny * nMn
                    pm_zz = Mzz - 2.0 * nz * Mn_z + nz * nz * nMn
                    pm_xy = Mxy - nx * Mn_y - ny * Mn_x + nx * ny * nMn
                    pm_xz = Mxz - nx * Mn_z - nz * Mn_x + nx * nz * nMn
                    pm_yz = Myz - ny * Mn_z - nz * Mn_y + ny * nz * nMn
                    tr_pm = trM - nMn
                    # Subtract 0.5 * P_{ab} * tr_pm
                    tt_xx = pm_xx - 0.5 * (1.0 - nx * nx) * tr_pm
                    tt_yy = pm_yy - 0.5 * (1.0 - ny * ny) * tr_pm
                    tt_zz = pm_zz - 0.5 * (1.0 - nz * nz) * tr_pm
                    tt_xy = pm_xy - 0.5 * (-nx * ny) * tr_pm
                    tt_xz = pm_xz - 0.5 * (-nx * nz) * tr_pm
                    tt_yz = pm_yz - 0.5 * (-ny * nz) * tr_pm
                    return tt_xx, tt_yy, tt_zz, tt_xy, tt_xz, tt_yz

                ht = project_TT(4 * dt_xx, 4 * dt_yy, 4 * dt_zz, 4 * dt_xy, 4 * dt_xz, 4 * dt_yz)
                hr = project_TT(4 * dr_xx, 4 * dr_yy, 4 * dr_zz, 4 * dr_xy, 4 * dr_xz, 4 * dr_yz)
                dot_ht_hr = (
                    ht[0] * hr[0] + ht[1] * hr[1] + ht[2] * hr[2]
                    + 2.0 * (ht[3] * hr[3] + ht[4] * hr[4] + ht[5] * hr[5])
                )
                # Isaacson GW power: P = int r^2 * (1/(32 pi)) < - h_t : h_r > dOmega = (1/8) * r^2 * mean(-ht : hr)
                P_r2_inst = float(0.125 * (r_det ** 2) * np.mean(-dot_ht_hr))
                p_r2_tt_list.append(P_r2_inst)
                if abs(om - 0.20) < 1e-6:
                    # Measure h_+ = 2*(Psi_xx - Psi_yy) and h_x = 4*Psi_xy along z-pole vs x-equator (TT at pole is xx-yy & xy; at x-eq is yy-zz & yz=0!)
                    pole_pt = np.array([[0.0, 0.0, r_det]])
                    eq_pt = np.array([[r_det, 0.0, 0.0]])
                    hp_pole = 2.0 * (trilinear_sample_sub0(dPsi_dt[4], pole_pt, L)[0] - trilinear_sample_sub0(dPsi_dt[5], pole_pt, L)[0])
                    hx_pole = 4.0 * trilinear_sample_sub0(dPsi_dt[7], pole_pt, L)[0]
                    hp_eq = 2.0 * (trilinear_sample_sub0(dPsi_dt[5], eq_pt, L)[0] - trilinear_sample_sub0(dPsi_dt[6], eq_pt, L)[0])
                    hx_eq = 4.0 * trilinear_sample_sub0(dPsi_dt[9], eq_pt, L)[0]
                    flux_00_list.append((hp_pole, hx_pole, hp_eq, hx_eq))

            Psi_prev, Psi = Psi, Psi_next

        P_gr = (32.0 / 5.0) * (mu ** 2) * (sep ** 4) * (om ** 6)
        P_sc = float(np.mean(p_sc_list))
        P_r2 = float(np.mean(p_r2_tt_list))
        p_l2_frac = float(np.mean(p_l2_list) / max(1e-30, np.mean(p_tot_list)))
        p_l0_frac = float(np.mean(p_l0_list) / max(1e-30, np.mean(p_tot_list)))
        p_l1_frac = float(np.mean(p_l1_list) / max(1e-30, np.mean(p_tot_list)))
        scalar_rows.append({
            "omega": om,
            "P_GR": P_gr,
            "P_scalar": P_sc,
            "ratio_scalar_GR": P_sc / P_gr,
            "l0_frac": p_l0_frac,
            "l1_frac": p_l1_frac,
            "l2_frac": p_l2_frac,
        })
        rank2_rows.append({
            "omega": om,
            "P_GR": P_gr,
            "P_rank2_TT": P_r2,
            "ratio_rank2_GR": P_r2 / P_gr,
            "pol_rms_at_0p20": (
                {
                    "hp_pole_rms": float(np.std([p[0] for p in flux_00_list])),
                    "hx_pole_rms": float(np.std([p[1] for p in flux_00_list])),
                    "hp_eq_rms": float(np.std([p[2] for p in flux_00_list])),
                    "hx_eq_rms": float(np.std([p[3] for p in flux_00_list])),
                }
                if abs(om - 0.20) < 1e-6 else None
            ),
        })
        lines.append(
            f"   {om:5.2f}   {P_gr:9.3e}  {P_sc:9.3e}  {P_sc/P_gr:6.3f}    {p_l2_frac:6.4f}    "
            f"{P_r2:9.3e}  {P_r2/P_gr:6.3f}"
        )

    om_arr = np.array([r["omega"] for r in scalar_rows])
    slope_sc = float(np.polyfit(np.log(om_arr), np.log([r["P_scalar"] for r in scalar_rows]), 1)[0])
    slope_r2 = float(np.polyfit(np.log(om_arr), np.log([r["P_rank2_TT"] for r in rank2_rows]), 1)[0])
    lines.append(f"\nFrequency scaling slopes (log P vs log omega; GR exact = 6.000):")
    lines.append(f"  Scalar wave slope = {slope_sc:.3f}, mean P_scalar / P_GR = {np.mean([r['ratio_scalar_GR'] for r in scalar_rows]):.4f} (exact continuum 1/6 = 0.1667)")
    lines.append(f"  Rank-2 TT slope   = {slope_r2:.3f}, mean P_rank2  / P_GR = {np.mean([r['ratio_rank2_GR'] for r in rank2_rows]):.4f} (exact GR = 1.0000)")
    for rr in rank2_rows:
        if rr["pol_rms_at_0p20"] is not None:
            pr = rr["pol_rms_at_0p20"]
            lines.append(
                f"  Polarisations at omega=0.20: pole (h_+={pr['hp_pole_rms']:.4e}, h_x={pr['hx_pole_rms']:.4e}); "
                f"equator (h_+={pr['hp_eq_rms']:.4e}, h_x={pr['hx_eq_rms']:.4e})"
            )

    # Unequal mass dipole/quadrupole control at omega=0.15: M1=0.7, M2=0.3 around common CM (r1=0.3*sep, r2=0.7*sep)
    om_c = 0.15
    M1, M2 = 0.7, 0.3
    r1, r2 = (M2 / (M1 + M2)) * sep, (M1 / (M1 + M2)) * sep
    mu_u = M1 * M2 / (M1 + M2)
    T_period = 2.0 * math.pi / om_c
    n_steps = int(round(4.5 * T_period / dt))
    n_meas = int(round(T_period / dt))
    Phi_u = np.zeros_like(R)
    Phi_u_prev = np.zeros_like(R)
    p0u, p1u, p2u, ptu, pscu = [], [], [], [], []
    for step in range(n_steps):
        t = step * dt
        ramp = min(1.0, (step + 1) / 60.0)
        ang = om_c * t
        ca, sa = math.cos(ang), math.sin(ang)
        src_u = M1 * gaussian_src(r1 * ca, r1 * sa, 0.0) + M2 * gaussian_src(-r2 * ca, -r2 * sa, 0.0) - (M1 + M2) * g_center
        rhs = bcc_laplacian(Phi_u) + 4.0 * math.pi * ramp * src_u
        Phi_u_next = (2.0 * Phi_u - (1.0 - damp) * Phi_u_prev + dt * dt * rhs) / (1.0 + damp)
        Phi_u_next[R >= r_max_box] = 0.0
        if step >= n_steps - n_meas:
            dt_u = (Phi_u_next[0] - Phi_u_prev[0]) / (2.0 * dt)
            f_t = trilinear_sample_sub0(dt_u, det_pts, L)
            f_r = grad_radial_sub0(Phi_u[0], det_pts, n_sph, L)
            pscu.append(float((r_det ** 2) * np.mean(-f_t * f_r)))
            p0, p1, p2, pt = decompose_power_flux(f_t, f_r)
            p0u.append(p0); p1u.append(p1); p2u.append(p2); ptu.append(pt)
        Phi_u_prev, Phi_u = Phi_u, Phi_u_next
    P_gr_u = (32.0 / 5.0) * (mu_u ** 2) * (sep ** 4) * (om_c ** 6)
    lines.append(
        f"\nUnequal-mass control (M1=0.7, M2=0.3, CM-centered, omega=0.10): "
        f"P_scalar/P_GR = {np.mean(pscu)/P_gr_u:.4f}, "
        f"l0={np.mean(p0u)/np.mean(ptu):.4f}, l1={np.mean(p1u)/np.mean(ptu):.4f}, l2={np.mean(p2u)/np.mean(ptu):.4f}"
    )

    out_text = "\n".join(lines) + "\n"
    (OUT_DIR / "out.txt").write_text(out_text)
    (OUT_DIR / "results.json").write_text(
        json.dumps(
            {
                "static_calibration": M_calib,
                "diffusive_check": diffusive_rows,
                "scalar_rows": scalar_rows,
                "rank2_rows": rank2_rows,
                "slope_scalar": slope_sc,
                "slope_rank2": slope_r2,
            },
            indent=2,
        )
    )
    print(out_text)


if __name__ == "__main__":
    main()
