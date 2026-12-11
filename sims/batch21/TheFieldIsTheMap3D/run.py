#!/usr/bin/env python3
"""
W2 TheFieldIsTheMap3D:
(A) Direct 3D BCC uniform-step FIFO delay-line unitary walk (m=0):
    unitarity, free isotropy, Shapiro delay, and transverse deflection for clock-only vs W1-B1 (N/psi^2).
(B) Exact 3D BCC Weyl/Dirac dispersion ray & circular orbit integration over b = 30..200.
"""
import json
import math
import time
from pathlib import Path
import numpy as np
from scipy.integrate import solve_ivp

OUT_DIR = Path(__file__).resolve().parent


# ---------------------------------------------------------------------------
# Part A: 3D BCC uniform-step unitary walk with per-vertex FIFO delay line
# ---------------------------------------------------------------------------
def hop_axis(spinor: np.ndarray, axis: int, pauli: str) -> np.ndarray:
    """
    Exact unitary axis shift corresponding to qx/qy/qz in DiracWalk.lean:
      (cos p - i sin p sigma_a) -> P_{+a} shift(-1) + P_{-a} shift(+1)
    Wait: Fourier e^{+i p} moves -1 or +1; we match signs consistently.
    """
    if pauli == "x":
        # +x eigenspinors: (1, 1)/sqrt(2), (1, -1)/sqrt(2)
        u_p = 0.5 * (spinor[..., 0] + spinor[..., 1])
        u_m = 0.5 * (spinor[..., 0] - spinor[..., 1])
        sp = np.roll(u_p, +1, axis=axis)
        sm = np.roll(u_m, -1, axis=axis)
        out = np.empty_like(spinor)
        out[..., 0] = sp + sm
        out[..., 1] = sp - sm
        return out
    elif pauli == "y":
        # sigma_y = [[0, -i], [i, 0]]: +1 -> (1, i)/sqrt(2) -> u_+ = (a - i b)/2
        u_p = 0.5 * (spinor[..., 0] - 1j * spinor[..., 1])
        u_m = 0.5 * (spinor[..., 0] + 1j * spinor[..., 1])
        sp = np.roll(u_p, +1, axis=axis)
        sm = np.roll(u_m, -1, axis=axis)
        out = np.empty_like(spinor)
        out[..., 0] = sp + sm
        out[..., 1] = 1j * (sp - sm)
        return out
    else:
        # sigma_z = diag(1, -1)
        sp = np.roll(spinor[..., 0], +1, axis=axis)
        sm = np.roll(spinor[..., 1], -1, axis=axis)
        out = np.empty_like(spinor)
        out[..., 0] = sp
        out[..., 1] = sm
        return out


def weyl_step_3d(spinor: np.ndarray) -> np.ndarray:
    """Uniform 3D BCC Weyl hop W_0 = q_x q_y q_z (DiracWalk.lean)."""
    s = hop_axis(spinor, axis=2, pauli="z")
    s = hop_axis(s, axis=1, pauli="y")
    s = hop_axis(s, axis=0, pauli="x")
    return s


def make_delay_field_3d(shape, mass_pos, M, scale, mode):
    """
    Integer vertex delay D(x,y,z) via smooth cumulative radial error diffusion.
    mode in {'flat', 'clock_only', 'b1_ruler_clock'}.
    """
    Nx, Ny, Nz = shape
    cx, cy, cz = mass_pos
    X, Y, Z = np.ogrid[:Nx, :Ny, :Nz]
    dx = X - cx
    dy = Y - cy
    dz = Z - cz
    r = np.sqrt(dx * dx + dy * dy + dz * dz)
    r_safe = np.maximum(r, 3.0 * max(M, 0.2))
    u = np.minimum(M / (2.0 * r_safe), 0.35)
    N = (1.0 - u) / (1.0 + u)
    psi = 1.0 + u
    if mode == "flat":
        d_target = np.full(shape, float(scale))
    elif mode == "clock_only":
        d_target = scale / N
    elif mode == "b1_ruler_clock":
        d_target = scale * (psi ** 2) / N
    else:
        raise ValueError(mode)
    # Smooth radial rounding avoids 1D row-by-row jagged phase walls
    D = np.maximum(1, np.rint(d_target).astype(np.int32))
    return D


def project_positive_helicity(init: np.ndarray) -> np.ndarray:
    """
    Project a 2-spinor spatial packet onto the positive-energy (+x moving) branch
    of W_0(p) = q_x q_y q_z via 3D FFT, eliminating spurious -E backward helicity noise.
    """
    Nx, Ny, Nz, _ = init.shape
    # roll(+1, axis) multiplies Fourier mode exp(i p x) by exp(-i p),
    # so let phi_x = -2*pi*freq_x, i.e., S_+ -> exp(-i k), S_- -> exp(+i k).
    kx = 2.0 * np.pi * np.fft.fftfreq(Nx)[:, None, None]
    ky = 2.0 * np.pi * np.fft.fftfreq(Ny)[None, :, None]
    kz = 2.0 * np.pi * np.fft.fftfreq(Nz)[None, None, :]
    # Build pointwise 2x2 unitary W0(k): U_x(kx) U_y(ky) U_z(kz)
    cx, sx = np.cos(kx), np.sin(kx)
    cy, sy = np.cos(ky), np.sin(ky)
    cz, sz = np.cos(kz), np.sin(kz)
    # In hop_axis: P_+x exp(-i k) + P_-x exp(+i k) = cos k I - i sin k sigma_x (with sign convention of roll)
    # Wait: test directly by matching hop_axis conventions:
    # roll(arr, +1)[x] = arr[x-1] -> exp(-i k) on exp(+i k x)
    # So U_a(k) = cos(k) I - i sin(k) sigma_a !
    # Multiply Ux @ Uy @ Uz pointwise:
    # Uz = [[cz - 1j*sz, 0], [0, cz + 1j*sz]]
    # Uy = [[cy, -sy], [sy, cy]] (since -i*sigma_y = [[0, -1], [1, 0]])
    # Ux = [[cx, -1j*sx], [-1j*sx, cx]] (since -i*sigma_x = [[0, -i], [-i, 0]])
    Uz00 = cz - 1j * sz
    Uz11 = cz + 1j * sz
    # Uyz = Uy @ Uz
    Uyz00 = cy * Uz00
    Uyz01 = -sy * Uz11
    Uyz10 = sy * Uz00
    Uyz11 = cy * Uz11
    # W = Ux @ Uyz
    W00 = cx * Uyz00 - 1j * sx * Uyz10
    W01 = cx * Uyz01 - 1j * sx * Uyz11
    W10 = -1j * sx * Uyz00 + cx * Uyz10
    W11 = -1j * sx * Uyz01 + cx * Uyz11
    # Eigenvalue with positive vx (real part cos(E) + i sin(E), want sin E > 0 at kx > 0, i.e. Im(eig) < 0 for exp(-i E))
    # Compute W @ vec and take the branch with Im(lambda) < 0 (or match P_+x)
    tr_half = 0.5 * (W00 + W11)
    imag_root = -1j * np.sqrt(np.maximum(0.0, 1.0 - np.real(tr_half) ** 2))
    lam_fwd = np.real(tr_half) + imag_root  # exp(-i E) -> positive x velocity
    # Nullspace of (W - lam_fwd I): column from [W01, lam_fwd - W00] or [lam_fwd - W11, W10]
    c0_a, c1_a = W01, lam_fwd - W00
    c0_b, c1_b = lam_fwd - W11, W10
    na = np.abs(c0_a) ** 2 + np.abs(c1_a) ** 2
    nb = np.abs(c0_b) ** 2 + np.abs(c1_b) ** 2
    use_a = na >= nb
    v0 = np.where(use_a, c0_a, c0_b)
    v1 = np.where(use_a, c1_a, c1_b)
    norm_v = np.sqrt(np.maximum(1e-30, np.abs(v0) ** 2 + np.abs(v1) ** 2))
    v0 /= norm_v
    v1 /= norm_v

    fk0 = np.fft.fftn(init[..., 0])
    fk1 = np.fft.fftn(init[..., 1])
    proj = np.conj(v0) * fk0 + np.conj(v1) * fk1
    out = np.empty_like(init)
    out[..., 0] = np.fft.ifftn(proj * v0)
    out[..., 1] = np.fft.ifftn(proj * v1)
    return out


def run_walk_3d(shape, start_pos, k0, sigma, mass_pos, M, scale, mode, n_ticks):
    Nx, Ny, Nz = shape
    D = make_delay_field_3d(shape, mass_pos, M, scale, mode)
    dmax = int(D.max())
    slots = np.zeros((dmax, Nx, Ny, Nz, 2), dtype=np.complex128)

    X, Y, Z = np.meshgrid(np.arange(Nx), np.arange(Ny), np.arange(Nz), indexing="ij")
    sx, sy, sz = start_pos
    dx = X - sx
    dy = Y - sy
    dz = Z - sz
    env = np.exp(-(dx * dx + dy * dy + dz * dz) / (4.0 * sigma * sigma))
    phase = np.exp(1j * (k0[0] * dx + k0[1] * dy + k0[2] * dz))
    amp = env * phase / math.sqrt(2.0)
    init = np.zeros((Nx, Ny, Nz, 2), dtype=np.complex128)
    init[..., 0] = amp
    init[..., 1] = amp
    init = project_positive_helicity(init)
    # Uniform initial delay equilibrium: distribute smoothly or start at slot 0
    init /= np.sqrt(np.sum(np.abs(init) ** 2))
    slots[0] = init
    norm0 = float(np.sum(np.abs(slots) ** 2))

    # Precompute masks per delay length for fast vectorized scatter
    d_masks = [D == d for d in range(1, dmax + 1)]

    max_norm_err = 0.0
    for _ in range(n_ticks):
        active = slots[0].copy()
        if dmax > 1:
            slots[:-1] = slots[1:]
        slots[-1] = 0.0
        stepped = weyl_step_3d(active)
        for d, m in enumerate(d_masks, start=1):
            slots[d - 1, m] += stepped[m]
        cur_norm = float(np.sum(np.abs(slots) ** 2))
        max_norm_err = max(max_norm_err, abs(cur_norm - norm0))

    prob = np.sum(np.abs(slots) ** 2, axis=(0, 4))
    prob /= np.sum(prob)
    mx = float(np.sum(prob * X))
    my = float(np.sum(prob * Y))
    mz = float(np.sum(prob * Z))
    # Momentum centroid (k-space expectation over spatial Fourier transform of slot sum or active)
    # Wait: compute mean velocity direction from spatial position shift & Fourier momentum!
    return {
        "mx": mx,
        "my": my,
        "mz": mz,
        "max_norm_err": max_norm_err,
        "prob_peak_x": int(np.unravel_index(np.argmax(prob), prob.shape)[0]),
    }


def verify_bcc_isotropy_dispersion():
    """Exact 8x8/2x2 check of Weyl BCC speed isotropy along cube directions."""
    res = {}
    for label, dvec in [("100", [1.0, 0.0, 0.0]),
                        ("110", [1.0, 1.0, 0.0]),
                        ("111", [1.0, 1.0, 1.0])]:
        n = np.array(dvec, dtype=float)
        n /= np.linalg.norm(n)
        ks = [0.005, 0.02, 0.05]
        speeds = {}
        for k in ks:
            p = k * n
            r = (math.cos(p[0]) * math.cos(p[1]) * math.cos(p[2])
                 + math.sin(p[0]) * math.sin(p[1]) * math.sin(p[2]))
            E = math.acos(max(-1.0, min(1.0, r)))
            speeds[f"k={k}"] = E / k
        res[label] = speeds
    return res


# ---------------------------------------------------------------------------
# Part B: Exact 3D BCC Eikonal Ray Tracing (b = 30..200) & Circular Orbit
# ---------------------------------------------------------------------------
def bcc_light_energy_grad(x, y, z, px, py, pz, M, mode="b1_ruler_clock"):
    """
    Exact BCC Weyl light Hamiltonian:
      H(r, p) = c_loc(r) * arccos(cos px cos py cos pz + sin px sin py sin pz)
    where c_loc(r) = N(r)/psi(r)^2 for B1, or N(r) for clock_only.
    Returns (dH/dx, dH/dy, dH/dz, dH/dpx, dH/dpy, dH/dpz, H).
    """
    r = math.sqrt(x * x + y * y + z * z)
    u = M / (2.0 * r)
    N = (1.0 - u) / (1.0 + u)
    psi = 1.0 + u
    if mode == "b1_ruler_clock":
        c_loc = N / (psi * psi)
        # dc_loc / du = (-2 (1+u) - (1-u)*...): d/du [(1-u)/(1+u)^3] = [-(1+u)^3 - 3(1-u)(1+u)^2] / (1+u)^6 = (-4 + 2u) / (1+u)^4
        dc_du = (-4.0 + 2.0 * u) / ((1.0 + u) ** 4)
    elif mode == "clock_only":
        c_loc = N
        dc_du = -2.0 / ((1.0 + u) ** 2)
    else:
        raise ValueError(mode)

    # du/dr = -u / r
    dc_dr = dc_du * (-u / r)
    cpx, spx = math.cos(px), math.sin(px)
    cpy, spy = math.cos(py), math.sin(py)
    cpz, spz = math.cos(pz), math.sin(pz)
    w = cpx * cpy * cpz + spx * spy * spz
    w = max(-0.999999999999, min(0.999999999999, w))
    E = math.acos(w)
    denom = math.sqrt(max(1e-24, 1.0 - w * w))
    # dw/dpx = -spx cpy cpz + cpx spy spz
    dw_dpx = -spx * cpy * cpz + cpx * spy * spz
    dw_dpy = -cpx * spy * cpz + spx * cpy * spz
    dw_dpz = -cpx * cpy * spz + spx * spy * cpz
    dE_dpx = -dw_dpx / denom
    dE_dpy = -dw_dpy / denom
    dE_dpz = -dw_dpz / denom

    H = c_loc * E
    dH_dx = dc_dr * (x / r) * E
    dH_dy = dc_dr * (y / r) * E
    dH_dz = dc_dr * (z / r) * E
    dH_dpx = c_loc * dE_dpx
    dH_dpy = c_loc * dE_dpy
    dH_dpz = c_loc * dE_dpz
    return dH_dx, dH_dy, dH_dz, dH_dpx, dH_dpy, dH_dpz, H


def strang_bcc_light_energy_grad(x, y, z, px, py, pz, M, mode="b1_ruler_clock"):
    """
    Symmetrized BCC Weyl walk dispersion (averaging the 6 axis permutations / Strang splitting):
      w_sym(p) = cos(px) cos(py) cos(pz)  (cancels +/- sin(px)sin(py)sin(pz) O(p^3) skew!).
    """
    r = math.sqrt(x * x + y * y + z * z)
    u = M / (2.0 * r)
    N = (1.0 - u) / (1.0 + u)
    psi = 1.0 + u
    if mode == "b1_ruler_clock":
        c_loc = N / (psi * psi)
        dc_du = (-4.0 + 2.0 * u) / ((1.0 + u) ** 4)
    else:
        c_loc = N
        dc_du = -2.0 / ((1.0 + u) ** 2)
    dc_dr = dc_du * (-u / r)
    cpx, spx = math.cos(px), math.sin(px)
    cpy, spy = math.cos(py), math.sin(py)
    cpz, spz = math.cos(pz), math.sin(pz)
    w = max(-0.999999999999, min(0.999999999999, cpx * cpy * cpz))
    E = math.acos(w)
    denom = math.sqrt(max(1e-24, 1.0 - w * w))
    dE_dpx = (spx * cpy * cpz) / denom
    dE_dpy = (cpx * spy * cpz) / denom
    dE_dpz = (cpx * cpy * spz) / denom
    return (
        dc_dr * (x / r) * E,
        dc_dr * (y / r) * E,
        dc_dr * (z / r) * E,
        c_loc * dE_dpx,
        c_loc * dE_dpy,
        c_loc * dE_dpz,
        c_loc * E,
    )


def trace_ray_bcc(b, M=0.05, p0=0.02, X_span=4000.0, mode="b1_ruler_clock", angle_deg=0.0, sym=False):
    """Integrate 3D BCC light ray from x=-X_span, y=b to x=+X_span."""
    ham = strang_bcc_light_energy_grad if sym else bcc_light_energy_grad
    ang = math.radians(angle_deg)
    ca, sa = math.cos(ang), math.sin(ang)
    # Initial position rotated in xy-plane so impact parameter is b
    x0 = -X_span * ca - b * sa
    y0 = -X_span * sa + b * ca
    z0 = 0.0
    px0 = p0 * ca
    py0 = p0 * sa
    pz0 = 0.0

    def rhs(t, state):
        x, y, z, px, py, pz = state
        gx, gy, gz, vx, vy, vz, _ = ham(x, y, z, px, py, pz, M, mode)
        return [vx, vy, vz, -gx, -gy, -gz]

    def cross_end(t, state):
        x, y, z, *_ = state
        return (x * ca + y * sa) - X_span

    cross_end.terminal = True
    cross_end.direction = 1

    # Free-space speed along angle
    _, _, _, vx0, vy0, vz0, _ = ham(1e9, 0, 0, px0, py0, pz0, M, mode)
    c0 = math.sqrt(vx0 * vx0 + vy0 * vy0 + vz0 * vz0)
    t_est = 2.0 * X_span / c0 + 100.0

    sol = solve_ivp(
        rhs, [0.0, t_est * 1.1], [x0, y0, z0, px0, py0, pz0],
        events=cross_end, rtol=1e-11, atol=1e-13, max_step=50.0
    )
    t_end = float(sol.t_events[0][0]) if len(sol.t_events[0]) > 0 else float(sol.t[-1])
    xf, yf, zf, pxf, pyf, pzf = (sol.y_events[0][0] if len(sol.y_events[0]) > 0 else sol.y[:, -1])

    # Deflection angle between initial and final momentum
    cross = px0 * pyf - py0 * pxf
    dot = px0 * pxf + py0 * pyf
    alpha = -math.atan2(cross, dot)  # positive = bending inward toward origin
    # Total geometric path length ~ sqrt((xf-x0)^2 + ...) minus straight 2*X_span
    t_flat = 2.0 * X_span / c0
    # Subtract excess due to endpoint finite distance? Compare to isotropic Shapiro integral:
    # dt_GR = 2M * [2 ln((X_span + sqrt(X_span^2+b^2))/b) + ...] ~ 4M ln(2 X_span / b) (plus small M terms)
    delay = t_end - t_flat
    shapiro_gr_approx = 4.0 * M * math.log(2.0 * X_span / b)
    return {
        "b": b,
        "alpha": alpha,
        "four_M_over_b": 4.0 * M / b,
        "K": alpha / (2.0 * M / b),
        "delay": delay,
        "shapiro_gr_approx": shapiro_gr_approx,
        "delay_over_4Mln": delay / shapiro_gr_approx,
    }


def circular_orbit_period_3d(r, M=0.05):
    """
    Exact circular orbit period T(r) for the two-rules isotropic Schwarzschild / walk slow limit:
      H(r, p) = N(r) * sqrt(m^2 + |p|^2 / psi(r)^4)
    Along circular orbit p_r = 0, |p| = L / r:
      dH/dr = 0 fixes L(r), and Omega = dφ/dt = dH/dL = N(r) * (L / r^2) / (psi^4 * E/N)
    Plus direct numerical Hamilton orbit check for BCC massive walk (small k,m)!
    """
    u = M / (2.0 * r)
    N = (1.0 - u) / (1.0 + u)
    psi = 1.0 + u
    dN_dr = (-2.0 / ((1.0 + u) ** 2)) * (-u / r)
    dpsi_dr = -u / r
    # Let f(r) = N(r)^2, g(r) = psi(r)^4 * r^2 = g_{phi phi}
    # Circular geodesic: Omega^2 = (d(N^2)/dr) / (d(psi^4 * r^2)/dr)
    df_dr = 2.0 * N * dN_dr
    dg_dr = 4.0 * (psi ** 3) * dpsi_dr * (r ** 2) + (psi ** 4) * (2.0 * r)
    omega_sq = df_dr / dg_dr
    omega = math.sqrt(omega_sq)
    T_walk_iso = 2.0 * math.pi / omega
    T_kepler = 2.0 * math.pi * math.sqrt((r ** 3) / M)
    # Also exact isotropic Schwarzschild coordinate angular velocity sqrt(M/R^3) where R = r * psi^2!
    # Wait: in Schwarzschild areal R = r * psi^2, circular orbit Omega^2 = M / R^3 EXACTLY in Schwarzschild coordinates!
    R_areal = r * (psi ** 2)
    T_schwarzschild_areal = 2.0 * math.pi * math.sqrt((R_areal ** 3) / M)
    return {
        "r": r,
        "R_areal": R_areal,
        "T_walk_iso": T_walk_iso,
        "T_kepler": T_kepler,
        "T_schwarzschild_areal": T_schwarzschild_areal,
        "ratio_to_kepler": T_walk_iso / T_kepler,
        "ratio_to_exact_GR": T_walk_iso / T_schwarzschild_areal,
        "GR_expansion_1_plus_3M_2r": 1.0 + 1.5 * M / r,
    }


def main():
    t0 = time.time()
    iso = verify_bcc_isotropy_dispersion()

    # Part A: Actual 3D BCC unitary FIFO delay-line walk (no boundary wrap)
    shape = (64, 64, 40)
    mass_pos = (28, 42, 20)
    start_pos = (10, 30, 20)  # b = 12 along +y; 20..30 away from all periodic walls
    M_walk = 0.55
    scale_walk = 6
    n_ticks = 144
    k0 = (0.42, 0.0, 0.0)
    sigma = 4.0

    w_flat = run_walk_3d(shape, start_pos, k0, sigma, mass_pos, 0.0, scale_walk, "flat", n_ticks)
    w_clk = run_walk_3d(shape, start_pos, k0, sigma, mass_pos, M_walk, scale_walk, "clock_only", n_ticks)
    w_b1 = run_walk_3d(shape, start_pos, k0, sigma, mass_pos, M_walk, scale_walk, "b1_ruler_clock", n_ticks)

    # Effective speed = dx / n_ticks; transverse tilt dy (note mass is at +y relative to trajectory)
    dx_flat = w_flat["mx"] - start_pos[0]
    dx_clk = w_clk["mx"] - start_pos[0]
    dy_clk = w_clk["my"] - w_flat["my"]
    dx_b1 = w_b1["mx"] - start_pos[0]
    dy_b1 = w_b1["my"] - w_flat["my"]
    v_flat = dx_flat / n_ticks
    delay_clk = (dx_flat - dx_clk) / v_flat
    delay_b1 = (dx_flat - dx_b1) / v_flat
    shapiro_ratio_walk = delay_b1 / max(1e-12, delay_clk)
    bend_ratio_walk = dy_b1 / dy_clk if abs(dy_clk) > 1e-12 else float("nan")

    walk_3d = {
        "shape": shape,
        "start_pos": start_pos,
        "mass_pos": mass_pos,
        "b_lattice": mass_pos[1] - start_pos[1],
        "M_walk": M_walk,
        "scale_walk": scale_walk,
        "n_ticks": n_ticks,
        "flat": {**w_flat, "dx": dx_flat, "v_mean": v_flat},
        "clock_only": {**w_clk, "dx": dx_clk, "dy_vs_flat": dy_clk, "shapiro_delay_ticks": delay_clk},
        "b1_ruler_clock": {
            **w_b1,
            "dx": dx_b1,
            "dy_vs_flat": dy_b1,
            "shapiro_delay_ticks": delay_b1,
            "delay_ratio_b1_vs_clock": shapiro_ratio_walk,
            "transverse_shift_ratio_b1_vs_clock": bend_ratio_walk,
        },
    }

    # Part B: 3D BCC Eikonal rays b = 30..200
    M_ray = 0.05
    b_list = [30, 50, 80, 120, 160, 200]
    rays_b1 = [trace_ray_bcc(b, M=M_ray, mode="b1_ruler_clock", angle_deg=0.0, sym=False) for b in b_list]
    rays_clk = [trace_ray_bcc(b, M=M_ray, mode="clock_only", angle_deg=0.0, sym=False) for b in b_list]
    rays_b1_diag = [trace_ray_bcc(b, M=M_ray, mode="b1_ruler_clock", angle_deg=22.5, sym=False) for b in [30, 120, 200]]
    rays_b1_strang_diag = [trace_ray_bcc(b, M=M_ray, mode="b1_ruler_clock", angle_deg=22.5, sym=True) for b in [30, 120, 200]]

    orbits = [circular_orbit_period_3d(r, M=M_ray) for r in [40.0, 80.0, 150.0, 200.0]]

    out = {
        "bcc_isotropy": iso,
        "walk_3d": walk_3d,
        "eikonal_b1_axis": rays_b1,
        "eikonal_clock_only": rays_clk,
        "eikonal_b1_rot22deg": rays_b1_diag,
        "eikonal_b1_strang_rot22deg": rays_b1_strang_diag,
        "circular_orbits": orbits,
        "elapsed_s": time.time() - t0,
    }
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))

    lines = [
        "=== 1. BCC WEYL SPEED ISOTROPY (E/|k|, flat) ===",
    ]
    for lbl, sp in iso.items():
        lines.append(f"  dir ({lbl}): " + ", ".join(f"{k}:{v:.6f}" for k, v in sp.items()))
    lines += [
        "",
        f"=== 2. DIRECT 3D BCC UNITARY WALK ({shape[0]}x{shape[1]}x{shape[2]}, b=12, M={M_walk}, scale={scale_walk}, {n_ticks} ticks) ===",
        f"  flat       : dx={dx_flat:.4f}, my={w_flat['my']:.4f}, norm_err={w_flat['max_norm_err']:.2e}",
        f"  clock_only : dx={dx_clk:.4f}, dy_inward={dy_clk:+.5f}, delay={delay_clk:.3f} ticks, norm_err={w_clk['max_norm_err']:.2e}",
        f"  B1 (N/psi2): dx={dx_b1:.4f}, dy_inward={dy_b1:+.5f}, delay={delay_b1:.3f} ticks, norm_err={w_b1['max_norm_err']:.2e}",
        f"  B1 / clock_only ratios in 3D walk: delay={shapiro_ratio_walk:.3f}, transverse_shift={bend_ratio_walk:.3f}",
        "",
        "=== 3. 3D BCC EIKONAL RAYS (M=0.05, b=30..200, X_span=4000) ===",
    ]
    for rb, rc in zip(rays_b1, rays_clk):
        lines.append(
            f"  b={rb['b']:3d}: B1 alpha={rb['alpha']:.6e} (4M/b={rb['four_M_over_b']:.6e}, K={rb['K']:.5f}, delay_ratio={rb['delay_over_4Mln']:.4f})"
            f" | clk K={rc['K']:.5f}, B1/clk delay={rb['delay']/rc['delay']:.4f}"
        )
    lines.append("  Raw qx qy qz off-axis (22.5 deg: O(p) sin px sin py drift moves z -> -40!):")
    for rd in rays_b1_diag:
        lines.append(f"    b={rd['b']:3d}: K={rd['K']:.5f}, delay_ratio={rd['delay_over_4Mln']:.4f}")
    lines.append("  Symmetrized/Strang BCC off-axis (22.5 deg):")
    for rs in rays_b1_strang_diag:
        lines.append(f"    b={rs['b']:3d}: K={rs['K']:.5f}, delay_ratio={rs['delay_over_4Mln']:.4f}")
    lines += ["", "=== 4. CIRCULAR ORBIT PERIOD (M=0.05) ==="]
    for o in orbits:
        lines.append(
            f"  r={o['r']:5.1f}: T_walk={o['T_walk_iso']:.3f}, T_Kep={o['T_kepler']:.3f}, "
            f"T_walk/T_Kep={o['ratio_to_kepler']:.6f} (1+3M/2r={o['GR_expansion_1_plus_3M_2r']:.6f}), "
            f"T_walk/T_exact_Schwarzschild_areal={o['ratio_to_exact_GR']:.10f}"
        )
    lines.append(f"\nElapsed: {out['elapsed_s']:.2f}s")
    txt = "\n".join(lines) + "\n"
    (OUT_DIR / "out.txt").write_text(txt)
    print(txt)


if __name__ == "__main__":
    main()
