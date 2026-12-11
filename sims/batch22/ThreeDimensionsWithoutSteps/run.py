#!/usr/bin/env python3
"""
Batch 22 — Q3: ThreeDimensionsWithoutSteps (Fixed beam k-space launch & non-wrapping box)
Compare shell-rounded D vs 3D Kronecker dithered D vs crowd-dithered D:
  1) Full 3D Strang walk (110 x 110 x 36, < 180 MB RAM) at b = 12, 18, 24 with M = 0.8, scale = 4,
     PLUS M = 0 flat-space baseline check!
  2) Equatorial 2D Strang slice (200 x 220, < 40 MB RAM) across b = 12, 18, 24, 36, 48, 60 at scale = 8
     comparing against finite-path Einstein 4M/b and Shapiro delay, plus p_back reflection!
"""
import json
import math
import time
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent


def field_profile(R, M, r_soft=2.0):
    if M == 0.0:
        return np.zeros_like(R), np.ones_like(R), np.ones_like(R)
    r_eff = np.sqrt(R * R + r_soft * r_soft)
    u = np.minimum(M / (2.0 * r_eff), 0.75)
    N = (1.0 - u) / (1.0 + u)
    psi2 = (1.0 + u) ** 2
    return u, N, psi2


def halton_3d_dither(shape):
    nx, ny, nz = shape
    X = np.arange(nx)[:, None, None]
    Y = np.arange(ny)[None, :, None]
    Z = np.arange(nz)[None, None, :]
    g1, g2, g3 = 0.7548776662466927, 0.5698402909980532, 0.4301597090019468
    return ((g1 * X + g2 * Y + g3 * Z) % 1.0) - 0.5


def make_collimated_beam_2d(Nx, Ny, x0, y0, k0=0.65, sig_x=8.0, sig_y=8.0):
    """Exact positive-energy k-space beam for U_2D = Q_x(kx) Q_y(2 ky) Q_x(kx)."""
    X = np.arange(Nx)[:, None] - x0
    Y = np.arange(Ny)[None, :] - y0
    env = np.exp(-(X ** 2) / (4.0 * sig_x ** 2) - (Y ** 2) / (4.0 * sig_y ** 2)) * np.exp(1j * k0 * X)
    # Transform to k-space and project every k-mode onto the forward (+kx) eigenspinor of U_2D(kx, ky)
    fk = np.fft.fft2(env)
    kx = 2.0 * math.pi * np.fft.fftfreq(Nx)[:, None]
    ky = 2.0 * math.pi * np.fft.fftfreq(Ny)[None, :]
    # Q_x(kx) Q_y(2 ky) Q_x(kx) = cos w I - i sin w (n . sigma)
    # Exact spinor via SU(2) Cayley-Klein:
    cx, sx = np.cos(kx), np.sin(kx)
    c2y, s2y = np.cos(2.0 * ky), np.sin(2.0 * ky)
    # c_0 = cos(2 kx) cos(2 ky), n_x = sin(2 kx) cos(2 ky), n_y = sin(2 ky), n_z = 0!
    # Wait: verify Q_x(a) Q_y(b) Q_x(a) = (c_a - i s_a X)(c_b - i s_b Y)(c_a - i s_a X):
    # X Y X = -Y, X Y + Y X = 0 => (c_a^2 - s_a^2) s_b Y? No:
    # (c_a - i s_a X) (-i s_b Y) (c_a - i s_a X) = -i s_b (c_a - i s_a X)(c_a + i s_a X) Y = -i s_b (c_a^2 + s_a^2) Y = -i s_b Y!!
    # So Q_x(kx) Q_y(2 ky) Q_x(kx) = cos(2 kx) cos(2 ky) I - i sin(2 kx) cos(2 ky) X - i sin(2 ky) Y!!
    # Exact! n_x = sin(2 kx) cos(2 ky), n_y = sin(2 ky), n_z = 0!
    nx_k = np.sin(2.0 * kx) * np.cos(2.0 * ky)
    ny_k = np.sin(2.0 * ky)
    nr = np.sqrt(nx_k ** 2 + ny_k ** 2) + 1e-18
    # Positive-energy (forward e^{-i w}) eigenstate of -(n . sigma) has +(n . sigma) |u+> = +|n| |u+>:
    # For (n_x X + n_y Y) = [[0, n_x - i n_y], [n_x + i n_y, 0]], +1 eigenvec is [1, (n_x + i n_y)/|n|] / sqrt(2)
    ph_s = (nx_k + 1j * ny_k) / nr
    psi0 = np.fft.ifft2(fk * (1.0 / math.sqrt(2.0)))
    psi1 = np.fft.ifft2(fk * (ph_s / math.sqrt(2.0)))
    w_k = np.arccos(np.clip(np.cos(2.0 * kx) * np.cos(2.0 * ky), -1.0, 1.0))
    return psi0, psi1, float(2.0 * k0)


def make_collimated_beam_3d(Nx, Ny, Nz, x0, y0, z0, k0=0.65, sig_x=6.0, sig_y=6.0, sig_z=5.0):
    X = np.arange(Nx)[:, None, None] - x0
    Y = np.arange(Ny)[None, :, None] - y0
    Z = np.arange(Nz)[None, None, :] - z0
    env = np.exp(-(X ** 2) / (4 * sig_x ** 2) - (Y ** 2) / (4 * sig_y ** 2) - (Z ** 2) / (4 * sig_z ** 2)) * np.exp(1j * k0 * X)
    fk = np.fft.fftn(env)
    kx = 2.0 * math.pi * np.fft.fftfreq(Nx)[:, None, None]
    ky = 2.0 * math.pi * np.fft.fftfreq(Ny)[None, :, None]
    kz = 2.0 * math.pi * np.fft.fftfreq(Nz)[None, None, :]
    # Exact SU(2) composition Q_x(kx) Q_y(ky) Q_z(2 kz) Q_y(ky) Q_x(kx):
    # Inner Q_y(ky) Q_z(2 kz) Q_y(ky) = cos(2 ky) cos(2 kz) I - i sin(2 ky) cos(2 kz) Y - i sin(2 kz) Z
    c_in = np.cos(2.0 * ky) * np.cos(2.0 * kz)
    ny_in = np.sin(2.0 * ky) * np.cos(2.0 * kz)
    nz_in = np.sin(2.0 * kz)
    # Outer Q_x(kx) (c_in I - i (ny_in Y + nz_in Z)) Q_x(kx):
    # Since X anticommutes with Y and Z, Q_x(kx) (ny Y + nz Z) Q_x(kx) = ny Y + nz Z!
    # And Q_x(kx) c_in Q_x(kx) = c_in (cos(2 kx) I - i sin(2 kx) X)!
    nx_t = c_in * np.sin(2.0 * kx)
    ny_t = ny_in
    nz_t = nz_in
    nr = np.sqrt(nx_t ** 2 + ny_t ** 2 + nz_t ** 2) + 1e-18
    # +1 eigenvec of (nx X + ny Y + nz Z): [nz + nr, nx + i ny] normalized
    v0 = nz_t + nr
    v1 = nx_t + 1j * ny_t
    vn = np.sqrt(v0 * v0 + np.abs(v1) ** 2) + 1e-18
    psi0 = np.fft.ifftn(fk * (v0 / vn))
    psi1 = np.fft.ifftn(fk * (v1 / vn))
    return psi0, psi1, float(2.0 * k0)


def run_2d_equatorial(b_list, M=0.8, scale=8, mode="dithered"):
    Nx, Ny = 180, 240
    cx, cy = 65.0, 90.0  # y0 = 90 + 60 = 150, well inside [0, 240)!
    X = np.arange(Nx)[:, None] - cx
    Y = np.arange(Ny)[None, :] - cy
    R = np.sqrt(X * X + Y * Y)
    _, N_arr, psi2_arr = field_profile(R, M, r_soft=2.0)
    target_D = scale * psi2_arr / N_arr
    dither_2d = halton_3d_dither((Nx, Ny, 1))[:, :, 0]
    rng = np.random.default_rng(42)

    if mode == "shell_rounded":
        D = np.maximum(1, np.round(target_D).astype(int))
    elif mode == "dithered":
        D = np.maximum(1, np.floor(target_D + 0.5 + dither_2d).astype(int))
    elif mode == "crowd_dither":
        D = np.maximum(1, np.floor(target_D + rng.random((Nx, Ny))).astype(int))
    else:
        raise ValueError(mode)

    D_flat = D.ravel()
    N_sites = Nx * Ny
    offsets = np.zeros(N_sites + 1, dtype=int)
    offsets[1:] = np.cumsum(D_flat)
    n_tot = int(offsets[-1])
    exit_idx = offsets[1:] - 1
    entry_idx = offsets[:-1]
    is_exit = np.zeros(n_tot, dtype=bool)
    is_exit[exit_idx] = True
    int_src = np.where(~is_exit)[0]
    int_dst = int_src + 1
    site_id = np.repeat(np.arange(N_sites), D_flat)

    inv_s2 = 1.0 / math.sqrt(2.0)

    def shift_X(g, step):
        p = (g[..., 0] + g[..., 1]) * inv_s2
        m = (g[..., 0] - g[..., 1]) * inv_s2
        p = np.roll(p, +step, axis=0)
        m = np.roll(m, -step, axis=0)
        out = np.empty_like(g)
        out[..., 0] = (p + m) * inv_s2
        out[..., 1] = (p - m) * inv_s2
        return out

    def shift_Y(g, step):
        p = (g[..., 0] - 1j * g[..., 1]) * inv_s2
        m = (g[..., 0] + 1j * g[..., 1]) * inv_s2
        p = np.roll(p, +step, axis=1)
        m = np.roll(m, -step, axis=1)
        out = np.empty_like(g)
        out[..., 0] = (p + m) * inv_s2
        out[..., 1] = (1j * p - 1j * m) * inv_s2
        return out

    X_grid = np.arange(Nx)[:, None]
    Y_grid = np.arange(Ny)[None, :]
    out_rows = []

    for b in b_list:
        x0 = cx - 42.0
        y0 = cy + float(b)
        psi0, psi1, w0 = make_collimated_beam_2d(Nx, Ny, x0, y0, k0=0.65, sig_x=8.0, sig_y=8.0)
        p0_flat = psi0.ravel()
        p1_flat = psi1.ravel()
        psi_buf = np.zeros((n_tot, 2), dtype=np.complex128)
        active = np.where((np.abs(p0_flat) > 1e-10) | (np.abs(p1_flat) > 1e-10))[0]
        for s_idx in active:
            d = D_flat[s_idx]
            st = offsets[s_idx]
            ph = np.exp(-1j * (w0 / d) * np.arange(d)) / math.sqrt(d)
            psi_buf[st:st + d, 0] = p0_flat[s_idx] * ph
            psi_buf[st:st + d, 1] = p1_flat[s_idx] * ph
        psi_buf /= np.linalg.norm(psi_buf)

        n_ticks = int(46 * scale)
        t1 = int(34 * scale)
        t2 = n_ticks
        xm_l, ym_l, P2 = [], [], None
        for t in range(n_ticks + 1):
            if t in (0, t1, t2):
                w = np.sum(np.abs(psi_buf) ** 2, axis=1)
                P = np.bincount(site_id, weights=w, minlength=N_sites).reshape(Nx, Ny)
                xm_l.append(float(np.sum(X_grid * P)))
                ym_l.append(float(np.sum(Y_grid * P)))
                if t == t2:
                    P2 = P
            if t < n_ticks:
                nxt = np.empty_like(psi_buf)
                if len(int_src) > 0:
                    nxt[int_dst] = psi_buf[int_src]
                ex = psi_buf[exit_idx].reshape(Nx, Ny, 2)
                ex = shift_X(ex, 1)
                ex = shift_Y(ex, 2)
                ex = shift_X(ex, 1)
                nxt[entry_idx] = ex.reshape(N_sites, 2)
                psi_buf = nxt

        norm_err = float(abs(np.linalg.norm(psi_buf) - 1.0))
        dx_late = xm_l[2] - xm_l[1]
        dy_late = ym_l[2] - ym_l[1]
        theta_walk = math.atan2(-dy_late, dx_late)
        # Reflection / backward weight: amplitude left behind x < cx - 5 at final time
        p_back = float(np.sum(P2[np.arange(Nx) < (cx - 5), :]))

        if M > 0.0:
            xs_path = np.linspace(float(x0 - cx), float(xm_l[1] - cx), 400)
            b2_eff = b * b + 4.0
            u_p = M / (2.0 * np.sqrt(xs_path ** 2 + b2_eff))
            n_p = ((1.0 + u_p) ** 3) / (1.0 - u_p)
            dn_du = (3.0 * (1.0 + u_p) ** 2 * (1.0 - u_p) + (1.0 + u_p) ** 3) / ((1.0 - u_p) ** 2)
            du_dy = -M * b / (2.0 * (xs_path ** 2 + b2_eff) ** 1.5)
            theta_ein_fin = float(-np.trapezoid((dn_du * du_dy) / n_p, xs_path))
            # Shapiro delay relative to flat wavepacket centroid propagation
            xs_d = np.linspace(float(x0 - cx), float(xm_l[2] - cx), 400)
            u_d = M / (2.0 * np.sqrt(xs_d ** 2 + b2_eff))
            n_d = ((1.0 + u_d) ** 3) / (1.0 - u_d)
            # Note: group speed in U_2D(k0=0.65, ky=0) is 2.0 sites per exit!
            delay_ein = float(np.trapezoid(n_d - 1.0, xs_d) * (scale / 2.0))
            delay_walk = float(t2 - (xm_l[2] - xm_l[0]) * (scale / 2.0))
        else:
            theta_ein_fin = 0.0
            delay_ein = 0.0
            delay_walk = 0.0

        out_rows.append({
            "b": b, "mode": mode, "M": M, "norm_err": norm_err,
            "theta_walk": theta_walk, "theta_4M_over_b": (4.0 * M / b if M > 0 else 0.0),
            "theta_einstein_finite": theta_ein_fin,
            "ratio_to_finite_GR": (theta_walk / theta_ein_fin if theta_ein_fin > 0 else 0.0),
            "p_back": p_back, "delay_walk": delay_walk, "delay_einstein": delay_ein,
        })
    return out_rows


def run_3d_verification(b_list=(12, 18, 24), M=0.8, scale=4):
    Nx, Ny, Nz = 96, 110, 32
    cx, cy, cz = 36.0, 42.0, 16.0  # y0 = 42 + 24 = 66, well clear of 0 and 110!
    X = np.arange(Nx)[:, None, None] - cx
    Y = np.arange(Ny)[None, :, None] - cy
    Z = np.arange(Nz)[None, None, :] - cz
    R = np.sqrt(X * X + Y * Y + Z * Z)
    _, N_arr, psi2_arr = field_profile(R, M, r_soft=2.0)
    target_D = scale * psi2_arr / N_arr
    dither_3d = halton_3d_dither((Nx, Ny, Nz))

    inv_s2 = 1.0 / math.sqrt(2.0)

    def shift_3d_axis(g, axis, step):
        if axis == 0:
            p = (g[..., 0] + g[..., 1]) * inv_s2
            m = (g[..., 0] - g[..., 1]) * inv_s2
            p = np.roll(p, +step, axis=0)
            m = np.roll(m, -step, axis=0)
            out = np.empty_like(g)
            out[..., 0] = (p + m) * inv_s2
            out[..., 1] = (p - m) * inv_s2
        elif axis == 1:
            p = (g[..., 0] - 1j * g[..., 1]) * inv_s2
            m = (g[..., 0] + 1j * g[..., 1]) * inv_s2
            p = np.roll(p, +step, axis=1)
            m = np.roll(m, -step, axis=1)
            out = np.empty_like(g)
            out[..., 0] = (p + m) * inv_s2
            out[..., 1] = (1j * p - 1j * m) * inv_s2
        else:
            out = np.empty_like(g)
            out[..., 0] = np.roll(g[..., 0], +step, axis=2)
            out[..., 1] = np.roll(g[..., 1], -step, axis=2)
        return out

    rows_3d = []
    N_sites = Nx * Ny * Nz
    X_g = np.arange(Nx)[:, None, None]
    Y_g = np.arange(Ny)[None, :, None]

    for mode in ["shell_rounded", "dithered"]:
        D = np.maximum(1, np.round(target_D).astype(int) if mode == "shell_rounded" else np.floor(target_D + 0.5 + dither_3d).astype(int))
        D_flat = D.ravel()
        offsets = np.zeros(N_sites + 1, dtype=int)
        offsets[1:] = np.cumsum(D_flat)
        n_tot = int(offsets[-1])
        exit_idx = offsets[1:] - 1
        entry_idx = offsets[:-1]
        is_exit = np.zeros(n_tot, dtype=bool)
        is_exit[exit_idx] = True
        int_src = np.where(~is_exit)[0]
        int_dst = int_src + 1
        site_id = np.repeat(np.arange(N_sites), D_flat)

        for b in b_list:
            x0, y0, z0 = cx - 22.0, cy + float(b), cz
            psi0, psi1, w0 = make_collimated_beam_3d(Nx, Ny, Nz, x0, y0, z0, k0=0.65, sig_x=5.0, sig_y=5.5, sig_z=4.5)
            p0_flat = psi0.ravel()
            p1_flat = psi1.ravel()
            psi_buf = np.zeros((n_tot, 2), dtype=np.complex64)
            active = np.where((np.abs(p0_flat) > 1e-8) | (np.abs(p1_flat) > 1e-8))[0]
            for s_idx in active:
                d = D_flat[s_idx]
                st = offsets[s_idx]
                ph = np.exp(-1j * (w0 / d) * np.arange(d)) / math.sqrt(d)
                psi_buf[st:st + d, 0] = p0_flat[s_idx] * ph
                psi_buf[st:st + d, 1] = p1_flat[s_idx] * ph
            psi_buf /= np.linalg.norm(psi_buf)

            n_ticks = 24 * scale
            t1, t2 = 17 * scale, n_ticks
            xm_l, ym_l, P2 = [], [], None
            for t in range(n_ticks + 1):
                if t in (0, t1, t2):
                    w = np.sum(np.abs(psi_buf) ** 2, axis=1)
                    P = np.bincount(site_id, weights=w, minlength=N_sites).reshape(Nx, Ny, Nz)
                    xm_l.append(float(np.sum(X_g * P)))
                    ym_l.append(float(np.sum(Y_g * P)))
                    if t == t2:
                        P2 = P
                if t < n_ticks:
                    nxt = np.empty_like(psi_buf)
                    if len(int_src) > 0:
                        nxt[int_dst] = psi_buf[int_src]
                    ex = psi_buf[exit_idx].reshape(Nx, Ny, Nz, 2)
                    ex = shift_3d_axis(ex, 0, 1)
                    ex = shift_3d_axis(ex, 1, 1)
                    ex = shift_3d_axis(ex, 2, 1)
                    ex = shift_3d_axis(ex, 2, 1)
                    ex = shift_3d_axis(ex, 1, 1)
                    ex = shift_3d_axis(ex, 0, 1)
                    nxt[entry_idx] = ex.reshape(N_sites, 2)
                    psi_buf = nxt

            dy_inward = ym_l[0] - ym_l[-1]
            theta_walk = math.atan2(ym_l[1] - ym_l[2], xm_l[2] - xm_l[1])
            p_back = float(np.sum(P2[np.arange(Nx) < (cx - 5), :, :]))
            xs_path = np.linspace(-22.0, float(xm_l[1] - cx), 300)
            b2_eff = b * b + 4.0
            u_p = M / (2.0 * np.sqrt(xs_path ** 2 + b2_eff))
            n_p = ((1.0 + u_p) ** 3) / (1.0 - u_p)
            dn_du = (3.0 * (1.0 + u_p) ** 2 * (1.0 - u_p) + (1.0 + u_p) ** 3) / ((1.0 - u_p) ** 2)
            du_dy = -M * b / (2.0 * (xs_path ** 2 + b2_eff) ** 1.5)
            theta_ein = float(-np.trapezoid((dn_du * du_dy) / n_p, xs_path))
            rows_3d.append({
                "mode": mode, "b": b, "dy_inward": dy_inward,
                "theta_walk": theta_walk, "theta_einstein_finite": theta_ein,
                "ratio": theta_walk / max(1e-12, theta_ein), "p_back": p_back,
            })
    return rows_3d


def main():
    t0 = time.time()
    lines = ["=== Q3: ThreeDimensionsWithoutSteps ==="]
    b_list = [12, 18, 24, 36, 48, 60]

    lines.append("\n--- 0. Flat-space M=0 Control (2D Equatorial, b=12, 24) ---")
    ctrl = run_2d_equatorial([12, 24], M=0.0, scale=8, mode="shell_rounded")
    for r in ctrl:
        line = f"M=0 ctrl b={r['b']:2d} | th_walk={r['theta_walk']:+.2e} | p_back={r['p_back']:.2e}"
        print(line); lines.append(line)

    lines.append("\n--- 1. Full 3D Strang Walk (96x110x32, M=0.8, scale=4) ---")
    rows_3d = run_3d_verification(b_list=(12, 18, 24), M=0.8, scale=4)
    for r in rows_3d:
        line = (f"3D {r['mode']:13s} b={r['b']:2d} | dy_in={r['dy_inward']:+.4f} | "
                f"th_walk={r['theta_walk']:+.5f} vs Ein_fin={r['theta_einstein_finite']:+.5f} "
                f"(ratio={r['ratio']:.3f}) | p_back={r['p_back']:.5f}")
        print(line); lines.append(line)

    lines.append("\n--- 2. Equatorial Strang Walk b = 12..60 (M=0.8, scale=8) ---")
    rows_2d_shell = run_2d_equatorial(b_list, M=0.8, scale=8, mode="shell_rounded")
    rows_2d_dith = run_2d_equatorial(b_list, M=0.8, scale=8, mode="dithered")
    rows_2d_crowd = run_2d_equatorial([12, 24, 48], M=0.8, scale=8, mode="crowd_dither")

    for r in rows_2d_shell + rows_2d_dith + rows_2d_crowd:
        line = (f"Eq {r['mode']:13s} b={r['b']:2d} | th_walk={r['theta_walk']:+.5f} | "
                f"th_Ein_fin={r['theta_einstein_finite']:+.5f} (4M/b={r['theta_4M_over_b']:.5f}) | "
                f"ratio={r['ratio_to_finite_GR']:.3f} | p_back={r['p_back']:.5f} | delay={r['delay_walk']:.2f} (GR={r['delay_einstein']:.2f})")
        print(line); lines.append(line)

    out = {
        "m0_ctrl": ctrl, "rows_3d": rows_3d,
        "rows_2d_shell": rows_2d_shell, "rows_2d_dith": rows_2d_dith, "rows_2d_crowd": rows_2d_crowd,
        "elapsed_s": time.time() - t0,
    }
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))
    print(f"Done in {out['elapsed_s']:.2f}s")


if __name__ == "__main__":
    main()
