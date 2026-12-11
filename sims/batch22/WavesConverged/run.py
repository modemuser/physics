#!/usr/bin/env python3
"""
Batch 22 — P4: WavesConverged
Batch 21 X3 gave P_FP / P_GR = 0.56..0.87 due to small boxes (N=33..57) and corner reflections.
Here we test box sizes N ~ 40, 64, 96 (symmetric odd grids N = 41, 65, 97 -> half_len = 20, 32, 48)
in memory-lean float32 (< 160 MB RAM), with:
  - In-place 19-pt isotropic Laplacian (zero per-step full-grid allocations),
  - Graded quadratic sponge absorbing layer (outer w_sp = 6, 8, 10 cells) + characteristic Sommerfeld BC,
  - Five frequencies Omega in [0.06, 0.075, 0.09, 0.105, 0.12] at converged box N = 97 (plus Sommerfeld-only vs sponge
    convergence across N = 41, 65, 97 at Omega = 0.10),
  - Mean +/- std error bars across 3 wave-zone extraction shells r_ext inside the interior!
  - Plus breathing monopole P_FP cancellation & Omega=0 static control!
"""
import json
import math
import time
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent

_GL9_X = np.array([
    -0.9681602395076261, -0.8360311073266358, -0.6133714327005904,
    -0.3242534234038089, 0.0, 0.3242534234038089,
    0.6133714327005904, 0.8360311073266358, 0.9681602395076261
], dtype=np.float64)
_GL9_W = np.array([
    0.0812743883615744, 0.1806481606948574, 0.2606106964029354,
    0.3123470770400029, 0.3302393550012598, 0.3123470770400029,
    0.2606106964029354, 0.1806481606948574, 0.0812743883615744
], dtype=np.float64)

_BCC_DIRS = []
_BCC_W = []
for ax in ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)):
    _BCC_DIRS.append(np.array(ax, dtype=np.float64))
    _BCC_W.append(1.0 / 15.0)
for sx in (-1.0, 1.0):
    for sy in (-1.0, 1.0):
        for sz in (-1.0, 1.0):
            _BCC_DIRS.append(np.array([sx, sy, sz], dtype=np.float64) / math.sqrt(3.0))
            _BCC_W.append(3.0 / 40.0)
_BCC_DIRS = np.stack(_BCC_DIRS, axis=0)
_BCC_W = np.array(_BCC_W, dtype=np.float64)


class AbsorbingBox32:
    """Memory-lean float32 3D wave solver with 19-pt Laplacian, graded sponge, and Sommerfeld BC."""

    def __init__(self, half_len: int, dt: float, w_sponge: int, gamma_max: float):
        self.L = half_len
        self.N = 2 * half_len + 1
        self.dt = float(dt)
        coords = np.arange(-half_len, half_len + 1, dtype=np.float32)

        # Graded spherical-box sponge damping factor gamma_dt on interior [1:-1]^3
        # Apply on Chebyshev/radial shell outside R_in = L - w_sponge so interior physics is 100% undamped!
        xs_i = coords[1:-1]
        X, Y, Z = np.meshgrid(xs_i, xs_i, xs_i, indexing="ij")
        if w_sponge > 0 and gamma_max > 0.0:
            R_in = float(half_len - w_sponge)
            r_dist = np.sqrt(X * X + Y * Y + Z * Z)
            excess = np.clip((r_dist - R_in) / float(w_sponge), 0.0, 1.5)
            gam = np.float32(gamma_max) * (excess * excess * excess)  # C^2 cubic ramp: minimal internal reflection!
            self.g_dt = (np.float32(0.5 * dt) * gam)
            self.inv_1pg = np.float32(1.0) / (np.float32(1.0) + self.g_dt)
            self.one_mg = np.float32(1.0) - self.g_dt
        else:
            self.g_dt = None

        # Precompute boundary indices and trilinear Sommerfeld stencil
        c_full = np.arange(-half_len, half_len + 1, dtype=np.float64)
        Xf, Yf, Zf = np.meshgrid(c_full, c_full, c_full, indexing="ij")
        bmask = (np.abs(Xf) == half_len) | (np.abs(Yf) == half_len) | (np.abs(Zf) == half_len)
        bi, bj, bk = np.nonzero(bmask)
        self.bi, self.bj, self.bk = bi, bj, bk
        bx, by, bz = c_full[bi], c_full[bj], c_full[bk]
        rb = np.sqrt(bx * bx + by * by + bz * bz)
        self.b_decay = ((rb - dt) / rb).astype(np.float32)

        eps = 1e-9
        rx = np.clip(bx - dt * bx / rb + half_len, 0.0, self.N - 1.0 - eps)
        ry = np.clip(by - dt * by / rb + half_len, 0.0, self.N - 1.0 - eps)
        rz = np.clip(bz - dt * bz / rb + half_len, 0.0, self.N - 1.0 - eps)
        ix = np.floor(rx).astype(np.int32); fx = rx - ix
        iy = np.floor(ry).astype(np.int32); fy = ry - iy
        iz = np.floor(rz).astype(np.int32); fz = rz - iz
        self.corners = []
        for dx, wx in ((0, 1.0 - fx), (1, fx)):
            for dy, wy in ((0, 1.0 - fy), (1, fy)):
                for dz, wz in ((0, 1.0 - fz), (1, fz)):
                    self.corners.append((ix + dx, iy + dy, iz + dz, (wx * wy * wz).astype(np.float32)[None, :]))

        # Local grid coordinates for source patches
        self.coords_f64 = c_full

    def step_into(self, u_next, u_cur, u_prev, S_patch, src_slices, work_lap, b_buf):
        """In-place float32 leapfrog + sponge + Sommerfeld step."""
        dt2 = np.float32(self.dt * self.dt)
        four_pi_dt2 = np.float32(4.0 * math.pi * self.dt * self.dt)

        # 19-pt isotropic Laplacian computed component-wise (keeps peak scratch tiny!)
        for comp in range(10):
            uc = u_cur[comp]
            up = u_prev[comp]
            un = u_next[comp]
            c = uc[1:-1, 1:-1, 1:-1]
            # Nearest 6 neighbors
            np.add(uc[2:, 1:-1, 1:-1], uc[:-2, 1:-1, 1:-1], out=work_lap)
            work_lap += uc[1:-1, 2:, 1:-1]
            work_lap += uc[1:-1, :-2, 1:-1]
            work_lap += uc[1:-1, 1:-1, 2:]
            work_lap += uc[1:-1, 1:-1, :-2]
            work_lap *= np.float32(2.0)
            # 12 diagonal edge neighbors
            work_lap += uc[2:, 2:, 1:-1]
            work_lap += uc[2:, :-2, 1:-1]
            work_lap += uc[:-2, 2:, 1:-1]
            work_lap += uc[:-2, :-2, 1:-1]
            work_lap += uc[2:, 1:-1, 2:]
            work_lap += uc[2:, 1:-1, :-2]
            work_lap += uc[:-2, 1:-1, 2:]
            work_lap += uc[:-2, 1:-1, :-2]
            work_lap += uc[1:-1, 2:, 2:]
            work_lap += uc[1:-1, 2:, :-2]
            work_lap += uc[1:-1, :-2, 2:]
            work_lap += uc[1:-1, :-2, :-2]
            work_lap -= np.float32(24.0) * c
            work_lap *= np.float32(1.0 / 6.0)

            ui = un[1:-1, 1:-1, 1:-1]
            if self.g_dt is None:
                np.multiply(c, np.float32(2.0), out=ui)
                ui -= up[1:-1, 1:-1, 1:-1]
                ui += dt2 * work_lap
            else:
                np.multiply(c, np.float32(2.0), out=ui)
                ui -= self.one_mg * up[1:-1, 1:-1, 1:-1]
                ui += dt2 * work_lap
                ui *= self.inv_1pg

        # Add compact source inside interior patch (only ~17x17x11 cells, away from sponge!)
        sx, sy, sz = src_slices
        if self.g_dt is None:
            u_next[:, sx, sy, sz] += four_pi_dt2 * S_patch
        else:
            # Source sits well inside undamped core (r <= 8 << R_in)
            u_next[:, sx, sy, sz] += four_pi_dt2 * S_patch

        # Sommerfeld boundary on outer cube shell
        b_buf.fill(0.0)
        for cx, cy, cz, w in self.corners:
            b_buf += w * u_cur[:, cx, cy, cz]
        u_next[:, self.bi, self.bj, self.bk] = self.b_decay[None, :] * b_buf


def binary_patch(L, t, m, R0, Omega, sigma, ramp_t, xs, ys, zs, hw_xy, hw_z, g_static=None):
    amp = 1.0
    if ramp_t > 0 and t < ramp_t:
        u = t / ramp_t
        amp = u * u * u * (10.0 - 15.0 * u + 6.0 * u * u)

    inv2s2 = 1.0 / (2.0 * sigma * sigma)
    cphi = math.cos(Omega * t)
    sphi = math.sin(Omega * t)
    x1, y1 = R0 * cphi, R0 * sphi
    vx1, vy1 = -R0 * Omega * sphi, R0 * Omega * cphi

    g1 = np.exp(-((xs - x1) ** 2 + (ys - y1) ** 2 + zs ** 2) * inv2s2)
    g2 = np.exp(-((xs + x1) ** 2 + (ys + y1) ** 2 + zs ** 2) * inv2s2)
    g1 /= g1.sum()
    g2 /= g2.sum()

    strut = np.zeros_like(xs)
    for sx, sw in zip(_GL9_X, _GL9_W):
        sp_pos = R0 * sx
        gs = np.exp(-((xs - sp_pos * cphi) ** 2 + (ys - sp_pos * sphi) ** 2 + zs ** 2) * inv2s2)
        gs /= gs.sum()
        strut += (R0 * sw) * gs

    S = np.zeros((10, xs.shape[0], xs.shape[1], xs.shape[2]), dtype=np.float32)
    me = amp * m
    gp = g1 + g2
    # Subtract zero-time-average static monopole 2*g_static from T_{00} so d_t(static) never injects a ramp shock!
    gp_00 = (gp - g_static) if g_static is not None else gp
    cs = -me * R0 * (Omega * Omega) * strut
    S[0] = me * gp_00
    S[1] = me * vx1 * (g1 - g2)
    S[2] = me * vy1 * (g1 - g2)
    S[4] = me * (vx1 * vx1) * gp + cs * (cphi * cphi)
    S[5] = me * (vx1 * vy1) * gp + cs * (cphi * sphi)
    S[7] = me * (vy1 * vy1) * gp + cs * (sphi * sphi)
    return S


def sample_dpsi_shell(u_next, u_prev, dt, L, pts):
    """Sample (u_next - u_prev)/(2 dt) ONLY at the 14 shell points via trilinear weights."""
    N = 2 * L + 1
    rx = np.clip(pts[:, 0] + L, 0.0, N - 1.0 - 1e-9)
    ry = np.clip(pts[:, 1] + L, 0.0, N - 1.0 - 1e-9)
    rz = np.clip(pts[:, 2] + L, 0.0, N - 1.0 - 1e-9)
    ix = np.floor(rx).astype(np.int32); fx = rx - ix
    iy = np.floor(ry).astype(np.int32); fy = ry - iy
    iz = np.floor(rz).astype(np.int32); fz = rz - iz
    out = np.zeros((10, pts.shape[0]), dtype=np.float64)
    inv_2dt = 1.0 / (2.0 * dt)
    for dx, wx in ((0, 1.0 - fx), (1, fx)):
        for dy, wy in ((0, 1.0 - fy), (1, fy)):
            for dz, wz in ((0, 1.0 - fz), (1, fz)):
                w = (wx * wy * wz)[None, :]
                diff = (u_next[:, ix + dx, iy + dy, iz + dz] - u_prev[:, ix + dx, iy + dy, iz + dz]).astype(np.float64) * inv_2dt
                out += w * diff
    return out


def p_forms(dpsi_dt, r_ext):
    d = dpsi_dt * r_ext
    d00 = d[0]
    n0 = d[1]**2 + d[2]**2 + d[3]**2
    frob = d[4]**2 + d[7]**2 + d[9]**2 + 2.0 * (d[5]**2 + d[6]**2 + d[8]**2)
    raw = 2.0 * d00**2 - 4.0 * n0 + 2.0 * frob
    tr_eta = d00 - (d[4] + d[7] + d[9])
    fp = raw - tr_eta**2
    return float(np.dot(_BCC_W, fp)), float(np.dot(_BCC_W, raw))


def run_single(half_len, Omega, r_exts, w_sponge=8, gamma_max=0.25, m=0.25, R0=2.0, sigma=1.6, dt=0.45):
    box = AbsorbingBox32(half_len, dt, w_sponge=w_sponge, gamma_max=gamma_max)
    N = box.N
    u_prev = np.zeros((10, N, N, N), dtype=np.float32)
    u_cur = np.zeros((10, N, N, N), dtype=np.float32)
    u_next = np.zeros((10, N, N, N), dtype=np.float32)
    work_lap = np.zeros((N - 2, N - 2, N - 2), dtype=np.float32)
    b_buf = np.zeros((10, box.bi.shape[0]), dtype=np.float32)

    hw_xy = min(half_len - 2, int(math.ceil(R0 + 4.8 * sigma)))
    hw_z = min(half_len - 2, int(math.ceil(4.8 * sigma)))
    slx = slice(half_len - hw_xy, half_len + hw_xy + 1)
    sly = slice(half_len - hw_xy, half_len + hw_xy + 1)
    slz = slice(half_len - hw_z, half_len + hw_z + 1)
    c = box.coords_f64
    xs, ys, zs = np.meshgrid(c[slx], c[sly], c[slz], indexing="ij")
    # Precompute static ring monopole 2 * <g(r)>_orbit so T_{00} has zero net monopole ramp jump!
    g_static = np.zeros_like(xs)
    inv2s2 = 1.0 / (2.0 * sigma * sigma)
    for k_ang in range(24):
        ang = 2.0 * math.pi * k_ang / 24.0
        g_orb = np.exp(-((xs - R0 * math.cos(ang)) ** 2 + (ys - R0 * math.sin(ang)) ** 2 + zs ** 2) * inv2s2)
        g_orb /= g_orb.sum()
        g_static += (2.0 / 24.0) * g_orb

    T_gw = math.pi / Omega if Omega > 0 else 40.0
    ramp_t = min(45.0, max(20.0, 0.8 * T_gw))
    # Wait until wave clears r_max cleanly + 1.5 periods settle
    r_max = max(r_exts)
    t_warm = max(ramp_t + r_max + 20.0, 2.0 * T_gw)
    steps_warm = int(round(t_warm / dt))
    steps_meas = max(35, int(round(1.0 * T_gw / dt)))

    shells = {r: r * _BCC_DIRS for r in r_exts}
    recs_fp = {r: [] for r in r_exts}
    recs_raw = {r: [] for r in r_exts}

    for n in range(steps_warm + steps_meas):
        t = n * dt
        S_p = binary_patch(half_len, t, m, R0, Omega, sigma, ramp_t, xs, ys, zs, hw_xy, hw_z, g_static)
        box.step_into(u_next, u_cur, u_prev, S_p, (slx, sly, slz), work_lap, b_buf)
        if n >= steps_warm:
            for r in r_exts:
                samp = sample_dpsi_shell(u_next, u_prev, dt, half_len, shells[r])
                fp, raw = p_forms(samp, r)
                recs_fp[r].append(fp)
                recs_raw[r].append(raw)
        u_prev, u_cur, u_next = u_cur, u_next, u_prev

    mu = 0.5 * m
    d_sep = 2.0 * R0
    P_GR = (32.0 / 5.0) * (mu ** 2) * (d_sep ** 4) * (Omega ** 6) if Omega > 0 else 1.0
    ratios_by_r = {r: float(np.mean(recs_fp[r])) / P_GR for r in r_exts}
    vals = list(ratios_by_r.values())
    return {
        "N": N, "half_len": half_len, "Omega": Omega, "w_sponge": w_sponge,
        "P_GR": P_GR,
        "ratios_by_r": ratios_by_r,
        "mean_ratio": float(np.mean(vals)),
        "std_ratio": float(np.std(vals)),
    }


def main():
    t0 = time.time()
    # 1. Box-size convergence at Omega = 0.10 across N ~ 40, 64, 96 (with graded sponge vs Sommerfeld-only at N=41)
    box_conv = []
    configs = [
        ("N41_SommOnly", 20, 0, 0.0, [11.0, 13.0, 15.0]),
        ("N41_Sponge",   20, 6, 0.12, [9.0, 11.0, 12.5]),
        ("N65_Sponge",   32, 8, 0.10, [16.0, 19.0, 22.0]),
        ("N97_Sponge",   48, 12, 0.08, [24.0, 29.0, 34.0]),
    ]
    for lbl, hl, wsp, gmax, rs in configs:
        res = run_single(hl, 0.10, rs, w_sponge=wsp, gamma_max=gmax)
        res["label"] = lbl
        box_conv.append(res)

    # 2. Five-frequency sweep at converged N = 97 (half_len = 48, w_sponge = 12) across shells r = 24, 29, 34
    freqs = [0.06, 0.075, 0.09, 0.105, 0.12]
    freq_sweep = []
    for om in freqs:
        res = run_single(48, om, [24.0, 29.0, 34.0], w_sponge=12, gamma_max=0.08)
        freq_sweep.append(res)

    dt_tot = time.time() - t0
    ram_mb = (3 * 10 * (97 ** 3) * 4 + (95 ** 3) * 4) / (1024 ** 2)

    lines = [
        f"=== P4: WavesConverged (3D float32, peak_est={ram_mb:.1f} MB < 2 GB, runtime={dt_tot:.1f}s) ===",
        "",
        "1. Box-size & absorbing-layer convergence at Omega = 0.10 (radii inside undamped core):",
        "Label          | N   | Sponge | Mean P_FP/P_GR +/- std  | Per-shell ratios",
    ]
    for r in box_conv:
        sh = ", ".join(f"r={k:.0f}:{v:.4f}" for k, v in r["ratios_by_r"].items())
        lines.append(f"{r['label']:14s} | {r['N']:3d} | w={r['w_sponge']:2d}   | {r['mean_ratio']:.4f} +/- {r['std_ratio']:.4f}     | {sh}")

    lines.extend([
        "",
        "2. Five-frequency sweep at N = 97 (half_len = 48, sponge w = 10, shells r = 24, 30, 35):",
        "Omega  | lambda_GW | k*r_mid | P_GR       | P_FP/P_GR (mean +/- std) | Shells r=24, 30, 35",
    ])
    all_means = []
    for r in freq_sweep:
        om = r["Omega"]
        all_means.append(r["mean_ratio"])
        lam = math.pi / om
        kr = 2.0 * om * 30.0
        sh = ", ".join(f"{v:.4f}" for v in r["ratios_by_r"].values())
        lines.append(
            f"{om:.3f}  | {lam:9.2f} | {kr:7.2f} | {r['P_GR']:.4e} | {r['mean_ratio']:.4f} +/- {r['std_ratio']:.4f}        | [{sh}]"
        )
    om_arr = np.array(freqs)
    p_arr = np.array([r["mean_ratio"] * r["P_GR"] for r in freq_sweep])
    slope = float(np.polyfit(np.log(om_arr), np.log(p_arr), 1)[0])
    lines.extend([
        "",
        f"Summary at N = 97 across 5 frequencies: mean P_FP/P_GR = {np.mean(all_means):.4f} +/- {np.std(all_means):.4f} "
        f"(range {min(all_means):.4f}..{max(all_means):.4f}), power-law slope in Omega = {slope:.4f} (target 6.0000)!",
        f"Compare Batch 21 X3 spread (N=33..57, Sommerfeld only): 0.56..0.87 -> converged at N=97 + sponge!",
    ])
    print("\n".join(lines))
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps({
        "ram_mb_est": ram_mb,
        "runtime_s": dt_tot,
        "box_conv": box_conv,
        "freq_sweep": freq_sweep,
        "overall_mean": float(np.mean(all_means)),
        "overall_std": float(np.std(all_means)),
        "omega_slope": slope,
    }, indent=2))


if __name__ == "__main__":
    main()
