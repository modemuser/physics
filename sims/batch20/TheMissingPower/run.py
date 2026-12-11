import sys
sys.dont_write_bytecode = True

import json
import math
import time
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


def bcc_laplacian_batch(F: np.ndarray, lap: np.ndarray, buf0: np.ndarray, buf1: np.ndarray, L: int):
    F0 = F[:, 0]
    F1 = F[:, 1]
    buf0.fill(0.0)
    buf1.fill(0.0)
    for bx in (0, 1):
        sx_m = slice(1 - bx, L - 1 - bx)
        sx_p = slice(1 + bx, L - 1 + bx)
        for by in (0, 1):
            sy_m = slice(1 - by, L - 1 - by)
            sy_p = slice(1 + by, L - 1 + by)
            for bz in (0, 1):
                sz_m = slice(1 - bz, L - 1 - bz)
                sz_p = slice(1 + bz, L - 1 + bz)
                buf0 += F1[:, sx_m, sy_m, sz_m]
                buf1 += F0[:, sx_p, sy_p, sz_p]
    lap[:, 0, 1:-1, 1:-1, 1:-1] = buf0 - 8.0 * F0[:, 1:-1, 1:-1, 1:-1]
    lap[:, 1, 1:-1, 1:-1, 1:-1] = buf1 - 8.0 * F1[:, 1:-1, 1:-1, 1:-1]


def fibonacci_sphere(n_pts: int):
    i = np.arange(n_pts, dtype=np.float64) + 0.5
    phi = 2.0 * math.pi * i / ((1.0 + math.sqrt(5.0)) / 2.0)
    z = 1.0 - 2.0 * i / n_pts
    r_xy = np.sqrt(np.maximum(0.0, 1.0 - z * z))
    return np.stack([r_xy * np.cos(phi), r_xy * np.sin(phi), z], axis=1)


def trilinear_batch_sub0(F0_batch: np.ndarray, pts: np.ndarray, L: int) -> np.ndarray:
    half = L // 2
    gx = pts[:, 0] + half
    gy = pts[:, 1] + half
    gz = pts[:, 2] + half
    i0 = np.floor(gx).astype(np.int64) % L
    j0 = np.floor(gy).astype(np.int64) % L
    k0 = np.floor(gz).astype(np.int64) % L
    fx = gx - np.floor(gx)
    fy = gy - np.floor(gy)
    fz = gz - np.floor(gz)
    i1 = (i0 + 1) % L
    j1 = (j0 + 1) % L
    k1 = (k0 + 1) % L
    val = np.zeros((F0_batch.shape[0], len(pts)), dtype=np.float64)
    for a, wx in ((i0, 1.0 - fx), (i1, fx)):
        for b, wy in ((j0, 1.0 - fy), (j1, fy)):
            for c, wz in ((k0, 1.0 - fz), (k1, fz)):
                val += (wx * wy * wz)[None, :] * F0_batch[:, a, b, c]
    return val


def grad_radial_batch_sub0(F0_batch: np.ndarray, dirs: np.ndarray, r_det: float, L: int, eps: float = 0.25) -> np.ndarray:
    p_plus = (r_det + eps) * dirs
    p_minus = (r_det - eps) * dirs
    return (trilinear_batch_sub0(F0_batch, p_plus, L) - trilinear_batch_sub0(F0_batch, p_minus, L)) / (2.0 * eps)


def tt_project_planar(M_xx: np.ndarray, M_xy: np.ndarray, M_yy: np.ndarray, dirs: np.ndarray):
    nx, ny, nz = dirs[:, 0], dirs[:, 1], dirs[:, 2]
    PM_tr = M_xx * (1.0 - nx * nx) + M_yy * (1.0 - ny * ny) - 2.0 * M_xy * nx * ny
    Mn_x = M_xx * nx + M_xy * ny
    Mn_y = M_xy * nx + M_yy * ny
    nMn = M_xx * nx * nx + 2.0 * M_xy * nx * ny + M_yy * ny * ny

    PM_xx = M_xx - 2.0 * nx * Mn_x + nx * nx * nMn
    PM_yy = M_yy - 2.0 * ny * Mn_y + ny * ny * nMn
    PM_zz = nz * nz * nMn
    PM_xy = M_xy - nx * Mn_y - ny * Mn_x + nx * ny * nMn
    PM_xz = -nz * Mn_x + nx * nz * nMn
    PM_yz = -nz * Mn_y + ny * nz * nMn

    Pxx = 1.0 - nx * nx
    Pyy = 1.0 - ny * ny
    Pzz = 1.0 - nz * nz
    Pxy = -nx * ny
    Pxz = -nx * nz
    Pyz = -ny * nz

    return (
        PM_xx - 0.5 * Pxx * PM_tr,
        PM_yy - 0.5 * Pyy * PM_tr,
        PM_zz - 0.5 * Pzz * PM_tr,
        PM_xy - 0.5 * Pxy * PM_tr,
        PM_xz - 0.5 * Pxz * PM_tr,
        PM_yz - 0.5 * Pyz * PM_tr,
    )


def build_sommerfeld_stencil(X, Y, Z, R, r_bc_min: float, cube_lim: float, dt: float, L: int):
    """Precompute 8-point trilinear characteristic advection Phi(t+dt, p) = ((r-dt)/r) Phi(t, p*(1-dt/r))."""
    mask = (R >= r_bc_min) & (np.abs(X) <= cube_lim) & (np.abs(Y) <= cube_lim) & (np.abs(Z) <= cube_lim)
    sub_idx, ix, iy, iz = np.where(mask)
    rx, ry, rz = X[mask], Y[mask], Z[mask]
    rr = R[mask]
    scale = (rr - dt) / rr
    half = L // 2
    gx = rx * scale + half
    gy = ry * scale + half
    gz = rz * scale + half
    i0 = np.floor(gx).astype(np.int64)
    j0 = np.floor(gy).astype(np.int64)
    k0 = np.floor(gz).astype(np.int64)
    fx = gx - i0
    fy = gy - j0
    fz = gz - k0
    return {
        "sub": sub_idx, "ix": ix, "iy": iy, "iz": iz,
        "scale": scale,
        "i0": i0, "j0": j0, "k0": k0,
        "fx": fx, "fy": fy, "fz": fz,
        "dead_mask": ~mask & (R >= r_bc_min),
    }


def apply_sommerfeld(F_next: np.ndarray, F_curr: np.ndarray, st: dict):
    F0 = F_curr[:, 0]
    i0, j0, k0 = st["i0"], st["j0"], st["k0"]
    fx, fy, fz = st["fx"], st["fy"], st["fz"]
    val = np.zeros((F_next.shape[0], len(i0)), dtype=np.float64)
    for a, wx in ((i0, 1.0 - fx), (i0 + 1, fx)):
        for b, wy in ((j0, 1.0 - fy), (j0 + 1, fy)):
            for c, wz in ((k0, 1.0 - fz), (k0 + 1, fz)):
                val += (wx * wy * wz)[None, :] * F0[:, a, b, c]
    val *= st["scale"][None, :]
    F_next[:, st["sub"], st["ix"], st["iy"], st["iz"]] = val


def run_binary_series(
    label: str,
    L: int,
    r_det_list,
    bc_mode: str,
    r_sp: float,
    sp_amp: float,
    sp_power: int,
    sigma: float,
    dt: float,
    n_orb: float,
    omegas=(0.10, 0.13, 0.16, 0.20, 0.24),
    norm_discrete: bool = True,
    n_rod: int = 17,
    run_scalar: bool = True,
):
    X, Y, Z, R = build_bcc(L)
    r_max = 0.5 * L - 1.5
    if bc_mode == "sponge":
        s = np.clip((R - r_sp) / max(1e-9, r_max - r_sp), 0.0, 1.0)
        damp = sp_amp * (s ** sp_power)
        outer_mask = R >= r_max
        som_st = None
    elif bc_mode == "sommerfeld":
        # Zero damping in interior, Characteristic Sommerfeld on outer cubic boundary + sphere
        damp = np.zeros_like(R)
        r_bc_min = 0.5 * L - 3.2
        cube_lim = 0.5 * L - 2.0
        som_st = build_sommerfeld_stencil(X, Y, Z, R, r_bc_min, cube_lim, dt, L)
        outer_mask = som_st["dead_mask"]
    else:
        raise ValueError(bc_mode)

    dirs = fibonacci_sphere(160)
    M1, M2, r0 = 0.5, 0.5, 1.0
    sep = 2.0 * r0
    mu = M1 * M2 / (M1 + M2)

    half = L // 2
    core_r = 8
    sl = slice(half - core_r, half + core_r + 1)
    Xc, Yc, Zc = X[:, sl, sl, sl], Y[:, sl, sl, sl], Z[:, sl, sl, sl]

    g0c = np.exp(-0.5 * (Xc * Xc + Yc * Yc + Zc * Zc) / (sigma * sigma))
    if norm_discrete:
        g0c *= 2.0 / np.sum(g0c)

    def gauss_core(x0, y0, z0):
        g = np.exp(-0.5 * ((Xc - x0) ** 2 + (Yc - y0) ** 2 + (Zc - z0) ** 2) / (sigma * sigma))
        if norm_discrete:
            g *= 2.0 / np.sum(g)
        return g

    s_nodes = np.linspace(-r0, r0, n_rod)
    ds = (2.0 * r0) / (n_rod - 1)
    rod_weights = np.full(n_rod, ds)
    rod_weights[0] *= 0.5
    rod_weights[-1] *= 0.5

    K = 4 if run_scalar else 3
    F_curr = np.zeros((K, 2, L, L, L), dtype=np.float64)
    F_prev = np.zeros((K, 2, L, L, L), dtype=np.float64)
    F_next = np.zeros((K, 2, L, L, L), dtype=np.float64)
    lap = np.zeros((K, 2, L, L, L), dtype=np.float64)
    buf0 = np.zeros((K, L - 2, L - 2, L - 2), dtype=np.float64)
    buf1 = np.zeros((K, L - 2, L - 2, L - 2), dtype=np.float64)

    inv1p = 1.0 / (1.0 + damp)
    c_prev = (1.0 - damp) * inv1p
    c_curr = 2.0 * inv1p
    dt2_inv1p = (dt * dt) * inv1p
    dt2_src_fac = (dt * dt) * inv1p[:, sl, sl, sl] * (4.0 * math.pi)

    rows = []
    for om in omegas:
        t0_wall = time.time()
        T_orb = 2.0 * math.pi / om
        n_steps = int(round(n_orb * T_orb / dt))
        n_meas = int(round(T_orb / dt))
        ramp_steps = max(40, int(round(0.75 * T_orb / dt)))

        F_curr.fill(0.0); F_prev.fill(0.0); F_next.fill(0.0); lap.fill(0.0)
        p_r2_by_r = {r_d: [] for r_d in r_det_list}
        p_sc_by_r = {r_d: [] for r_d in r_det_list}
        om2 = om * om
        F_c = M1 * om2 * r0

        for step in range(n_steps):
            t = step * dt
            ramp = min(1.0, (step + 1) / ramp_steps)
            ang = om * t
            ca, sa = math.cos(ang), math.sin(ang)
            vx, vy = -om * sa * r0, om * ca * r0

            g_p = gauss_core(r0 * ca, r0 * sa, 0.0)
            g_m = gauss_core(-r0 * ca, -r0 * sa, 0.0)
            g_kin = M1 * g_p + M2 * g_m
            g_rod_line = np.zeros_like(Xc)
            for s_val, w_val in zip(s_nodes, rod_weights):
                g_rod_line += w_val * gauss_core(s_val * ca, s_val * sa, 0.0)

            bcc_laplacian_batch(F_curr, lap, buf0, buf1, L)
            np.multiply(c_curr, F_curr, out=F_next)
            F_next -= c_prev * F_prev
            F_next += dt2_inv1p * lap

            T_scale = ramp * dt2_src_fac
            F_next[0, :, sl, sl, sl] += T_scale * (g_kin * (vx * vx) - F_c * g_rod_line * (ca * ca))
            F_next[1, :, sl, sl, sl] += T_scale * (g_kin * (vx * vy) - F_c * g_rod_line * (ca * sa))
            F_next[2, :, sl, sl, sl] += T_scale * (g_kin * (vy * vy) - F_c * g_rod_line * (sa * sa))
            if run_scalar:
                F_next[3, :, sl, sl, sl] += T_scale * (g_kin - (M1 + M2) * g0c)

            if som_st is not None:
                apply_sommerfeld(F_next, F_curr, som_st)
            F_next[:, outer_mask] = 0.0

            if step >= n_steps - n_meas:
                F_dt = (F_next[:, 0] - F_prev[:, 0]) / (2.0 * dt)
                for r_d in r_det_list:
                    det_pts = r_d * dirs
                    dt_vals = trilinear_batch_sub0(F_dt, det_pts, L)
                    dr_vals = grad_radial_batch_sub0(F_curr[:, 0], dirs, r_d, L)
                    t_comps = tt_project_planar(dt_vals[0], dt_vals[1], dt_vals[2], dirs)
                    r_comps = tt_project_planar(dr_vals[0], dr_vals[1], dr_vals[2], dirs)
                    dot_tr = (
                        t_comps[0] * r_comps[0] + t_comps[1] * r_comps[1] + t_comps[2] * r_comps[2]
                        + 2.0 * (t_comps[3] * r_comps[3] + t_comps[4] * r_comps[4] + t_comps[5] * r_comps[5])
                    )
                    p_r2_by_r[r_d].append(2.0 * (r_d ** 2) * float(np.mean(-dot_tr)))
                    if run_scalar:
                        p_sc_by_r[r_d].append((r_d ** 2) * float(np.mean(-dt_vals[3] * dr_vals[3])))

            F_prev, F_curr, F_next = F_curr, F_next, F_prev

        P_gr = (32.0 / 5.0) * (mu ** 2) * (sep ** 4) * (om ** 6)
        by_r = {}
        for r_d in r_det_list:
            pr2 = float(np.mean(p_r2_by_r[r_d]))
            psc = float(np.mean(p_sc_by_r[r_d])) if run_scalar else None
            by_r[str(r_d)] = {
                "r_det": r_d,
                "kGW_r": 2.0 * om * r_d,
                "P_r2": pr2,
                "ratio_r2_GR": pr2 / P_gr,
                "P_sc": psc,
                "ratio_sc_GR": (psc / P_gr) if psc is not None else None,
            }
        rows.append({
            "omega": om,
            "P_GR": P_gr,
            "by_r": by_r,
            "wall_s": round(time.time() - t0_wall, 2),
        })
        summary_str = " ".join(f"r={r_d}:{by_r[str(r_d)]['ratio_r2_GR']:.4f}" for r_d in r_det_list)
        print(f"  [{label}] om={om:.2f} {summary_str} ({rows[-1]['wall_s']:.2f}s)", flush=True)

    # Aggregate slope & mean per r_det
    om_arr = np.array([r["omega"] for r in rows])
    stats_by_r = {}
    for r_d in r_det_list:
        rs = [r["by_r"][str(r_d)] for r in rows]
        ratios = [x["ratio_r2_GR"] for x in rs]
        slope_r2 = float(np.polyfit(np.log(om_arr), np.log([x["P_r2"] for x in rs]), 1)[0])
        st_d = {
            "mean_r2_GR": float(np.mean(ratios)),
            "std_r2_GR": float(np.std(ratios)),
            "min_r2_GR": float(np.min(ratios)),
            "max_r2_GR": float(np.max(ratios)),
            "slope_r2": slope_r2,
        }
        if run_scalar:
            sc_ratios = [x["ratio_sc_GR"] for x in rs]
            st_d["mean_sc_GR"] = float(np.mean(sc_ratios))
            st_d["std_sc_GR"] = float(np.std(sc_ratios))
            st_d["slope_sc"] = float(np.polyfit(np.log(om_arr), np.log([x["P_sc"] for x in rs]), 1)[0])
        stats_by_r[str(r_d)] = st_d

    return {
        "label": label,
        "params": {
            "L": L, "r_det_list": list(r_det_list), "bc_mode": bc_mode,
            "r_sp": r_sp, "sp_amp": sp_amp, "sp_power": sp_power,
            "sigma": sigma, "dt": dt, "n_orb": n_orb,
        },
        "rows": rows,
        "stats_by_r": stats_by_r,
    }


def main():
    t_start = time.time()
    configs = [
        # 1) Batch 19 abrupt cubic sponge baseline (L=40, multi-r_det shows radial standing wave!)
        dict(label="A_N19_sponge_L40", L=40, r_det_list=(7.0, 8.5, 10.5), bc_mode="sponge", r_sp=12.0, sp_amp=0.35, sp_power=3, sigma=0.55, dt=0.25, n_orb=4.5, omegas=(0.10, 0.13, 0.16, 0.20, 0.24), run_scalar=True),
        # 2) Same L=40 box, characteristic Sommerfeld outgoing BC!
        dict(label="B_Sommerfeld_L40", L=40, r_det_list=(7.0, 8.5, 10.5, 13.0), bc_mode="sommerfeld", r_sp=0.0, sp_amp=0.0, sp_power=2, sigma=0.55, dt=0.25, n_orb=5.5, omegas=(0.10, 0.13, 0.16, 0.20, 0.24), run_scalar=True),
        # 3) Refined L=48, sigma=0.75, dt=0.20, Sommerfeld BC!
        dict(label="C_Sommerfeld_L48_sig0.75", L=48, r_det_list=(8.5, 11.0, 14.0, 17.0), bc_mode="sommerfeld", r_sp=0.0, sp_amp=0.0, sp_power=2, sigma=0.75, dt=0.20, n_orb=5.5, omegas=(0.10, 0.13, 0.16, 0.20, 0.24), run_scalar=True),
    ]

    results = []
    lines = [
        "J1 TheMissingPower (Standing-wave sponge reflection vs Sommerfeld outgoing BC)",
        "=" * 80,
    ]
    for cfg in configs:
        res = run_binary_series(**cfg)
        results.append(res)
        p = res["params"]
        lines.append(f"\n[{res['label']}] L={p['L']}, bc={p['bc_mode']}, sigma={p['sigma']}, dt={p['dt']}, n_orb={p['n_orb']}")
        hdr = "  omega   " + "  ".join(f"r={rd:4.1f}(r2/GR)" for rd in p["r_det_list"])
        lines.append(hdr)
        for r in res["rows"]:
            vals = "    ".join(f"{r['by_r'][str(rd)]['ratio_r2_GR']:7.4f}" for rd in p["r_det_list"])
            lines.append(f"  {r['omega']:5.2f}     {vals}")
        for rd in p["r_det_list"]:
            st = res["stats_by_r"][str(rd)]
            sc_s = f" | sc/GR={st['mean_sc_GR']:.4f}+-{st['std_sc_GR']:.4f} slope={st['slope_sc']:.3f}" if "mean_sc_GR" in st else ""
            lines.append(
                f"  r={rd:4.1f}: P_r2/GR = {st['mean_r2_GR']:.4f} +- {st['std_r2_GR']:.4f} "
                f"[{st['min_r2_GR']:.4f}..{st['max_r2_GR']:.4f}], slope={st['slope_r2']:.3f}{sc_s}"
            )

    lines.append(f"\nTotal runtime: {time.time() - t_start:.1f} s")
    out_txt = "\n".join(lines) + "\n"
    (OUT_DIR / "out.txt").write_text(out_txt)
    (OUT_DIR / "results.json").write_text(json.dumps(results, indent=2))
    print("\n" + out_txt)


if __name__ == "__main__":
    main()
