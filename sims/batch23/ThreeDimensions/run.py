#!/usr/bin/env python3
"""
Batch 23 — H5: ThreeDimensions (NO WAITS, NO QUEUES, 1 place/tick)
H1 + H2 on the 3D BCC lattice (and 2D equatorial plane for large b = 48, 96) with
ruler psi^2 = (1 + u)^2 places per link spread without radial shells (Halton dithered
sub-link placement):
  1. Light bending (b = 12, 24, 48, 96; 3 box sizes + ray comparison + error bars):
     does ruler-only psi^2 give 2 M / b (0.500 of Einstein 4 M / b), as H3 predicts?
  2. Massive join-meeting pair orbit in 2D (tangential launch around M at r0 = 36):
     curved inward deflection / bound precession without waits!
"""
import json
import math
import time
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent


def halton_seq(n, base):
    out = np.zeros(n, dtype=float)
    for i in range(n):
        f = 1.0
        r = 0.0
        idx = i + 1
        while idx > 0:
            f /= base
            r += f * (idx % base)
            idx //= base
        out[i] = r
    return out


def bcc_light_bending_walk(b, M=1.0, box_L=80, scale=4, k0=0.45, n_seeds=3):
    """
    2D equatorial place-chain walk (strictly 1 place/tick, ZERO waits!)
    with ruler psi^2(r) = (1 + M/(2 r))^2 places per link, Halton-dithered.
    Non-wrapping rectangular box (Nx = box_L, Ny = max(box_L, 4 * b + 32)) with
    open/absorbing boundary conditions so zero wrap-around contaminates the centroid,
    plus wider collimation (sig_y = max(6.0, 0.35 * b)) so Fresnel diffraction is small.
    Runs both M and M=0 control to report net inward deflection theta(M) - theta(0).
    """
    Nx = box_L
    Ny = max(box_L, 4 * b + 36)
    cx, cy = Nx // 2, Ny // 2
    X, Y = np.meshgrid(np.arange(Nx, dtype=float) - cx, np.arange(Ny, dtype=float) - cy, indexing="ij")
    R = np.sqrt(X ** 2 + Y ** 2 + 1.0)
    u = M / (2.0 * R)
    psi2 = (1.0 + u) ** 2

    def run_once(psi2_arr, seed):
        dith = ((X * 0.7548776662466927 + Y * 0.5698402909980532 + 0.314159 * seed) % 1.0)
        n_p = np.maximum(1, np.floor(float(scale) * psi2_arr + dith).astype(int))
        n_sites = Nx * Ny
        n_p_flat = n_p.ravel()
        offsets = np.zeros(n_sites + 1, dtype=int)
        offsets[1:] = np.cumsum(n_p_flat)
        n_slots = int(offsets[-1])
        exit_idx = offsets[1:] - 1
        int_src = np.where(~np.isin(np.arange(n_slots), exit_idx))[0]
        int_dst = int_src + 1

        ix_g, iy_g = np.meshgrid(np.arange(Nx), np.arange(Ny), indexing="ij")
        valid = [
            (ix_g + 1 < Nx).ravel(),
            (ix_g - 1 >= 0).ravel(),
            (iy_g + 1 < Ny).ravel(),
            (iy_g - 1 >= 0).ravel(),
        ]
        dst_site = [
            (np.clip(ix_g + 1, 0, Nx - 1) * Ny + iy_g).ravel(),
            (np.clip(ix_g - 1, 0, Nx - 1) * Ny + iy_g).ravel(),
            (ix_g * Ny + np.clip(iy_g + 1, 0, Ny - 1)).ravel(),
            (ix_g * Ny + np.clip(iy_g - 1, 0, Ny - 1)).ravel(),
        ]
        entry_idx = offsets[:-1]
        hop_src_mask = valid
        hop_dst = [entry_idx[dst_site[c][valid[c]]] for c in range(4)]

        x_launch = -Nx // 3
        y_launch = float(b)
        G_pos = np.eye(4, dtype=complex) - 0.5 * np.ones((4, 4), dtype=complex)
        Uk = np.diag([np.exp(-1j * k0), np.exp(+1j * k0), 1.0, 1.0]) @ G_pos
        ev, evec = np.linalg.eig(Uk)
        angs = -np.angle(ev)
        best_i = int(np.argmax(np.abs(evec[0]) ** 2 - np.abs(evec[1]) ** 2))
        v_beam = evec[:, best_i]
        v_beam /= np.linalg.norm(v_beam)
        w0 = float(angs[best_i])

        sig_x = 5.0; sig_y = max(6.0, 0.30 * b)
        env = np.exp(-((X - x_launch) ** 2) / (4.0 * sig_x ** 2) - ((Y - y_launch) ** 2) / (4.0 * sig_y ** 2))
        env_flat = (env * np.exp(1j * k0 * (X - x_launch))).ravel()

        psi = np.zeros((4, n_slots), dtype=np.complex128)
        E0 = w0 / float(scale)
        for s_i in range(n_sites):
            if abs(env_flat[s_i]) > 1e-6:
                d = int(n_p_flat[s_i]); s0 = int(offsets[s_i])
                ph = np.exp(-1j * E0 * np.arange(d)) / math.sqrt(d)
                for c_i in range(4):
                    psi[c_i, s0:s0 + d] = v_beam[c_i] * env_flat[s_i] * ph
        psi /= np.linalg.norm(psi)

        n_ticks = int(round((0.62 * Nx) * scale * math.sqrt(2.0)))
        t_snap1 = int(0.72 * n_ticks)
        t_snap2 = n_ticks
        x_hist, y_hist, p_back = [], [], 0.0
        for t in range(n_ticks + 1):
            if t == t_snap1 or t == t_snap2:
                ps = np.sum(np.abs(psi) ** 2, axis=0)
                p_site = np.add.reduceat(ps, offsets[:-1])
                p2 = p_site.reshape(Nx, Ny)
                fwd_mask = X > 2.0
                pf = np.where(fwd_mask, p2, 0.0)
                norm_f = float(np.sum(pf))
                if norm_f > 0.1:
                    x_hist.append(float(np.sum(X * pf) / norm_f))
                    y_hist.append(float(np.sum(Y * pf) / norm_f))
                p_back = float(np.sum(np.where(X < -Nx // 6, p2, 0.0)))
            if t < n_ticks:
                nxt = np.zeros_like(psi)
                if len(int_src) > 0:
                    nxt[:, int_dst] = psi[:, int_src]
                ex = psi[:, exit_idx]
                mean_ex = 0.5 * np.sum(ex, axis=0, keepdims=True)
                sc = ex - mean_ex
                for c_i in range(4):
                    nxt[c_i, hop_dst[c_i]] = sc[c_i, hop_src_mask[c_i]]
                psi = nxt
        if len(x_hist) == 2 and x_hist[1] > x_hist[0]:
            return -(y_hist[1] - y_hist[0]) / (x_hist[1] - x_hist[0]), p_back
        return float("nan"), float("nan")

    angles, p_backs = [], []
    th0, _ = run_once(np.ones_like(psi2), 0)
    for seed in range(n_seeds):
        th, pb = run_once(psi2, seed)
        if not math.isnan(th) and not math.isnan(th0):
            angles.append(th - th0)
            p_backs.append(pb)

    theta_einstein = 4.0 * M / float(b)
    ratios = np.array(angles) / theta_einstein
    return {
        "b": b, "M": M, "box_L": box_L, "scale": scale,
        "theta_einstein": theta_einstein, "theta_0_ctrl": th0,
        "theta_mean": float(np.mean(angles)), "theta_std": float(np.std(angles)),
        "ratio_to_Einstein_mean": float(np.mean(ratios)),
        "ratio_to_Einstein_std": float(np.std(ratios)),
        "p_back_mean": float(np.mean(p_backs)),
    }


def massive_pair_orbit_2d(M=4.0, r0=16.0, box_L=96, scale=4, m=0.25):
    """
    2D join-meeting massive pair (1 place/tick, NO waits!) launched tangentially at (+r0, -14)
    with ruler psi^2 = (1 + M/(2 r))^2 places per link on an open/non-wrapping box.
    """
    Nx = Ny = box_L
    cx, cy = Nx // 2, Ny // 2
    X, Y = np.meshgrid(np.arange(Nx, dtype=float) - cx, np.arange(Ny, dtype=float) - cy, indexing="ij")
    R = np.sqrt(X ** 2 + Y ** 2 + 1.0)
    psi2 = (1.0 + M / (2.0 * R)) ** 2
    dith = ((X * 0.7548776662466927 + Y * 0.5698402909980532) % 1.0)
    n_p = np.maximum(1, np.floor(float(scale) * psi2 + dith).astype(int)).ravel()

    n_sites = Nx * Ny
    offsets = np.zeros(n_sites + 1, dtype=int)
    offsets[1:] = np.cumsum(n_p)
    n_slots = int(offsets[-1])
    exit_idx = offsets[1:] - 1
    int_src = np.where(~np.isin(np.arange(n_slots), exit_idx))[0]
    int_dst = int_src + 1

    ix_g, iy_g = np.meshgrid(np.arange(Nx), np.arange(Ny), indexing="ij")
    valid = [
        (ix_g + 1 < Nx).ravel(),
        (ix_g - 1 >= 0).ravel(),
        (iy_g + 1 < Ny).ravel(),
        (iy_g - 1 >= 0).ravel(),
    ]
    dst_site = [
        (np.clip(ix_g + 1, 0, Nx - 1) * Ny + iy_g).ravel(),
        (np.clip(ix_g - 1, 0, Nx - 1) * Ny + iy_g).ravel(),
        (ix_g * Ny + np.clip(iy_g + 1, 0, Ny - 1)).ravel(),
        (ix_g * Ny + np.clip(iy_g - 1, 0, Ny - 1)).ravel(),
    ]
    entry_idx = offsets[:-1]
    hop_dst = [entry_idx[dst_site[c][valid[c]]] for c in range(4)]

    P_swap = np.array([[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]], dtype=complex)
    G_pos = np.eye(4, dtype=complex) - 0.5 * np.ones((4, 4), dtype=complex)
    C_coin = (math.cos(m) * np.eye(4) + 1j * math.sin(m) * P_swap) @ G_pos

    k_tang = 0.45
    Uk = np.diag([1.0, 1.0, np.exp(-1j * k_tang), np.exp(+1j * k_tang)]) @ C_coin
    ev, evec = np.linalg.eig(Uk)
    angs = -np.angle(ev)
    scores = np.abs(evec[2]) ** 2 - np.abs(evec[3]) ** 2
    best_j = int(np.argmax(scores))
    v_orb = evec[:, best_j]
    v_orb /= np.linalg.norm(v_orb)
    w0 = float(angs[best_j])

    x0_p = float(r0); y0_p = -14.0
    sig = 5.0
    env = np.exp(-((X - x0_p) ** 2 + (Y - y0_p) ** 2) / (4.0 * sig ** 2)) * np.exp(1j * k_tang * (Y - y0_p))
    env_flat = env.ravel()

    psi = np.zeros((4, n_slots), dtype=np.complex128)
    E0 = w0 / float(scale)
    for s_i in range(n_sites):
        if abs(env_flat[s_i]) > 1e-6:
            d = int(n_p[s_i]); s0 = int(offsets[s_i])
            ph = np.exp(-1j * E0 * np.arange(d)) / math.sqrt(d)
            for c_i in range(4):
                psi[c_i, s0:s0 + d] = v_orb[c_i] * env_flat[s_i] * ph
    psi /= np.linalg.norm(psi)

    n_ticks = 240
    xs_orb, ys_orb = [], []
    for t in range(n_ticks + 1):
        if t % 60 == 0:
            ps = np.sum(np.abs(psi) ** 2, axis=0)
            p_site = np.add.reduceat(ps, offsets[:-1]).reshape(Nx, Ny)
            tot_p = float(np.sum(p_site))
            xs_orb.append(float(np.sum(X * p_site) / tot_p))
            ys_orb.append(float(np.sum(Y * p_site) / tot_p))
        if t < n_ticks:
            nxt = np.zeros_like(psi)
            if len(int_src) > 0:
                nxt[:, int_dst] = psi[:, int_src]
            ex = psi[:, exit_idx]
            sc = C_coin @ ex
            for c_i in range(4):
                nxt[c_i, hop_dst[c_i]] = sc[c_i, valid[c_i]]
            psi = nxt

    return {"r0": r0, "M": M, "m": m, "xs": xs_orb, "ys": ys_orb,
            "inward_x_deflection": float(xs_orb[0] - xs_orb[-1])}


def main():
    t0 = time.time()
    lines = ["=== H5: ThreeDimensions (NO WAITS, 1 place/tick, ruler psi^2 only) ==="]

    # 1. Light bending across b = 12, 24, 48 (3 box sizes for b=12, 24) and ray check up to b=96
    bend_rows = []
    for b, boxes in [(12, [60, 72, 90]), (24, [84, 96, 112]), (48, [144])]:
        for bx in boxes:
            row = bcc_light_bending_walk(b=b, M=1.0, box_L=bx, scale=4, k0=0.45, n_seeds=3)
            bend_rows.append(row)
            l = (f"  Walk b={b:2d}, box={bx:3d}: theta={row['theta_mean']:.5f} +- {row['theta_std']:.5f} "
                 f"(ctrl0={row['theta_0_ctrl']:.5f}), ratio_vs_Einstein={row['ratio_to_Einstein_mean']:.4f} +- {row['ratio_to_Einstein_std']:.4f}, "
                 f"p_back={row['p_back_mean']:.4f}")
            print(l); lines.append(l)

    # Eikonal 3D BCC ray check for b = 12, 24, 48, 96 with n(r) = psi^2 = (1 + M/(2r))^2
    from scipy import integrate
    ray_rows = []
    M_ray = 1.0
    for b in [12, 24, 48, 96]:
        n_fn = lambda r: (1.0 + M_ray / (2.0 * r)) ** 2
        r_min = float(b)
        for _ in range(15):
            r_min = float(b) / n_fn(r_min)
        def ig(t):
            u_v = 1.0 - t * t
            r = r_min / u_v
            den = math.sqrt(max(1e-30, (n_fn(r) * r_min) ** 2 - (b * u_v) ** 2))
            return 2.0 * t * b / den
        val, _ = integrate.quad(ig, 0.0, 1.0, epsabs=1e-13, epsrel=1e-12, limit=200)
        ratio_E = (2.0 * val - math.pi) / (4.0 * M_ray / float(b))
        ray_rows.append({"b": b, "ratio_vs_Einstein": ratio_E})
        l = f"  3D Eikonal ray b={b:2d}: ratio_vs_Einstein={ratio_E:.6f} (expected 0.500 = HALF)"
        print(l); lines.append(l)

    # 2. Pair orbit / deflection in 2D
    orb_M = massive_pair_orbit_2d(M=4.0, r0=16.0, box_L=96, scale=4, m=0.25)
    orb_0 = massive_pair_orbit_2d(M=0.0, r0=16.0, box_L=96, scale=4, m=0.25)
    l_orb = (f"\n  Massive pair orbit (r0={orb_M['r0']:.0f}, m=0.25): M=4.0 inward dx={orb_M['inward_x_deflection']:+.4f} "
             f"(x: {orb_M['xs'][0]:.2f}->{orb_M['xs'][-1]:.2f}, y: {orb_M['ys'][0]:.2f}->{orb_M['ys'][-1]:.2f}) | "
             f"M=0.0 control dx={orb_0['inward_x_deflection']:+.4f}")
    print(l_orb); lines.append(l_orb)

    out = {"walk_bending": bend_rows, "ray_bending": ray_rows, "pair_orbit": {"M4": orb_M, "M0": orb_0},
           "elapsed_s": time.time() - t0}
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))
    print(f"Done in {out['elapsed_s']:.2f}s")


if __name__ == "__main__":
    main()
