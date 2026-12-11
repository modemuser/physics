#!/usr/bin/env python3
"""Test long-wavelength k0 = 0.12 (w0 = 0.24 rad << pi) at scale = 8, 16 on Q3 dithered vs shell_rounded."""
import json, math, time
from pathlib import Path
import numpy as np
from run import field_profile, halton_3d_dither, make_collimated_beam_2d, make_collimated_beam_3d

OUT_DIR = Path(__file__).resolve().parent

def run_eq_lw(b_list, M=0.8, scale=12, k0=0.12, mode="dithered"):
    Nx, Ny = 180, 240
    cx, cy = 65.0, 90.0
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
    else:
        D = np.maximum(1, np.floor(target_D + rng.random((Nx, Ny))).astype(int))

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
        p = (g[..., 0] + g[..., 1]) * inv_s2; m = (g[..., 0] - g[..., 1]) * inv_s2
        p = np.roll(p, +step, axis=0); m = np.roll(m, -step, axis=0)
        out = np.empty_like(g); out[..., 0] = (p + m) * inv_s2; out[..., 1] = (p - m) * inv_s2
        return out

    def shift_Y(g, step):
        p = (g[..., 0] - 1j * g[..., 1]) * inv_s2; m = (g[..., 0] + 1j * g[..., 1]) * inv_s2
        p = np.roll(p, +step, axis=1); m = np.roll(m, -step, axis=1)
        out = np.empty_like(g); out[..., 0] = (p + m) * inv_s2; out[..., 1] = (1j * p - 1j * m) * inv_s2
        return out

    X_grid = np.arange(Nx)[:, None]
    Y_grid = np.arange(Ny)[None, :]
    rows = []
    for b in b_list:
        x0 = cx - 42.0; y0 = cy + float(b)
        psi0, psi1, w0 = make_collimated_beam_2d(Nx, Ny, x0, y0, k0=k0, sig_x=10.0, sig_y=10.0)
        p0_f, p1_f = psi0.ravel(), psi1.ravel()
        psi_buf = np.zeros((n_tot, 2), dtype=np.complex128)
        act = np.where((np.abs(p0_f) > 1e-9) | (np.abs(p1_f) > 1e-9))[0]
        for s_idx in act:
            d = D_flat[s_idx]; st = offsets[s_idx]
            ph = np.exp(-1j * (w0 / d) * np.arange(d)) / math.sqrt(d)
            psi_buf[st:st + d, 0] = p0_f[s_idx] * ph
            psi_buf[st:st + d, 1] = p1_f[s_idx] * ph
        psi_buf /= np.linalg.norm(psi_buf)

        n_ticks = int(46 * scale); t1 = int(34 * scale); t2 = n_ticks
        xm_l, ym_l, P2 = [], [], None
        for t in range(n_ticks + 1):
            if t in (0, t1, t2):
                w = np.sum(np.abs(psi_buf) ** 2, axis=1)
                P = np.bincount(site_id, weights=w, minlength=N_sites).reshape(Nx, Ny)
                xm_l.append(float(np.sum(X_grid * P)))
                ym_l.append(float(np.sum(Y_grid * P)))
                if t == t2: P2 = P
            if t < n_ticks:
                nxt = np.empty_like(psi_buf)
                if len(int_src) > 0: nxt[int_dst] = psi_buf[int_src]
                ex = psi_buf[exit_idx].reshape(Nx, Ny, 2)
                ex = shift_X(ex, 1); ex = shift_Y(ex, 2); ex = shift_X(ex, 1)
                nxt[entry_idx] = ex.reshape(N_sites, 2)
                psi_buf = nxt
        th_w = math.atan2(ym_l[1] - ym_l[2], xm_l[2] - xm_l[1])
        p_back = float(np.sum(P2[np.arange(Nx) < (cx - 5), :]))
        if M > 0:
            xs_path = np.linspace(float(x0 - cx), float(xm_l[1] - cx), 400)
            b2_eff = b * b + 4.0
            u_p = M / (2.0 * np.sqrt(xs_path ** 2 + b2_eff))
            n_p = ((1.0 + u_p) ** 3) / (1.0 - u_p)
            dn_du = (3.0 * (1.0 + u_p) ** 2 * (1.0 - u_p) + (1.0 + u_p) ** 3) / ((1.0 - u_p) ** 2)
            du_dy = -M * b / (2.0 * (xs_path ** 2 + b2_eff) ** 1.5)
            th_ein = float(-np.trapezoid((dn_du * du_dy) / n_p, xs_path))
            xs_d = np.linspace(float(x0 - cx), float(xm_l[2] - cx), 400)
            u_d = M / (2.0 * np.sqrt(xs_d ** 2 + b2_eff))
            n_d = ((1.0 + u_d) ** 3) / (1.0 - u_d)
            del_ein = float(np.trapezoid(n_d - 1.0, xs_d) * (scale / 2.0))
        else:
            th_ein = 0.0
            del_ein = 0.0
        del_w = float(t2 - (xm_l[2] - xm_l[0]) * (scale / 2.0))
        rows.append({"b": b, "mode": mode, "th_walk": th_w, "th_ein": th_ein, "4M/b": 4*M/b,
                     "ratio": (th_w/th_ein if th_ein > 0 else 0.0), "p_back": p_back, "delay_w": del_w, "delay_ein": del_ein})
    return rows

if __name__ == "__main__":
    lines = ["=== Q3 Long-Wavelength Fix (k0=0.12, scale=12) ==="]
    all_r = {}
    for md in ["shell_rounded", "dithered", "crowd_dither"]:
        bs = [12, 18, 24, 36, 48, 60] if md != "crowd_dither" else [12, 24, 48]
        rs = run_eq_lw(bs, M=0.8, scale=12, k0=0.12, mode=md)
        all_r[md] = rs
        for r in rs:
            line = (f"LW {r['mode']:13s} b={r['b']:2d} | th_w={r['th_walk']:+.5f} vs Ein_fin={r['th_ein']:+.5f} "
                    f"(4M/b={r['4M/b']:.5f}) | ratio={r['ratio']:.3f} | p_back={r['p_back']:.4f} | "
                    f"delay={r['delay_w']:.2f} (GR={r['delay_ein']:.2f})")
            print(line); lines.append(line)
    (OUT_DIR / "out_lw.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results_lw.json").write_text(json.dumps(all_r, indent=2))
