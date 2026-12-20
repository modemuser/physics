"""run2259: Machine base layer (sharp 0/1 stream) vs observer statistics and 1/r scaling.

Tests:
1. Exact Shannon-slope identity 1/T_stream = dh_nat/domega = ln(alpha/omega) = ln N = -2 phi,
   and strict invariance of machine-side quantities under changing observer unit eps.
2. Radial scaling across r in [4, 28] for continuum (u = M/(2r), M = 0.2) and BCC net
   (u = q * K(r), q = 0.2): 1-N, phi, -1/T_stream, delta_eps_loc/eps ~ 1/r; T_stream ~ -r;
   spread deficit (1/4 - alpha*omega) and entropy deficit (1 - h_bit) ~ 1/r^2.
3. Gradient comparison of V_slope = ln N = -2 phi vs V_clock = N - 1 and V_price_unit = -(eps_loc/eps - 1).
4. Sharp 0/1 stream sampling over B in {30, 300, 3000, 30000} ticks and single-window SNR.
"""
from __future__ import annotations

import json
import math
import os
import sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "src", "python"))

import numpy as np
from physics import atom, config, hinge, info


def fit_slope(x: np.ndarray, y: np.ndarray) -> float:
    return float(np.polyfit(np.log(x), np.log(np.abs(y)), 1)[0])


def write_svg(
    path: str,
    rs: np.ndarray,
    mach_c: dict,
    obs_c: dict,
    m_mass: float,
) -> None:
    w, h = 920, 420
    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" viewBox="0 0 {w} {h}">',
        '<style>text{font-family:monospace;font-size:11px;fill:#222}.title{font-size:13px;font-weight:bold}.axis{stroke:#444;stroke-width:1.2}.grid{stroke:#e5e5e5;stroke-width:1}</style>',
        f'<rect width="{w}" height="{h}" fill="#ffffff"/>',
        '<text x="20" y="24" class="title">Run 2259: Base-layer scaling (continuum M=0.2): machine T_stream vs observer eps_loc</text>',
    ]

    # Left panel: log-log magnitude vs r
    lx0, ly0, lw, lh = 65, 55, 360, 300
    lines.append(f'<text x="{lx0}" y="45" class="title">Log10(|quantity|) vs Log10(r)</text>')
    lines.append(f'<rect x="{lx0}" y="{ly0}" width="{lw}" height="{lh}" fill="none" stroke="#999"/>')
    log_r = np.log10(rs)
    rx_min, rx_max = float(log_r[0]), float(log_r[-1])
    ry_min, ry_max = -5.5, 2.5

    def map_left(xr, yv):
        px = lx0 + (xr - rx_min) / (rx_max - rx_min) * lw
        py = ly0 + (1.0 - (yv - ry_min) / (ry_max - ry_min)) * lh
        return px, py

    for y_tick in (-4, -2, 0, 2):
        _, py = map_left(rx_min, float(y_tick))
        lines.append(f'<line x1="{lx0}" y1="{py:.1f}" x2="{lx0+lw}" y2="{py:.1f}" class="grid"/>')
        lines.append(f'<text x="{lx0-32}" y="{py+4:.1f}">1e{y_tick}</text>')
    for r_tick in (4, 8, 16, 28):
        px, _ = map_left(math.log10(r_tick), ry_min)
        lines.append(f'<line x1="{px:.1f}" y1="{ly0}" x2="{px:.1f}" y2="{ly0+lh}" class="grid"/>')
        lines.append(f'<text x="{px-8:.1f}" y="{ly0+lh+16}">r={r_tick}</text>')

    series_left = [
        ("|1/T_stream| = 2 phi (~1/r)", -mach_c["inv_T_stream"], "#1f77b4", "none"),
        ("delta_eps_loc / eps (~1/r)", obs_c["delta_eps_loc"], "#d62728", "4,3"),
        ("|T_stream| (~r)", -mach_c["T_stream"], "#2ca02c", "none"),
        ("spread deficit (~1/r^2)", 0.25 - mach_c["spread"], "#9467bd", "none"),
    ]
    for idx, (label, vals, color, dash) in enumerate(series_left):
        pts = []
        for xr, y_val in zip(log_r, vals):
            px, py = map_left(float(xr), math.log10(abs(float(y_val))))
            pts.append(f"{px:.1f},{py:.1f}")
        dash_attr = f' stroke-dasharray="{dash}"' if dash != "none" else ""
        lines.append(f'<polyline fill="none" stroke="{color}" stroke-width="2"{dash_attr} points="{" ".join(pts)}"/>')
        ly_leg = ly0 + 18 + idx * 16
        lines.append(f'<line x1="{lx0+12}" y1="{ly_leg-4}" x2="{lx0+32}" y2="{ly_leg-4}" stroke="{color}" stroke-width="2"{dash_attr}/>')
        lines.append(f'<text x="{lx0+38}" y="{ly_leg}">{label}</text>')

    # Right panel: ratio V / (-M/r) vs r
    rx0, ry0, rw, rh = 505, 55, 385, 300
    lines.append(f'<text x="{rx0}" y="45" class="title">Potentials normalized by -M/r (Newton = 1)</text>')
    lines.append(f'<rect x="{rx0}" y="{ry0}" width="{rw}" height="{rh}" fill="none" stroke="#999"/>')
    v_newt = -m_mass / rs
    v_slope = mach_c["inv_T_stream"] / v_newt
    v_clock = (mach_c["N"] - 1.0) / v_newt
    v_price = -(obs_c["delta_eps_loc"]) / v_newt
    r_min_x, r_max_x = float(rs[0]), float(rs[-1])
    yv_min, yv_max = 0.96, 1.04

    def map_right(r_val, ratio_val):
        px = rx0 + (r_val - r_min_x) / (r_max_x - r_min_x) * rw
        py = ry0 + (1.0 - (ratio_val - yv_min) / (yv_max - yv_min)) * rh
        return px, py

    for y_tick in (0.97, 1.00, 1.03):
        _, py = map_right(r_min_x, y_tick)
        lines.append(f'<line x1="{rx0}" y1="{py:.1f}" x2="{rx0+rw}" y2="{py:.1f}" class="grid"/>')
        lines.append(f'<text x="{rx0-38}" y="{py+4:.1f}">{y_tick:.2f}</text>')
    for r_tick in (4, 10, 16, 22, 28):
        px, _ = map_right(float(r_tick), yv_min)
        lines.append(f'<line x1="{px:.1f}" y1="{ry0}" x2="{px:.1f}" y2="{ry0+rh}" class="grid"/>')
        lines.append(f'<text x="{px-8:.1f}" y="{ry0+rh+16}">r={r_tick}</text>')

    series_right = [
        ("V_slope = ln N = -2 phi (no u^2 term)", v_slope, "#1f77b4"),
        ("V_clock = N - 1 (-2u + 2u^2)", v_clock, "#2ca02c"),
        ("V_price = -(eps_loc/eps - 1) (-2u - 2u^2)", v_price, "#d62728"),
    ]
    for idx, (label, vals, color) in enumerate(series_right):
        pts = []
        for rv, yv in zip(rs, vals):
            px, py = map_right(float(rv), float(yv))
            pts.append(f"{px:.1f},{py:.1f}")
        lines.append(f'<polyline fill="none" stroke="{color}" stroke-width="2" points="{" ".join(pts)}"/>')
        ly_leg = ry0 + 22 + idx * 16
        lines.append(f'<line x1="{rx0+12}" y1="{ly_leg-4}" x2="{rx0+32}" y2="{ly_leg-4}" stroke="{color}" stroke-width="2"/>')
        lines.append(f'<text x="{rx0+38}" y="{ly_leg}">{label}</text>')

    lines.append("</svg>")
    with open(path, "w", encoding="utf-8") as fh:
        fh.write("\n".join(lines) + "\n")


def main() -> None:
    out_lines: list[str] = []

    def emit(line: str = "") -> None:
        print(line)
        out_lines.append(line)

    emit("=== Run 2259: Base-layer two sides, stream Shannon temperature, and radial 1/r scaling ===")
    emit("")

    # 1. Exact identity and strict eps invariance
    emit("1. Exact identity 1/T_stream = dh_nat/domega = ln(alpha/omega) = ln N = -2 phi:")
    emit("   u        alpha     omega     N=a/w     phi       1/T_stream   T_stream   fd_err      eps_loc(eps=1)  eps_loc(eps=3.7)")
    h_fd = 1e-7
    identity_rows = []
    max_id_err = 0.0
    max_fd_err = 0.0
    max_eps_sep_err = 0.0
    for u_val in (-0.30, 0.00, 0.02, 0.10, 0.25, 0.60):
        alpha = 0.5 * (1.0 - u_val)
        omega = 0.5 * (1.0 + u_val)
        dh_dw = (info.binary_entropy(omega + h_fd, "nat") - info.binary_entropy(omega - h_fd, "nat")) / (2.0 * h_fd)
        with config.override(
            eps=1.0,
            base_field={"profile": "flat", "alpha": alpha, "omega": omega, "source_strength": 0.2, "window_ticks": 30},
        ):
            st1 = info.base_layer_statistics()
        with config.override(
            eps=3.7,
            base_field={"profile": "flat", "alpha": alpha, "omega": omega, "source_strength": 0.2, "window_ticks": 30},
        ):
            st37 = info.base_layer_statistics()
        m1 = st1["machine"]
        m37 = st37["machine"]
        id_err = max(
            abs(m1["inv_T_stream"] - math.log(alpha / omega)),
            abs(m1["inv_T_stream"] - math.log(m1["N"])),
            abs(m1["inv_T_stream"] - (-2.0 * m1["phi"])),
        )
        fd_err = abs(m1["inv_T_stream"] - dh_dw)
        sep_err = max(abs(m1[k] - m37[k]) for k in ("alpha", "omega", "N", "phi", "inv_T_stream"))
        max_id_err = max(max_id_err, id_err)
        max_fd_err = max(max_fd_err, fd_err)
        max_eps_sep_err = max(max_eps_sep_err, sep_err)
        t_str = "inf" if math.isinf(m1["T_stream"]) else f"{m1['T_stream']:8.4f}"
        emit(
            f"   {u_val:+6.2f}   {alpha:6.4f}    {omega:6.4f}    {m1['N']:7.4f}   {m1['phi']:+7.4f}   "
            f"{m1['inv_T_stream']:+9.6f}   {t_str}   {fd_err:.2e}    {st1['observer']['eps_loc']:11.6f}     {st37['observer']['eps_loc']:11.6f}"
        )
        identity_rows.append(
            {
                "u": u_val,
                "alpha": alpha,
                "omega": omega,
                "N": m1["N"],
                "phi": m1["phi"],
                "inv_T_stream": m1["inv_T_stream"],
                "T_stream": None if math.isinf(m1["T_stream"]) else m1["T_stream"],
                "fd_err": fd_err,
                "id_err": id_err,
                "eps_loc_1": st1["observer"]["eps_loc"],
                "eps_loc_3_7": st37["observer"]["eps_loc"],
            }
        )

    hg = hinge.from_counts(6, 9)
    with config.override(
        base_field={"profile": "flat", "alpha": float(hg.alpha), "omega": float(hg.omega), "source_strength": 0.2, "window_ticks": 30}
    ):
        inv_t_hg = info.stream_inv_temperature()
        t_hg = info.stream_temperature()
    emit(f"   hinge.from_counts(6, 9): alpha={float(hg.alpha):.4f}, omega={float(hg.omega):.4f}, N={float(hg.N):.6f}, "
         f"1/T_stream={inv_t_hg:+.6f}, -2*phi={-2.0*hg.phi:+.6f}, T_stream={t_hg:+.6f} (negative -> inverted population lead)")
    emit(f"   max algebraic id error = {max_id_err:.3e}, max FD error = {max_fd_err:.3e}, max machine change under eps=3.7 = {max_eps_sep_err:.3e}")
    emit("")

    # 2. Radial profiles (continuum M=0.2 and BCC q=0.2)
    rs = np.arange(4.0, 29.0, 2.0)
    m_mass = 0.2
    st_cont = info.base_layer_statistics(r=rs, eps=1.0, profile="harmonic_continuum", source_strength=m_mass)
    mach_c = st_cont["machine"]
    obs_c = st_cont["observer"]

    Kinf, _ = atom.kernel_table(L2=128)
    k_vals = np.array([float(Kinf[int(rv), 0, 0]) for rv in rs], dtype=np.float64)
    st_bcc = info.base_layer_statistics(K_val=k_vals, eps=1.0, profile="harmonic_bcc", source_strength=m_mass)
    mach_b = st_bcc["machine"]
    obs_b = st_bcc["observer"]

    emit("2. Radial profiles for harmonic_continuum (u = M/(2r), M = 0.2, eps = 1.0):")
    emit("    r    omega      N         phi        1/T_stream   T_stream    spread     delta_eps_loc  1/4-spread")
    for i, rv in enumerate(rs):
        emit(
            f"   {rv:4.0f}  {mach_c['omega'][i]:7.5f}  {mach_c['N'][i]:8.6f}  {mach_c['phi'][i]:+9.6f}  "
            f"{mach_c['inv_T_stream'][i]:+10.6f}  {mach_c['T_stream'][i]:+9.3f}  {mach_c['spread'][i]:8.6f}  "
            f"{obs_c['delta_eps_loc'][i]:+11.6f}  {0.25 - mach_c['spread'][i]:.3e}"
        )

    mask = rs >= 8.0
    slopes_cont = {
        "one_minus_N": fit_slope(rs[mask], 1.0 - mach_c["N"][mask]),
        "phi": fit_slope(rs[mask], mach_c["phi"][mask]),
        "neg_inv_T_stream": fit_slope(rs[mask], -mach_c["inv_T_stream"][mask]),
        "delta_eps_loc": fit_slope(rs[mask], obs_c["delta_eps_loc"][mask]),
        "abs_T_stream": fit_slope(rs[mask], -mach_c["T_stream"][mask]),
        "spread_deficit": fit_slope(rs[mask], 0.25 - mach_c["spread"][mask]),
        "entropy_deficit_bit": fit_slope(rs[mask], 1.0 - mach_c["h_bit"][mask]),
    }
    slopes_bcc = {
        "one_minus_N": fit_slope(rs[mask], 1.0 - mach_b["N"][mask]),
        "phi": fit_slope(rs[mask], mach_b["phi"][mask]),
        "neg_inv_T_stream": fit_slope(rs[mask], -mach_b["inv_T_stream"][mask]),
        "delta_eps_loc": fit_slope(rs[mask], obs_b["delta_eps_loc"][mask]),
        "abs_T_stream": fit_slope(rs[mask], -mach_b["T_stream"][mask]),
        "spread_deficit": fit_slope(rs[mask], 0.25 - mach_b["spread"][mask]),
        "entropy_deficit_bit": fit_slope(rs[mask], 1.0 - mach_b["h_bit"][mask]),
    }
    emit("")
    emit("   Log-log slopes on r in [8, 28]:")
    for key in slopes_cont:
        emit(f"   {key:20s}: continuum = {slopes_cont[key]:+8.4f}, bcc = {slopes_bcc[key]:+8.4f}")
    emit("")

    # 3. Gradient comparison among V_slope, V_clock, and V_price_unit
    v_newt = -m_mass / rs
    v_slope = mach_c["inv_T_stream"]
    v_clock = mach_c["N"] - 1.0
    v_price = -obs_c["delta_eps_loc"]
    emit("3. Continuum potentials and forces normalized by Newton (-M/r and +M/r^2):")
    emit("    r   V_slope/(-M/r)  V_clock/(-M/r)  V_price/(-M/r)   F_slope_ratio  F_clock_ratio  F_price_ratio")
    grad_rows = []
    for i, rv in enumerate(rs):
        rs_s = float(v_slope[i] / v_newt[i])
        rs_c = float(v_clock[i] / v_newt[i])
        rs_p = float(v_price[i] / v_newt[i])
        if i + 1 < len(rs):
            dr = float(rs[i + 1] - rs[i])
            f_newt = (v_newt[i + 1] - v_newt[i]) / dr
            f_s = ((v_slope[i + 1] - v_slope[i]) / dr) / f_newt
            f_c = ((v_clock[i + 1] - v_clock[i]) / dr) / f_newt
            f_p = ((v_price[i + 1] - v_price[i]) / dr) / f_newt
            f_txt = f"{f_s:11.6f}    {f_c:11.6f}    {f_p:11.6f}"
        else:
            f_s = f_c = f_p = None
            f_txt = "      --             --             --"
        emit(f"   {rv:4.0f}    {rs_s:11.6f}     {rs_c:11.6f}     {rs_p:11.6f}     {f_txt}")
        grad_rows.append(
            {
                "r": float(rv),
                "V_slope_ratio": rs_s,
                "V_clock_ratio": rs_c,
                "V_price_ratio": rs_p,
                "F_slope_ratio": f_s,
                "F_clock_ratio": f_c,
                "F_price_ratio": f_p,
            }
        )
    emit("")

    # 4. Sharp 0/1 tick stream sampling and window SNR
    emit("4. Sharp 0/1 stream sampling over B ticks (4000 windows each):")
    emit("   case             u         B      mean_omega_hat  exact_omega   emp_var_w   exact_var_w  SNR_exact  SNR_emp")
    sim_rows = []
    sample_cases = [
        ("near_r4_M0.2", 4.0),
        ("mid_r10_M0.2", 10.0),
        ("far_r28_M0.2", 28.0),
        ("strong_u0.2", None),
    ]
    for cname, r_case in sample_cases:
        if r_case is None:
            u_c = 0.20
            a_c, w_c = 0.40, 0.60
        else:
            a_c, w_c = info.base_shares(r=r_case, profile="harmonic_continuum", source_strength=m_mass)
            u_c = w_c - a_c
        for B in (30, 300, 3000, 30000):
            sim = info.simulate_stream_window(alpha=a_c, omega=w_c, window_ticks=B, n_windows=4000, seed=42)
            std_u_exact = 2.0 * math.sqrt(sim["exact_window_var"])
            std_u_emp = 2.0 * math.sqrt(sim["empirical_window_var"])
            snr_exact = abs(u_c) / std_u_exact
            snr_emp = abs(2.0 * sim["mean_omega_hat"] - 1.0) / std_u_emp
            emit(
                f"   {cname:13s}  {u_c:6.4f}  {B:6d}      {sim['mean_omega_hat']:8.5f}      {w_c:8.5f}   "
                f"{sim['empirical_window_var']:9.3e}   {sim['exact_window_var']:9.3e}   {snr_exact:7.3f}    {snr_emp:7.3f}"
            )
            sim_rows.append(
                {
                    "case": cname,
                    "u": u_c,
                    "B": B,
                    "mean_omega_hat": sim["mean_omega_hat"],
                    "exact_omega": w_c,
                    "empirical_window_var": sim["empirical_window_var"],
                    "exact_window_var": sim["exact_window_var"],
                    "snr_exact": snr_exact,
                    "snr_emp": snr_emp,
                }
            )

    svg_path = os.path.join(HERE, "two_sides_base_layer.svg")
    write_svg(svg_path, rs, mach_c, obs_c, m_mass)

    out_path = os.path.join(HERE, "out.txt")
    with open(out_path, "w", encoding="utf-8") as fh:
        fh.write("\n".join(out_lines) + "\n")

    results = {
        "max_id_err": max_id_err,
        "max_fd_err": max_fd_err,
        "max_eps_sep_err": max_eps_sep_err,
        "hinge_6_9": {
            "alpha": float(hg.alpha),
            "omega": float(hg.omega),
            "N": float(hg.N),
            "phi": float(hg.phi),
            "inv_T_stream": float(inv_t_hg),
            "T_stream": float(t_hg),
        },
        "identity_rows": identity_rows,
        "slopes_continuum_r8_28": slopes_cont,
        "slopes_bcc_r8_28": slopes_bcc,
        "gradient_rows": grad_rows,
        "sampling_rows": sim_rows,
    }
    res_path = os.path.join(HERE, "results.json")
    with open(res_path, "w", encoding="utf-8") as fh:
        json.dump(results, fh, indent=2)


if __name__ == "__main__":
    main()
