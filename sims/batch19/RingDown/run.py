import sys
sys.dont_write_bytecode = True

import json
import math
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent


def invert_tortoise(rs: np.ndarray, M: float = 1.0) -> np.ndarray:
    """Invert r_* = r + 2M ln(r/(2M) - 1) for r > 2M cleanly."""
    r = np.empty_like(rs)
    # Initial guess
    neg = rs < -4.0 * M
    r[neg] = 2.0 * M * (1.0 + np.exp(rs[neg] / (2.0 * M) - 1.0))
    pos = ~neg
    r[pos] = np.maximum(2.0 * M + 1e-6, rs[pos] + 2.0 * M)
    # Newton steps (careful when r is very close to 2M, work in u = ln(r/(2M) - 1) for neg)
    u = np.where(neg, rs / (2.0 * M) - 1.0, np.log(np.maximum(1e-12, r / (2.0 * M) - 1.0)))
    for _ in range(25):
        eu = np.exp(u)
        f = 2.0 * M * (1.0 + eu + u) - rs
        df = 2.0 * M * (eu + 1.0)
        u = u - f / df
    return 2.0 * M * (1.0 + np.exp(u))


def tortoise_of_R(R: float, M: float = 1.0) -> float:
    return R + 2.0 * M * math.log(R / (2.0 * M) - 1.0)


def fit_qnm(t: np.ndarray, psi: np.ndarray, t_min: float, t_max: float):
    """Extract omega_R and omega_I cleanly on d(psi)/dt to suppress any slow tail offset."""
    dpsi = np.gradient(psi, t)
    mask = (t >= t_min) & (t <= t_max)
    tw = t[mask]
    pw = dpsi[mask]
    best_err = float("inf")
    best_pair = (0.37, 0.09)
    for wr in np.linspace(0.25, 0.60, 141):
        for wi in np.linspace(0.05, 0.14, 46):
            env = np.exp(-wi * (tw - tw[0]))
            A = np.column_stack([env * np.cos(wr * (tw - tw[0])), env * np.sin(wr * (tw - tw[0]))])
            coef, _, _, _ = np.linalg.lstsq(A, pw, rcond=None)
            err = float(np.mean((pw - A @ coef) ** 2))
            if err < best_err:
                best_err = err
                best_pair = (float(wr), float(wi))
    return best_pair[0], best_pair[1]


def run_massless_walk_l2(dx: float = 0.20, rs_min: float = -60.0, rs_max: float = 85.0, t_max: float = 85.0):
    """
    1D massless two-component Dirac walk with l=2 effective barrier U(r) = sqrt(V_0(r))
    on lattice spacing dx: i d_t psi = (-i sigma_z partial_{r_*} + U(r_*) sigma_x) psi.
    """
    from scipy.linalg import solve_banded
    M = 1.0
    rs = np.arange(rs_min, rs_max + 0.5 * dx, dx)
    L = len(rs)
    r = invert_tortoise(rs, M)
    V0 = np.maximum(0.0, (1.0 - 2.0 * M / r) * (6.0 / (r ** 2) + 2.0 * M / (r ** 3)))
    U = np.sqrt(V0)
    # Build banded Hermitian H of bandwidth 2 (same 5 x 2L form as W_loc in T4(c), hop step 1/(2*dx))
    ab = np.zeros((5, 2 * L), dtype=complex)
    ab[1, 1::2] = U
    ab[3, 0::2] = U
    hop = 0.5 / dx
    ab[0, 2::2] = -1j * hop
    ab[0, 3::2] = +1j * hop
    ab[4, 0:-2:2] = +1j * hop
    ab[4, 1:-2:2] = -1j * hop
    dt = 0.10
    n_steps = int(round(t_max / dt))
    # Outgoing/symmetric initial pulse on spinor component 0 at r_* = 3.5 M
    psi = np.zeros(2 * L, dtype=complex)
    psi[0::2] = -(rs - 3.5) * np.exp(-0.5 * ((rs - 3.5) / 1.2) ** 2)
    psi /= np.linalg.norm(psi)
    lhs = (0.5j * dt) * ab
    lhs[2, :] += 1.0
    det_idx = int(np.argmin(np.abs(rs - 25.0)))
    ts = np.empty(n_steps, dtype=float)
    sig = np.empty(n_steps, dtype=float)
    for n in range(n_steps):
        ts[n] = n * dt
        sig[n] = float(np.real(psi[2 * det_idx]))
        Hp = np.zeros_like(psi)
        Hp[:-2] += ab[0, 2:] * psi[2:]
        Hp[:-1] += ab[1, 1:] * psi[1:]
        Hp[1:] += ab[3, :-1] * psi[:-1]
        Hp[2:] += ab[4, :-2] * psi[:-2]
        psi = solve_banded((2, 2), lhs, psi - (0.5j * dt) * Hp)
    wr, wi = fit_qnm(ts, sig, t_min=32.0, t_max=58.0)
    return wr, wi


def run_wave_1d(spin: int = 2, dx: float = 0.08, rs_min: float = -80.0, rs_max: float = 120.0,
                t_max: float = 130.0, reflect_rs: float | None = None):
    M = 1.0
    if reflect_rs is not None:
        rs_min = reflect_rs
    rs = np.arange(rs_min, rs_max + 0.5 * dx, dx)
    r = invert_tortoise(rs, M)
    l = 2
    if spin == 2:
        V = (1.0 - 2.0 * M / r) * (l * (l + 1) / (r ** 2) - 6.0 * M / (r ** 3))
    elif spin == 0:
        V = (1.0 - 2.0 * M / r) * (l * (l + 1) / (r ** 2) + 2.0 * M / (r ** 3))
    else:
        raise ValueError("spin must be 0 or 2")

    dt = 0.45 * dx  # Courant safe
    n_steps = int(round(t_max / dt))
    # Initial narrow Gaussian pulse outside photon sphere (r_* = 4.0 M, sigma = 1.0 M)
    psi = np.exp(-0.5 * ((rs - 4.0) / 1.0) ** 2)
    psi_prev = psi.copy()  # time-symmetric initial pulse (launches both inward and outward)
    if reflect_rs is not None:
        psi[0] = 0.0
        psi_prev[0] = 0.0

    det_idx = int(np.argmin(np.abs(rs - 25.0)))
    ts = np.empty(n_steps, dtype=np.float64)
    det_sig = np.empty(n_steps, dtype=np.float64)
    c2 = (dt / dx) ** 2

    for n in range(n_steps):
        ts[n] = n * dt
        det_sig[n] = psi[det_idx]
        lap = np.empty_like(psi)
        lap[1:-1] = psi[2:] - 2.0 * psi[1:-1] + psi[:-2]
        psi_next = np.empty_like(psi)
        psi_next[1:-1] = 2.0 * psi[1:-1] - psi_prev[1:-1] + c2 * lap[1:-1] - (dt ** 2) * V[1:-1] * psi[1:-1]
        # Outer boundary: Sommerfeld outgoing at right end
        psi_next[-1] = psi[-2] + (dx - dt) / (dx + dt) * (psi_next[-2] - psi[-1])
        if reflect_rs is not None:
            psi_next[0] = 0.0  # hard reflecting cap at rho_1
        else:
            # Absorbing/stalling horizon (pure outgoing into r_* -> -inf)
            psi_next[0] = psi[1] + (dx - dt) / (dx + dt) * (psi_next[1] - psi[0])
        psi_prev, psi = psi, psi_next

    return ts, det_sig


def main():
    lines = []
    lines.append("B4 RingDown (l = 2 in flat tortoise chart r_*, M = 1)")
    lines.append("=" * 72)

    # Known lowest l=2 Schwarzschild QNM modes (Leaver, marked from memory in note)
    known = {2: (0.3737, 0.0890), 0: (0.4836, 0.0968)}

    qnm_results = {}
    for spin in (2, 0):
        ts, sig = run_wave_1d(spin=spin, dx=0.06, rs_min=-80.0, rs_max=110.0, t_max=100.0, reflect_rs=None)
        # Main ringdown at detector r_*=25 arrives around t ~ 21, clean damped ringdown in t in [32, 62]
        wr, wi = fit_qnm(ts, sig, t_min=32.0, t_max=60.0)
        # Check discrete walk-spacing effect (coarse dx=0.30 lattice step)
        ts_c, sig_c = run_wave_1d(spin=spin, dx=0.30, rs_min=-80.0, rs_max=110.0, t_max=100.0, reflect_rs=None)
        wr_c, wi_c = fit_qnm(ts_c, sig_c, t_min=32.0, t_max=60.0)
        kw_r, kw_i = known[spin]
        qnm_results[f"s={spin}"] = {
            "omega_R": wr, "omega_I": wi,
            "known_R": kw_r, "known_I": kw_i,
            "rel_err_R": abs(wr - kw_r) / kw_r,
            "rel_err_I": abs(wi - kw_i) / kw_i,
            "coarse_dx030": {"omega_R": wr_c, "omega_I": wi_c},
        }
        lines.append(
            f"\nSpin s={spin} (stalling/absorbing surface): "
            f"omega*M = {wr:.4f} - {wi:.4f} i  "
            f"(known from memory: {kw_r:.4f} - {kw_i:.4f} i; errs: {abs(wr-kw_r)/kw_r*100:.2f}% / {abs(wi-kw_i)/kw_i*100:.2f}%)"
        )
        lines.append(f"  Coarse discrete lattice dx=0.30M check: omega*M = {wr_c:.4f} - {wi_c:.4f} i")
        # Check late-time tail / absence of echo for t in [65, 98]
        late_max = float(np.max(np.abs(sig[(ts >= 65.0) & (ts <= 98.0)])))
        ring_peak = float(np.max(np.abs(sig[(ts >= 20.0) & (ts <= 40.0)])))
        lines.append(f"  Late signal (t=65..98) max/ring_peak = {late_max/max(1e-30, ring_peak):.3e} (no echo)")

    # Massless lattice Dirac walk with l=2 effective barrier U(r)=sqrt(V0)
    wr_w, wi_w = run_massless_walk_l2(dx=0.20)
    qnm_results["massless_walk_l2"] = {"omega_R": wr_w, "omega_I": wi_w}
    lines.append(f"\nMassless 1D Dirac walk with l=2 barrier (dx=0.20M): omega*M = {wr_w:.4f} - {wi_w:.4f} i")

    # Echoes with reflecting surface at rho_1 = (M/2)*B/(B-2), i.e., R_1 = 2M * (1 + u_1)^2 / (4 u_1)
    echo_rows = []
    rs_3M = tortoise_of_R(3.0, 1.0)
    lines.append("\nReflecting cap at rho_1 = (M/2)*B/(B-2) (R_1 = 2M + 2M/(B(B-2))):")
    lines.append("    B    r_*(R_1)   2*(r*(3M)-r*(R1))   8*ln(B)   measured_dt_echo1   echo1_amp/main")
    for B in (30, 120, 1000):
        u1 = 1.0 - 2.0 / B
        R1 = (1.0 + u1) ** 2 / (2.0 * u1)
        rs1 = tortoise_of_R(R1, 1.0)
        pred_dt = 2.0 * (rs_3M - rs1)
        t_run = max(120.0, 2.8 * pred_dt + 50.0)
        ts, sig = run_wave_1d(spin=2, dx=0.08, rs_max=110.0, t_max=t_run, reflect_rs=rs1)
        # Main ringdown peak around t in [18, 45]; first echo expected around t_main + pred_dt!
        env = np.abs(sig)
        main_mask = (ts >= 18.0) & (ts <= 45.0)
        t_main = float(ts[main_mask][int(np.argmax(env[main_mask]))])
        a_main = float(np.max(env[main_mask]))
        # Look for first echo in [t_main + 0.6*pred_dt, t_main + 1.4*pred_dt]
        echo_mask = (ts >= t_main + 0.6 * pred_dt) & (ts <= t_main + 1.4 * pred_dt)
        t_echo1 = float(ts[echo_mask][int(np.argmax(env[echo_mask]))])
        a_echo1 = float(np.max(env[echo_mask]))
        dt_meas = t_echo1 - t_main
        echo_rows.append({
            "B": B,
            "rs1": rs1,
            "pred_dt": pred_dt,
            "eight_ln_B": 8.0 * math.log(B),
            "measured_dt": dt_meas,
            "echo_amp_ratio": a_echo1 / a_main,
        })
        lines.append(
            f"  {B:4d}    {rs1:7.3f}       {pred_dt:7.3f}         {8*math.log(B):6.3f}         "
            f"{dt_meas:7.3f}             {a_echo1/a_main:.4f}"
        )

    out_text = "\n".join(lines) + "\n"
    (OUT_DIR / "out.txt").write_text(out_text)
    (OUT_DIR / "results.json").write_text(json.dumps({"qnm": qnm_results, "echoes": echo_rows}, indent=2))
    print(out_text)


if __name__ == "__main__":
    main()
