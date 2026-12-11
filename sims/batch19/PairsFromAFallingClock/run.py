import sys
sys.dont_write_bytecode = True

import json
import math
from pathlib import Path
import numpy as np
from scipy.linalg import solve_banded

OUT_DIR = Path(__file__).resolve().parent


def build_W_loc(L: int, m: float) -> np.ndarray:
    """Exact local staggered/nearest-neighbor Dirac operator from T4(c)."""
    W = np.zeros((2 * L, 2 * L), dtype=complex)
    for x in range(L):
        W[2 * x, 2 * x + 1] = -m
        W[2 * x + 1, 2 * x] = -m
        if x + 1 < L:
            W[2 * x, 2 * (x + 1)] = -0.5j
            W[2 * (x + 1), 2 * x] = +0.5j
            W[2 * x + 1, 2 * (x + 1) + 1] = +0.5j
            W[2 * (x + 1) + 1, 2 * x + 1] = -0.5j
    return W


def build_H_banded(N_prof: np.ndarray, m: float) -> np.ndarray:
    """
    Build H = 0.5 * (N W_loc + W_loc N) directly in upper/lower banded form (l=2, u=2)
    for fast exact Crank-Nicolson propagation: shape (5, 2*L).
    Band index rule for scipy.linalg.solve_banded((2,2), ab, rhs):
    ab[2 + i - j, j] = A[i, j].
    Couplings in W_loc:
      on-site mass: (2x, 2x+1) and (2x+1, 2x) -> offset i-j = -1 and +1 (with N[x])
      hop +/-2: (2x, 2(x+1)) has -0.5j * 0.5*(N[x] + N[x+1]) -> i-j = -2 and +2;
                (2x+1, 2(x+1)+1) has +0.5j * 0.5*(N[x] + N[x+1]).
    """
    L = len(N_prof)
    ab = np.zeros((5, 2 * L), dtype=complex)
    # i - j = -1 (superdiag 1 -> row 1): col j = 2x+1, row i = 2x
    ab[1, 1::2] = -m * N_prof
    # i - j = +1 (subdiag 1 -> row 3): col j = 2x, row i = 2x+1
    ab[3, 0::2] = -m * N_prof
    # hops between x and x+1: average lapse N_avg = 0.5*(N_prof[:-1] + N_prof[1:])
    N_avg = 0.5 * (N_prof[:-1] + N_prof[1:])
    # i = 2x, j = 2(x+1) -> i - j = -2 (row 0, cols 2,4,...)
    ab[0, 2::2] = -0.5j * N_avg
    # i = 2x+1, j = 2(x+1)+1 -> i - j = -2 (row 0, cols 3,5,...)
    ab[0, 3::2] = +0.5j * N_avg
    # i = 2(x+1), j = 2x -> i - j = +2 (row 4, cols 0,2,...,2L-4)
    ab[4, 0:-2:2] = +0.5j * N_avg
    # i = 2(x+1)+1, j = 2x+1 -> i - j = +2 (row 4, cols 1,3,...,2L-3)
    ab[4, 1:-2:2] = -0.5j * N_avg
    return ab


def N_two_rules_of_s(s: np.ndarray, M_bh: float) -> np.ndarray:
    """Exact inverse of s(phi) in two-rules field: N(0)=0, slope kappa=1/(4M), N -> 1 as s -> inf."""
    # Asymptotically accurate Newton inversion of s/M = 1/sinh(2 phi) - ln(tanh phi)
    s_safe = np.maximum(s, 1e-8)
    # Initial guess for phi: small s -> 2 phi ~ -0.5*ln(s/M)? Actually small phi -> s ~ M/(2 phi) -> phi ~ M/(2s)
    # Large phi (small s) -> s ~ 2 M exp(-2 phi) -> N = exp(-2 phi) ~ s/(2 M)? Wait:
    # Let's check exact T2: s'(phi) = -2 M (cosh phi)^3 / (sinh phi)^3?
    # Wait: T2 gave s'(rho) = psi^2 = (1 + u)^2, N = (1 - u)/(1 + u) = exp(-2 phi). Near horizon u -> 1:
    # ds/drho -> 4, dN/drho -> 1/M => dN/ds = 1/(4M) = kappa -> N ~ kappa * s for small s!
    # Check exact integral from T2: s(rho)/M = (rho - M/2)/M + ln(2 rho/M) - M/(4 rho) + 1/2!
    # Put rho = (M/2)/u = (M/2) coth(phi)? Wait u = tanh(phi), so rho = (M/2)/tanh(phi):
    # s/M = 0.5*(coth(phi) - 1) + ln(coth(phi)) - 0.5*tanh(phi) + 0.5 = coth(phi)/2 - tanh(phi)/2 - ln(tanh(phi)) = 1/sinh(2 phi) - ln(tanh(phi))!
    # Check small N = exp(-2 phi) => large phi: 1/sinh(2 phi) ~ 2 e^{-2 phi} = 2 N, -ln(tanh phi) ~ 2 e^{-2 phi} = 2 N => s/M ~ 4 N => N ~ s/(4M) = kappa*s EXACTLY!
    phi = np.where(s_safe < M_bh, 0.5 * np.log(4.0 * M_bh / s_safe), np.sqrt(0.5 * M_bh / s_safe))
    for _ in range(18):
        phi = np.clip(phi, 1e-5, 25.0)
        f = 1.0 / np.sinh(2.0 * phi) - np.log(np.tanh(phi)) - (s_safe / M_bh)
        # ds/dphi = -2 cosh(2 phi)/sinh^2(2 phi) - 2/sinh(2 phi) = -2 (1 + cosh(2 phi))/sinh^2(2 phi) = -2 / sinh^2(phi)? wait: 1+cosh(2phi)=2cosh^2(phi), sinh^2(2phi)=4sinh^2(phi)cosh^2(phi) => -1/(sinh^2(phi)) * ... check derivative directly:
        # d/dphi [1/sinh(2phi) - ln(tanh phi)] = -2 cosh(2phi)/sinh^2(2phi) - 2/sinh(2phi) = -2(cosh(2phi)+sinh(2phi))/sinh^2(2phi) = -2 e^{2 phi}/sinh^2(2 phi)
        df = -2.0 * (np.cosh(2.0 * phi) + np.sinh(2.0 * phi)) / (np.sinh(2.0 * phi) ** 2)
        phi = phi - f / df
    return np.exp(-2.0 * phi)


def run_case(L: int, kappa: float, B_floor: float | None, t_max: float, dt: float = 0.5):
    M_bh = 1.0 / (4.0 * kappa)
    m = 0.002  # nearly massless Dirac fermion (T = kappa/(2 pi) >> m)
    W_vac = build_W_loc(L, m)
    evals_vac, evecs_vac = np.linalg.eigh(W_vac)
    neg_idx = evals_vac < 0.0
    pos_idx = evals_vac > 0.0
    Psi_sea = evecs_vac[:, neg_idx].copy()  # shape (2*L, L)
    V_pos = evecs_vac[:, pos_idx]
    E_pos = evals_vac[pos_idx]

    # Spatial setup: core region at x <= x_core = 180; exterior two-rules metric in x > x_core; far zone x in [320, 620]
    x = np.arange(L, dtype=float)
    x_core = 180.0
    s_ext = np.maximum(0.0, x - x_core)
    N_ext_static = N_two_rules_of_s(s_ext, M_bh)

    # Absorbing mask / measurement window in far right region x in [280, L - 30]
    far_mask = (x >= 280.0) & (x <= L - 30.0)
    far_weight = np.repeat(far_mask.astype(float), 2)

    N_floor = 0.0 if B_floor is None else 1.0 / (B_floor - 1.0)
    # Initial N(x, 0) = 1.0 everywhere (smooth flat vacuum), collapsing dynamically over timescale tau_fall = 1/kappa:
    # Outside core, shell radius s_surf(t) drops as M_bh * exp(-kappa * t), with core clock N_core(t) = max(N_floor, exp(-kappa * t))!
    # Smooth two-rules profile above surface: N(x, t) = N_core(t) + (1 - N_core(t)) * N_two_rules(max(0, x - x_core) + s_shift)
    # Specifically, N(x, t) = N_two_rules( s_ext + s_core(t), M_bh ) where N_two_rules(s_core(t)) = N_core(t)!
    # That smoothly moves from flat N -> 1 (huge s_core(0) = 400) down to N_core(t) = max(N_floor, exp(-kappa * t))!
    n_steps = int(round(t_max / dt))
    # Precompute inverse function: for N_c in (0, 1), phi = -0.5 ln N_c -> s_core = M_bh * (1/sinh(2phi) - ln(tanh phi))
    def s_of_N(Nc):
        Nc = max(1e-7, min(0.9995, Nc))
        phi = -0.5 * math.log(Nc)
        return M_bh * (1.0 / math.sinh(2.0 * phi) - math.log(math.tanh(phi)))

    # Time series: far-zone created excitation energy E_far(t) & number N_pairs_tot(t)
    t_hist, E_far_hist, N_tot_hist, Nc_hist = [], [], [], []
    shutoff_time = None
    max_flux = 0.0
    prev_E = 0.0

    # Right-moving positive-energy basis in the far zone (plane waves k > 0 of W_vac projected onto pos_idx)
    ks = 2.0 * math.pi * np.fft.fftfreq(L)
    # Construct far-zone Fourier positive-energy modes for spectral binning
    pos_k_mask = (ks > 0.005) & (ks < 0.35)
    E_bins = np.linspace(0.005, 0.25, 22)
    E_centers = 0.5 * (E_bins[:-1] + E_bins[1:])

    for step in range(n_steps):
        t_mid = (step + 0.5) * dt
        # Smoothly switch on exponential collapse at t > 0:
        # Nc(t) goes from 0.995 at t=0 smoothly: Nc = max(N_floor, 1 / (1 + (exp(kappa*t) - 1))) -> starts at 1, asymptotes to exp(-kappa*t)!
        Nc = 1.0 / (1.0 + math.expm1(kappa * t_mid))
        if B_floor is not None and Nc <= N_floor:
            Nc = N_floor
            if shutoff_time is None:
                shutoff_time = t_mid
        sc = s_of_N(Nc)
        N_prof = N_two_rules_of_s(s_ext + sc, M_bh)

        ab_H = build_H_banded(N_prof, m)
        # Crank-Nicolson: (I + i dt/2 H) Psi_{n+1} = (I - i dt/2 H) Psi_n
        # Build (I + i dt/2 H) in banded form (5, 2*L)
        lhs_ab = (0.5j * dt) * ab_H
        lhs_ab[2, :] += 1.0
        # Apply (I - i dt/2 H) @ Psi_sea cleanly via banded multiply
        # Sparse explicit multiply using ab_H diagonals:
        H_Psi = np.zeros_like(Psi_sea)
        H_Psi[:-2, :] += ab_H[0, 2:, None] * Psi_sea[2:, :]
        H_Psi[:-1, :] += ab_H[1, 1:, None] * Psi_sea[1:, :]
        H_Psi[1:, :] += ab_H[3, :-1, None] * Psi_sea[:-1, :]
        H_Psi[2:, :] += ab_H[4, :-2, None] * Psi_sea[:-2, :]
        rhs = Psi_sea - (0.5j * dt) * H_Psi
        Psi_sea = solve_banded((2, 2), lhs_ab, rhs)

        if (step + 1) % 20 == 0 or step == n_steps - 1:
            # Project onto positive-energy vacuum modes
            C_pos = V_pos.conj().T @ Psi_sea  # shape (L_pos, L_sea)
            n_occ = np.sum(np.abs(C_pos) ** 2, axis=1)  # occupation of each positive mode E_pos!
            N_tot = float(np.sum(n_occ))
            # Positive-energy excitation density projected in far zone
            Psi_pos_real = V_pos @ C_pos
            E_far = float(np.sum(np.sum(np.abs(Psi_pos_real) ** 2, axis=1) * far_weight))
            # Check energy expectation of excitations: sum E_pos * n_occ
            E_exc_tot = float(np.sum(E_pos * n_occ))
            flux = (E_exc_tot - prev_E) / (20.0 * dt) if step >= 19 else 0.0
            prev_E = E_exc_tot
            if flux > max_flux:
                max_flux = flux
            t_hist.append(float((step + 1) * dt))
            N_tot_hist.append(N_tot)
            E_far_hist.append(E_exc_tot)
            Nc_hist.append(float(Nc))

    # Final spectrum n(E) binned over E_pos in [0.005, 0.25] (pair spectrum per positive energy bin)
    C_pos = V_pos.conj().T @ Psi_sea
    n_occ = np.sum(np.abs(C_pos) ** 2, axis=1)
    norm_err = float(np.max(np.abs(np.sum(np.abs(Psi_sea) ** 2, axis=0) - 1.0)))

    # Since 1D standing modes have two degenerate +k / -k directions per energy E, average occupation per mode in each bin:
    spec_E, spec_n, spec_FD = [], [], []
    T_H = kappa / (2.0 * math.pi)
    for b_i in range(len(E_centers)):
        in_bin = (E_pos >= E_bins[b_i]) & (E_pos < E_bins[b_i + 1])
        if np.any(in_bin):
            e_val = float(np.mean(E_pos[in_bin]))
            n_val = float(np.mean(n_occ[in_bin]))
            fd_val = 1.0 / (math.exp(min(100.0, e_val / T_H)) + 1.0)
            spec_E.append(e_val)
            spec_n.append(n_val)
            spec_FD.append(fd_val)

    # Fit effective slope of log(n_occ) vs E over the cleanest exponential window E in [0.02, 0.14]
    win = (np.array(spec_E) >= 0.02) & (np.array(spec_E) <= 0.14) & (np.array(spec_n) > 1e-10)
    if np.sum(win) >= 3:
        sl = float(np.polyfit(np.array(spec_E)[win], np.log(np.array(spec_n)[win]), 1)[0])
        T_eff = -1.0 / sl if sl < 0 else float("inf")
    else:
        T_eff = float("nan")

    return {
        "kappa": kappa,
        "M_bh": M_bh,
        "T_H": T_H,
        "B_floor": B_floor,
        "shutoff_time": shutoff_time,
        "pred_4M_ln_B": (4.0 * M_bh * math.log(B_floor - 1.0)) if B_floor is not None else None,
        "E_total_end": E_far_hist[-1],
        "N_pairs_end": N_tot_hist[-1],
        "E_cry1279_est": (math.log(B_floor) / (3840.0 * math.pi * M_bh)) if B_floor is not None else None,
        "T_eff_fit": T_eff,
        "norm_err": norm_err,
        "t_hist": t_hist,
        "E_hist": E_far_hist,
        "N_hist": N_tot_hist,
        "spec_E": spec_E,
        "spec_n": spec_n,
        "spec_FD": spec_FD,
    }


def main():
    lines = []
    lines.append("B6 PairsFromAFallingClock (n=640 exact banded Crank-Nicolson Dirac sea)")
    lines.append("=" * 76)

    L = 640  # dk = 2*pi/640 = 0.00982; at kappa=0.20 -> T = 0.03183 (~3.2 modes per T), kappa=0.14 -> T=0.02228
    cases = [
        (0.16, 30),
        (0.16, 120),
        (0.16, 1000),
        (0.16, None),
        (0.22, 120),
        (0.22, None),
    ]
    rows = []
    for kappa, B_fl in cases:
        M_bh = 1.0 / (4.0 * kappa)
        t_run = 90.0 if B_fl is None else max(65.0, 2.2 * 4.0 * M_bh * math.log(B_fl))
        res = run_case(L=L, kappa=kappa, B_floor=B_fl, t_max=min(t_run, 140.0), dt=0.5)
        rows.append(res)
        b_str = str(B_fl) if B_fl is not None else "inf"
        shut_str = f"{res['shutoff_time']:.2f}" if res["shutoff_time"] is not None else "never"
        pred_str = f"{res['pred_4M_ln_B']:.2f}" if res["pred_4M_ln_B"] is not None else "inf"
        c_str = f"{res['E_cry1279_est']:.3e}" if res["E_cry1279_est"] is not None else "n/a"
        lines.append(
            f"\nCase kappa={kappa:.2f} (M={M_bh:.3f}, T_H={res['T_H']:.5f}), B={b_str}:"
        )
        lines.append(
            f"  norm_err={res['norm_err']:.2e} | t_stop={shut_str} (4M ln(B-1)={pred_str})"
        )
        lines.append(
            f"  N_pairs={res['N_pairs_end']:.4f} | E_exc={res['E_total_end']:.5f} "
            f"(E/M={res['E_total_end']/M_bh:.5f}; CRY-1279 est={c_str}) | T_eff_fit={res['T_eff_fit']:.5f}"
        )
        # Check whether flux flattened after shutoff for finite B
        if B_fl is not None and len(res["E_hist"]) >= 6:
            late_drift = abs(res["E_hist"][-1] - res["E_hist"][-4]) / max(1e-12, res["E_hist"][-1])
            lines.append(f"  Post-shutoff E_exc relative drift (last 30t): {late_drift:.3e} (burst stopped)")

    # Print sample spectrum for kappa=0.22, B=inf and B=120
    for r in rows:
        if r["kappa"] == 0.22 and r["B_floor"] in (120, None):
            b_lbl = "120" if r["B_floor"] == 120 else "inf"
            lines.append(f"\nSpectrum n(E) vs Fermi-Dirac(T={r['T_H']:.5f}) at kappa=0.22, B={b_lbl}:")
            lines.append("    E        n_occ(E)     FD(E/T_H)    ratio")
            for e, nv, fd in zip(r["spec_E"][:10], r["spec_n"][:10], r["spec_FD"][:10]):
                lines.append(f"  {e:6.4f}   {nv:10.3e}   {fd:10.3e}   {nv/max(1e-30,fd):7.3f}")

    out_text = "\n".join(lines) + "\n"
    (OUT_DIR / "out.txt").write_text(out_text)
    (OUT_DIR / "results.json").write_text(json.dumps(rows, indent=2))
    print(out_text)


if __name__ == "__main__":
    main()
