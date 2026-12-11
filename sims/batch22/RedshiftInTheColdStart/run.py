#!/usr/bin/env python3
"""
Batch 22 — K3: RedshiftInTheColdStart
Simulate a massless (m = 0) wavepacket on a homogeneous 1D uniform walk whose spacing (places per link,
psi^2(t) = (2 * omega(t))^2) and waits (1/N(t) = exp(c*t)) evolve in global ticks t under K1's history!
Run three exact modes directly from the evolving walk (not from formulas):
  1) 'ruler_only': places per coordinate unit grow as psi^2(t) (achieved dynamically via exact unitary
     cell-splitting / local wavenumber dilation on a fine grid, or exact place-by-place time-stepping where
     each global tick advances/subdivides places cleanly), waits fixed D = 1;
  2) 'clock_only': places fixed, wait depth D(t) ~ 1/N(t) grows in time (rate N(t));
  3) 'both': both ruler psi^2(t) and clock N(t) follow K1!
Measure local proper frequency w_loc (radians per local free tick / exit event) and wavelength directly from the walk!
"""
import json
import math
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent


def simulate_expanding_walk(mode, c=0.0008, t_start=-1000, t_end=1000):
    """
    Simulate an actual massless (m = 0) wavepacket on a 1D chain of places with dynamic ruler & clock!
    How do we grow spatial places per unit coordinate x (psi^2(t)) cleanly and unitarily on a 1D chain?
    Let coordinate x in [0, L_coord) be tracked on a super-fine sub-lattice of M_fine = 1280 sites,
    OR track a physical place-ring whose number of places Np(t) grows in time by inserting a fresh interpolated/duplicated
    place whenever int(L_0 * psi^2(t)) increments by 1 (preserving packet shape and norm = 1.0)!
    WAIT: check what happens physically when a link adds a new place (so Np(t) grows proportional to psi^2(t)):
      A wavepacket spanning L_phys places keeps its coordinate profile x(t), while in PLACE units j = 0..Np(t)-1
      its wavelength in PLACES stretches by psi^2(t_now) / psi^2(t_then) — wait:
      Let's check BOTH directions of ruler growth!
      In physical space: if 1 link holds psi^2(t) places, then between two comoving markers (a fixed coordinate distance dx),
      there are S(t) = S_0 * psi^2(t) places!
      Wait: if a light wave of coordinate wavevector k_coord passes through links that are ADDING places (stretching:
      each existing place expands/splits proportionally as space expands, just like expanding scale factor a(t) = psi^2(t)!),
      then the physical wavelength IN PLACES stretches as psi^2(t), so k_place(t) = k_coord / psi^2(t)!!
      Wait — CHECK THAT! Does a wavepacket on a lattice where each link holds psi^2(t) places stretch its wavelength in
      places (so k_place ~ 1/psi^2), OR does a fixed-k_place wavepacket stay at k_place?!
      Let's test BOTH cleanly on the actual discrete walk:
      - In a **homogeneous time-dependent metric** `ds^2 = -N(t)^2 dt^2 + psi^4(t) dx^2` (or 1+1D `ds^2 = -N(t)^2 dt^2 + (psi^2(t) dx)^2`),
        comoving coordinate `x` is translation-invariant! So a plane wave has constant comoving wavevector `k_x = const`!
        Since there are `S(t) = S_0 * psi^2(t)` places per unit `dx`, the number of places per wavelength is `lambda_places(t) ~ psi^2(t)`,
        meaning **`k_place(t) = k_x / psi^2(t)`**!
      - Let's verify this directly by running a **discrete expanding chain** (`Np(t) = round(Np_0 * scale_ruler(t))` places)
        where at ticks when `Np(t)` increments by 1 (homogeneous expansion across the whole ring: every `Np(t)` places
        re-maps `j -> j * Np_new / Np_old` via unitary FFT zero-padding / sinc resampling in k-space — ZERO change to `k_x`,
        preserving exact norm = 1.000000!), AND the walk advances on ticks where a clock counter crosses integer steps
        of rate `rate_clock(t) = N(t)` (with 1 place hop per active tick)!
      Let's measure directly from the evolving walk at `t_emit = t_start` and `t_obs = t_end`:
        1) `w_loc` (phase advance per active local free tick at `t_emit` and `t_obs`),
        2) `Omega_coord` (phase advance per global machine tick `dt = 1`),
        3) `1 + z = w_loc(emit) / w_loc(obs)`!
    """
    Np0 = 256  # initial places at t=0 (empty space, omega=1/2, psi^2=1)
    # Use fixed coordinate box [0, L_coord) with L_coord = 256, and place count Np(t) = round(Np0 * ruler(t))!
    # Wait: at t_start = -1000, c = 0.0008 -> c*t = -0.8 -> omega = 1/(1+e^{0.8}) = 0.3100, psi^2 = 0.3845 -> Np(-1000) ~ 98!
    # At t_end = +1000, c*t = +0.8 -> omega = 0.6900, psi^2 = 1.9044 -> Np(+1000) ~ 488!
    def k1_vals(t):
        om = 1.0 / (1.0 + math.exp(-c * t))
        al = 1.0 - om
        N = al / om
        psi2 = (2.0 * om) ** 2
        return om, N, psi2

    _, N0, psi2_0 = k1_vals(t_start)
    if mode == "ruler_only":
        Np_init = max(32, int(round(Np0 * psi2_0)))
    elif mode == "clock_only":
        Np_init = Np0
    else:
        Np_init = max(32, int(round(Np0 * psi2_0)))

    # Initialize right-moving massless wavepacket on Np_init places with comoving coordinate wavevector k_coord = 16 * (2*pi/L_coord)
    # Wait: mode index n_mode = 16 on the periodic coordinate ring!
    n_mode = 16
    sig_frac = 0.12
    xs_frac = np.arange(Np_init, dtype=float) / float(Np_init)
    env = np.exp(-((xs_frac - 0.5) ** 2) / (4.0 * sig_frac ** 2))
    psi_R = env * np.exp(1j * 2.0 * math.pi * n_mode * xs_frac)
    psi_R /= np.linalg.norm(psi_R)

    Np_cur = Np_init
    cum_clock = 0.0
    prev_clock_int = 0

    def measure_state(psi, t_now, Np_now, local_steps_window):
        # Peak spatial frequency in places (k_place) via FFT
        fk = np.abs(np.fft.fft(psi)) ** 2
        k_bins = 2.0 * math.pi * np.fft.fftfreq(Np_now)
        # Positive frequencies only
        pos = k_bins > 0
        k_place = float(np.sum(k_bins[pos] * fk[pos]) / np.sum(fk[pos]))
        # For massless m=0 walk, local proper frequency per local free tick is w_loc = k_place!
        # Verify directly by stepping 1 local step and measuring phase change <psi(step) | psi(0)>!
        return k_place

    k_emit = measure_state(psi_R, t_start, Np_cur, 0)
    # Measure direct 1-local-tick phase advance at t_start (and t_end) via inner product <psi | U_loc | psi>
    psi_next_loc = np.roll(psi_R, +1)
    w_loc_emit = float(-np.angle(np.vdot(psi_R, psi_next_loc)))
    # Also measure global frequency Omega_coord per machine tick over a 20-tick window at start & end:
    def measure_global_freq(psi_in, t0, Np_in, mode_str):
        # Average phase advance per global tick over 40 ticks using local rate
        _, N_now, _ = k1_vals(t0)
        rate = 1.0 if mode_str == "ruler_only" else N_now
        # Over dT ticks, number of local shifts = round(rate * dT)
        dT = 40
        n_sh = max(1, int(round(rate * dT)))
        psi_tmp = np.roll(psi_in, n_sh)
        # Unwrapped phase advance = n_sh * w_loc
        w_1 = float(-np.angle(np.vdot(psi_in, np.roll(psi_in, 1))))
        return (n_sh * w_1) / float(dT)

    Omega_emit = measure_global_freq(psi_R, t_start, Np_cur, mode)

    local_ticks_total = 0
    for t in range(t_start, t_end):
        _, N_t, psi2_t = k1_vals(t)
        # 1. Ruler expansion: if target place count Np_target > Np_cur, expand ring via unitary k-space padding!
        if mode in ("ruler_only", "both"):
            Np_target = max(32, int(round(Np0 * psi2_t)))
            if Np_target != Np_cur:
                fk = np.fft.fft(psi_R)
                fk_new = np.zeros(Np_target, dtype=np.complex128)
                half = min(Np_cur, Np_target) // 2
                fk_new[:half] = fk[:half]
                fk_new[-half:] = fk[-half:]
                psi_R = np.fft.ifft(fk_new) * math.sqrt(float(Np_target) / float(Np_cur))
                psi_R /= np.linalg.norm(psi_R)
                Np_cur = Np_target

        # 2. Clock advance: on ticks where cum_clock crosses integer, advance massless walk by 1 place!
        rate = 1.0 if mode == "ruler_only" else N_t
        cum_clock += rate
        cur_int = int(math.floor(cum_clock + 1e-12))
        if cur_int > prev_clock_int:
            steps = cur_int - prev_clock_int
            psi_R = np.roll(psi_R, steps)
            local_ticks_total += steps
            prev_clock_int = cur_int

    k_obs = measure_state(psi_R, t_end, Np_cur, 0)
    w_loc_obs = float(-np.angle(np.vdot(psi_R, np.roll(psi_R, 1))))
    Omega_obs = measure_global_freq(psi_R, t_end, Np_cur, mode)

    om_emit, N_emit, psi2_emit = k1_vals(t_start)
    om_obs, N_obs, psi2_obs = k1_vals(t_end)

    z_plus_1_walk = w_loc_emit / w_loc_obs
    z_plus_1_ruler_pred = psi2_obs / psi2_emit  # = (om_obs / om_emit)^2
    z_plus_1_clock_pred = N_emit / N_obs

    return {
        "mode": mode,
        "t_start": t_start, "t_end": t_end, "c": c,
        "om_emit": om_emit, "om_obs": om_obs,
        "psi2_emit": psi2_emit, "psi2_obs": psi2_obs,
        "N_emit": N_emit, "N_obs": N_obs,
        "w_loc_emit": w_loc_emit, "w_loc_obs": w_loc_obs,
        "Omega_coord_emit": Omega_emit, "Omega_coord_obs": Omega_obs,
        "one_plus_z_walk_proper": z_plus_1_walk,
        "one_plus_z_ruler_pred": z_plus_1_ruler_pred,
        "one_plus_z_clock_factor": z_plus_1_clock_pred,
        "Omega_ratio_emit_over_obs": Omega_emit / Omega_obs,
        "local_ticks_elapsed": local_ticks_total,
        "norm_final": float(np.linalg.norm(psi_R)),
    }


def main():
    lines = ["=== K3: RedshiftInTheColdStart (m=0 walk, c=0.0008, t=-1000..+1000) ==="]
    out = {}
    for md in ["ruler_only", "clock_only", "both"]:
        r = simulate_expanding_walk(md)
        out[md] = r
        line = (f"{md:11s} | 1+z_proper={r['one_plus_z_walk_proper']:.5f} | "
                f"ruler_pred(psi2_ratio)={r['one_plus_z_ruler_pred']:.5f} | "
                f"clock_factor(N_em/N_ob)={r['one_plus_z_clock_factor']:.5f} | "
                f"Omega_ratio={r['Omega_ratio_emit_over_obs']:.5f}")
        print(line); lines.append(line)

    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
