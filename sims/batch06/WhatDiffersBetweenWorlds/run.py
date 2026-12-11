"""A5 WhatDiffersBetweenWorlds: coupled W-world symplectic leapfrog N-body chaos and CM-wandering toy."""
import json
import time
import numpy as np


def make_plummer(n_part, a=1.0, seed=42):
    rng = np.random.default_rng(seed)
    u = rng.uniform(1e-6, 0.996, size=n_part)
    r = a / np.sqrt(u ** (-2.0 / 3.0) - 1.0)
    # Clip extreme outliers beyond 10a so single-world r_90 is clean and timestep stays uniform
    r = np.minimum(r, 8.0 * a)
    cos_t = rng.uniform(-1.0, 1.0, size=n_part)
    sin_t = np.sqrt(1.0 - cos_t ** 2)
    phi = rng.uniform(0.0, 2.0 * np.pi, size=n_part)
    pos = np.column_stack([r * sin_t * np.cos(phi), r * sin_t * np.sin(phi), r * cos_t])

    # Rejection sampling for Plummer velocity distribution: g(q) = q^2 (1 - q^2)^(7/2)
    vel = np.zeros((n_part, 3))
    v_esc = np.sqrt(2.0 / np.sqrt(r ** 2 + a ** 2))
    g_max = 0.092
    for i in range(n_part):
        while True:
            q = rng.uniform(0.0, 1.0)
            y = rng.uniform(0.0, g_max)
            if y < (q ** 2) * ((1.0 - q ** 2) ** 3.5):
                vmag = q * v_esc[i]
                ct = rng.uniform(-1.0, 1.0)
                st = np.sqrt(1.0 - ct ** 2)
                ph = rng.uniform(0.0, 2.0 * np.pi)
                vel[i] = [vmag * st * np.cos(ph), vmag * st * np.sin(ph), vmag * ct]
                break

    pos -= np.mean(pos, axis=0)
    vel -= np.mean(vel, axis=0)
    return pos, vel


def compute_accel_and_U(pos_all, W_pair, m_p, eps2, need_U=False):
    """BLAS-vectorized softened Newtonian acceleration and exact coupled potential energy."""
    sq = np.sum(pos_all ** 2, axis=1)
    r2 = np.maximum(sq[:, None] + sq[None, :] - 2.0 * (pos_all @ pos_all.T), 0.0) + eps2
    inv_r = 1.0 / np.sqrt(r2)
    np.fill_diagonal(inv_r, 0.0)
    inv_r3 = inv_r / r2

    weights = W_pair * m_p * inv_r3
    # sum_j weights[i, j] * (x_j - x_i) = weights @ pos_all - row_sum * pos_all
    acc = (weights @ pos_all) - np.sum(weights, axis=1, keepdims=True) * pos_all
    U = -0.5 * (m_p ** 2) * float(np.sum(W_pair * inv_r)) if need_U else 0.0
    return acc, U


def radial_quantiles(pos, center):
    dists = np.linalg.norm(pos - center[None, :], axis=1)
    return float(np.percentile(dists, 50)), float(np.percentile(dists, 90))


def run_coupled_sim(n_part, n_worlds, w_cross, dt_factor=0.015, n_tdyn=20.0,
                    pert_sigma=1e-4, cm_kick=0.0, seed=101):
    m_p = 1.0 / n_part
    eps = 0.25
    eps2 = eps ** 2
    pos0, vel0 = make_plummer(n_part, a=1.0, seed=42)

    r_h0 = float(np.percentile(np.linalg.norm(pos0, axis=1), 50))
    m_eff = 1.0 + (n_worlds - 1) * w_cross
    t_dyn = np.sqrt((r_h0 ** 3) / m_eff)

    C_mat = np.full((n_worlds, n_worlds), float(w_cross))
    np.fill_diagonal(C_mat, 1.0)
    world_idx = np.repeat(np.arange(n_worlds), n_part)
    W_pair = C_mat[np.ix_(world_idx, world_idx)]

    rng = np.random.default_rng(seed)
    pos_list = []
    vel_list = []
    for a in range(n_worlds):
        p = pos0 + rng.normal(0.0, pert_sigma, size=pos0.shape)
        p -= np.mean(p, axis=0)
        pos_list.append(p)
        vel_list.append(vel0.copy())
    pos_all = np.vstack(pos_list)
    vel_all = np.vstack(vel_list)

    # Exact virial scaling: set initial kinetic energy K = 0.5 * |U| in coupled potential
    acc, U0 = compute_accel_and_U(pos_all, W_pair, m_p, eps2, need_U=True)
    K_raw = 0.5 * m_p * float(np.sum(vel_all ** 2))
    v_scale = np.sqrt(0.5 * abs(U0) / K_raw)
    vel_all *= v_scale

    # Add optional opposite CM velocity kick between worlds (zero net global momentum)
    if cm_kick > 0.0:
        v_rms = np.sqrt(np.mean(np.sum(vel_all[:n_part] ** 2, axis=1)))
        dirs = np.array([[1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0],
                         [0, 0, 1], [0, 0, -1], [1, 1, 0], [-1, -1, 0]], dtype=float)
        kicks = dirs[:n_worlds]
        kicks -= np.mean(kicks, axis=0)
        kicks = kicks / (np.linalg.norm(kicks, axis=1, keepdims=True) + 1e-12) * (cm_kick * v_rms)
        for a in range(n_worlds):
            vel_all[a * n_part:(a + 1) * n_part] += kicks[a]

    # Recompute exact t=0 energy and acceleration
    acc, U0 = compute_accel_and_U(pos_all, W_pair, m_p, eps2, need_U=True)
    K0 = 0.5 * m_p * float(np.sum(vel_all ** 2))
    E0 = K0 + U0

    dt = dt_factor * t_dyn
    n_steps = int(round(n_tdyn / dt_factor))
    sample_every = max(1, n_steps // 100)

    times_tdyn = []
    delta_r_hist = []
    cm_sep_hist = []
    r50_sum_hist = []
    r90_sum_hist = []
    r50_one_hist = []
    r90_one_hist = []
    max_rel_dE = 0.0

    for step in range(n_steps + 1):
        if step % sample_every == 0:
            K = 0.5 * m_p * float(np.sum(vel_all ** 2))
            _, U = compute_accel_and_U(pos_all, W_pair, m_p, eps2, need_U=True)
            rel_dE = abs((K + U) - E0) / abs(E0)
            if rel_dE > max_rel_dE:
                max_rel_dE = rel_dE

            pos_w = pos_all.reshape(n_worlds, n_part, 3)
            # (a) pairwise particle separation across worlds
            pair_dr2 = []
            pair_cm2 = []
            cms = np.mean(pos_w, axis=1)  # (W, 3)
            for a in range(n_worlds):
                for b in range(a + 1, n_worlds):
                    pair_dr2.append(np.mean(np.sum((pos_w[a] - pos_w[b]) ** 2, axis=1)))
                    pair_cm2.append(float(np.sum((cms[a] - cms[b]) ** 2)))
            delta_r = np.sqrt(float(np.mean(pair_dr2)))
            cm_sep = np.sqrt(float(np.mean(pair_cm2)))

            # (c) single-world vs summed density radial extents
            global_cm = np.mean(pos_all, axis=0)
            r50_sum, r90_sum = radial_quantiles(pos_all, global_cm)
            r50_ones = []
            r90_ones = []
            for a in range(n_worlds):
                r50_a, r90_a = radial_quantiles(pos_w[a], cms[a])
                r50_ones.append(r50_a)
                r90_ones.append(r90_a)

            times_tdyn.append(step * dt_factor)
            delta_r_hist.append(delta_r / r_h0)
            cm_sep_hist.append(cm_sep / r_h0)
            r50_sum_hist.append(r50_sum / r_h0)
            r90_sum_hist.append(r90_sum / r_h0)
            r50_one_hist.append(float(np.mean(r50_ones)) / r_h0)
            r90_one_hist.append(float(np.mean(r90_ones)) / r_h0)

        if step == n_steps:
            break

        # Symplectic Velocity-Verlet (Kick-Drift-Kick)
        vel_all += 0.5 * dt * acc
        pos_all += dt * vel_all
        acc, _ = compute_accel_and_U(pos_all, W_pair, m_p, eps2, need_U=False)
        vel_all += 0.5 * dt * acc

    times = np.array(times_tdyn)
    drs = np.array(delta_r_hist)
    cms_arr = np.array(cm_sep_hist)

    # Fit Lyapunov exponent on exponential growth window 3*delta_r(0) < delta_r < 0.25
    win = (drs > 3.0 * drs[0]) & (drs < 0.25)
    lyap_tdyn = None
    if np.sum(win) >= 4:
        slope, _ = np.polyfit(times[win], np.log(drs[win]), 1)
        lyap_tdyn = float(slope)
    else:
        # Fallback: take earliest window up to first 0.5 crossing
        sat_idx = np.where(drs >= 0.5)[0]
        end_idx = int(sat_idx[0]) if len(sat_idx) > 0 else len(drs) // 2
        if end_idx >= 3:
            slope, _ = np.polyfit(times[:end_idx], np.log(drs[:end_idx]), 1)
            lyap_tdyn = float(slope)

    sat_hits = np.where(drs >= 0.5)[0]
    t_sat = float(times[sat_hits[0]]) if len(sat_hits) > 0 else None

    tail = times >= 12.0
    return {
        "N_per_world": n_part,
        "W": n_worlds,
        "w_cross": w_cross,
        "cm_kick": cm_kick,
        "r_h0": r_h0,
        "t_dyn": float(t_dyn),
        "max_rel_dE": float(max_rel_dE),
        "lyapunov_per_tdyn": lyap_tdyn,
        "t_sat_0p5_rh_tdyn": t_sat,
        "delta_r_over_rh_initial": float(drs[0]),
        "delta_r_over_rh_final_mean": float(np.mean(drs[tail])),
        "cm_sep_over_rh_final_mean": float(np.mean(cms_arr[tail])),
        "cm_sep_over_rh_max": float(np.max(cms_arr)),
        "r50_one_over_rh0_late": float(np.mean(np.array(r50_one_hist)[tail])),
        "r50_sum_over_rh0_late": float(np.mean(np.array(r50_sum_hist)[tail])),
        "r90_one_over_rh0_late": float(np.mean(np.array(r90_one_hist)[tail])),
        "r90_sum_over_rh0_late": float(np.mean(np.array(r90_sum_hist)[tail])),
        "r50_ratio_sum_over_one": float(np.mean(np.array(r50_sum_hist)[tail]) / np.mean(np.array(r50_one_hist)[tail])),
        "r90_ratio_sum_over_one": float(np.mean(np.array(r90_sum_hist)[tail]) / np.mean(np.array(r90_one_hist)[tail])),
        "samples": {
            "t_tdyn": [round(float(x), 3) for x in times[::5]],
            "delta_r_over_rh": [round(float(x), 5) for x in drs[::5]],
            "cm_sep_over_rh": [round(float(x), 5) for x in cms_arr[::5]],
        },
    }


def main():
    t0 = time.time()
    n_part = 120
    sweep_w = [run_coupled_sim(n_part, 4, w, pert_sigma=1e-4, cm_kick=0.0)
               for w in [0.0, 0.05, 0.20, 0.36, 1.0]]
    sweep_W = [run_coupled_sim(n_part, W, 0.36, pert_sigma=1e-4, cm_kick=0.0)
               for W in [2, 4, 8]]
    kick_runs = [run_coupled_sim(n_part, 4, w, pert_sigma=1e-4, cm_kick=0.05)
                 for w in [0.0, 0.05, 0.36]]

    max_dE_all = max(r["max_rel_dE"] for r in sweep_w + sweep_W + kick_runs)
    assert max_dE_all < 5e-3, f"Energy drift too high: {max_dE_all}"

    out = {
        "sweep_w_W4_zero_kick": sweep_w,
        "sweep_W_w036_zero_kick": sweep_W,
        "cm_kick_0p05vrms_W4": kick_runs,
        "max_rel_dE_all": max_dE_all,
        "elapsed_sec": round(time.time() - t0, 2),
    }
    with open("sims/batch6/WhatDiffersBetweenWorlds/results.json", "w") as f:
        json.dump(out, f, indent=2)

    print(f"WhatDiffersBetweenWorlds OK ({out['elapsed_sec']}s, max|dE/E0|={max_dE_all:.2e})")
    print("=== W=4, zero kick ===")
    for r in sweep_w:
        print(f"  w={r['w_cross']:.2f}: lyap={r['lyapunov_per_tdyn']:.3f}/tdyn, t_sat={r['t_sat_0p5_rh_tdyn']}, "
              f"dr_fin={r['delta_r_over_rh_final_mean']:.3f}, cm_fin={r['cm_sep_over_rh_final_mean']:.4f}, "
              f"r50_sum/one={r['r50_ratio_sum_over_one']:.4f}, r90_sum/one={r['r90_ratio_sum_over_one']:.4f}")
    print("=== w=0.36, varying W ===")
    for r in sweep_W:
        print(f"  W={r['W']}: lyap={r['lyapunov_per_tdyn']:.3f}/tdyn, t_sat={r['t_sat_0p5_rh_tdyn']}, "
              f"cm_fin={r['cm_sep_over_rh_final_mean']:.4f}, r50_sum/one={r['r50_ratio_sum_over_one']:.4f}")
    print("=== W=4, cm_kick=0.05 v_rms ===")
    for r in kick_runs:
        print(f"  w={r['w_cross']:.2f}: cm_max={r['cm_sep_over_rh_max']:.4f}, cm_fin={r['cm_sep_over_rh_final_mean']:.4f}, "
              f"r50_sum/one={r['r50_ratio_sum_over_one']:.4f}, r90_sum/one={r['r90_ratio_sum_over_one']:.4f}")


if __name__ == "__main__":
    main()
