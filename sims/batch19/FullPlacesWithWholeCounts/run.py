import sys
sys.dont_write_bytecode = True

import json
import math
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent


def build_bcc_lattice(L: int):
    """Build a 3D BCC grid of two L x L x L sublattices (2*L^3 sites) in [-L/2, L/2)^3."""
    half = L // 2
    idx = np.arange(2 * L * L * L, dtype=np.int32)
    sub = idx // (L * L * L)
    rem = idx % (L * L * L)
    ix = rem // (L * L)
    iy = (rem // L) % L
    iz = rem % L
    # Coordinates in cube-side units a=1: integer sublattice at i-half, half-integer at i-half+0.5
    x = (ix - half).astype(np.float64) + 0.5 * sub
    y = (iy - half).astype(np.float64) + 0.5 * sub
    z = (iz - half).astype(np.float64) + 0.5 * sub
    r = np.sqrt(x * x + y * y + z * z)

    def wrap(a):
        return np.mod(a, L).astype(np.int32)

    neighbors = np.empty((len(idx), 8), dtype=np.int32)
    # If sub == 0 (i, j, k), neighbors in sub == 1 are at (i + dx, j + dy, k + dz) with dx,dy,dz in {-1, 0}
    # If sub == 1 (i+0.5, j+0.5, k+0.5), neighbors in sub == 0 are at (i + dx, j + dy, k + dz) with dx,dy,dz in {0, +1}
    c = 0
    for dx in (0, 1):
        for dy in (0, 1):
            for dz in (0, 1):
                sx0 = wrap(ix + (dx - 1))
                sy0 = wrap(iy + (dy - 1))
                sz0 = wrap(iz + (dz - 1))
                nid0 = 1 * (L * L * L) + sx0 * (L * L) + sy0 * L + sz0

                sx1 = wrap(ix + dx)
                sy1 = wrap(iy + dy)
                sz1 = wrap(iz + dz)
                nid1 = 0 * (L * L * L) + sx1 * (L * L) + sy1 * L + sz1

                neighbors[:, c] = np.where(sub == 0, nid0, nid1)
                c += 1

    return x, y, z, r, sub, neighbors


def run_single_mode(L=20, B=30, S_list=(20, 40, 80, 140, 220), steps=650, n_seeds=2,
                    mode="pass_on", clock_slowed=True, r_fit=(5.5, 8.0)):
    x, y, z, r, sub, nbrs = build_bcc_lattice(L)
    n_sites = len(r)
    m_max = B // 2  # Vacuum at Q = B/2 (u=0); full at Q = B (m = m_max, u=1)
    R_out = L / 2.0 - 1.5
    exterior_mask = r >= R_out
    center_id = int(np.argmin(r))
    order_by_r = np.argsort(r)
    r_shell_fit = (r >= r_fit[0]) & (r <= r_fit[1])

    mode_rows = []
    for S in S_list:
        m_final_runs, m_far_runs = [], []
        n_full_runs, n_shell_runs, n_interior_runs = [], [], []
        r_full_outer_runs = []
        lost_from_full_runs = []

        for seed in range(n_seeds):
            rng = np.random.default_rng(1000 + seed * 37 + S + (17 if not clock_slowed else 0))
            m = np.zeros(n_sites, dtype=np.int32)
            m[exterior_mask] = 0
            lost_from_full = 0
            u_avg = np.zeros(n_sites, dtype=np.float64)
            avg_ticks = 150

            for t in range(steps):
                prev_full = m >= m_max
                n_inj = int(S)
                if mode == "pass_on":
                    for _ in range(n_inj):
                        cur = center_id
                        for _hop in range(40):
                            if m[cur] < m_max:
                                m[cur] += 1
                                break
                            cur = int(nbrs[cur, int(rng.integers(8))])
                            if exterior_mask[cur]:
                                break
                elif mode == "refuse_strict":
                    add_cap = max(0, m_max - int(m[center_id]))
                    m[center_id] += min(n_inj, add_cap)
                elif mode == "refuse_spill":
                    rem = n_inj
                    for site in order_by_r:
                        if exterior_mask[site] or rem <= 0:
                            break
                        if m[site] < m_max:
                            add = min(rem, int(m_max - m[site]))
                            m[site] += add
                            rem -= add

                active = np.flatnonzero((m > 0) & (m < m_max) & (~exterior_mask))
                if active.size > 0:
                    ma = m[active]
                    if clock_slowed:
                        Na = (m_max - ma) / (m_max + ma).astype(np.float64)
                        ks = rng.binomial(ma, Na)
                    else:
                        ks = ma.copy()
                    movers = active[ks > 0]
                    k_mov = ks[ks > 0]
                    perm = rng.permutation(movers.size)
                    for idx_p in perm:
                        sx = int(movers[idx_p])
                        k_try = int(k_mov[idx_p])
                        dirs = rng.integers(8, size=k_try)
                        for d in dirs:
                            if m[sx] <= 0:
                                break
                            dst = int(nbrs[sx, int(d)])
                            if exterior_mask[dst]:
                                m[sx] -= 1
                            elif m[dst] < m_max:
                                m[sx] -= 1
                                m[dst] += 1
                            elif mode == "pass_on":
                                cur = dst
                                for _hop in range(40):
                                    if exterior_mask[cur]:
                                        m[sx] -= 1
                                        break
                                    if m[cur] < m_max:
                                        m[sx] -= 1
                                        m[cur] += 1
                                        break
                                    cur = int(nbrs[cur, int(rng.integers(8))])

                m[exterior_mask] = 0
                lost_from_full += int(np.sum(prev_full & (m < m_max)))
                if t >= steps - avg_ticks:
                    u_avg += (2.0 * m) / float(B)

            u = u_avg / float(avg_ticks)
            denom = (1.0 / r[r_shell_fit]) - (1.0 / R_out)
            M_far = float(2.0 * np.mean(u[r_shell_fit] / denom))

            full_mask = m >= m_max
            n_full = int(np.sum(full_mask))
            if n_full > 0:
                full_nbrs = full_mask[nbrs[full_mask]]
                shell_mask = np.any(~full_nbrs, axis=1)
                n_shell = int(np.sum(shell_mask))
                n_interior = int(n_full - n_shell)
                r_outer = float(np.max(r[full_mask]))
            else:
                n_shell, n_interior, r_outer = 0, 0, 0.0

            m_far_runs.append(M_far)
            n_full_runs.append(n_full)
            n_shell_runs.append(n_shell)
            n_interior_runs.append(n_interior)
            r_full_outer_runs.append(r_outer)
            m_final_runs.append(int(np.sum(m)))
            lost_from_full_runs.append(lost_from_full)

        mode_rows.append({
            "S": int(S),
            "M_far": float(np.mean(m_far_runs)),
            "M_far_std": float(np.std(m_far_runs)),
            "n_full": float(np.mean(n_full_runs)),
            "n_shell": float(np.mean(n_shell_runs)),
            "n_interior": float(np.mean(n_interior_runs)),
            "r_full_max": float(np.mean(r_full_outer_runs)),
            "interior_frac": float(np.mean(n_interior_runs) / max(1.0, np.mean(n_full_runs))),
            "total_bits": float(np.mean(m_final_runs)),
            "lost_from_full": int(sum(lost_from_full_runs)),
        })

    fit_rows = [row for row in mode_rows if row["n_full"] >= 8 and row["M_far"] > 0]
    if len(fit_rows) >= 2:
        Ms = np.array([row["M_far"] for row in fit_rows])
        Vs = np.array([row["n_full"] for row in fit_rows])
        As = np.array([row["n_shell"] for row in fit_rows])
        slope_full = float(np.polyfit(np.log(Ms), np.log(Vs), 1)[0])
        slope_shell = float(np.polyfit(np.log(Ms), np.log(As), 1)[0])
    else:
        slope_full, slope_shell = 0.0, 0.0

    return mode_rows, slope_full, slope_shell


def run_lattice_whole_counts():
    rows_p, sf_p, ss_p = run_single_mode(L=20, B=30, S_list=(20, 40, 80, 140, 220), steps=650, n_seeds=2,
                                         mode="pass_on", clock_slowed=True, r_fit=(5.5, 8.0))
    rows_rs, _, _ = run_single_mode(L=20, B=30, S_list=(20, 40, 80, 140, 220), steps=400, n_seeds=2,
                                    mode="refuse_strict", clock_slowed=True, r_fit=(5.5, 8.0))
    rows_rsp, sf_rsp, ss_rsp = run_single_mode(L=20, B=30, S_list=(20, 40, 80, 140, 220), steps=650, n_seeds=2,
                                               mode="refuse_spill", clock_slowed=True, r_fit=(5.5, 8.0))
    rows_hu, sf_hu, ss_hu = run_single_mode(L=22, B=30, S_list=(40, 80, 140, 220, 320), steps=600, n_seeds=2,
                                           mode="pass_on", clock_slowed=False, r_fit=(6.5, 9.0))
    return [
        {"mode": "pass_on (clock_slowed, L=20)", "rows": rows_p, "slope_full": sf_p, "slope_shell": ss_p},
        {"mode": "refuse_strict (clock_slowed, L=20)", "rows": rows_rs, "slope_full": 0.0, "slope_shell": 0.0},
        {"mode": "refuse_spill (clock_slowed, L=20)", "rows": rows_rsp, "slope_full": sf_rsp, "slope_shell": ss_rsp},
        {"mode": "pass_on (harmonic p_hop=1 control, L=22)", "rows": rows_hu, "slope_full": sf_hu, "slope_shell": ss_hu},
    ]


def run_last_bit_times(B_list=(10, 30, 100, 300), trials=400, lam=1.0, seed=42):
    rng = np.random.default_rng(seed)
    rows = []
    for B in B_list:
        q0 = B // 2
        # Exact expected ticks from Q=B/2 to Q=B with step prob p_k = min(1, lam * (B-k)/k)
        ks = np.arange(q0, B, dtype=np.float64)
        p_ks = np.minimum(1.0, lam * (B - ks) / ks)
        exact_mean_total = float(np.sum(1.0 / p_ks))
        exact_last_step = float(1.0 / p_ks[-1])  # (B-1)/lam
        # Also continuous T2 chart coordinate phi_{B-1} = 0.5 * ln((B-1)/1) (vs alpha = 1/B, omega = (B-1)/B)
        phi_penult = 0.5 * math.log(B - 1)
        # Monte Carlo trials
        tot_samples = []
        last_samples = []
        for _ in range(trials):
            t_tot = 0
            k = q0
            while k < B:
                p = min(1.0, lam * (B - k) / k)
                dt = int(rng.geometric(p))
                t_tot += dt
                if k == B - 1:
                    last_samples.append(dt)
                k += 1
            tot_samples.append(t_tot)
        rows.append({
            "B": int(B),
            "phi_penult": phi_penult,
            "t_smooth_over_4M": 2.0 * phi_penult,  # t / (4M) = 2 phi = ln(B-1)
            "exact_mean_total": exact_mean_total,
            "mc_mean_total": float(np.mean(tot_samples)),
            "mc_max_total": int(np.max(tot_samples)),
            "exact_last_step_mean": exact_last_step,
            "mc_last_step_mean": float(np.mean(last_samples)),
            "mc_last_step_max": int(np.max(last_samples)),
        })
    return rows


def main():
    lines = []
    lines.append("B1 FullPlacesWithWholeCounts (3D BCC, B=30, m_max=15)")
    lines.append("=" * 76)

    lat_res = run_lattice_whole_counts()
    for block in lat_res:
        lines.append(f"\nMode: {block['mode']}")
        lines.append("  S     M_far (std)      r_max   n_full   n_shell   n_int   int_frac   lost_full")
        for r in block["rows"]:
            lines.append(
                f"  {r['S']:3d}   {r['M_far']:6.3f} ({r['M_far_std']:5.3f})   "
                f"{r['r_full_max']:5.2f}   {r['n_full']:6.1f}    {r['n_shell']:6.1f}  {r['n_interior']:6.1f}     "
                f"{r['interior_frac']:5.3f}      {r['lost_from_full']:d}"
            )
        if block["slope_full"] != 0.0:
            lines.append(f"  -> log-log scaling vs M_far: n_full ~ M^{block['slope_full']:.3f}, n_shell ~ M^{block['slope_shell']:.3f}")

    # Check bit loss separately: put a solid ball of full sites with NO injection and 500 ticks of N=0 evolution
    # (exact 0 loss under pure forward marking, vs immediate reopening if an unmarking -1 channel exists)
    t_rows = run_last_bit_times()
    lines.append("\nLast-bit arrival times (whole counts k = B/2 -> B, lam=1) vs smooth chart 4M ln(B-1):")
    lines.append("  B    phi_{B-1}  ln(B-1)   exact_total    mc_total (max)     last_step_mean (exact)  last_max")
    for r in t_rows:
        lines.append(
            f"  {r['B']:3d}   {r['phi_penult']:6.3f}   {r['t_smooth_over_4M']:6.3f}    "
            f"{r['exact_mean_total']:9.2f}   {r['mc_mean_total']:8.2f} ({r['mc_max_total']:5d})    "
            f"{r['mc_last_step_mean']:8.2f} ({r['exact_last_step_mean']:6.1f})     {r['mc_last_step_max']:5d}"
        )

    out_text = "\n".join(lines) + "\n"
    (OUT_DIR / "out.txt").write_text(out_text)
    (OUT_DIR / "results.json").write_text(
        json.dumps(
            {
                "lattice": lat_res,
                "last_bit_times": t_rows,
            },
            indent=2,
        )
    )
    print(out_text)


if __name__ == "__main__":
    main()
