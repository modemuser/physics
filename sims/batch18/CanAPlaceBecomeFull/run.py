"""B4 CanAPlaceBecomeFull: 3D BCC lattice dynamics with capacity B, 3 caps, Batch 17 (f) & Batch 16 rules."""
import sys
sys.dont_write_bytecode = True

import json
import math
import numpy as np

OUT = {}
B = 30.0
L = 16  # 2 * 16^3 = 8192 BCC vertices; center at (0, 8, 8, 8)
c = L // 2

idx = np.arange(L, dtype=np.float64)
ii, jj, kk = np.meshgrid(idx, idx, idx, indexing='ij')
r0 = np.sqrt((ii - c)**2 + (jj - c)**2 + (kk - c)**2)
r1 = np.sqrt((ii + 0.5 - c)**2 + (jj + 0.5 - c)**2 + (kk + 0.5 - c)**2)
R_grid = np.stack([r0, r1], axis=0)
R_bound = L / 2.0 - 1.5
boundary_mask = R_grid >= R_bound

def bcc_neighbor_sum(arr):
    a0, a1 = arr[0], arr[1]
    s0 = np.zeros_like(a0)
    s1 = np.zeros_like(a1)
    for dx in (0, 1):
        for dy in (0, 1):
            for dz in (0, 1):
                s0 += np.roll(np.roll(np.roll(a1, dx, axis=0), dy, axis=1), dz, axis=2)
                s1 += np.roll(np.roll(np.roll(a0, -dx, axis=0), -dy, axis=1), -dz, axis=2)
    return np.stack([s0, s1], axis=0)

def bcc_distribute_to_neighbors(flow):
    return 0.125 * bcc_neighbor_sum(flow)

def run_continuum_bcc(rule, cap, clock_mode, start_mode='vacuum', lam=10.0, n_steps=1200):
    """Continuous-count BCC lattice dynamics with supercritical source lam=10.0 (B=30).
    rule: 'f' (Batch 17 universal) or 'n16' (Batch 16 alpha-proportional)
    cap: 'refuse', 'reflect', 'pass_on'
    clock_mode: 'unslowed', 'slow_mark_only', 'slow_all', 'slow_link_min'
    start_mode: 'empty' (alpha=1, Q=0) or 'vacuum' (alpha=1/2, Q=B/2)
    """
    Q_bg = 0.0 if start_mode == 'empty' else 0.5 * B
    Q = np.full((2, L, L, L), Q_bg, dtype=np.float64)
    hit_full_tick = None
    gaps = []
    times = []
    D = 0.5
    for t in range(1, n_steps + 1):
        Q_safe = np.maximum(Q, 1e-12)
        N_loc = np.where(Q <= 0.5 * B, 1.0, (B - Q) / Q_safe)
        N_loc = np.clip(N_loc, 0.0, 1.0)
        alpha_loc = np.clip((B - Q) / B, 0.0, 1.0)

        mark_mult = N_loc[0, c, c, c] if clock_mode in ('slow_mark_only', 'slow_all', 'slow_link_min') else 1.0
        if rule == 'f':
            dm = lam * mark_mult
        else:
            dm = lam * alpha_loc[0, c, c, c] * mark_mult

        e = Q - Q_bg
        if clock_mode == 'slow_link_min':
            # Symmetric slowed link: flux between x and y slowed by N(x)*N(y) (so arriving at near-full y slows by N(y)!)
            # Note: using geometric/product conductance D * N(x) * N(y) * (e[y] - e[x]) / 8
            # Conserves flux AND slows arrival into a nearly-full place by N(y)!
            s0, s1 = np.zeros_like(e[0]), np.zeros_like(e[1])
            a0, a1, n0, n1 = e[0], e[1], N_loc[0], N_loc[1]
            for dx in (0, 1):
                for dy in (0, 1):
                    for dz in (0, 1):
                        nb_a1 = np.roll(np.roll(np.roll(a1, dx, axis=0), dy, axis=1), dz, axis=2)
                        nb_n1 = np.roll(np.roll(np.roll(n1, dx, axis=0), dy, axis=1), dz, axis=2)
                        s0 += n0 * nb_n1 * (nb_a1 - a0)
                        nb_a0 = np.roll(np.roll(np.roll(a0, -dx, axis=0), -dy, axis=1), -dz, axis=2)
                        nb_n0 = np.roll(np.roll(np.roll(n0, -dx, axis=0), -dy, axis=1), -dz, axis=2)
                        s1 += n1 * nb_n0 * (nb_a0 - a1)
            Q_next = Q + (D / 8.0) * np.stack([s0, s1], axis=0)
        else:
            hop_rate = N_loc if clock_mode == 'slow_all' else np.ones_like(Q)
            out_flow = D * hop_rate * e

            if cap in ('refuse', 'reflect'):
                not_full = (Q < B - 1e-15).astype(np.float64)
                open_nbrs = bcc_neighbor_sum(not_full)
                inflow = not_full * bcc_distribute_to_neighbors(out_flow)
                actual_out = out_flow * (open_nbrs / 8.0)
                Q_next = Q + inflow - actual_out
            else:
                inflow = bcc_distribute_to_neighbors(out_flow)
                Q_next = Q + inflow - out_flow

        Q_next[0, c, c, c] += dm

        if cap in ('refuse', 'reflect'):
            Q_next = np.minimum(Q_next, B)
        else:
            for _ in range(8):
                over = np.maximum(0.0, Q_next - B)
                if np.max(over) < 1e-15:
                    break
                Q_next = np.minimum(Q_next, B) + bcc_distribute_to_neighbors(over)
                Q_next[boundary_mask] = Q_bg
            Q_next = np.minimum(Q_next, B)

        Q_next[boundary_mask] = Q_bg
        Q = Q_next

        max_Q = float(np.max(Q))
        gap = B - max_Q
        if hit_full_tick is None and gap <= 0.0:
            hit_full_tick = t
        if t in (1, 2, 5, 10, 20, 50, 100, 200, 400, 600, 800, 1000, 1200):
            gaps.append(gap)
            times.append(t)

    law = 'reached_full'
    if hit_full_tick is None:
        ts = np.array(times, dtype=float)
        gs = np.array(gaps, dtype=float)
        g_tail = gs[-4:]
        rel_change = abs(g_tail[-1] - g_tail[0]) / max(1e-12, g_tail[-1])
        if rel_change < 1e-3:
            law = f"steady_subcritical_gap={g_tail[-1]:.6f}"
        else:
            m = (ts >= 50) & (gs > 1e-14)
            t_sub, g_sub = ts[m], gs[m]
            lg = np.log(g_sub)
            c_exp = np.polyfit(t_sub, lg, 1)
            r2_exp = 1.0 - np.sum((lg - np.polyval(c_exp, t_sub))**2) / max(1e-30, np.sum((lg - lg.mean())**2))
            lt = np.log(t_sub)
            c_pow = np.polyfit(lt, lg, 1)
            r2_pow = 1.0 - np.sum((lg - np.polyval(c_pow, lt))**2) / max(1e-30, np.sum((lg - lg.mean())**2))
            if r2_exp > r2_pow:
                law = f"exponential (slope={c_exp[0]:.5f}/tick, R2={r2_exp:.6f})"
            else:
                law = f"power_law (exp={c_pow[0]:.3f}, R2={r2_pow:.6f})"
    return {
        'rule': rule, 'cap': cap, 'clock_mode': clock_mode, 'start_mode': start_mode,
        'hit_full_tick': hit_full_tick,
        'final_max_Q': float(np.max(Q)),
        'final_gap': float(B - np.max(Q)),
        'approach_law': law,
        'times': times, 'gaps': gaps,
    }

print("=== 1. Supercritical 3D BCC sweep (lam=10.0, B=30, vacuum start) ===")
cont_results = []
for clock_mode in ('unslowed', 'slow_mark_only', 'slow_all', 'slow_link_min'):
    for rule in ('f', 'n16'):
        for cap in ('refuse', 'reflect', 'pass_on'):
            if clock_mode == 'slow_link_min' and cap != 'pass_on':
                continue
            res = run_continuum_bcc(rule, cap, clock_mode, start_mode='vacuum', lam=10.0, n_steps=1200)
            cont_results.append(res)
            print(f"clock={clock_mode:14s} | rule={rule:3s} | cap={cap:7s} | full_tick={str(res['hit_full_tick']):4s} | "
                  f"final_gap={res['final_gap']:.4e} | {res['approach_law']}")

print("\n=== 2. Isolated single-place recurrence test (pure clock slowing without diffusion escape) ===")
iso_results = {}
for name, fn in [
    ('unslowed_f: +0.5', lambda q: q + 0.5),
    ('unslowed_n16: +2.0*(B-Q)/B', lambda q: q + 2.0 * (B - q) / B),
    ('slowed_f: +2.0*(B-Q)/Q', lambda q: q + 2.0 * (B - q) / q),
    ('slowed_n16: +2.0*(B-Q)^2/(B*Q)', lambda q: q + 2.0 * ((B - q)**2) / (B * q)),
]:
    # Track exact log-gap g = B - q to avoid float64 cancellation near B
    gap_v = 15.0
    hit = None
    ts_i, gs_i = [], []
    for t in range(1, 2001):
        q_cur = B - gap_v
        if 'unslowed_f' in name:
            gap_v = max(0.0, gap_v - 0.5)
        elif 'unslowed_n16' in name:
            gap_v = gap_v * (1.0 - 2.0 / B)
        elif 'slowed_f' in name:
            gap_v = gap_v * (1.0 - 2.0 / q_cur)
        else:
            gap_v = gap_v * (1.0 - 2.0 * gap_v / (B * q_cur))
        if hit is None and gap_v <= 0.0:
            hit = t
        if t in (10, 20, 50, 100, 200, 400, 800, 1200, 1600, 2000):
            ts_i.append(t)
            gs_i.append(gap_v)
    law = 'reached_full'
    if hit is None:
        ts_a = np.array(ts_i[2:], dtype=float)
        gs_a = np.array(gs_i[2:], dtype=float)
        mask = gs_a > 1e-300
        if mask.sum() >= 3:
            lg = np.log(gs_a[mask])
            ce = np.polyfit(ts_a[mask], lg, 1)
            r2e = 1.0 - np.sum((lg - np.polyval(ce, ts_a[mask]))**2) / np.sum((lg - lg.mean())**2)
            cp = np.polyfit(np.log(ts_a[mask]), lg, 1)
            r2p = 1.0 - np.sum((lg - np.polyval(cp, np.log(ts_a[mask])))**2) / np.sum((lg - lg.mean())**2)
            law = f"exp(rate={ce[0]:.5f}, R2={r2e:.6f})" if r2e > r2p else f"pow(exp={cp[0]:.4f}, R2={r2p:.6f})"
    iso_results[name] = {'hit_full_tick': hit, 'final_gap': gap_v, 'law': law}
    print(f"  {name:34s} | full_tick={str(hit):4s} | final_gap={gap_v:.3e} | {law}")
OUT['isolated_recurrence'] = iso_results

print("\n=== 3. Empty start (alpha = 1, Q = 0 everywhere, lam=10.0) ===")
empty_results = []
for clock_mode in ('unslowed', 'slow_mark_only', 'slow_all'):
    for rule in ('f', 'n16'):
        res = run_continuum_bcc(rule, 'pass_on', clock_mode, start_mode='empty', lam=10.0, n_steps=1200)
        empty_results.append(res)
        print(f"EMPTY start | clock={clock_mode:14s} | rule={rule:3s} | full_tick={str(res['hit_full_tick']):4s} | "
              f"final_gap={res['final_gap']:.4e} | {res['approach_law']}")

def run_discrete_integer(clock_slowed, n_steps=2000, n_trials=20, lam=2.0):
    rng = np.random.default_rng(42)
    B_int = 30
    hit_ticks = []
    for _ in range(n_trials):
        Q_c = 15
        hit = None
        for t in range(1, n_steps + 1):
            N_c = (B_int - Q_c) / float(Q_c)
            p_mark = min(1.0, lam * (N_c if clock_slowed else 1.0) / 8.0)
            if rng.random() < p_mark:
                Q_c += 1
            if Q_c >= B_int:
                hit = t
                break
        hit_ticks.append(hit)
    return hit_ticks

hits_unslowed = run_discrete_integer(False)
hits_slowed = run_discrete_integer(True)
print(f"\n=== 4. Discrete integer Q in Z (+1 mark jumps) ===")
print(f"  Integer +1 jumps, unslowed: {sum(h is not None for h in hits_unslowed)}/20 reached Q=B, mean tick = {np.mean([h for h in hits_unslowed if h]):.1f}")
print(f"  Integer +1 jumps, clock-slowed (prob ~ N): {sum(h is not None for h in hits_slowed)}/20 reached Q=B, mean tick = {np.mean([h for h in hits_slowed if h]):.1f}")

L_big = 24
c_big = L_big // 2
idx_b = np.arange(L_big, dtype=np.float64)
iib, jjb, kkb = np.meshgrid(idx_b, idx_b, idx_b, indexing='ij')
r0b = np.sqrt((iib - c_big)**2 + (jjb - c_big)**2 + (kkb - c_big)**2)
r1b = np.sqrt((iib + 0.5 - c_big)**2 + (jjb + 0.5 - c_big)**2 + (kkb + 0.5 - c_big)**2)
R_big = np.stack([r0b, r1b], axis=0)
bound_big = R_big >= (L_big / 2.0 - 1.5)

def bcc_nb_sum_big(arr):
    a0, a1 = arr[0], arr[1]
    s0 = np.zeros_like(a0)
    s1 = np.zeros_like(a1)
    for dx in (0, 1):
        for dy in (0, 1):
            for dz in (0, 1):
                s0 += np.roll(np.roll(np.roll(a1, dx, axis=0), dy, axis=1), dz, axis=2)
                s1 += np.roll(np.roll(np.roll(a0, -dx, axis=0), -dy, axis=1), -dz, axis=2)
    return np.stack([s0, s1], axis=0)

print("\n=== 5. Shape & growth as body mass M_fed increases (3D BCC L=24, B=30, pass_on cap) ===")
B_g = 30.0
Q_bg_g = 0.5 * B_g
Q_g = np.full((2, L_big, L_big, L_big), Q_bg_g, dtype=np.float64)
shell_mask_far = (R_big >= 7.5) & (R_big <= 9.5)
growth_log = []
for stage, S_src in enumerate([10.0, 20.0, 40.0, 70.0, 100.0, 140.0, 180.0]):
    for _ in range(400):
        e = Q_g - Q_bg_g
        inflow = 0.125 * bcc_nb_sum_big(0.5 * e)
        Q_next = Q_g + inflow - 0.5 * e
        Q_next[0, c_big, c_big, c_big] += S_src
        for _ in range(18):
            over = np.maximum(0.0, Q_next - B_g)
            if np.max(over) < 1e-10:
                break
            Q_next = np.minimum(Q_next, B_g) + 0.125 * bcc_nb_sum_big(over)
            Q_next[bound_big] = Q_bg_g
        Q_next = np.minimum(Q_next, B_g)
        Q_next[bound_big] = Q_bg_g
        Q_g = Q_next
    u_g = (2.0 * Q_g / B_g) - 1.0
    M_far = float(np.mean(2.0 * R_big[shell_mask_far] * u_g[shell_mask_far]))
    near_full = u_g >= (1.0 - 2.0 / B_g)
    r_nf = float(np.max(R_big[near_full])) if np.any(near_full) else 0.0
    n_nf = int(np.sum(near_full))
    n_full_core = int(np.sum(u_g >= 1.0 - 1e-6))
    shell_band = (R_big >= max(0.0, r_nf - 1.0)) & (R_big <= r_nf + 0.5)
    marks_in_shell = float(np.sum(Q_g[shell_band] - Q_bg_g))
    growth_log.append({
        'S_src': S_src, 'M_far': M_far, 'M_over_2': M_far / 2.0,
        'r_near_full': r_nf, 'n_near_full': n_nf, 'n_full_core': n_full_core,
        'marks_in_shell_band': marks_in_shell,
        'u_center': float(u_g[0, c_big, c_big, c_big]),
        'u_r2': float(u_g[0, c_big + 2, c_big, c_big]),
    })
    print(f"  S_src={S_src:5.1f} | M_far={M_far:6.3f} | r_nf={r_nf:5.2f} (M/2={M_far/2:5.2f}) | "
          f"n_full={n_full_core:4d} | n_nf={n_nf:4d} | marks_shell={marks_in_shell:7.1f}")

m_arr = np.array([g['M_far'] for g in growth_log if g['n_near_full'] >= 15])
n_arr = np.array([g['n_near_full'] for g in growth_log if g['n_near_full'] >= 15])
s_arr = np.array([g['marks_in_shell_band'] for g in growth_log if g['n_near_full'] >= 15])
r_arr = np.array([g['r_near_full'] for g in growth_log if g['n_near_full'] >= 15])
exp_n_vs_M = float(np.polyfit(np.log(m_arr), np.log(n_arr), 1)[0]) if len(m_arr) >= 2 else float('nan')
exp_shell_vs_M = float(np.polyfit(np.log(m_arr), np.log(s_arr), 1)[0]) if len(m_arr) >= 2 else float('nan')
exp_r_vs_M = float(np.polyfit(np.log(m_arr), np.log(r_arr), 1)[0]) if len(m_arr) >= 2 else float('nan')
print(f"  Exponents vs M_far: r_nf ~ M^{exp_r_vs_M:.3f}, n_near_full (ball) ~ M^{exp_n_vs_M:.3f}, marks_shell_band ~ M^{exp_shell_vs_M:.3f}")

OUT['continuum_sweep'] = cont_results
OUT['empty_start'] = empty_results
OUT['discrete_integer'] = {
    'unslowed_hits': sum(h is not None for h in hits_unslowed),
    'unslowed_mean_tick': float(np.mean([h for h in hits_unslowed if h])),
    'slowed_hits': sum(h is not None for h in hits_slowed),
    'slowed_mean_tick': float(np.mean([h for h in hits_slowed if h])),
}
OUT['growth_pass_on'] = growth_log
OUT['growth_exponents'] = {
    'r_nf_vs_M': exp_r_vs_M,
    'n_nf_vs_M': exp_n_vs_M,
    'marks_shell_band_vs_M': exp_shell_vs_M,
}

with open('<local-path>', 'w') as f:
    json.dump(OUT, f, indent=2)
print("Saved results.json successfully.")
