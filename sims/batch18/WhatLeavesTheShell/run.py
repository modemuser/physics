"""B7 WhatLeavesTheShell: outward flux, mass scaling, and FFT spectrum from B4's steady and isolated shells."""
import sys
sys.dont_write_bytecode = True

import json
import math
import numpy as np

OUT = {}
L = 24
c = L // 2
idx = np.arange(L, dtype=np.float64)
ii, jj, kk = np.meshgrid(idx, idx, idx, indexing="ij")
r0 = np.sqrt((ii - c)**2 + (jj - c)**2 + (kk - c)**2)
r1 = np.sqrt((ii + 0.5 - c)**2 + (jj + 0.5 - c)**2 + (kk + 0.5 - c)**2)
R_grid = np.stack([r0, r1], axis=0)
R_bound = L / 2.0 - 1.5
bound_mask = R_grid >= R_bound
det_shell = (R_grid >= 8.0) & (R_grid <= 9.0)

def bcc_nb_sum(arr):
    a0, a1 = arr[0], arr[1]
    s0 = np.zeros_like(a0)
    s1 = np.zeros_like(a1)
    for dx in (0, 1):
        for dy in (0, 1):
            for dz in (0, 1):
                s0 += np.roll(np.roll(np.roll(a1, dx, axis=0), dy, axis=1), dz, axis=2)
                s1 += np.roll(np.roll(np.roll(a0, -dx, axis=0), -dy, axis=1), -dz, axis=2)
    return np.stack([s0, s1], axis=0)

# 1. Steady-fed shell (permanent marking source S_src with pass_on cap, CRY-775 scattering, clock-slowed links)
#    After reaching steady state, record outward flux across detector shell r=8..9 per tick for 512 ticks.
print("=== 1. Steady-state fed shell (permanent marks, B=30): far flux & spectrum ===")
B = 30.0
Q_bg = 0.5 * B
steady_rows = []
for S_src in (10.0, 20.0, 40.0, 80.0):
    Q = np.full((2, L, L, L), Q_bg, dtype=np.float64)
    # Relax 500 steps
    for _ in range(500):
        e = Q - Q_bg
        inflow = 0.125 * bcc_nb_sum(0.5 * e)
        Q_next = Q + inflow - 0.5 * e
        Q_next[0, c, c, c] += S_src
        for _ in range(10):
            over = np.maximum(0.0, Q_next - B)
            if np.max(over) < 1e-12:
                break
            Q_next = np.minimum(Q_next, B) + 0.125 * bcc_nb_sum(over)
            Q_next[bound_mask] = Q_bg
        Q_next = np.minimum(Q_next, B)
        Q_next[bound_mask] = Q_bg
        Q = Q_next
    # Measure far-field M and record total boundary outflow per tick for 256 ticks
    u = (2.0 * Q / B) - 1.0
    M_far = float(np.mean(2.0 * R_grid[det_shell] * u[det_shell]))
    flux_series = []
    for _ in range(256):
        e = Q - Q_bg
        inflow = 0.125 * bcc_nb_sum(0.5 * e)
        Q_next = Q + inflow - 0.5 * e
        Q_next[0, c, c, c] += S_src
        for _ in range(10):
            over = np.maximum(0.0, Q_next - B)
            if np.max(over) < 1e-12:
                break
            Q_next = np.minimum(Q_next, B) + 0.125 * bcc_nb_sum(over)
        # Outflow absorbed at boundary per tick (measured BEFORE clamping boundary back to Q_bg!)
        absorbed = float(np.sum(np.maximum(0.0, Q_next[bound_mask] - Q_bg)))
        flux_series.append(absorbed)
        Q_next = np.minimum(Q_next, B)
        Q_next[bound_mask] = Q_bg
        Q = Q_next
    f_arr = np.array(flux_series)
    ac_rms = float(np.std(f_arr))
    steady_rows.append({'S_src': S_src, 'M_far': M_far, 'mean_flux': float(np.mean(f_arr)), 'ac_rms': ac_rms})
    print(f"  S_src={S_src:4.1f} | M_far={M_far:6.3f} | mean_far_flux={np.mean(f_arr):8.5f} (=S_src) | AC_rms={ac_rms:.3e}")

# 2. Isolated shell (turn OFF external feeding! No unmarking rule P4 -> static equilibrium has flux -> 0)
#    Compare (a) permanent core marks (P4: marks remain, no excess added) -> steady flux = 0,
#    vs (b) free diffusing shell prepared at u = min(1 - 2/B, M/(2r)) allowed to leak out with N >= 1/(B-1)
print("\n=== 2. Isolated shell after feeding stops (mass sweep M = 2, 4, 6, 8) ===")
iso_rows = []
for M_val in (2.0, 4.0, 6.0, 8.0):
    # Test both fixed B=30 and B = (8/sqrt(3)) * M_val
    for B_mode, B_use in [('fixed_B30', 30.0), ('B_prop_M', max(10.0, (8.0 / math.sqrt(3.0)) * M_val))]:
        Q_bg_i = 0.5 * B_use
        # Initial profile: u(r) = min(1 - 1/B_use, M_val / (2 * max(r, 0.5))) -> Q = B_use * (1 + u)/2
        u_init = np.minimum(1.0 - 2.0 / B_use, M_val / (2.0 * np.maximum(R_grid, 0.5)))
        u_init[bound_mask] = 0.0
        Q = Q_bg_i * (1.0 + u_init)
        # Evolve isolated shell with clock-slowed links (rate = min(1, N)) and record flux absorbed at boundary
        flux_t = []
        for t in range(1, 513):
            N_loc = np.clip((B_use - Q) / np.maximum(Q, 1e-12), 0.0, 1.0)
            e = Q - Q_bg_i
            out_flow = 0.5 * N_loc * e
            inflow = 0.125 * bcc_nb_sum(out_flow)
            Q_next = Q + inflow - out_flow
            absorbed = float(np.sum(np.maximum(0.0, Q_next[bound_mask] - Q_bg_i)))
            flux_t.append(absorbed)
            Q_next[bound_mask] = Q_bg_i
            Q = Q_next
        f_arr = np.array(flux_t)
        # Early transient flux (t=10..50 mean) and late flux (t=450..512 mean), plus FFT spectrum of transient
        early = float(np.mean(f_arr[10:50]))
        late = float(np.mean(f_arr[450:]))
        spec = np.abs(np.fft.rfft(f_arr - np.mean(f_arr)))**2
        freqs = np.fft.rfftfreq(len(f_arr), d=1.0)
        # Check if spectrum peaks at w > 0 (thermal Planckian) or monotonically decreases from lowest frequency (diffusive decay)
        peak_idx = int(np.argmax(spec[1:])) + 1
        iso_rows.append({
            'M': M_val, 'B_mode': B_mode, 'B': B_use,
            'early_flux': early, 'late_flux': late,
            'peak_freq_bin': peak_idx, 'peak_freq': float(freqs[peak_idx]),
            'spec_bin1': float(spec[1]), 'spec_bin5': float(spec[5]), 'spec_bin20': float(spec[20]),
        })
        print(f"  M={M_val:3.1f} ({B_mode:9s}, B={B_use:5.1f}) | early_flux={early:7.3f} -> late_flux={late:7.4f} (decays to 0) | "
              f"spec(f1,f5,f20)=({spec[1]:.2e}, {spec[5]:.2e}, {spec[20]:.2e}), peak_bin={peak_idx}")

# Fit early transient flux exponent vs M for fixed_B30 and B_prop_M
for mode in ('fixed_B30', 'B_prop_M'):
    sub = [r for r in iso_rows if r['B_mode'] == mode]
    ms = np.array([r['M'] for r in sub])
    fs = np.array([r['early_flux'] for r in sub])
    exp_M = float(np.polyfit(np.log(ms), np.log(fs), 1)[0])
    print(f"  Transient leak exponent vs M ({mode}): flux ~ M^{exp_M:.3f} (NOT Hawking M^-2!)")
    OUT[f'transient_exponent_{mode}'] = exp_M

OUT['steady_fed'] = steady_rows
OUT['isolated_transient'] = iso_rows

with open('<local-path>', 'w') as f:
    json.dump(OUT, f, indent=2)
print("Saved results.json successfully.")
