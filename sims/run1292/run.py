"""Run 1292: edge phase family, gauge/crossing count, tick-turning phase. Reuses run 1285's setup (imported, unchanged). See lab_notes.md."""
import numpy as np, json, importlib.util, math
spec = importlib.util.spec_from_file_location('r1285', 'sims/run1285/run.py'); r5 = importlib.util.module_from_spec(spec); spec.loader.exec_module(r5)
RH, m, T = r5.RH, r5.m, r5.T
X = 900
x, N, S, Sp, Sm = r5.setup(X)
Bin, Bout = S & ~Sp, ~S & Sp; Ain, Aout = S & ~Sm, ~S & Sm
def coin(rule):
    th = m * N if rule == 'R1' else m * np.abs(N); c, s = np.cos(th), np.sin(th)
    return c, s
def packet(R0, w=30.0):
    A = np.exp(-(x - R0) ** 2 / (4 * w * w)).astype(complex); B = A.copy(); nr = np.sqrt((abs(A) ** 2 + abs(B) ** 2).sum()); return A / nr, B / nr
def walk(rule, gate=None, R0=600.0, snaps=(), pot=None, T=T):
    """gate(t) -> (fA, fB) arrays applied to arriving amounts in the step t -> t+1. pot: phase per tick on every amplitude inside S after the step.
    returns density E[t,x] (all ticks), snapshots {t:(A,B)}"""
    c, s = coin(rule); A, B = packet(R0); E = np.zeros((T + 1, len(x))); sn = {}
    for t in range(T + 1):
        E[t] = abs(A) ** 2 + abs(B) ** 2
        if t in snaps: sn[t] = (A.copy(), B.copy())
        A2 = c * A - 1j * s * B; B2 = -1j * s * A + c * B; A = np.roll(A2, 1); B = np.roll(B2, -1)
        if gate is not None:
            fA, fB = gate(t); A = A * fA; B = B * fB
        if pot is not None: A = np.where(S, A * pot, A); B = np.where(S, B * pot, B)
    return E, sn
one = np.ones(len(x), complex)
def gB(phi_of_t, out_lag=0):   # B in e^{i phi(t)}, B out e^{-i phi(t-out_lag)}
    def g(t):
        fB = one.copy(); fB[Bin] = np.exp(1j * phi_of_t(t)); fB[Bout] = np.exp(-1j * phi_of_t(t - out_lag)); return one, fB
    return g
def gA(phi_of_t, out_lag=0):
    def g(t):
        fA = one.copy(); fA[Ain] = np.exp(1j * phi_of_t(t)); fA[Aout] = np.exp(-1j * phi_of_t(t - out_lag)); return fA, one
    return g
def gC(phi_of_t, out_lag=0):   # common: both amounts
    def g(t):
        fA = one.copy(); fB = one.copy(); p = np.exp(1j * phi_of_t(t)); q = np.exp(-1j * phi_of_t(t - out_lag))
        fA[Ain] = p; fB[Bin] = p; fA[Aout] = q; fB[Bout] = q; return fA, fB
    return g
const = lambda ph: (lambda t: ph)
out = {}
R0E, _ = walk('R0'); R1E, _ = walk('R1'); peak = R1E.max(); out['peak_R1'] = float(peak)
def cmpE(Ea, Eb):
    d = {}
    for t in (1600, 4200):
        dd = Ea[t] - Eb[t]
        d[str(t)] = {'max_place_over_peak_pct': float(100 * np.abs(dd).max() / peak), 'half_L1_pct_of_weight': float(100 * 0.5 * np.abs(dd).sum()), 'signed_sum_inside_S_pct_of_weight': float(100 * dd[S].sum())}
    d['max_all_ticks_over_peak_pct'] = float(100 * np.abs(Ea - Eb).max() / peak)
    d['max_first1600_over_peak_pct'] = float(100 * np.abs(Ea[:1601] - Eb[:1601]).max() / peak)
    return d
# ---------- (a)
a = {'GB': {}, 'GA': {}}; ks = list(range(0, 25))
EB = {}; EA = {}
for k in ks:
    ph = k * math.pi / 12
    EB[k], _ = walk('R0', gB(const(ph))); EA[k], _ = walk('R0', gA(const(ph)))
    a['GB'][k] = {'phi_over_pi': k / 12, 'vs_R0': cmpE(EB[k], R0E), 'vs_R1': cmpE(EB[k], R1E)}
    a['GA'][k] = {'phi_over_pi': k / 12, 'vs_R0': cmpE(EA[k], R0E), 'vs_R1': cmpE(EA[k], R1E)}
# R2 as 1285 builds it, to compare GB(pi) with it, and meeting sign check
x_, S_, M_, fA2, fB2 = r5.tick_ops('R2', X)
a['GB_pi_vs_R1_max_diff'] = float(np.abs(EB[12] - R1E).max()); a['GB_2pi_vs_R0_max_diff'] = float(np.abs(EB[24] - R0E).max())
a['GB_fB_equals_R2_fB'] = bool(np.allclose(np.where(Bin | Bout, -1, 1), fB2)); a['GA_pi_vs_R1_max_diff'] = float(np.abs(EA[12] - R1E).max())
a['GA_phi_equals_GB_minus_phi_max_diff_over_k'] = {k: float(np.abs(EA[k] - EB[24 - k]).max()) for k in ks}
a['GB_phi_vs_GB_minus_phi_density_max_diff'] = {k: float(np.abs(EB[k] - EB[24 - k]).max()) for k in range(0, 13)}
# smoothness: second difference of the 1600/4200 curves; fit degree: Fourier content of the curve of density vs phi (place-wise at tick 4200)
for t in (1600, 4200):
    stack = np.array([EB[k][t] for k in range(24)])           # phi_k, 24 points: a trigonometric polynomial in phi
    F = np.fft.fft(stack, axis=0); pw = (abs(F) ** 2).sum(1); a[f'GB_density_fourier_power_by_harmonic_tick{t}'] = [float(v / pw.sum()) for v in pw[:8]]
curve = lambda who, t, key: [a[who][k]['vs_R0'][str(t)][key] for k in ks]
a['curve_GB_vs_R0_tick1600_max_place_pct'] = curve('GB', 1600, 'max_place_over_peak_pct'); a['curve_GB_vs_R0_tick4200_max_place_pct'] = curve('GB', 4200, 'max_place_over_peak_pct')
a['curve_GB_vs_R0_tick1600_halfL1'] = curve('GB', 1600, 'half_L1_pct_of_weight'); a['curve_GB_vs_R0_tick4200_halfL1'] = curve('GB', 4200, 'half_L1_pct_of_weight')
a['argmax_k_GB_vs_R0'] = {'1600_max_place': int(np.argmax(a['curve_GB_vs_R0_tick1600_max_place_pct'])), '4200_max_place': int(np.argmax(a['curve_GB_vs_R0_tick4200_max_place_pct'])), '1600_halfL1': int(np.argmax(a['curve_GB_vs_R0_tick1600_halfL1'][:25])), '4200_halfL1': int(np.argmax(a['curve_GB_vs_R0_tick4200_halfL1']))}
a['argmax_k_GB_vs_R0_all_ticks_max_place'] = int(np.argmax([a['GB'][k]['vs_R0']['max_all_ticks_over_peak_pct'] for k in ks]))
a['all_ticks_max_over_peak_pct_by_k'] = [a['GB'][k]['vs_R0']['max_all_ticks_over_peak_pct'] for k in ks]
out['a'] = a
# P2 slower, just the curve at tick 4200 and the pi check
R0E2, _ = walk('R0', R0=450.0); R1E2, _ = walk('R1', R0=450.0); pk2 = R1E2.max(); out['a_P2'] = {'pi_vs_R1_max_diff': None, 'curve_vs_R0_max_all_ticks_pct': []}
for k in ks:
    E2, _ = walk('R0', gB(const(k * math.pi / 12)), R0=450.0)
    out['a_P2']['curve_vs_R0_max_all_ticks_pct'].append(float(100 * np.abs(E2 - R0E2).max() / pk2))
    if k == 12: out['a_P2']['pi_vs_R1_max_diff'] = float(np.abs(E2 - R1E2).max())
# ---------- (b) entries DFT
snapT = tuple(range(0, T + 1, 20)); K = 24; PS = []
for k in range(K):
    _, sn = walk('R0', gB(const(k * math.pi / 12)), snaps=snapT); PS.append(np.array([np.stack(sn[t]) for t in snapT]))   # (nt, 2, nx)
PS = np.array(PS)                                           # (K, nt, 2, nx)
nn = np.arange(K); Wn = np.exp(-1j * 2 * math.pi * np.outer(nn, nn) / K) / K
psi_n = np.einsum('nk,ktax->ntax', Wn, PS)                  # component with n entries
dens_n = (abs(psi_n) ** 2).sum(2)                            # (n, nt, nx)
cross_share = {}
for cc in (0, 1, 2, 3, 4):
    sh = np.zeros(len(snapT))
    for n in range(K):
        ins = dens_n[n][:, S].sum(1); outs = dens_n[n][:, ~S].sum(1)
        if 2 * n - 1 == cc: sh += ins
        if 2 * n == cc: sh += outs
    cross_share[cc] = sh
rest = 1 - sum(cross_share.values()); recon = np.abs((np.abs(PS[5]) ** 2).sum(1) - (np.abs(np.einsum('n,ntax->tax', np.exp(1j * nn * 5 * math.pi / 12), psi_n)) ** 2).sum(1)).max()
tot_n = dens_n.sum((0, 2)); pair = {}
# effect (GB(pi/2)=k6 and GB(pi)=k12 vs R0) at snapshot ticks, and cross-term weight
eff6 = np.array([0.5 * np.abs(EB[6][t] - R0E[t]).sum() for t in snapT]); eff6p = np.array([np.abs(EB[6][t] - R0E[t]).max() / peak for t in snapT])
eff12 = np.array([0.5 * np.abs(EB[12][t] - R0E[t]).sum() for t in snapT])
Esum_n = dens_n.sum(0); Ek6 = (abs(PS[6]) ** 2).sum(1)
cross_w = np.abs(Ek6 - Esum_n).sum(1) / 2                   # interference between different n at phi = pi/2, half L1
b = {'ticks': list(snapT), 'share_by_crossings_c0..c4': {str(c): [float(v) for v in cross_share[c]] for c in cross_share}, 'sum_over_n_of_component_weights_minus_1_max': float(np.abs(tot_n - 1).max()), 'dft_reconstruction_error': float(recon),
     'effect_halfL1_GBpi2_vs_R0': [float(v) for v in eff6], 'effect_maxplace_over_peak_GBpi2_vs_R0': [float(v) for v in eff6p], 'effect_halfL1_GBpi_vs_R0': [float(v) for v in eff12], 'interference_between_entry_counts_halfL1_at_pi2': [float(v) for v in cross_w]}
ix = lambda t: snapT.index(t)
b['table'] = {str(t): {'c0': float(cross_share[0][ix(t)]), 'c1': float(cross_share[1][ix(t)]), 'c2': float(cross_share[2][ix(t)]), 'c3': float(cross_share[3][ix(t)]), 'c4plus': float(1 - sum(cross_share[c][ix(t)] for c in range(4))), 'effect_halfL1_pi2': float(eff6[ix(t)]), 'effect_maxplace_pct_pi2': float(100 * eff6p[ix(t)]), 'effect_halfL1_pi': float(eff12[ix(t)]), 'interference_halfL1': float(cross_w[ix(t)])} for t in (200, 400, 540, 600, 800, 1000, 1200, 1600, 2000, 2600, 3000, 3600, 4200)}
b['share_by_entries_n_0..5_at_table_ticks'] = {str(t): [float(dens_n[n][ix(t)].sum()) for n in range(6)] for t in (800, 1000, 1600, 2000, 2600, 3000, 3600, 4200)}
b['mean_n_and_spread_n'] = {str(t): [float((np.arange(K) * dens_n[:, ix(t)].sum(1)).sum()), float(np.sqrt(((np.arange(K) ** 2) * dens_n[:, ix(t)].sum(1)).sum() - (np.arange(K) * dens_n[:, ix(t)].sum(1)).sum() ** 2))] for t in (800, 1000, 1600, 2000, 2600, 3000, 3600, 4200)}
# overlap-weighted measure: sum over places of the 2nd largest component density (where two entry counts meet)
def meet(t):
    d = dens_n[:, ix(t), :]; return float(np.minimum(np.sort(d, 0)[-1], 2 * np.sort(d, 0)[-2]).sum() - np.sort(d, 0)[-1].sum() + np.sort(d, 0)[-1].sum() * 0 + np.sort(d, 0)[-2].sum())
b['weight_of_second_largest_entry_component_by_place_summed'] = {str(t): float(np.sort(dens_n[:, ix(t), :], 0)[-2].sum()) for t in (800, 1000, 1600, 2000, 2600, 3000, 3600, 4200)}
# first tick where effect (halfL1 pi/2) exceeds 1e-6, and first tick with any c>=2 weight above 1e-6
b['first_tick_effect_halfL1_over_1e-6'] = next((t for t, v in zip(snapT, eff6) if v > 1e-6), None)
b['first_tick_c2_over_1e-6'] = next((t for t, v in zip(snapT, cross_share[2]) if v > 1e-6), None); b['first_tick_c1_over_1e-6'] = next((t for t, v in zip(snapT, cross_share[1]) if v > 1e-6), None)
b['first_tick_c2_over_1e-3'] = next((t for t, v in zip(snapT, cross_share[2]) if v > 1e-3), None)
b['effect_zero_with_nothing_crossed_twice_check'] = 'see table; compare effect before first_tick_c2'
out['b'] = b
# ---------- (c)
def speed_spread(E):   # inside-S part: share, centre and width where weight inside > 1e-3; speed from centre between the two ticks
    w = E[:, S].sum(1); xs = x[S]; cen = np.where(w > 1e-6, (E[:, S] * xs).sum(1) / np.maximum(w, 1e-300), np.nan)
    wid = np.sqrt(np.where(w > 1e-6, (E[:, S] * xs ** 2).sum(1) / np.maximum(w, 1e-300) - cen ** 2, np.nan)); return w, cen, wid
def summ(E):
    w, cen, wid = speed_spread(E); k = int(np.nanargmin(cen)) if np.isfinite(cen).any() else None
    first_in = int(np.argmax(w > 0.5)) if (w > 0.5).any() else None; ex = np.where(w > 0.5)[0]
    d = {'inside_max_share': float(w.max()), 'turn_tick': k, 'turn_place': float(cen[k]) if k is not None else None, 'ticks_more_than_half_inside': [int(ex[0]), int(ex[-1])] if len(ex) else None, 'width_inside_at_peak_share': float(wid[int(np.argmax(w))]), 'centre_inside_at_ticks': {str(t): (float(cen[t]) if np.isfinite(cen[t]) else None) for t in (600, 700, 800, 1000, 1600, 2400)}}
    # speed of the centre inside, a mean over 20 ticks right after the first tick with >0.3 inside
    t0 = int(np.argmax(w > 0.3)) if (w > 0.3).any() else None
    if t0 is not None and t0 + 40 < T and np.isfinite(cen[t0:t0 + 41]).all(): d['inside_centre_speed_first_40_ticks_after_30pct_in'] = float((cen[t0 + 40] - cen[t0]) / 40)
    d['squares_inside_at_ticks'] = {str(t): float(w[t]) for t in (600, 800, 1000, 1600, 2400, 4200)}
    d['out_start_side_at_4200'] = float(E[4200][x >= RH].sum()); return d
c = {'R0': summ(R0E), 'R1': summ(R1E)}
omegas = {'2pi_2_9': 2 * math.pi * 2 / 9, 'pi_over_2_(2pi_t/4)': 2 * math.pi / 4, 'theta_1.2': m, 'minus_theta': -m}
for nm, om in omegas.items():
    rec = {'omega_rad_per_tick': om}
    phi = lambda t, om=om: om * t
    runs = {}
    for lag_nm, lag in (('same_tick', 0), ('matched_out_lag1', 1)):
        runs[f'common_{lag_nm}'], _ = walk('R0', gC(phi, lag)); runs[f'GB_{lag_nm}'], _ = walk('R0', gB(phi, lag))
    for sg in (1, -1):
        runs[f'potential_step_exp({"-" if sg>0 else "+"}i omega)'], _ = walk('R0', None, pot=np.exp(-1j * sg * om))
    rec['density_diff_max_over_peak_pct'] = {}
    names = list(runs)
    for a_ in names:
        rec['density_diff_max_over_peak_pct'][a_ + '_vs_R0'] = float(100 * np.abs(runs[a_] - R0E).max() / peak)
    for g in ('common_same_tick', 'common_matched_out_lag1', 'GB_same_tick', 'GB_matched_out_lag1'):
        for p in ('potential_step_exp(-i omega)', 'potential_step_exp(+i omega)'):
            rec['density_diff_max_over_peak_pct'][f'{g}_vs_{p}'] = float(100 * np.abs(runs[g] - runs[p]).max() / peak)
    rec['summary'] = {k_: summ(v) for k_, v in runs.items()}; c[nm] = rec
out['c'] = c
json.dump(out, open('sims/run1292/results.json', 'w'), indent=1)
print('done')
