"""Run 1285: the old line (run 1234's line.py walk, unchanged) with five rules behind the horizon. See lab_notes.md.
Rules: R0 bare plain (th=m|N|); R1 mirrored (th=m N); R2 plain + sign of B flipped on links crossing an edge (WAL-160's E);
R3a diag(1,i) in / diag(1,-i) out on crossing amounts; R3b i in / -i out on both amounts; R4 inside places use P C^-1 P (WAL-169, place by place)."""
import numpy as np, json, sys
RH, m, T = 300.0, 1.2, 4200
PACKETS = {'P1': (600.0, 30.0, False), 'P2_slower': (450.0, 30.0, False), 'P2c_slower_cut': (450.0, 30.0, True), 'P3_other_side': (-600.0, 30.0, False)}  # cut = start amounts set to nothing inside S (the Gaussian tail), renormalised
RULES = ['R0', 'R1', 'R2', 'R3a', 'R3b', 'R4']

def setup(X):
    x = np.arange(-X, X + 1).astype(float); r = np.maximum(np.abs(x), 1.0); N = (1 - RH / r) / (1 + RH / r)
    S = N < 0; Sp = np.roll(S, -1); Sm = np.roll(S, 1)           # Sp[i]=S[i+1], Sm[i]=S[i-1]
    return x, N, S, Sp, Sm

def tick_ops(rule, X):
    x, N, S, Sp, Sm = setup(X)
    th = m * N if rule == 'R1' else m * np.abs(N)
    c, s = np.cos(th), np.sin(th)
    M = np.array([[c, -1j * s], [-1j * s, c]]).transpose(2, 0, 1)   # per-place coin
    if rule == 'R4':                                                  # inside only: P C^-1 P (numerical inverse), outside C
        P = np.array([[0, 1], [1, 0]]); Mi = np.linalg.inv(M)
        Wl = np.einsum('ab,xbc,cd->xad', P, Mi, P); M = np.where(S[:, None, None], Wl, M)
    Bin, Bout = S & ~Sp, ~S & Sp          # B arriving at i from i+1
    Ain, Aout = S & ~Sm, ~S & Sm          # A arriving at i from i-1
    fA = np.ones(len(x), complex); fB = np.ones(len(x), complex)
    if rule == 'R2': fB[Bin | Bout] = -1
    if rule == 'R3a': fB[Bin] = 1j; fB[Bout] = -1j
    if rule == 'R3b': fB[Bin] = 1j; fB[Bout] = -1j; fA[Ain] = 1j; fA[Aout] = -1j
    return x, S, M, fA, fB

def run(rule, R0, w, X, keep=True, cut=False):
    x, S, M, fA, fB = tick_ops(rule, X)
    A = np.exp(-(x - R0) ** 2 / (4 * w * w)).astype(complex); B = A.copy()
    if cut: A[np.abs(x) < RH] = 0; B = A.copy()
    nrm = np.sqrt((abs(A) ** 2 + abs(B) ** 2).sum()); A /= nrm; B /= nrm
    ix = {v: int(np.where(x == v)[0][0]) for v in (299, 300, -300, -299)}
    ts = {k: [] for k in ('mid', 'wid', 'e_in', 'e_right', 'e_left', 'e299', 'e300', 'em300', 'em299', 'w299', 'w300', 'wm300', 'wm299', 'W_in', 'W_out', 'tot')}
    E = np.zeros((T + 1, len(x))) if keep else None; Wp = np.zeros((T + 1, len(x))) if keep else None
    prof = []
    for t in range(T + 1):
        e = abs(A) ** 2 + abs(B) ** 2; wr = 2 * (np.conj(A) * B).real; tot = e.sum()
        mx = (e * x).sum() / tot
        ts['mid'].append(mx); ts['wid'].append(np.sqrt((e * (x - mx) ** 2).sum() / tot)); ts['e_in'].append(e[S].sum() / tot)
        ts['e_right'].append(e[x >= RH].sum() / tot); ts['e_left'].append(e[x <= -RH].sum() / tot)
        for k, v in (('e299', 299), ('e300', 300), ('em300', -300), ('em299', -299)): ts[k].append(e[ix[v]])
        for k, v in (('w299', 299), ('w300', 300), ('wm300', -300), ('wm299', -299)): ts[k].append(wr[ix[v]])
        ts['W_in'].append(wr[S].sum()); ts['W_out'].append(wr[~S].sum()); ts['tot'].append(tot)
        if keep: E[t] = e; Wp[t] = wr
        if t % 20 == 0: prof.append(np.stack([e[::4], wr[::4]]).astype(np.float32))
        A2 = M[:, 0, 0] * A + M[:, 0, 1] * B; B2 = M[:, 1, 0] * A + M[:, 1, 1] * B
        A = np.roll(A2, 1) * fA; B = np.roll(B2, -1) * fB
    ts = {k: np.array(v) for k, v in ts.items()}
    return ts, E, Wp, np.array(prof), x

def unit_test_wal169(X=900, seed=1):
    """Whole ring, th = m|N| everywhere: R U(th)^-1 R = U(-th)?  R: B_new[i]=A[i+1], A_new[i]=B[i-1]."""
    x, N, S, Sp, Sm = setup(X); rng = np.random.default_rng(seed); n = len(x)
    A = rng.normal(size=n) + 1j * rng.normal(size=n); B = rng.normal(size=n) + 1j * rng.normal(size=n)
    th = m * np.abs(N); c, s = np.cos(th), np.sin(th)
    def U(A, B, c, s):
        A2 = c * A - 1j * s * B; B2 = -1j * s * A + c * B; return np.roll(A2, 1), np.roll(B2, -1)
    def Uinv(A, B):
        A2 = np.roll(A, -1); B2 = np.roll(B, 1); return c * A2 + 1j * s * B2, 1j * s * A2 + c * B2
    R = lambda A, B: (np.roll(B, 1), np.roll(A, -1))
    a, b = R(A, B); a, b = Uinv(a, b); a, b = R(a, b)
    a2, b2 = U(A, B, np.cos(-th), np.sin(-th))
    return float(max(abs(a - a2).max(), abs(b - b2).max()))

def summarize(ts, rule, sg=1):
    mid = sg * ts['mid']; k = int(np.argmin(mid)); cross = [t for t in range(1, T + 1) if (mid[t - 1] - RH) * (mid[t] - RH) < 0]
    rin = np.where(ts['e_in'] > 1e-3, ts['W_in'] / np.maximum(ts['e_in'], 1e-300) / np.maximum(ts['tot'], 1e-300), np.nan)  # written/squares inside (the share-weighted ratio)
    rin = np.where(ts['e_in'] > 1e-3, ts['W_in'] / (ts['e_in'] * ts['tot']), np.nan)
    rtot = (ts['W_in'] + ts['W_out']) / ts['tot']
    full = np.where(ts['e_in'] > 0.5)[0]
    d = {'rule': rule, 'cross_ticks': cross, 'turn_tick': k, 'turn_place': float(mid[k]), 'e_in_max': float(ts['e_in'].max()),
         'W_in_over_e_in_min': float(np.nanmin(rin)), 'W_in_over_e_in_max': float(np.nanmax(rin)),
         'W_in_over_e_in_at_turn': float(rin[k]) if not np.isnan(rin[k]) else None,
         'ticks_with_more_than_half_inside': [int(full[0]), int(full[-1])] if len(full) else None,
         'W_in_over_e_in_when_more_than_half_inside_min_max': [float(np.nanmin(rin[full])), float(np.nanmax(rin[full]))] if len(full) else None,
         'W_total_over_squares_at_crossing': [float(rtot[t]) for t in cross[:1]],
         'min_abs_W_total_over_squares_in_crossing_window': None,
         'sum_W_in_all_ticks': float(ts['W_in'].sum()), 'sum_W_out_all_ticks': float(ts['W_out'].sum()),
         'squares_kept_to': float(np.abs(ts['tot'] - 1).max()),
         'start_side_out_final': float((ts['e_right'] if sg > 0 else ts['e_left'])[-1]), 'start_side_out_max_after_turn': float((ts['e_right'] if sg > 0 else ts['e_left'])[k:].max()), 'far_side_out_max': float((ts['e_left'] if sg > 0 else ts['e_right']).max()),
         'edge_density_max': {kk: float(ts[kk].max()) for kk in ('e299', 'e300', 'em300', 'em299')},
         'final_mid_toward_start_side_positive': float(mid[-1]), 'final_width': float(ts['wid'][-1])}
    for nm, ek, wk in (('right_edge_x300', 'e300', 'w300'), ('right_edge_x299', 'e299', 'w299')):
        e_, w_ = ts[ek], ts[wk]; big = e_ > 0.2 * e_.max(); ratio = w_[big] / e_[big]
        d['edge_place_' + nm] = {'max_density': float(e_.max()), 'written_over_squares_at_place_range_where_density_over_20pct_of_max': [float(ratio.min()), float(ratio.max())], 'at_tick_of_max_density': float(w_[int(np.argmax(e_))] / e_.max())}
    zc = [t for t in range(1, T + 1) if rtot[t - 1] * rtot[t] < 0]; d['ticks_where_total_written_over_squares_changes_sign'] = zc[:6]
    if cross:
        t0 = cross[0]; win = slice(max(t0 - 40, 0), t0 + 41); d['min_abs_W_total_over_squares_in_crossing_window'] = float(np.abs(rtot[win]).min())
        d['W_total_over_squares_at_crossing_pm40'] = [float(rtot[max(t0 - 40, 0)]), float(rtot[t0]), float(rtot[min(t0 + 40, T)])]
    return d, rin, rtot

def compare(E, Wp, a, b, S):
    de = np.abs(E[a] - E[b]); pk = E['R1'].max(); pkt = E['R1'].max(1)
    r = {'max_abs_dens_diff': float(de.max()), 'over_global_peak_pct': float(100 * de.max() / pk), 'over_per_tick_peak_pct_max': float(100 * (de.max(1) / pkt).max())}
    r['by_window_of_600_ticks_over_global_peak_pct'] = [float(100 * de[i:i + 600].max() / pk) for i in range(0, T + 1, 600)]
    r['first_1600_ticks_over_global_peak_pct'] = float(100 * de[:1601].max() / pk); r['sampled_every_100_first_1600_pct'] = float(100 * de[:1601:100].max() / pk)
    return r

if __name__ == '__main__':
    out = {'unit_test_wal169_whole_ring_max_abs_diff': unit_test_wal169(), 'packets': {}, 'length_check': {}}
    print('WAL-169 whole ring, R U^-1 R vs U(-th): max |diff| =', out['unit_test_wal169_whole_ring_max_abs_diff'])
    for X, tag in ((900, 'X900'), (1800, 'X1800')):
        for pn, (R0, w, cut) in PACKETS.items():
            res, Es, Ws, profs = {}, {}, {}, {}
            for rule in RULES:
                ts, E, Wp, prof, x = run(rule, R0, w, X, cut=cut); res[rule] = ts; Es[rule] = E; profs[rule] = prof
                Ws[rule] = Wp if rule in ('R0', 'R1', 'R2', 'R4') else None
                if tag == 'X1800': Es[rule] = E[:, ::1]
            S = np.abs(x) < RH
            if tag == 'X900':
                summ = {}
                for rule in RULES:
                    d, rin, rtot = summarize(res[rule], rule, 1 if R0 > 0 else -1); summ[rule] = d
                    np.savez_compressed(f'sims/run1285/ticks_{pn}_{rule}.npz', **{k: v.astype(np.float64) for k, v in res[rule].items()}, W_in_over_e_in=rin, W_total_over_squares=rtot)
                np.savez_compressed(f'sims/run1285/profiles_{pn}.npz', x=x[::4], **{r: profs[r] for r in RULES})
                pairs = [('R1', 'R2'), ('R0', 'R1'), ('R0', 'R2'), ('R3a', 'R0'), ('R3b', 'R0'), ('R3a', 'R1'), ('R3b', 'R1'), ('R4', 'R1')]
                cmp = {f'{a}_vs_{b}': compare(Es, Ws, a, b, S) for a, b in pairs}
                # meeting relations (every tick, every place)
                wrel = {}
                for a, b in (('R2', 'R1'), ('R4', 'R1'), ('R0', 'R1')):
                    dd = Ws[a] - Ws[b]; ds = Ws[a] + Ws[b]
                    wrel[f'{a}_vs_{b}'] = {'max|w_a-w_b| outside': float(np.abs(dd[:, ~S]).max()), 'max|w_a+w_b| inside': float(np.abs(ds[:, S]).max()),
                                           'max|w_a-w_b| inside': float(np.abs(dd[:, S]).max()), 'max|w_a+w_b| outside': float(np.abs(ds[:, ~S]).max())}
                # R3a: densities and meeting differences against R0 at single places
                out['packets'][pn] = {'start': R0, 'width': w, 'cut_tail_inside': cut, 'summary': summ, 'density_comparisons': cmp, 'meeting_relations': wrel}
                print(f'\n=== {pn}: start {R0}, width {w}, X {X}')
                for rule in RULES:
                    d = summ[rule]; print(f" {rule:4s} cross {d['cross_ticks']} turn {d['turn_place']:+.1f}@{d['turn_tick']} inside_max {d['e_in_max']:.3f}  W_in/e_in min {d['W_in_over_e_in_min']:+.3f} max {d['W_in_over_e_in_max']:+.3f} at_turn {d['W_in_over_e_in_at_turn']}  start_side_out_end {d['start_side_out_final']:.3f} far_side_max {d['far_side_out_max']:.3f} sq {d['squares_kept_to']:.1e}  |W|tot near crossing min {d['min_abs_W_total_over_squares_in_crossing_window']} signchanges {d['ticks_where_total_written_over_squares_changes_sign']} edge300 w/e {d['edge_place_right_edge_x300']['written_over_squares_at_place_range_where_density_over_20pct_of_max']}")
                for k, v in cmp.items(): print(f'  dens {k}: max {v["max_abs_dens_diff"]:.2e}  = {v["over_global_peak_pct"]:.3f}% of peak; per-tick-peak max {v["over_per_tick_peak_pct_max"]:.3f}%; first 1600 ticks {v["first_1600_ticks_over_global_peak_pct"]:.3f}% (every 100th: {v["sampled_every_100_first_1600_pct"]:.3f}%); by 600-tick windows {[round(q,2) for q in v["by_window_of_600_ticks_over_global_peak_pct"]]}')
                for k, v in wrel.items(): print('  meeting', k, {kk: f'{vv:.1e}' for kk, vv in v.items()})
            else:   # length check against X900 run of the same packet: ticks files
                lc = {}
                for rule in RULES:
                    a = np.load(f'sims/run1285/ticks_{pn}_{rule}.npz'); lc[rule] = {k: float(np.abs(a[k] - res[rule][k]).max()) for k in ('mid', 'e_in', 'W_in', 'W_out', 'e299', 'e300', 'e_right')}
                out['length_check'][pn] = lc; print('\nlength check (X 900 vs 1800, max abs diff over ticks):'); [print(' ', r, {k: f'{v:.1e}' for k, v in d.items()}) for r, d in lc.items()]
    json.dump(out, open('sims/run1285/results.json', 'w'), indent=1)
