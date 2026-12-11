"""Run 1332: light on a swelling net. See predicted.md (written before the run) and lab_notes.md."""
import numpy as np, json, math
T0 = 20.0; H = 0.001; N0 = 3000; D0 = 500; TT = 1000; SRC = 100
GOLD = 0.6180339887

def run(case, h=H, copy=False, zc='wave'):
    n = N0; R = np.zeros(n); src = SRC; rd = SRC + D0; head = SRC; acc = 0.0
    trace = []; sizes = []; path = []; head_arrival = None; snaps = {}
    for t in range(TT):
        R = np.roll(R, 1)                      # the walk: one place a tick, exactly
        head += 1                              # a tagged place carried by the walk
        R[src] = math.sin(2 * math.pi * t / T0)  # source sends, fixed period in its own ticks
        m = 0
        if case in ('U', 'Uc', 'W', 'O', 'Z', 'C'):
            off = (t * GOLD) % 1
            if case in ('U', 'Uc'): lo, hi, base = 0, n - 1, n
            elif case == 'W': lo, hi, base = src, rd, rd - src
            elif case == 'O': lo, hi, base = rd + 1, n - 1, rd - src   # outside the path, same count as W
            else:
                lo, hi, base = src, rd, rd - src
                if zc == 'wave':      # rate h per place of the part the wave covers (second pass)
                    nz0 = np.nonzero(np.abs(R[lo:hi]) > 1e-9)[0]
                    base = (nz0.max() + 1) if len(nz0) else 0
            acc += H * base if h == H else h * base
            m = int(acc); acc -= m
            if m > 0:
                if case in ('Z', 'C'):
                    nz = np.nonzero(np.abs(R[lo:hi]) > 1e-9)[0]
                    front = lo + (nz.max() if len(nz) else 0)
                    cand = np.arange(lo, front)
                    v = np.abs(R[cand])
                    cand = cand[v < 0.15] if case == 'Z' else cand[v > 0.95]
                    if len(cand) == 0: cand = np.array([lo])
                    runs = np.split(cand, np.nonzero(np.diff(cand) > 1)[0] + 1)   # one run = one node (or crest)
                    mids = np.array([r[len(r) // 2] for r in runs])               # one pick per run, runs picked evenly
                    pos = mids[(((np.arange(m) + off) * len(mids) / m).astype(int)) % len(mids)]
                else:
                    size = hi - lo
                    pos = lo + (((np.arange(m) + off) * size / m).astype(int)) % max(size, 1)
                pos = np.unique(np.clip(pos, 0, n - 2))
                newv = R[pos] if (copy or case == 'Uc') else 0.5 * (R[pos] + R[pos + 1])
                s_sh = int(np.sum(pos < src)); r_sh = int(np.sum(pos < rd)); h_sh = int(np.sum(pos < head))
                R = np.insert(R, pos + 1, newv)
                src += s_sh; rd += r_sh; head += h_sh; n = len(R)
        if case == 'A':
            R = R * math.exp(H / 2)            # every amount grows alike (the budget), links fixed
        if head_arrival is None and head >= rd: head_arrival = t
        trace.append(R[rd]); sizes.append(n); path.append(rd - src)
        if t in (600, 750, 850, 950): snaps[t] = (R.copy(), src, rd)
    return np.array(trace), np.array(sizes), np.array(path), snaps, head_arrival

def upcross(x):
    return np.array([i - 1 + (-x[i - 1]) / (x[i] - x[i - 1]) for i in range(1, len(x)) if x[i - 1] < 0 <= x[i]])

def snapshot_spacing(R, rd):
    lo = max(rd - 70, 0); seg = R[lo:rd + 70]
    u = upcross(seg)
    return float(np.median(np.diff(u))) if len(u) > 2 else None

out = {}
for case, kw in [('U', {}), ('Uc', {}), ('W', {}), ('O', {}), ('Z', {}), ('C', {}), ('A', {}), ('Z', dict(zc='path')), ('C', dict(zc='path'))]:
    tr, sizes, path, snaps, head_arr = run(case, **kw)
    ups = upcross(tr)
    rows = []
    for j in range(len(ups) - 1):
        k = j + 1                              # first detected crossing is the source's k = 1 (t = T0)
        t1 = k * T0; t2 = ups[j]
        age = t2 - t1
        age_mid = 0.5 * (ups[j] + ups[j + 1]) - 0.5 * ((j + 1) * T0 + (j + 2) * T0)
        P = ups[j + 1] - ups[j]
        pred_rate = math.exp(H * age_mid) if case in ('U', 'Uc', 'W', 'Z', 'C') else 1.0
        # ratio of net sizes between the emission tick and the arrival tick (the whole net, U and Uc)
        a_ratio = sizes[min(int(t2), TT - 1)] / sizes[int(t1)]
        pa = path[min(int(t2), TT - 1)] / path[int(t1)]
        rows.append(dict(k=k, t_emit=t1, t_arrive=float(t2), age=float(age), period=float(P), ratio=float(P / T0),
                         pred_e_h_age=pred_rate, size_ratio=float(a_ratio), path_ratio=float(pa)))
    # snapshot wavelength in links on arrival, against the period read there
    snapw = {}
    for t, (R, s, r) in snaps.items():
        snapw[t] = snapshot_spacing(R, r)
    ratios = np.array([r['ratio'] for r in rows]); pred = np.array([r['pred_e_h_age'] for r in rows])
    sz = np.array([r['size_ratio'] for r in rows])
    name = case + ('_firstpass_path_rate' if kw.get('zc') == 'path' else '')
    out[name] = dict(first_arrival_tick=float(ups[0]) if len(ups) else None, head_arrival_tick=head_arr,
                     first_nonzero_tick=int(np.nonzero(np.abs(tr) > 1e-9)[0][0]),
                     n_crests=len(rows), final_net=int(sizes[-1]), final_path=int(path[-1]),
                     max_rel_err_vs_e_h_age=float(np.max(np.abs(ratios / pred - 1))) if len(rows) else None,
                     max_rel_err_vs_size_ratio=float(np.max(np.abs(ratios / sz - 1))) if len(rows) else None,
                     ratio_first_last=[float(ratios[0]), float(ratios[-1])] if len(rows) else None,
                     frac_small_abs_lt_0p2=float(np.mean(np.abs(tr[int(ups[0]):]) < 0.2)) if len(ups) else float(np.mean(np.abs(tr) < 0.2)),
                     amp_late=float(np.max(np.abs(tr[-100:]))), snapshot_link_wavelength=snapw, rows=rows,
                     mean_ratio=float(ratios.mean()) if len(rows) else None, mean_pred=float(pred.mean()) if len(rows) else None,
                     mean_size_ratio=float(sz.mean()) if len(rows) else None)
# the file's law F, computed by its formula (by definition): phase per link kept, light crosses 1/s^2 links a tick
hp = H / 2; Fp = []
for r in out['A']['rows']:
    Fp.append(math.exp(2 * hp * r['age']))
out['F_formula_ratio_first_last'] = [Fp[0], Fp[-1]]
# A: the ruler read in raw counts: lambda_length = lambda_links * s^2, with s = e^{hp t}; read in shares L = 1
A_rows = out['A']['rows']
out['A_length_raw_ratio_arrive_over_emit_first_last'] = [math.exp(2 * hp * A_rows[0]['age']), math.exp(2 * hp * A_rows[-1]['age'])]
out['A_length_shares_ratio'] = 1.0
out['A_amp_counts_growth_check'] = dict(amp_late_counts=out['A']['amp_late'], expected=math.exp(hp * (TT - 1) * 2 - 0) if False else None)
json.dump(out, open('sims/run1332/results.json', 'w'), indent=1)
for c in ['U', 'Uc', 'W', 'O', 'Z', 'C', 'A', 'Z_firstpass_path_rate', 'C_firstpass_path_rate']:
    o = out[c]
    print(c, 'first', o['first_arrival_tick'], 'head', o['head_arrival_tick'], 'nz', o['first_nonzero_tick'], 'crests', o['n_crests'],
          'net', o['final_net'], 'path', o['final_path'], 'errEhAge', o['max_rel_err_vs_e_h_age'], 'errSize', o['max_rel_err_vs_size_ratio'],
          'ratio f/l', o['ratio_first_last'], 'mean', o['mean_ratio'], o['mean_pred'], o['mean_size_ratio'], 'small', round(o['frac_small_abs_lt_0p2'], 3), 'amp', round(o['amp_late'], 3), o['snapshot_link_wavelength'])
print('F', out['F_formula_ratio_first_last'], 'A raw length', out['A_length_raw_ratio_arrive_over_emit_first_last'])
