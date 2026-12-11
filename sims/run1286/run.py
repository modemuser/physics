"""Run 1286: is the inside of a horizon the outside run backward off the tape (WAL-177). See lab_notes.md.
The walk is run 1234's line.py, unchanged (coin (cos th, -i sin th), then A one place up, B one place down),
on a ring of 2X+1 places. Rules: H th = m N (horizon rule: plain outside, mirrored inside), P th = m|N| (plain, no mirror).
Written at a place a tick: w = 2 Re(conj(A) B) (WAL-085 on a line, what arrives at the place).
Marks (readings, put in): r1 = w times the sign of the slope of the turn in u (+ outside); r2 = w times dth/du over its value at the start."""
import numpy as np, json
OUT = '<local-path>'
RH, m, X, T = 300.0, 1.2, 1500, 3000
x = np.arange(-X, X + 1).astype(float); r = np.maximum(np.abs(x), 1.0); u = RH / r; N = (1 - u) / (1 + u)
inside = np.abs(x) < RH
TH = {'H': m * N, 'P': m * np.abs(N)}
# slope of the turn in u: d(mN)/du = -2m/(1+u)^2 (H, one sign); for P it flips inside; for -th all flip.
dNdu = -2.0 / (1 + u) ** 2
SLOPE = {'H': m * dNdu, 'P': m * np.where(inside, -dNdu, dNdu)}
for k in list(TH): TH['-' + k] = -TH[k]; SLOPE['-' + k] = -SLOPE[k]

def tick(A, B, th):
    c, s = np.cos(th), np.sin(th)
    A2 = c * A - 1j * s * B; B2 = -1j * s * A + c * B
    return np.roll(A2, 1), np.roll(B2, -1)
def Rrev(A, B): return np.roll(B, 1), np.roll(A, -1)          # the link from x to y onto the link from y to x
def Crev(A, B): a, b = Rrev(A, B); return np.conj(a), np.conj(b)
def written(A, B): return 2 * (np.conj(A) * B).real
def packet(R0, w=30.0):
    A = np.exp(-(x - R0) ** 2 / (4 * w * w)).astype(complex); B = A.copy(); n = np.sqrt((abs(A) ** 2 + abs(B) ** 2).sum()); return A / n, B / n

def fall(rule, R0, T=T, keep_states=()):
    th = TH[rule]; sl = SLOPE[rule]; i0 = int(np.where(x == R0)[0][0]); s_out = np.sign(sl[i0]); w2 = sl / sl[i0]
    A, B = packet(R0)
    rows = {k: [] for k in ('mid', 'e_in', 'tot', 'W', 'M1', 'M2', 'M1_in', 'M1_out')}
    C1 = np.zeros(len(x)); C2 = np.zeros(len(x)); states = {}; C1_at = {}
    for t in range(T):
        if t in keep_states: states[t] = (A.copy(), B.copy())
        e = abs(A) ** 2 + abs(B) ** 2; tot = e.sum(); wr = written(A, B)
        m1 = wr * np.sign(sl) * s_out; m2 = wr * w2
        rows['mid'].append((e * x).sum() / tot); rows['e_in'].append(e[inside].sum() / tot); rows['tot'].append(tot)
        rows['W'].append(wr.sum()); rows['M1'].append(m1.sum()); rows['M2'].append(m2.sum()); rows['M1_in'].append(m1[inside].sum()); rows['M1_out'].append(m1[~inside].sum())
        C1 += m1; C2 += m2; C1_at[t] = None
        if t % 50 == 0: C1_at[t] = C1.copy()
        A, B = tick(A, B, th)
    rows = {k: np.array(v) for k, v in rows.items()}
    return rows, C1, {t: v for t, v in C1_at.items() if v is not None}, states, (A, B)

res = {'put_in': 'w = 2Re(conj A B) per place per tick is what a body writes (a reading, WAL-146); r1 = w * sign of slope of the turn in u (+ outside); r2 = w * slope / slope at start. Tape T1 = running sum of all marks; T2 = running sum at each place.', 'packets': {}}
for R0 in (600.0, 900.0, 450.0):
    rows, C1end, C1_at, _, _ = fall('H', R0)
    mid = rows['mid']; cross = [t for t in range(1, T) if (mid[t - 1] - RH) * (mid[t] - RH) < 0]
    tin = cross[0]; tout = cross[1] if len(cross) > 1 else T; kt = int(np.argmin(mid))
    T1 = np.cumsum(rows['M1']); T1r2 = np.cumsum(rows['M2'])
    K = min(tin, tout - tin); Eo = rows['M1'][tin - K:tin][::-1]; Ei = rows['M1'][tin:tin + K]
    ent = {'K': K, 'rel_mismatch_in_vs_minus_out_reversed': float(np.linalg.norm(Ei + Eo) / np.linalg.norm(Eo)),
           'sum_in': float(Ei.sum()), 'sum_out_last_K': float(Eo.sum()), 'corr_in_with_minus_out': float(np.corrcoef(Ei, -Eo)[0, 1])}
    # per place tapes (T2) at the crossing in, the turn, the crossing out
    def T2stats(t):
        tt = (t // 50) * 50; C = C1_at[tt]
        return {'tick': tt, 'min_place_count': float(C.min()), 'place_of_min': float(x[np.argmin(C)]),
                'below_nothing_total': float(C[C < 0].sum()), 'inside_places_total': float(C[inside].sum()), 'outside_places_total': float(C[~inside].sum())}
    d = {'start': R0, 'cross_ticks': cross[:4], 'turn_tick': kt, 'turn_place': float(mid[kt]), 'squares_kept_to': float(np.abs(rows['tot'] - 1).max()),
         'r1_written_before_crossing_in': float(rows['M1'][:tin].sum()), 'r1_taken_while_inside': float(rows['M1'][tin:tout].sum()), 'r1_after_out_to_T': float(rows['M1'][tout:].sum()),
         'r1_inside_places_while_inside': float(rows['M1_in'][tin:tout].sum()), 'r1_outside_places_while_inside': float(rows['M1_out'][tin:tout].sum()),
         'r2_written_before_crossing_in': float(rows['M2'][:tin].sum()), 'r2_taken_while_inside': float(rows['M2'][tin:tout].sum()),
         'T1_r1_at_cross_in_turn_cross_out_end': [float(T1[tin]), float(T1[kt]), float(T1[min(tout, T - 1)]), float(T1[-1])],
         'T1_r1_min_after_cross_in': float(T1[tin:].min()), 'T1_r1_min_tick': int(tin + np.argmin(T1[tin:])), 'T1_r1_ever_below_nothing': bool((T1 < 0).any()),
         'T1_r2_min_after_cross_in': float(T1r2[tin:].min()), 'T1_r2_ever_below_nothing': bool((T1r2 < 0).any()),
         'mark_a_tick_r1_mean_before_in_and_while_inside': [float(rows['M1'][:tin].mean()), float(rows['M1'][tin:tout].mean())],
         'entry_for_entry': ent, 'T2_at_cross_in': T2stats(tin), 'T2_at_turn': T2stats(kt), 'T2_at_cross_out': T2stats(min(tout, T - 1))}
    # first tick at which some place's own count goes below nothing (threshold 1e-6)
    first = None
    for tt in sorted(C1_at):
        if C1_at[tt].min() < -1e-6: first = tt; break
    d['T2_first_tick_some_place_below_nothing_sampled_50'] = first
    if first is not None:
        C = C1_at[first]; d['T2_first_below_place'] = float(x[np.argmin(C)]); d['T2_middle_then'] = float(mid[first])
    res['packets'][str(int(R0))] = d
    print(f"\n== packet at rest at {R0:.0f}: crossings {cross[:4]}, turn {mid[kt]:+.1f} at {kt}, squares {d['squares_kept_to']:.1e}")
    for k in ('r1_written_before_crossing_in', 'r1_taken_while_inside', 'r1_after_out_to_T', 'r1_inside_places_while_inside', 'r1_outside_places_while_inside', 'r2_written_before_crossing_in', 'r2_taken_while_inside',
              'T1_r1_at_cross_in_turn_cross_out_end', 'T1_r1_min_after_cross_in', 'T1_r1_min_tick', 'T1_r1_ever_below_nothing', 'T1_r2_min_after_cross_in', 'T1_r2_ever_below_nothing', 'mark_a_tick_r1_mean_before_in_and_while_inside', 'entry_for_entry',
              'T2_at_cross_in', 'T2_at_turn', 'T2_at_cross_out', 'T2_first_tick_some_place_below_nothing_sampled_50', 'T2_first_below_place', 'T2_middle_then'):
        if k in d: print(f"  {k}: {d[k]}")

# ---- reversal tests (packet 600)
R0 = 600.0; rt = {}
for n in (400, 800, 1400):
    rows, _, _, st, end = fall('H', R0, T=n + 1, keep_states=set(range(n + 1)))
    Wf = [written(*st[t]) for t in range(n + 1)]
    # RT1: R psi_n under -th_H: Lean says retrace to R psi_{n-k}, writing per place what tick n-k-1 wrote
    a, b = Rrev(*st[n]); err = 0.0; werr = 0.0; M1sum = 0.0; Wsum_fwd = 0.0
    sl_f = SLOPE['H']; sl_r = SLOPE['-H']; i0 = int(np.where(x == R0)[0][0])
    for k in range(n):
        wr = written(a, b); werr = max(werr, np.abs(wr - Wf[n - k - 1]).max())
        M1sum += (wr * np.sign(sl_r) * np.sign(sl_f[i0])).sum(); Wsum_fwd += (Wf[n - k - 1] * np.sign(sl_f) * np.sign(sl_f[i0])).sum()
        a, b = tick(a, b, TH['-H']); ra, rb = Rrev(*st[n - k - 1]); err = max(err, np.abs(a - ra).max(), np.abs(b - rb).max())
    # RT3: C psi_n under H itself (plain time reversal): retrace to C psi_{n-k}
    a, b = Crev(*st[n]); err3 = 0.0; werr3 = 0.0; M1sum3 = 0.0
    for k in range(n):
        wr = written(a, b); werr3 = max(werr3, np.abs(wr - Wf[n - k - 1]).max()); M1sum3 += (wr * np.sign(sl_f) * np.sign(sl_f[i0])).sum()
        a, b = tick(a, b, TH['H']); ca, cb = Crev(*st[n - k - 1]); err3 = max(err3, np.abs(a - ca).max(), np.abs(b - cb).max())
    # RT2: R psi_n under H itself (the inside's own rule from the reversed state): how far does it retrace?
    a, b = Rrev(*st[n]); dev = []
    for k in range(n):
        a, b = tick(a, b, TH['H']); ra, rb = Rrev(*st[n - k - 1])
        dev.append(np.sqrt((abs(a - ra) ** 2 + abs(b - rb) ** 2).sum()))
    dev = np.array(dev); kfirst = int(np.argmax(dev > 0.1)) if (dev > 0.1).any() else None
    rt[str(n)] = {'middle_at_n': float(rows['mid'][n]), 'share_inside_at_n': float(rows['e_in'][n]),
                  'RT1_R_then_minus_thH_retrace_max_err': float(err), 'RT1_written_per_place_reversed_max_err': float(werr),
                  'RT1_r1_marks_of_replay_sum': float(M1sum), 'RT1_r1_marks_of_forward_sum': float(Wsum_fwd), 'RT1_net_r1': float(M1sum + Wsum_fwd),
                  'RT3_C_then_H_retrace_max_err': float(err3), 'RT3_written_reversed_max_err': float(werr3), 'RT3_r1_marks_of_replay_sum': float(M1sum3),
                  'RT2_R_then_H_distance_from_retrace_at_k_10_100_n': [float(dev[min(9, n - 1)]), float(dev[min(99, n - 1)]), float(dev[-1])], 'RT2_first_k_distance_over_0.1': kfirst}
    print(f"\n== reversal at n = {n} (middle {rows['mid'][n]:+.1f}, inside share {rows['e_in'][n]:.3f})"); [print('  ', k, v) for k, v in rt[str(n)].items()]

# RT2b: plain run P forward n = 800 (body inside under the plain rule), reversed by R, run under H (inside H = -th_P)
n = 800; rowsP, _, _, stP, _ = fall('P', R0, T=n + 1, keep_states=set(range(n + 1)))
a, b = Rrev(*stP[n]); dev = []; share_out = []
for k in range(n):
    a, b = tick(a, b, TH['H']); ra, rb = Rrev(*stP[n - k - 1]); dev.append(np.sqrt((abs(a - ra) ** 2 + abs(b - rb) ** 2).sum())); share_out.append(float((abs(ra[~inside]) ** 2 + abs(rb[~inside]) ** 2).sum()))
dev = np.array(dev); share_out = np.array(share_out)
rt['RT2b_P800_R_then_H'] = {'middle_at_n': float(rowsP['mid'][n]), 'share_inside_at_n': float(rowsP['e_in'][n]),
                            'distance_from_retrace_at_k_10_100_200_400_800': [float(dev[k - 1]) for k in (10, 100, 200, 400, 800)],
                            'share_of_retrace_outside_at_same_k': [float(share_out[k - 1]) for k in (10, 100, 200, 400, 800)],
                            'first_k_distance_over_0.1': int(np.argmax(dev > 0.1)) if (dev > 0.1).any() else None}
print('\n== RT2b', rt['RT2b_P800_R_then_H'])
res['reversal'] = rt
json.dump(res, open(OUT + 'results.json', 'w'), indent=1)
