"""Run 1303 rest: parts C (ring sizes), D (758/759), E (746 and '2,-1,-1'), F (804/805, phases), G (arrow), H (E8 split)."""
import sys, json, time, itertools, math, cmath, random
from math import gcd
from fractions import Fraction as Fr
from collections import Counter, defaultdict
import numpy as np
sys.path.insert(0, '.')
from physics.engine import ring, census, bits, frame_period, cycle_states
import run as R1
from run import build, analyse, cycle_bits, rises, clk, lcm

OUT = {}

def pulse_stats(C, meta, fa, on, day, tot, nodeH):
    """for cycles with frame period == day: pulses (rising edges of the hub) per day, run lengths, equal-spacing flag"""
    per = C['period']; basin = C['basin']
    hist = Counter(); spacing = Counter()
    for li in np.flatnonzero(fa == day):
        if on[li] == 0:
            hist['0'] += int(basin[li]); continue
        h = cycle_bits(C, li, nodeH); P = len(h)
        r = rises(h)
        k = Fr(len(r) * day, P)
        hist[str(k)] += int(basin[li])
        if len(r) >= 1 and P == day:
            gaps = tuple(sorted(set(((r[(i + 1) % len(r)] - r[i]) % P) if len(r) > 1 else P for i in range(len(r)))))
            spacing[(str(k), gaps)] += int(basin[li])
    return hist, spacing

def partC():
    res = []
    pairs = [(3, 8), (4, 6), (6, 10), (3, 10), (5, 8), (3, 6), (3, 4), (4, 8), (3, 12), (5, 6)]
    for (F, Rr) in pairs:
        for e8 in (None, 'return reads E8'):
            n = 7 + F + Rr + (6 if e8 else 0)
            if n > 26: continue
            ins, kind, meta = build(F, Rr, 4, 'NOR', 'direct', e8=e8)
            C, fa, ff, fro, on, tot = analyse(ins, kind, meta)
            day = lcm(clk(F), clk(Rr))
            share = Fr(int(C['basin'][fa == day].sum()), tot)
            hist, spacing = pulse_stats(C, meta, fa, on, day, tot, meta['H'])
            r = dict(F=F, R=Rr, e8=e8, bits=n, floor_clock=clk(F), roof_clock=clk(Rr), day_lcm=day,
                     share_on_day_pct=round(100 * float(share), 3),
                     frame_periods_seen={str(k): round(100 * int(C['basin'][fa == k].sum()) / tot, 3) for k in sorted(set(fa.tolist()))},
                     prediction_pulses_per_day_if_one_per_roof_beat=day // clk(Rr),
                     pulses_per_day_pct={k: round(100 * v / tot, 4) for k, v in sorted(hist.items(), key=lambda kv: Fr(kv[0]))},
                     equal_spacing_pct={str(k): round(100 * v / tot, 4) for k, v in sorted(spacing.items()) if len(k[1]) == 1 and Fr(k[0]) >= 1})
            res.append(r); print('C', F, Rr, e8, day, r['share_on_day_pct'], r['pulses_per_day_pct'], flush=True)
    OUT['C'] = res
    # bare two clocks with a NOR reader (no coupling)
    res2 = []
    for (F, Rr) in [(3, 8), (4, 6), (6, 10), (3, 10), (5, 8), (3, 6), (3, 4), (4, 8), (2, 3), (3, 5), (5, 6), (7, 8), (3, 12), (5, 4), (9, 8)]:
        ins = ring(F, 0) + ring(Rr, F); H = F + Rr
        ins.append([0, F])
        kind = ['NOR'] * len(ins)
        meta = dict(floor=list(range(F)), roof=list(range(F, F + Rr)), H=H)
        C, fa, ff, fro, on, tot = analyse(ins, kind, meta)
        day = lcm(clk(F), clk(Rr))
        share = Fr(int(C['basin'][fa == day].sum()), tot)
        hist, spacing = pulse_stats(C, meta, fa, on, day, tot, H)
        r = dict(F=F, R=Rr, floor_clock=clk(F), roof_clock=clk(Rr), day_lcm=day, share_on_day=str(share),
                 pulses_per_day_pct_of_day_starts={k: round(100 * v / int(C['basin'][fa == day].sum()), 3) for k, v in sorted(hist.items(), key=lambda kv: Fr(kv[0]))},
                 prediction_clock_F_over_gcd=clk(F) // gcd(clk(F), clk(Rr)), prediction_day_over_roof_clock=day // clk(Rr))
        res2.append(r); print('C2', F, Rr, day, r['pulses_per_day_pct_of_day_starts'], flush=True)
    OUT['C_bare_reader'] = res2

# ---------------------------------------------------------------- D (758, 759)
def three_pulse_cycle():
    ins, kind, meta = build(3, 8, 4, 'NOR', 'direct', e8='return reads E8')
    C, fa, ff, fro, on, tot = analyse(ins, kind, meta)
    per = C['period']; found = []
    for li in np.flatnonzero((per == 24) & (on == 3)):
        h = cycle_bits(C, li, meta['H']); hp = [t for t in range(24) if h[t]]
        if all(((hp[(i + 1) % 3] - hp[i]) % 24) == 8 for i in range(3)):
            found.append(dict(li=int(li), hp=hp, e8=cycle_bits(C, li, meta['e8']), colour=cycle_bits(C, li, 2),
                              basin=int(C['basin'][li])))
    return found, tot

def drift_pulses(m):
    s = tuple(i % 2 for i in range(m)); out = []
    for _ in range(2 * m):
        out.append(int(not (s[0] or s[1])))
        s = tuple(int(not s[(i - 1) % m]) for i in range(m))
    return out

def shift_phase(v):
    mu = sum(v) / 3; c = [x - mu for x in v]
    z = sum(c[k] * cmath.exp(-2j * math.pi * k / 3) for k in range(3))
    if abs(z) < 1e-9: return None
    d = cmath.phase(z) % (2 * math.pi / 3); return min(d, 2 * math.pi / 3 - d)

def partD():
    found, tot = three_pulse_cycle()
    res = dict(n_three_pulse_cycles=len(found))
    cyc = found[0]
    hp = cyc['hp']; e8 = cyc['e8']
    res['cycle_used'] = dict(pulses=hp, e8_on_ticks=[t for t in range(24) if e8[t]], colour_pattern=''.join(map(str, cyc['colour'])))
    base = [sum(e8[(t - k) % 24] for k in range(1, 9)) for t in hp]
    res['baseline_counts_before_each_pulse_time_order'] = base
    out758 = {}
    for m in (3, 5, 7, 9, 11, 15, 21, 27, 33):
        dp = drift_pulses(m); D = len(dp); L = lcm(24, D)
        results = set(); spread = set()
        for off in range(D):
            tot_ = defaultdict(int)
            for T in range(L):
                t = T % 24
                if t in hp:
                    tot_[t] += sum(int(e8[(T - k) % 24] or dp[(T - k + off) % D]) for k in range(1, 9))
            reps = L // 24
            vals = tuple(round(tot_[t] / reps, 3) for t in hp)
            results.add(vals)
            spread.add(round(abs(vals[0] - vals[1]), 3))   # (not meaningful for equal-pair labelling; see the pair below)
        # the split of the pair that the baseline has equal: baseline counts equal pair = indices with equal base
        pairs = [(i, j) for i in range(3) for j in range(i + 1, 3) if base[i] == base[j]]
        splits = set()
        for vals in results:
            for (i, j) in pairs: splits.add(round(abs(vals[i] - vals[j]), 3))
        out758[m] = dict(D=D, gcd_with_24=gcd(24, D), n_distinct_count_triples=len(results), max_split_of_baseline_pair=max(splits) if splits else None,
                         splits=sorted(splits)[:6], three_over_m=round(3 / m, 3))
        print('D758', m, out758[m], flush=True)
    res['run758_drift_loop_per_m'] = out758
    # variation: all odd and even m 2..40: does the pair split iff 3 | m ?
    tab = {}
    for m in range(2, 41):
        dp = drift_pulses(m); D = len(dp); L = lcm(24, D)
        mx = 0.0
        pairs = [(i, j) for i in range(3) for j in range(i + 1, 3) if base[i] == base[j]]
        for off in range(D):
            tot_ = defaultdict(int)
            for T in range(L):
                t = T % 24
                if t in hp:
                    tot_[t] += sum(int(e8[(T - k) % 24] or dp[(T - k + off) % D]) for k in range(1, 9))
            reps = L // 24
            for (i, j) in pairs:
                mx = max(mx, abs(tot_[hp[i]] - tot_[hp[j]]) / reps)
        tab[m] = dict(D=D, g24=gcd(24, D), max_pair_split=round(mx, 3))
    res['pair_split_by_m_2_to_40'] = tab
    res['split_iff_3_divides_m'] = all((tab[m]['max_pair_split'] > 0) == (m % 3 == 0) for m in tab)
    res['split_iff_gcd24_has_factor3'] = all((tab[m]['max_pair_split'] > 0) == (tab[m]['g24'] % 3 == 0) for m in tab)
    res['m_failing_split_iff_3|m'] = [m for m in tab if (tab[m]['max_pair_split'] > 0) != (m % 3 == 0)]
    # 759 rerun: two loops
    order = hp
    out759 = []
    ms = [3, 9, 15, 21, 27, 33]
    for m1, m2 in itertools.combinations_with_replacement(ms, 2):
        a, b = drift_pulses(m1), drift_pulses(m2); D1, D2 = len(a), len(b)
        L = lcm(lcm(24, D1), D2); sh = set(); splits = set(); n_off = 0
        for o1 in range(D1):
            for o2 in range(D2):
                vals = []
                for t in order:
                    idx = range(t, L, 24); tt = 0
                    for i in idx:
                        tt += sum(int(e8[(i - k) % 24] or a[(i - k + o1) % D1] or b[(i - k + o2) % D2]) for k in range(1, 9))
                    vals.append(tt / len(idx))
                if len(set(round(v, 6) for v in vals)) == 3:
                    s = shift_phase(vals)
                    if s is not None: sh.add(round(s, 4))
                # pair split
                splits.add(round(max(abs(vals[i] - vals[j]) for i in range(3) for j in range(i + 1, 3) if base[i] == base[j]), 3))
                n_off += 1
        out759.append(dict(m1=m1, m2=m2, offsets=n_off, distinct_shifts=sorted(sh)[:8], n_shifts=len(sh),
                           max_pair_split=max(splits), three_over_m_sum=round(3 / m1 + 3 / m2, 3)))
        print('D759', out759[-1], flush=True)
    res['run759_two_loops'] = out759
    OUT['D'] = res

# ---------------------------------------------------------------- E (746, 2,-1,-1)
def partE():
    res = {}
    x = [1, 0, 0]; y = [1 - v for v in x]; P = 3; p = Fr(sum(x), P)
    lag = []
    for k in range(3):
        auto = Fr(sum(x[t] * x[(t + k) % P] for t in range(P)), P) - p * p
        cross = Fr(sum(x[t] * y[(t + k) % P] for t in range(P)), P) - p * (1 - p)
        lag.append(dict(lag=k, auto_cov=str(auto), auto_in_ninths=str(auto * 9), cross_cov=str(cross), cross_in_ninths=str(cross * 9)))
    res['746_lags'] = lag
    # general: counts c of three windows with one window one more than the others
    gen = {}
    for c in [(1, 1, 2), (2, 3, 3), (0, 0, 1), (5, 5, 6), (3, 3, 4), (2, 2, 2), (0, 1, 2), (1, 3, 2), (4, 4, 1)]:
        gen[str(c)] = tuple(3 * v - sum(c) for v in c)
    res['3c_minus_sum'] = gen
    # all 8-8-8 cycles of the return-reads-E8 net: the time-ordered window counts
    found, tot = three_pulse_cycle()
    classes = Counter()
    for f in found:
        hp = f['hp']; e8 = f['e8']
        cnt = [sum(e8[(t - k) % 24] for k in range(1, 9)) for t in hp]
        s = sum(cnt)
        # on-ticks of the E8 gate in the day, total
        classes[(tuple(cnt), s, tuple(3 * c - s for c in cnt))] += f['basin']
    res['888_cycles_window_counts_(counts, day_total_on, 3c-sum)_starts'] = {str(k): v for k, v in classes.items()}
    res['n_888_cycles'] = len(found)
    res['E8_gate_on_share_in_day'] = sorted({str(Fr(sum(f['e8']), 24)) for f in found})
    OUT['E'] = res
    print('E', json.dumps(res)[:1200])

# ---------------------------------------------------------------- F (804, 805, phases)
def mixer(kind805, H, spots, a=None, pair=None):
    ins = ring(3, 0) + ring(8, 3)
    if kind805:
        ins += [[i, 3 + a] for i in range(3)]; gates0 = 11
    else:
        ins.append([3 + pair[0], 3 + pair[1]]); ins.append([11]); ins += [[i, 12] for i in range(3)]; gates0 = 13
    h0 = len(ins); ins += ring(H, h0)
    for i in range(3): ins[h0 + spots[i]].append(gates0 + i)
    return ins, h0, gates0

def partF():
    res = {'805_windows': [], '804_pulses': []}
    for kind805 in (True, False):
        for H, spots in ((5, (0, 1, 3)), (5, (0, 2, 4)), (7, (0, 2, 4))):
            for variant in ((0, 3) if kind805 else ((0, 1), (1, 3))):
                if kind805: ins, h0, g0 = mixer(True, H, spots, a=variant)
                else: ins, h0, g0 = mixer(False, H, spots, pair=variant)
                n = len(ins); tot = 1 << n
                C = census(ins)
                per = C['period']; basin = C['basin']; I = C['I']
                fclk = frame_period(C, [0, 1, 2]); froof = frame_period(C, list(range(3, 11)))
                clean_clock = (fclk == 6)
                cnt = Counter()
                for li in range(len(per)):
                    w = int(basin[li]); P = int(per[li])
                    if not clean_clock[li]: cnt['clock not clean'] += w; continue
                    if P % 24 or froof[li] != 8 : cnt['not on 24-day / roof not clean 8'] += w; continue
                    seq = lambda node: cycle_bits(C, li, node)
                    if kind805:
                        roof = seq(3 + variant)
                        opens = [t for t in range(P) if roof[t] == 0 and roof[t - 1] == 1]
                        if len(opens) * 8 != P: cnt['window not once per 8'] += w; continue
                    else:
                        beat = seq(11); opens = [t for t in range(P) if beat[t]]
                        if len(opens) != 3 * P // 24 or any(((opens[(i + 1) % len(opens)] - opens[i]) % P) != 8 for i in range(len(opens))):
                            cnt['beat not 1 in 8'] += w; continue
                    hubs = [seq(h0 + j) for j in range(H)]
                    hubstate = [tuple(hubs[j][t] for j in range(H)) for t in range(P)]
                    if len(set(hubstate)) <= 2: cnt['clean, hub dead'] += w; continue
                    wins = [tuple(hubstate[(b + k) % P] for k in range(1, 9)) if not kind805 else tuple(hubstate[(b + k) % P] for k in range(8)) for b in opens[:3]]
                    cnt['ALIVE: %d distinct hub windows' % len(set(wins))] += w
                key = '805_windows' if kind805 else '804_pulses'
                r = dict(H=H, spots=spots, variant=variant, bits=n, counts_starts={k: v for k, v in cnt.items()},
                         counts_pct={k: round(100 * v / tot, 3) for k, v in cnt.items()})
                res[key].append(r); print('F', key, H, spots, variant, r['counts_pct'], flush=True)
    # phases a beat of b ticks reaches on a clock of 6
    ph = {}
    for b in range(1, 25):
        ph[b] = dict(phases_on_6_clock=sorted({(b * k) % 6 for k in range(100)}), n=len({(b * k) % 6 for k in range(100)}), six_over_gcd=6 // gcd(6, b))
    res['beat_phases_on_clock_of_6'] = ph
    res['phase_count_is_6_over_gcd'] = all(v['n'] == v['six_over_gcd'] for v in ph.values())
    OUT['F'] = res

# ---------------------------------------------------------------- G (arrow)
def partG():
    res = {}
    # (1) autonomy: one-way link floor -> roof; the floor's next-state bits depend only on floor bits
    F, Rr = 3, 8
    ins = ring(F, 0) + ring(Rr, F) + ring(5, F + Rr)
    ins[F + Rr].append(0)           # bridge first gate reads floor node 0
    ins[F].append(F + Rr + 4)       # roof first gate reads bridge last
    n = len(ins)
    from physics.engine import step_table
    f = step_table(ins, ['NOR'] * n)
    s = np.arange(1 << n, dtype=np.uint32)
    maskF = np.uint32((1 << F) - 1)
    fl = f & maskF; src = s & maskF
    ok = True
    table = {}
    for a, b in zip(src, fl):
        if table.setdefault(int(a), int(b)) != int(b): ok = False; break
    res['floor_rows_of_step_table_depend_only_on_floor_bits_(up_link,5-ring_bridge)'] = ok
    # the floor+bridge feed-forward part: also the bridge depends only on floor+bridge
    mask_fb = np.uint32(((1 << F) - 1) | (((1 << 5) - 1) << (F + Rr)))
    fb = f & mask_fb; sb = s & mask_fb
    t2 = {}; ok2 = True
    for a, b in zip(sb[::7], fb[::7]):
        if t2.setdefault(int(a), int(b)) != int(b): ok2 = False; break
    res['floor_and_bridge_closed_under_the_step_(sampled_every_7th_state)'] = ok2
    # (2) day and offset parity classes with the arrow up, down, none
    out = []
    for Bn in (3, 5, 7):
        for direction in ('up', 'down', 'none'):
            taps = [0] if direction == 'none' else list(range(Bn))
            for tap in taps:
                ins = ring(3, 0) + ring(8, 3) + ring(Bn, 11)
                if direction == 'up': ins[11].append(0); ins[3].append(11 + tap)
                if direction == 'down': ins[11].append(3); ins[0].append(11 + tap)
                if direction == 'none': pass
                n = len(ins); tot = 1 << n
                C = census(ins)
                per = C['period']; basin = C['basin']
                ff = frame_period(C, [0, 1, 2]); fro = frame_period(C, list(range(3, 11)))
                ok = np.flatnonzero((ff == 6) & (fro == 8) & (per % 24 == 0))
                parity = Counter()
                nfull = 0
                for li in ok:
                    fl = rises(cycle_bits(C, li, 0)); rf = rises(cycle_bits(C, li, 3))
                    if not fl or not rf: continue
                    cls = ''.join(map(str, sorted({(b - fl[0]) % 2 for b in rf})))
                    parity[cls] += int(basin[li])
                r = dict(bridge=Bn, direction=direction, tap=tap, bits=n, day_kept_pct=round(100 * int(basin[ok].sum()) / tot, 3),
                         starts_day_kept=int(basin[ok].sum()), offset_parity_classes_starts=dict(parity))
                out.append(r); print('G', r, flush=True)
    res['arrow_runs'] = out
    OUT['G'] = res

# ---------------------------------------------------------------- H (E8)
def partH():
    res = {}
    cartan = np.zeros((8, 8), dtype=int)
    # Bourbaki E8: chain 1-3-4-5-6-7-8, node 2 on node 4
    edges = [(1, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (2, 4)]
    for i in range(8): cartan[i, i] = 2
    for a, b in edges: cartan[a - 1, b - 1] = cartan[b - 1, a - 1] = -1
    def roots(nodes):
        nodes = list(nodes); k = len(nodes)
        if k == 0: return set()
        A = cartan[np.ix_(nodes, nodes)]
        simple = [tuple(int(i == j) for j in range(k)) for i in range(k)]
        pos = set(simple); frontier = list(simple)
        while frontier:
            new = []
            for r in frontier:
                rv = np.array(r)
                for i in range(k):
                    # reflection s_i(r) = r - <r, alpha_i^vee> alpha_i ; <r,a_i> = sum_j r_j A[j][i]
                    c = int(rv @ A[:, i]); v = rv.copy(); v[i] -= c; t = tuple(int(x) for x in v)
                    if all(x >= 0 for x in t) and any(t) and t not in pos: pos.add(t); new.append(t)
            frontier = new
        return pos
    cache = {}
    def nroots(S):
        S = tuple(sorted(S))
        if S not in cache: cache[S] = 2 * len(roots(S))
        return cache[S]
    cum = [nroots(range(k)) for k in range(0, 9)]
    res['roots_of_first_k_nodes_(Bourbaki_order_1..8)'] = cum
    slabs = [cum[1] - cum[0]] + [cum[1] - cum[0]] if False else None
    seq = [2] + [cum[k] - cum[k - 1] for k in range(2, 9)]   # E1's own 2, then slabs of the steps
    # tower's list 2,2,4,12,20,32,54,114: E1's own 2, then E1->E2 ... : cum differences from 2,4,8,20,40,72,126,240
    seq_tower = [2, 2, 4, 12, 20, 32, 54, 114]
    diffs = [cum[1]] + [cum[k] - cum[k - 1] for k in range(2, 9)]
    res['slabs_from_cartan'] = diffs
    res['slabs_equal_tower_list_(2,2,4,12,20,32,54,114)'] = diffs == seq_tower
    res['sum'] = sum(diffs)
    A = sum(seq_tower[0::2]); B = sum(seq_tower[1::2])
    res['alternating_sums'] = [A, B]
    # how many sign choices (subsets of the 8 slabs) sum to 80 ; to 160
    cnts = Counter()
    for m in range(256):
        cnts[sum(seq_tower[i] for i in range(8) if m >> i & 1)] += 1
    res['subsets_of_slabs_summing_to_80'] = cnts[80]; res['subsets_summing_to_160'] = cnts[160]
    res['subsets_summing_to_80_list'] = [[seq_tower[i] for i in range(8) if m >> i & 1] for m in range(256)
                                          if sum(seq_tower[i] for i in range(8) if m >> i & 1) == 80]
    # without E1's own 2: 7 slabs
    s7 = seq_tower[1:]
    res['without_E1_own_2'] = dict(alternating=[sum(s7[0::2]), sum(s7[1::2])])
    # over node orders: the nested sub-diagram root counts; alternating slab split A:B
    allsplits = Counter()
    for perm in itertools.permutations(range(8)):
        c = [0]
        for k in range(1, 9): c.append(nroots(perm[:k]))
        sl = [c[1]] + [c[k] - c[k - 1] for k in range(2, 9)]
        allsplits[(sum(sl[0::2]), sum(sl[1::2]))] += 1
    res['all_8!_node_orders_alternating_split_(A,B)_counts'] = {str(k): v for k, v in sorted(allsplits.items())}
    res['orders_with_split_80_160'] = allsplits[(80, 160)]; res['orders_total'] = math.factorial(8)
    # the split is slabs of a nested chain; Z_2 and Z_3 gradings of the roots
    allroots = []
    P = roots(range(8))
    allroots = [r for r in P] + [tuple(-x for x in r) for r in P]
    res['n_roots'] = len(allroots)
    Rarr = np.array(allroots)
    z3 = Counter(); z2 = Counter()
    for lam in itertools.product(range(3), repeat=8):
        cl = (Rarr @ np.array(lam)) % 3
        z3[tuple(sorted(np.bincount(cl, minlength=3).tolist()))] += 1
    for lam in itertools.product(range(2), repeat=8):
        cl = (Rarr @ np.array(lam)) % 2
        z2[tuple(sorted(np.bincount(cl, minlength=2).tolist()))] += 1
    res['Z3_gradings_class_counts_(multiset)'] = {str(k): v for k, v in sorted(z3.items())}
    res['Z2_gradings_class_counts'] = {str(k): v for k, v in sorted(z2.items())}
    res['any_grading_with_class_of_80_roots'] = any(80 in k for k in list(z3) + list(z2))
    # grading by a single node coefficient (the Z-grading by simple root k): counts of roots per level
    lvl = {}
    for k in range(8):
        c = Counter(int(r[k]) for r in allroots); lvl[k + 1] = {str(a): b for a, b in sorted(c.items())}
    res['Z_grading_by_simple_root_k_levels'] = lvl
    # roots with the node-1 coefficient odd, etc. : all Z2 gradings already counted
    OUT['H'] = res
    print('H', json.dumps({k: v for k, v in res.items() if 'list' not in k and 'Z_grading' not in k})[:2500], flush=True)


def seqperiod(s):
    P = len(s)
    return next(k for k in range(1, P + 1) if P % k == 0 and all(s[i] == s[(i + k) % P] for i in range(P)))

def partI():
    """what the 24 of a three-pulse cycle is made of: periods of hub, roof, colour, E8 ring in every 8-8-8 cycle,
    for the net with the E8 ring read by nothing (3.48% of starts) and by the return (1.24%)."""
    res = {}
    for variant in ('plain', 'return reads E8', 'hub reads E8', 'landing reads E8'):
        ins, kind, meta = build(3, 8, 4, 'NOR', 'direct', e8=variant)
        C, fa, ff, fro, on, tot = analyse(ins, kind, meta)
        per = C['period']; cnt = Counter(); e8pat = Counter(); nstarts = 0
        for li in np.flatnonzero((per == 24) & (on == 3)):
            h = cycle_bits(C, li, meta['H']); hp = [t for t in range(24) if h[t]]
            if not all(((hp[(i + 1) % 3] - hp[i]) % 24) == 8 for i in range(3)): continue
            e = cycle_bits(C, li, meta['e8']); ro = cycle_bits(C, li, meta['ro']); col = cycle_bits(C, li, 2)
            key = (('hub', seqperiod(h)), ('roof node', seqperiod(ro)), ('colour', seqperiod(col)), ('E8 gate', seqperiod(e)))
            cnt[key] += int(C['basin'][li]); nstarts += int(C['basin'][li])
            e6 = tuple(e[:6]); e8pat[(e6, tuple(sum(e[(t - k) % 24] for k in range(1, 9)) for t in hp))] += 1
        res[variant] = dict(starts_pct=round(100 * nstarts / tot, 4),
                            periods={str(k): round(100 * v / tot, 4) for k, v in cnt.items()},
                            e8_gate_pattern_first_6_and_window_counts={str(k): v for k, v in e8pat.items()})
        print('I', variant, res[variant]['starts_pct'], list(res[variant]['periods'].items()), flush=True)
    OUT['I'] = res


def partJ():
    """BOT-177: the colourless hub (guess: hub = NOR(latch, return) with no colour tap), three pulses 8 apart, bridge length L."""
    res = []
    for e8 in ('plain', 'return reads E8'):
        for L in (3, 4, 5, 6, 7, 8):
            ins, kind, meta = build(3, 8, L, 'NOR', 'direct', e8=e8, colour=False)
            if len(ins) > 25: continue
            C, fa, ff, fro, on, tot = analyse(ins, kind, meta)
            per = C['period']; basin = C['basin']
            n888 = 0
            for li in np.flatnonzero(on == 3):
                P = int(per[li]); h = cycle_bits(C, li, meta['H']); hp = [t for t in range(P) if h[t]]
                if P % 8 == 0 and all(((hp[(i + 1) % 3] - hp[i]) % P) == P // 3 for i in range(3)) and P // 3 == 8: n888 += int(basin[li])
            day_keep = int(basin[(fa == 24)].sum())
            r = dict(e8=e8, L=L, bits=len(ins), share_floor_roof_frame_24_pct=round(100 * day_keep / tot, 3), three_pulses_8_apart_pct=round(100 * n888 / tot, 3))
            res.append(r); print('J', r, flush=True)
    OUT['J'] = res

if __name__ == '__main__':
    for p in sys.argv[1:]:
        globals()['part' + p]()
        json.dump(OUT, open('results_%s.json' % p, 'w'), indent=1, default=str)
