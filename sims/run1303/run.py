"""Run 1303: the tower's day, three pulses and arrow, redone. See lab_notes.md. python run.py [part...]"""
import sys, json, time, itertools
from math import gcd
from fractions import Fraction as Fr
from collections import Counter
import numpy as np
sys.path.insert(0, '.')
from physics.engine import ring, census, bits, frame_period, cycle_states

OUT = {}
def clk(N): return N if N % 2 == 0 else 2 * N          # clock of the one-bit start of a ring of N NOT gates (RingClocks)
def lcm(a, b): return a * b // gcd(a, b)

def build(F, R, L, hub='NOR', ret='direct', e8=None, colour=True, latch_hub=True):
    """net of runs 752/754, rings put in as F (floor) and R (roof)."""
    ins = [[1], [0]] + ring(F, 2)
    H = 2 + F
    ins.append([0, 2] if colour else [0])
    ro = H + 1
    ins += ring(R, ro)
    bo = ro + R
    ins += ring(L, bo)
    ins[bo].append(H)                 # bridge first gate reads the hub
    ins[ro].append(bo + L - 1)        # roof first gate reads the bridge's last
    kind = ['NOR'] * len(ins)
    kind[H] = hub
    nxt = len(ins)
    if ret == 'direct':
        ins[H].append(ro + 3)
    elif ret.startswith('ring'):
        M = int(ret[4:]); ins += ring(M, nxt); ins[nxt].append(ro + 3); ins[H].append(nxt + M - 1); nxt += M
    kind += ['NOR'] * (len(ins) - len(kind))
    g = None
    if e8:
        g = len(ins); hexa = ring(6, g); hexa[2].append(g); ins += hexa; kind += ['NOR'] * 6
        if e8 == 'hub reads E8': ins[H].append(g)
        if e8 == 'landing reads E8': ins[ro].append(g)
        if e8 == 'return reads E8': ins[ro + 3].append(g)
    meta = dict(H=H, ro=ro, bo=bo, F=F, R=R, L=L, e8=g, floor=list(range(2, 2 + F)), roof=list(range(ro, ro + R)))
    return ins, kind, meta

def cycle_bits(C, li, node):
    """the sequence of one node's bit around cycle li (index into labs)"""
    I, fI, labs = C['I'], C['fI'], C['labs']
    start = int(labs[li]); seq = []; s = start
    while True:
        seq.append((int(I[s]) >> node) & 1); s = int(fI[s])
        if s == start: break
    return seq

def rises(seq):
    P = len(seq); return [t for t in range(P) if seq[t] == 1 and seq[t - 1] == 0]

def analyse(ins, kind, meta, want_triples=False):
    n = len(ins); tot = 1 << n
    C = census(ins, kind)
    fr_all = frame_period(C, meta['floor'] + meta['roof'])
    fr_flo = frame_period(C, meta['floor'])
    fr_rof = frame_period(C, meta['roof'])
    hubbits = bits(C['I'], meta['H'])
    ncyc = len(C['period'])
    on = np.bincount(C['inv'], weights=hubbits, minlength=ncyc).astype(np.int64)
    return C, fr_all, fr_flo, fr_rof, on, tot

# --------------------------------------------------------------------------------------------- A
def partA():
    res = []
    for hub in ('NOR', 'NAND'):
        for L in (4, 5, 6, 7):
            for ret in ('none', 'direct', 'ring3', 'ring5'):
                n = 14 + L + (0 if ret == 'none' else 0 if ret == 'direct' else int(ret[4:]))
                if n > 25: res.append(dict(hub=hub, L=L, ret=ret, skipped='more than 25 bits')); continue
                ins, kind, meta = build(3, 8, L, hub, ret)
                t0 = time.time()
                C, fa, ff, fro, on, tot = analyse(ins, kind, meta)
                basin = C['basin']; per = C['period']
                d24 = fa == 24
                share24 = Fr(int(basin[d24].sum()), tot)
                # hub pulses a day on the 24-day cycles, weighted by starts
                hist = Counter(); onshare = Counter(); parity = Counter()
                idxs = np.flatnonzero(d24)
                for li in idxs:
                    P = int(per[li]); w = int(basin[li])
                    pulses = Fr(int(on[li]) * 24, P)
                    hist[str(pulses)] += w
                    onshare[str(Fr(int(on[li]), P))] += w
                    if ff[li] == 6 and fro[li] == 8 and len(idxs) < 40000:
                        fl = rises(cycle_bits(C, li, 2)); rf = rises(cycle_bits(C, li, meta['ro']))
                        if fl and rf:
                            cls = frozenset((b - fl[0]) % 2 for b in rf)
                            parity[''.join(map(str, sorted(cls)))] += w
                res.append(dict(hub=hub, L=L, ret=ret, bits=n, starts=tot, cycles=int(len(per)),
                                share24=str(share24), share24_pct=round(100 * float(share24), 2),
                                pulses_per_day={k: v for k, v in sorted(hist.items())},
                                pulses_per_day_pct={k: round(100 * v / tot, 3) for k, v in sorted(hist.items())},
                                hub_on_share_top={k: v for k, v in onshare.most_common(4)},
                                offset_parity_classes=dict(parity), secs=round(time.time() - t0, 1)))
                print('A', hub, L, ret, 'share24 %.1f%%' % res[-1]['share24_pct'], res[-1]['pulses_per_day_pct'], dict(parity), flush=True)
    OUT['A'] = res

# --------------------------------------------------------------------------------------------- B
def three_pulse_cycles(C, meta, fa, ff, fro, on):
    per = C['period']
    sel = np.flatnonzero((per == 24) & (on == 3))
    out = []
    for li in sel:
        h = cycle_bits(C, li, meta['H'])
        hp = [t for t in range(24) if h[t]]
        gaps = tuple(sorted(((hp[(i + 1) % 3] - hp[i]) % 24) for i in range(3)))
        out.append((int(li), hp, gaps))
    return out

def partB():
    res = {}
    keep = {}
    for variant in (None, 'hub reads E8', 'landing reads E8', 'return reads E8'):
        ins, kind, meta = build(3, 8, 4, 'NOR', 'direct', e8=variant if variant else 'plain')
        if variant is None:   # the E8 ring present but read by nothing
            pass
        t0 = time.time()
        C, fa, ff, fro, on, tot = analyse(ins, kind, meta)
        basin = C['basin']; per = C['period']
        r = dict(bits=len(ins), cycles=int(len(per)), share24_pct=round(100 * float(basin[fa == 24].sum()) / tot, 3))
        # frame here = floor + roof (as in the tower: sp of nodes 2-4 and 6-13)
        # pulses a day on 24-day cycles
        hist = Counter()
        for li in np.flatnonzero(fa == 24):
            hist[str(Fr(int(on[li]) * 24, int(per[li])))] += int(basin[li])
        r['pulses_per_day_pct'] = {k: round(100 * v / tot, 4) for k, v in sorted(hist.items())}
        tp = three_pulse_cycles(C, meta, fa, ff, fro, on)
        e8n = meta['e8']
        w3 = Counter(); wc = Counter(); trip = Counter(); trip_w = Counter(); mod6 = Counter(); mod8 = Counter()
        n3 = 0; n3_colour_tick = 0; n3_weight = 0; n3_w_colour_tick = 0
        for li, hp, gaps in tp:
            w = int(basin[li])
            w3[gaps] += w
            if gaps != (8, 8, 8): continue
            n3 += 1; n3_weight += w
            colour_period = int(ff[li])
            wc[colour_period] += w
            if colour_period == 6: n3_colour_tick += 1; n3_w_colour_tick += w
            if e8n is not None:
                e = cycle_bits(C, li, e8n)
                cnt = tuple(sum(e[(t - k) % 24] for k in range(1, 9)) for t in hp)
                key = ''.join(map(str, sorted(cnt)))
                trip[key] += 1; trip_w[key] += w
        r['three_pulse_gap_sets_starts_pct'] = {str(k): round(100 * v / tot, 4) for k, v in w3.items()}
        r['three_pulses_8_apart'] = dict(cycles=n3, starts=n3_weight, starts_pct=round(100 * n3_weight / tot, 4),
                                          by_colour_period_starts=dict(wc), cycles_with_colour_ticking=n3_colour_tick,
                                          starts_with_colour_ticking=n3_w_colour_tick,
                                          e8_window_counts_sorted_cycles=dict(trip), e8_window_counts_sorted_starts=dict(trip_w))
        # single pulse against the colour clock (run 753 / 760): P == 24, one pulse, colour period 6
        sel = np.flatnonzero((per == 24) & (on == 1))
        nsingle = 0; wsingle = 0
        for li in sel:
            w = int(basin[li])
            if fa[li] != 24 or ff[li] != 6: continue
            h = cycle_bits(C, li, meta['H']); tpulse = h.index(1)
            rf = rises(cycle_bits(C, li, 2)); rr = rises(cycle_bits(C, li, meta['ro']))
            mod6[(tpulse - rf[0]) % 6] += w
            mod8[(tpulse - rr[0]) % 8] += w
            nsingle += 1; wsingle += w
        r['single_pulse_colour_ticking'] = dict(cycles=nsingle, starts=wsingle, pulse_minus_colour_rise_mod6_starts=dict(mod6),
                                                pulse_minus_roof_first_rise_mod8_starts=dict(mod8))
        r['secs'] = round(time.time() - t0, 1)
        res[variant or 'E8 ring present, read by nothing'] = r
        keep[variant] = (C, meta, tp)
        print('B', variant, json.dumps(r)[:900], flush=True)
        if variant == 'return reads E8':
            # deterministic three-pulse cycle for part D: first 8-8-8 cycle in label order
            for li, hp, gaps in tp:
                if gaps == (8, 8, 8):
                    OUT['_cyc'] = dict(e8=cycle_bits(C, li, meta['e8']), hub=hp, colour=cycle_bits(C, li, 2), li=li,
                                       state=cycle_states(C, li)[0])
                    break
    OUT['B'] = res

if __name__ == '__main__':
    parts = sys.argv[1:] or ['A', 'B']
    for p in parts:
        globals()['part' + p]()
    json.dump({k: v for k, v in OUT.items()}, open('results_%s.json' % ''.join(parts), 'w'), indent=1, default=str)
