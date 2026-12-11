"""run2149: question 7 of notes/PLATE-PLAN.md (the feedback loop): what an observer's reading loses, whether the lost
part decides the next meeting, whether the loop closes, and what form the observer's frequencies have.

Exact integers / fractions on src/python/physics/.  Plate dynamics: the dots-only hop of run 2139 (layout (ii)); the meeting rule
'passing the bit' is a PUT-IN, convention of run 2145 (= src/python/physics/engine.py, meet = 'pass'; not imported):
one tick = hop by g = <W a, theta> along link t mod 4, a -> W a, t -> t + 1; then EXACTLY two chronons on one pixel whose
current roots have <a, theta> = -<b, theta> = +-1 are both reflected in theta.
Frame of tick 0: a0 = W^(-t) a.  sigma = <a0, u2> (drift class), f = <a0, b> (day sum).
"""
from __future__ import annotations

import json
import math
import os
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction as Fr

import numpy as np
import sympy as sp

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
from physics import e8, tick, labels  # noqa: E402

T0 = time.time()
RES: dict = {}
PROG = {"stages": [], "done": False}


def stage(name, summary):
    PROG["stages"].append({"stage": name, "seconds": round(time.time() - T0, 1), "summary": summary})
    json.dump(PROG, open(os.path.join(HERE, "progress.json"), "w"), indent=1, default=str)
    rows = "".join(f"<tr><td>{s['stage']}</td><td>{s['seconds']}</td><td><pre>{json.dumps(s['summary'], indent=1, default=str)}</pre></td></tr>"
                   for s in PROG["stages"])
    refresh = "" if PROG["done"] else '<meta http-equiv="refresh" content="3">'
    open(os.path.join(HERE, "dashboard.html"), "w").write(
        f"<!doctype html><html><head><meta charset='utf-8'>{refresh}<title>run2149</title>"
        "<style>body{font:14px system-ui;margin:2em;background:#111;color:#ddd}td{vertical-align:top;padding:4px 10px;"
        "border-top:1px solid #333}pre{margin:0;white-space:pre-wrap}</style></head><body>"
        f"<h2>run2149: what the observer's reading loses, and whether it decides the next meeting "
        f"({'done' if PROG['done'] else 'running'})</h2>"
        "<p>Fed by progress.json (same content). Exact integers and fractions; the meeting rule is a put-in; the uniform "
        "weight over hidden values is an assumption.</p>"
        f"<table><tr><th>stage</th><th>s</th><th>summary</th></tr>{rows}</table></body></html>")
    print(f"[{time.time() - T0:6.1f}s] {name}: {json.dumps(summary, default=str)[:3000]}", flush=True)


def H(counter):
    """Shannon entropy in bits of a Counter of counts."""
    n = sum(counter.values())
    return -sum(v / n * math.log2(v / n) for v in counter.values() if v) if n else 0.0


def Hcond(table):
    """H(O | R) in bits for table[r] = Counter over o."""
    n = sum(sum(c.values()) for c in table.values())
    return sum(sum(c.values()) / n * H(c) for c in table.values())


# ---------------------------------------------------------------------------------------------- tables
R = np.array(e8.ROOTS, dtype=np.int64)
C = np.array(e8.CARTAN, dtype=np.int64)
N = 240
IDX = e8.INDEX
W = tick.tick_matrix()
WPERM = np.array([IDX[tuple(int(v) for v in W @ R[i])] for i in range(N)])
WINV = np.argsort(WPERM)
WPOW = np.zeros((30, N), dtype=np.int64)
WPOW[0] = np.arange(N)
for t in range(1, 30):
    WPOW[t] = WPERM[WPOW[t - 1]]
assert (WPERM[WPOW[29]] == np.arange(N)).all()
PROD = R @ C @ R.T
NEG = np.array([IDX[tuple(int(-v) for v in r)] for r in R])
TH = IDX[tuple(e8.THETA)]
STH = np.array([IDX[tuple(int(v) for v in R[a] - PROD[a, TH] * R[TH])] for a in range(N)])     # s_theta a
BIT = PROD[:, TH]
U2 = (1, 2, 2, 3, 2, 2, 1, 1)
IU2 = IDX[U2]
SIG = PROD[:, IU2]
DAYV = np.array(tick.day_vector(), dtype=np.int64)
FSUM = R @ C @ DAYV
HOPG = BIT[WPERM]
LAYOUT_II = np.array([[1, 0], [-1, 0], [0, 1], [0, -1]], dtype=np.int64)
LAB = [labels.old_label(r) for r in e8.ROOTS]
KIND0 = [l.kind for l in LAB]
KIND = [l.kind + (f" {abs(l.generation)}" if l.generation else "") for l in LAB]
KIND0[IU2] = KIND0[NEG[IU2]] = "light"
KIND[IU2], KIND[NEG[IU2]] = "light(+u2)", "light(-u2)"
FULL = [(l.kind, l.generation, l.colour, l.T3, l.Y, l.charge) for l in LAB]
G = np.array([BIT[WPOW[t]] for t in range(30)]).T          # G[a, t] = <W^t a, theta>
CNT = [(int((G[a] == 0).sum()), int((G[a] != 0).sum())) for a in range(N)]
assert Counter(SIG.tolist()) == {0: 126, 1: 56, -1: 56, 2: 1, -2: 1}

# check the hop against run 2139's saved paths
npz = np.load(os.path.join(HERE, "..", "run2139", "hop_paths.npz"))
assert (npz["roots"] == R).all()
pos4 = np.zeros((N, 4), dtype=np.int64)
cur = np.arange(N)
for t in range(240):
    pos4[np.arange(N), t % 4] += HOPG[cur]
    cur = WPERM[cur]
    assert (pos4 == npz["D"][:, t + 1]).all() and (cur == npz["root_index"][:, t + 1]).all()

# classes (sigma, f); rings
CLS = sorted({(int(SIG[a]), int(FSUM[a])) for a in range(N)})
CID = np.array([CLS.index((int(SIG[a]), int(FSUM[a]))) for a in range(N)])
NC = len(CLS)


def orbits(perm):
    oid = -np.ones(N, dtype=np.int64)
    ph = np.zeros(N, dtype=np.int64)
    k = 0
    for a in range(N):
        if oid[a] >= 0:
            continue
        x, p = a, 0
        while oid[x] < 0:
            oid[x], ph[x] = k, p
            x, p = int(perm[x]), p + 1
        k += 1
    return oid, ph, k


RING, RPH, NRING = orbits(WPERM)                 # W-rings
W2 = WPERM[WPERM]
RING2, RPH2, NRING2 = orbits(W2)                 # rings of W^2 (the shifts that keep sigma)
RLEN = np.array([int((RING == RING[a]).sum()) for a in range(N)])
RLEN2 = np.array([int((RING2 == RING2[a]).sum()) for a in range(N)])
stage("tables", dict(roots=N, classes_sigma_f=NC, W_rings=NRING, W_ring_lengths=dict(sorted(Counter(Counter(RING.tolist()).values()).items())),
                     W2_rings=NRING2, W2_ring_lengths=dict(sorted(Counter(Counter(RING2.tolist()).values()).items())),
                     hop_equals_run2139_paths=True))

# ============================================================================================== LEG 1
def parts(g):
    g = [Fr(int(x)) for x in g]
    mean = sum(g) / 30
    a2 = sum(g[t] * (-1) ** t for t in range(30)) / 30
    p2 = [a2 * (-1) ** t for t in range(30)]
    m3 = [sum(g[t] for t in range(30) if t % 3 == r) / 10 - mean for r in range(3)]
    m5 = [sum(g[t] for t in range(30) if t % 5 == r) / 6 - mean for r in range(5)]
    p3 = [m3[t % 3] for t in range(30)]
    p5 = [m5[t % 5] for t in range(30)]
    rem = [g[t] - mean - p2[t] - p3[t] - p5[t] for t in range(30)]
    return mean, a2, tuple(m3), tuple(m5), rem


PARTS = [parts(G[a]) for a in range(N)]
assert all(all(x == 0 for x in p[4]) for p in PARTS)
assert all(PARTS[a][0] == Fr(int(FSUM[a]), 30) for a in range(N))
kappa = {PARTS[a][1] / int(SIG[a]) for a in range(N) if SIG[a] != 0}
assert len(kappa) == 1 and all(PARTS[a][1] == 0 for a in range(N) if SIG[a] == 0)
kappa = kappa.pop()
# the hidden part: (period-3 table, period-5 table)
HID = [(PARTS[a][2], PARTS[a][3]) for a in range(N)]
bits_fix_root = len({tuple(G[a]) for a in range(N)}) == N
vis_plus_hidden_fix_root = len({(int(SIG[a]), int(FSUM[a]), HID[a]) for a in range(N)}) == N
hidden_alone_classes = Counter(Counter(HID).values())          # how many roots share one hidden part
n_p3 = len({h[0] for h in HID})
n_p5 = len({h[1] for h in HID})
# how few hops identify the current root: a -> (HOPG[a], HOPG[Wa], ...)
kmin = None
for k in range(1, 31):
    if len({tuple(int(HOPG[WPOW[j][a]]) for j in range(k)) for a in range(N)}) == N:
        kmin = k
        break
# amplitudes: mean square of each part over a day
def msq(a):
    mean, a2, m3, m5, _ = PARTS[a]
    return (mean ** 2, a2 ** 2, sum(x * x for x in m3) / 3, sum(x * x for x in m5) / 5)


class_rows = []
single_ring_classes = 0
for ci, (s, f) in enumerate(CLS):
    mem = [a for a in range(N) if CID[a] == ci]
    r2 = Counter(int(RING2[a]) for a in mem)
    r1 = Counter(int(RING[a]) for a in mem)
    # are two rings of the class the same wave up to a shift or a reversal?  (compare hidden parts as sequences)
    seqs = {}
    for a in mem:
        seqs.setdefault(int(RING2[a]), set()).add(tuple(G[a]))
    rel = []
    ks = sorted(seqs)
    for i in range(len(ks)):
        for j in range(i + 1, len(ks)):
            g0 = next(iter(seqs[ks[i]]))
            rev = tuple(g0[(-t) % 30] for t in range(30))
            shifts_rev = {tuple(rev[(t + k) % 30] for t in range(30)) for k in range(30)}
            neg_shift = {tuple(-g0[(t + k) % 30] for t in range(30)) for k in range(30)}
            rel.append(dict(same_up_to_shift=bool(seqs[ks[i]] & seqs[ks[j]]),
                            time_reversed=bool(shifts_rev & seqs[ks[j]]), negated=bool(neg_shift & seqs[ks[j]])))
    amp = Counter(msq(a) for a in mem)
    single = len(r2) == 1
    single_ring_classes += single
    class_rows.append(dict(sigma=s, f=f, roots=len(mem), bits_lost_log2=round(math.log2(len(mem)), 3),
                           rings_of_W2=sorted(r2.values()), rings_of_W=len(r1), ring_length_W=sorted({int(RLEN[a]) for a in mem}),
                           return_time_keeping_sigma=sorted({int(RLEN2[a]) for a in mem}),
                           fibre_is_one_ring=single, counts_EQ=sorted({CNT[a] for a in mem}),
                           kinds=dict(Counter(KIND0[a].lstrip("-") for a in mem)),
                           distinct_hidden_parts=len({HID[a] for a in mem}),
                           mean_squares_steady_p2_p3_p5=[[str(x) for x in k] + [v] for k, v in sorted(amp.items(), key=str)],
                           relations_between_rings=rel))
RES["leg1_parts"] = dict(
    remainder_zero_all_240=True, steady_is_f_over_30=True,
    period2_amplitude_over_sigma=str(kappa), statement="g_t = f/30 + (%s) sigma (-1)^t + p3(t mod 3) + p5(t mod 5)" % kappa,
    thirty_bits_fix_the_root=bits_fix_root, sigma_f_and_hidden_part_fix_the_root=vis_plus_hidden_fix_root,
    roots_sharing_one_hidden_part={str(k): v for k, v in sorted(hidden_alone_classes.items())},
    distinct_period3_parts=n_p3, distinct_period5_parts=n_p5,
    hops_needed_to_identify_the_root=kmin,
    classes=class_rows, classes_that_are_one_ring=single_ring_classes, classes_total=NC)
stage("leg1 parts and classes", dict(kappa=str(kappa), bits_fix_root=bits_fix_root, hops_to_identify=kmin,
                                     distinct_p3=n_p3, distinct_p5=n_p5, single_ring_classes=f"{single_ring_classes} of {NC}",
                                     classes=[dict(c=(r["sigma"], r["f"]), n=r["roots"], rings=r["rings_of_W2"], lost=r["bits_lost_log2"],
                                                   rel=r["relations_between_rings"][:1]) for r in class_rows]))

# ---- worldlines from the origin: plate pixel (layout ii), y2 = px + py, w2 = px - py, lattice time T
TW = 120
PX = np.zeros((N, TW + 1, 2), dtype=np.int64)
TL = np.zeros((N, TW + 1), dtype=np.int64)
cur = np.arange(N)
for t in range(TW):
    PX[:, t + 1] = PX[:, t] + HOPG[cur][:, None] * LAYOUT_II[t % 4][None, :]
    TL[:, t + 1] = TL[:, t] + HOPG[cur]
    cur = WPERM[cur]
Y2 = PX[:, :, 0] + PX[:, :, 1]
W2c = PX[:, :, 0] - PX[:, :, 1]
tt = np.arange(TW + 1)
assert (Y2[:, 60:] - Y2[:, :-60] == -30 * SIG[:, None]).all()          # y(t+60) = y(t) - 15 sigma
assert (W2c[:, 60:] == W2c[:, :-60]).all()                               # the other plate axis is periodic
assert (TL[:, 60:] - TL[:, :-60] == 2 * FSUM[:, None]).all()
C4 = 2 * Y2 + tt[None, :] * SIG[:, None]                                 # 4 c(t)
assert np.abs(C4).max() == 6
assert (C4[:, 60:] == C4[:, :-60]).all()
TP30 = 30 * TL - tt[None, :] * FSUM[:, None]                             # 30 (T - f t / 30)
# periods present in the wobble c, in w, and in T's periodic part (float FFT over 60 ticks: computed)
def periods_present(x):
    out = Counter()
    for a in range(N):
        ft = np.abs(np.fft.rfft(x[a, :60].astype(float)))
        for k in range(1, 31):
            if ft[k] > 1e-9:
                out[Fr(60, k)] += 1
    return {str(k): v for k, v in sorted(out.items(), reverse=True)}


per_c, per_w, per_T = periods_present(C4), periods_present(W2c), periods_present(TP30)
# the steady line: mean over one period of 60
MY = [Fr(int(C4[a, :60].sum()), 120) for a in range(N)]                  # mean of y2 + t sigma / 2   (y2 units)
MW = [Fr(int(W2c[a, :60].sum()), 60) for a in range(N)]                  # mean of w2


def coset(my, mw):
    u = math.floor(my)
    v = u + 2 * math.floor((mw - u) / 2)
    return (my - u, mw - v)


COS = [coset(MY[a], MW[a]) for a in range(N)]
COSY = [MY[a] - math.floor(MY[a]) for a in range(N)]
fib_R1 = Counter()         # full steady line on the plate (both axes)
fib_R1y = Counter()        # only the drift axis read (transverse unread)
r1_rows = []
r1_one_ring = True
for ci, (s, f) in enumerate(CLS):
    mem = [a for a in range(N) if CID[a] == ci]
    g = Counter(COS[a] for a in mem)
    gy = Counter(COSY[a] for a in mem)
    for v in g.values():
        fib_R1[v] += v
    for v in gy.values():
        fib_R1y[v] += v
    # is every R1 fibre inside one ring?
    for key in g:
        if len({int(RING2[a]) for a in mem if COS[a] == key}) > 1:
            r1_one_ring = False
    r1_rows.append(dict(sigma=s, f=f, roots=len(mem), fibre_sizes_both_axes=dict(sorted(Counter(g.values()).items())),
                        fibre_sizes_drift_axis_only=dict(sorted(Counter(gy.values()).items())),
                        distinct_mean_offsets=len(g)))
exp_bits = lambda c: sum(n / N * math.log2(k) for k, n in c.items())
RES["leg1_readings"] = dict(
    wobble_periods_roots_with_that_period=dict(c_along_drift=per_c, transverse=per_w, lattice_time=per_T),
    R0=dict(reading="(sigma, f)", fibre="all roots of the class x every pixel", fibre_sizes_roots={f"{c}": int((CID == i).sum()) for i, c in enumerate(CLS)},
            mean_bits_lost_over_240_roots=round(sum(math.log2(int((CID == CID[a]).sum())) for a in range(N)) / N, 4)),
    R1=dict(reading="(sigma, f, mean line over 60 ticks on both plate axes)", rows=r1_rows,
            roots_by_fibre_size=dict(sorted(fib_R1.items())), mean_bits_lost=round(exp_bits(fib_R1), 4),
            every_fibre_inside_one_ring=r1_one_ring),
    R1_drift_axis_only=dict(roots_by_fibre_size=dict(sorted(fib_R1y.items())), mean_bits_lost_roots_only=round(exp_bits(fib_R1y), 4),
                            note="times the unread transverse positions"),
    R3=dict(reading="pixel and old label of the CURRENT root; t mod 60 unknown (the machine needs t mod 4 only)",
            fibre="roots with that label x 4 link phases",
            kind_only=dict(sorted(Counter(Counter(KIND0).values()).items())),
            kind_and_generation=dict(sorted(Counter(Counter(KIND).values()).items())),
            full_label_kind_gen_colour_T3_Y_charge=dict(sorted(Counter(Counter(FULL).values()).items())),
            mean_bits_lost_kind_only=round(sum(math.log2(4 * Counter(KIND0)[KIND0[a]]) for a in range(N)) / N, 4),
            mean_bits_lost_kind_and_generation=round(sum(math.log2(4 * Counter(KIND)[KIND[a]]) for a in range(N)) / N, 4),
            mean_bits_lost_full_label=round(sum(math.log2(4 * Counter(FULL)[FULL[a]]) for a in range(N)) / N, 4)))
stage("leg1 readings R0 R1 R3", dict(periods=RES["leg1_readings"]["wobble_periods_roots_with_that_period"],
                                     R0_bits=RES["leg1_readings"]["R0"]["mean_bits_lost_over_240_roots"],
                                     R1=dict(by_size=dict(sorted(fib_R1.items())), bits=RES["leg1_readings"]["R1"]["mean_bits_lost"], inside_one_ring=r1_one_ring,
                                             rows=[(r["sigma"], r["f"], r["fibre_sizes_both_axes"]) for r in r1_rows]),
                                     R1y=dict(sorted(fib_R1y.items())), R3={k: v for k, v in RES["leg1_readings"]["R3"].items() if k not in ("reading", "fibre")}))

# ---- R2: the radar reading of run 2148 (y2 units, light |dy2| = dt)
TLO, THI = -400, 500
TTX = np.arange(TLO, THI + 1)


def worldline_y2(a0):
    y = np.zeros(THI - TLO + 1, dtype=np.int64)
    o = -TLO
    SY = (1, -1, 1, -1)
    a = a0
    for t in range(0, THI):
        y[o + t + 1] = y[o + t] + HOPG[a] * SY[t % 4]
        a = int(WPERM[a])
    a = a0
    for t in range(0, TLO, -1):
        b = int(WINV[a])
        y[o + t - 1] = y[o + t] - HOPG[b] * SY[(t - 1) % 4]
        a = b
    return y


TE = np.arange(0, 120)
YE = np.arange(-80, 81)


def radar(obs):
    yo = worldline_y2(obs)
    dist = np.abs(YE[:, None] - yo[None, :])
    a = TTX[None, :] + dist
    b = TTX[None, :] - dist
    a_sufmin = np.minimum.accumulate(a[:, ::-1], axis=1)[:, ::-1]
    b_premax = np.maximum.accumulate(b, axis=1)
    t1 = np.empty((len(YE), len(TE)), dtype=np.int64)
    t2 = np.empty_like(t1)
    for k in range(len(YE)):
        t1[k] = TTX[np.searchsorted(a_sufmin[k], TE, side="right") - 1]
        t2[k] = TTX[np.searchsorted(b_premax[k], TE, side="left")]
    return t1, t2


obs_pick = dict(rest_f2=next(a for a in range(N) if (SIG[a], FSUM[a]) == (0, 2)),
                rest_f0_period5=next(a for a in range(N) if (SIG[a], FSUM[a]) == (0, 0) and CNT[a] == (18, 12)),
                mover_sigma1_f1=next(a for a in range(N) if (SIG[a], FSUM[a]) == (1, 1)))
r2 = {}
OFFS = list(range(20, 29))
for name, ob in obs_pick.items():
    t1, t2 = radar(ob)
    # one ping: events (tE in 30..89, all yE away from the grid's edge) per reading
    cnt = Counter()
    for k in range(10, len(YE) - 10):
        for j in range(len(TE)):
            cnt[(int(t1[k, j]), int(t2[k, j]))] += 1
    per_event = Counter()
    for k in range(10, len(YE) - 10):
        for j in range(30, 90):
            per_event[cnt[(int(t1[k, j]), int(t2[k, j]))]] += 1
    # a track: the readings of one chronon's events at 60 successive ticks
    tracks = {}
    tracks_rel = {}
    for a0 in range(N):
        for off in OFFS:
            ys = Y2[a0, :60] + off
            if ys.min() < YE[0] or ys.max() > YE[-1]:
                continue
            seq = tuple((int(t1[y - YE[0], t]), int(t2[y - YE[0], t])) for t, y in enumerate(ys))
            tracks.setdefault(seq, []).append((a0, off))
    sizes = Counter(len(v) for v in tracks.values())
    nstates = sum(len(v) for v in tracks.values())
    # shorter tracks: how many ticks until all states are told apart
    need = None
    for k in (1, 2, 3, 4, 6, 8, 10, 12, 15, 20, 30, 45, 60):
        d = set()
        nst = 0
        for a0 in range(N):
            for off in OFFS:
                ys = Y2[a0, :k] + off
                d.add(tuple((int(t1[y - YE[0], t]), int(t2[y - YE[0], t])) for t, y in enumerate(ys)))
                nst += 1
        if len(d) == nst:
            need = k
            break
    r2[name] = dict(observer_root=int(ob), one_ping_events_per_reading={str(k): v for k, v in sorted(per_event.items())},
                    one_ping_fibre="240 roots x (events per reading) x unread transverse places",
                    track_60_ticks=dict(states=nstates, distinct_tracks=len(tracks), fibre_sizes=dict(sorted(sizes.items()))),
                    ticks_of_track_that_tell_all_states_apart=need)
RES["leg1_R2_radar"] = r2
stage("leg1 R2 radar", r2)

# ============================================================================================== LEG 2
A_all, B_all = np.meshgrid(np.arange(N), np.arange(N), indexing="ij")
A_all, B_all = A_all.ravel(), B_all.ravel()
KLIST = sorted(set(KIND))
KID = np.array([KLIST.index(k) for k in KIND])
K0LIST = sorted(set(KIND0))
K0ID = np.array([K0LIST.index(k) for k in KIND0])
NK = len(KLIST)


def acc(table, keys, outs):
    code = keys.astype(np.int64) * 1_000_000 + outs.astype(np.int64)
    for c, n in zip(*np.unique(code, return_counts=True)):
        table[int(c) // 1_000_000][int(c) % 1_000_000] += int(n)


T_R0 = defaultdict(Counter)        # (X, Y) -> outcome at R0 level (fire, X', Y')
T_R0p = defaultdict(Counter)       # (X, Y, parity)
T_R0p_fire = defaultdict(Counter)
T_R0t = defaultdict(Counter)       # (X, Y, t mod 30)  -> fire         (the day's phase known, roots not)
T_ring = defaultdict(Counter)      # (ring2 A, ring2 B, parity) -> fire (which wave, not its phase)
T_phase = defaultdict(Counter)     # (X, Y, t0, phase A, phase B) -> fire (phase from the lowest root of its ring: an arbitrary origin)
T_bits = defaultdict(Counter)      # (X, Y, parity, gA, gB) -> R0 outcome   (must be a function)
T_rel = defaultdict(Counter)       # |sigma1 - sigma2| -> fire
T_kout = defaultdict(Counter)      # (X, Y, parity, gA, gB) -> outgoing kinds in the frame of tick 0
T_kin_k = defaultdict(Counter)     # kinds at tick 0 (kind + generation) -> fire
for t0 in range(60):
    w, wi = WPOW[t0 % 30], WPOW[(-t0) % 30]
    ca, cb = w[A_all], w[B_all]
    ga, gb = BIT[ca], BIT[cb]
    fire = (ga + gb == 0) & (np.abs(ga) == 1)
    na, nb = np.where(fire, STH[ca], ca), np.where(fire, STH[cb], cb)
    a1, b1 = wi[na], wi[nb]
    X, Y = CID[A_all], CID[B_all]
    X1, Y1 = CID[a1], CID[b1]
    s1, s2 = SIG[A_all], SIG[B_all]
    assert (SIG[a1][fire] == s1[fire] - ga[fire] * (-1) ** t0).all() and (FSUM[a1][fire] == FSUM[A_all][fire] - ga[fire]).all()
    assert (SIG[b1][fire] == s2[fire] - gb[fire] * (-1) ** t0).all() and (FSUM[b1][fire] == FSUM[B_all][fire] - gb[fire]).all()
    out0 = fire * (NC * NC) + X1 * NC + Y1
    par = t0 % 2
    acc(T_R0, X * NC + Y, out0)
    acc(T_R0p, (X * NC + Y) * 2 + par, out0)
    acc(T_R0p_fire, (X * NC + Y) * 2 + par, fire)
    acc(T_R0t, (X * NC + Y) * 30 + t0 % 30, fire)
    acc(T_ring, (RING2[A_all] * NRING2 + RING2[B_all]) * 2 + par, fire)
    acc(T_phase, (((X * NC + Y) * 60 + t0) * 15 + RPH2[A_all]) * 15 + RPH2[B_all], fire)
    acc(T_bits, (((X * NC + Y) * 2 + par) * 5 + ga + 2) * 5 + gb + 2, out0)
    acc(T_rel, np.abs(s1 - s2), fire)
    acc(T_kout, (((X * NC + Y) * 2 + par) * 5 + ga + 2) * 5 + gb + 2, fire * (NK * NK) + KID[a1] * NK + KID[b1])
    acc(T_kin_k, KID[A_all] * NK + KID[B_all], fire)

rel_tab = {d: dict(cases=sum(c.values()), fires=c.get(1, 0), share=str(Fr(c.get(1, 0), sum(c.values()))),
                   percent=round(100 * c.get(1, 0) / sum(c.values()), 1)) for d, c in sorted(T_rel.items())}
run2145 = {0: "783/11075", 1: "757/7112", 2: "28/121", 3: "27/56", 4: "1"}
reproduced = all(rel_tab[d]["share"] == run2145[d] for d in range(5))


def Pfire(c):
    return Fr(c.get(1, 0), sum(c.values()))


pair_rows = []
for key in sorted(T_R0):
    X, Y = key // NC, key % NC
    c = T_R0[key]
    tot = sum(c.values())
    fired = sum(v for o, v in c.items() if o >= NC * NC)
    pe, po = Pfire(T_R0p_fire[key * 2]), Pfire(T_R0p_fire[key * 2 + 1])
    outs = {f"{CLS[(o % (NC * NC)) // NC]} {CLS[o % NC]}": v for o, v in sorted(c.items()) if o >= NC * NC}
    pair_rows.append(dict(X=CLS[X], Y=CLS[Y], cases=tot, P_fire=str(Fr(fired, tot)), P_fire_even_tick=str(pe), P_fire_odd_tick=str(po),
                          H_outcome_bits=round(H(c), 4), outcomes_when_fired=outs))
det_pairs = [r for r in pair_rows if r["P_fire"] in ("0", "1")]
und_pairs = [r for r in pair_rows if r["P_fire"] not in ("0", "1")]
cases_total = sum(r["cases"] for r in pair_rows)
# the same by sigma pair only (the coarsest), as run 2145
T_sig = defaultdict(Counter)
for r in pair_rows:
    T_sig[(r["X"][0], r["Y"][0])]["cases"] += r["cases"]
    T_sig[(r["X"][0], r["Y"][0])]["fires"] += int(Fr(r["P_fire"]) * r["cases"])
sig_rows = {str(k): str(Fr(v["fires"], v["cases"])) for k, v in sorted(T_sig.items())}

# R3: kinds of the CURRENT roots (no tick count): a and b uniform
ga, gb = BIT[A_all], BIT[B_all]
fire = (ga + gb == 0) & (np.abs(ga) == 1)
na, nb = np.where(fire, STH[A_all], A_all), np.where(fire, STH[B_all], B_all)
T_R3 = defaultdict(Counter)
T_R3f = defaultdict(Counter)
T_R30 = defaultdict(Counter)
T_R3full = defaultdict(Counter)
acc(T_R3, KID[A_all] * NK + KID[B_all], fire * (NK * NK) + KID[na] * NK + KID[nb])
acc(T_R3f, KID[A_all] * NK + KID[B_all], fire)
acc(T_R30, K0ID[A_all] * len(K0LIST) + K0ID[B_all], fire)
FLIST = sorted(set(FULL), key=str)
FID = np.array([FLIST.index(x) for x in FULL])
acc(T_R3full, FID[A_all] * len(FLIST) + FID[B_all], fire * (len(FLIST) ** 2) + FID[na] * len(FLIST) + FID[nb])
r3_det = sum(1 for c in T_R3f.values() if len(c) == 1)
r3_det_fire = sum(1 for c in T_R3f.values() if len(c) == 1 and 1 in c)
r3_det_w = sum(sum(c.values()) for c in T_R3f.values() if len(c) == 1)
r3f_det = sum(1 for c in T_R3full.values() if len(c) == 1)
r3f_det_w = sum(sum(c.values()) for c in T_R3full.values() if len(c) == 1)
r3f_fire_det = sum(1 for c in T_R3full.values() if len(c) == 1 and next(iter(c)) >= len(FLIST) ** 2)
ex3 = sorted(((Pfire(c), KLIST[k // NK], KLIST[k % NK]) for k, c in T_R3f.items()), reverse=True)
RES["leg2"] = dict(
    weight="uniform over ordered pairs of starting roots and 60 phases (an ASSUMPTION), as run 2145; a = b included as cases",
    by_relative_drift=rel_tab, reproduces_run2145_shares=reproduced, by_sigma_pair=sig_rows,
    R0=dict(class_pairs=len(pair_rows), determined=len(det_pairs), determined_fire_always=[(r["X"], r["Y"]) for r in det_pairs if r["P_fire"] == "1"],
            determined_never=[(r["X"], r["Y"]) for r in det_pairs if r["P_fire"] == "0"],
            undetermined=len(und_pairs), weight_of_undetermined=str(Fr(sum(r["cases"] for r in und_pairs), cases_total)),
            H_fire_given_R0=round(Hcond({k: Counter({0: sum(v for o, v in c.items() if o < NC * NC), 1: sum(v for o, v in c.items() if o >= NC * NC)})
                                         for k, c in T_R0.items()}), 5),
            H_outcome_given_R0=round(Hcond(T_R0), 5),
            H_fire_given_R0_and_tick_parity=round(Hcond(T_R0p_fire), 5),
            H_outcome_given_R0_and_tick_parity=round(Hcond(T_R0p), 5),
            H_fire_given_R0_and_day_phase_t_mod_30=round(Hcond(T_R0t), 5),
            H_fire_given_which_rings_and_parity=round(Hcond(T_ring), 5),
            H_fire_given_R0_tick_and_phase_on_ring_without_ring=round(Hcond(T_phase), 5),
            H_outcome_given_R0_parity_and_the_two_bits=round(Hcond(T_bits), 5),
            H_outgoing_kinds_given_R0_parity_and_the_two_bits=round(Hcond(T_kout), 5),
            H_fire_unconditional=round(H(Counter({0: cases_total - sum(c.get(1, 0) for c in T_rel.values()), 1: sum(c.get(1, 0) for c in T_rel.values())})), 5),
            rows=pair_rows),
    R3=dict(kind_and_generation_pairs=len(T_R3f), determined=r3_det, determined_and_fires=r3_det_fire,
            weight_determined=str(Fr(r3_det_w, N * N)),
            H_fire_given_kind_only=round(Hcond(T_R30), 5), H_fire_given_kind_and_generation=round(Hcond(T_R3f), 5),
            H_outcome_kinds_given_kind_and_generation=round(Hcond(T_R3), 5),
            full_label_pairs=len(T_R3full), full_label_pairs_determined=r3f_det, of_them_firing=r3f_fire_det,
            weight_determined_full_label=str(Fr(r3f_det_w, N * N)), H_outcome_given_full_label=round(Hcond(T_R3full), 5),
            highest_P_fire=[(str(p), a, b) for p, a, b in ex3[:8]],
            H_fire_given_kinds_at_tick_0_frame=round(Hcond(T_kin_k), 5)))
stage("leg2 one meeting", dict(by_relative_drift=rel_tab, reproduced=reproduced, by_sigma_pair=sig_rows,
                               R0={k: v for k, v in RES["leg2"]["R0"].items() if k != "rows"}, R3=RES["leg2"]["R3"]))

# ---- a random gas: actual frequencies (computed; one seed)
def gas(L, n, ticks, seed):
    rng = np.random.default_rng(seed)
    root = rng.integers(0, N, n)
    px = rng.integers(0, L, (n, 2))
    meet = defaultdict(Counter)       # (X, Y, parity) unordered -> fire
    rel = defaultdict(Counter)
    multi = 0
    for t in range(ticks):
        px = (px + HOPG[root][:, None] * LAYOUT_II[t % 4][None, :]) % L
        root = WPERM[root]
        tc = t + 1
        pid = px[:, 0] * L + px[:, 1]
        o = np.argsort(pid, kind="stable")
        sp_ = pid[o]
        same = sp_[1:] == sp_[:-1]
        first = same.copy()
        first[1:] &= ~same[:-1]
        first[:-1] &= ~same[1:]
        multi += int(same.sum() - first.sum())
        i = np.nonzero(first)[0]
        if not len(i):
            continue
        ia, ib = o[i], o[i + 1]
        ra, rb = root[ia], root[ib]
        f = (BIT[ra] + BIT[rb] == 0) & (np.abs(BIT[ra]) == 1)
        wi = WPOW[(-tc) % 30]
        a0, b0 = wi[ra], wi[rb]
        for x, y, ff, sa, sb in zip(CID[a0].tolist(), CID[b0].tolist(), f.tolist(), SIG[a0].tolist(), SIG[b0].tolist()):
            meet[(min(x, y), max(x, y), tc % 2)][int(ff)] += 1
            rel[abs(sa - sb)][int(ff)] += 1
        root[ia[f]], root[ib[f]] = STH[ra[f]], STH[rb[f]]
    return meet, rel, multi


gmeet, grel, gmulti = gas(24, 72, 40000, 2149)
PF = {}
for key, c in T_R0p_fire.items():
    xy, par = key // 2, key % 2
    PF[(xy // NC, xy % NC, par)] = Pfire(c)
exp_f = sum(float(PF[(x, y, p)]) * sum(c.values()) for (x, y, p), c in gmeet.items())
var_f = sum(float(PF[(x, y, p)]) * (1 - float(PF[(x, y, p)])) * sum(c.values()) for (x, y, p), c in gmeet.items())
obs_f = sum(c.get(1, 0) for c in gmeet.values())
gas_rel = {d: dict(meetings=sum(c.values()), fires=c.get(1, 0), percent=round(100 * c.get(1, 0) / sum(c.values()), 2),
                   uniform_weight_percent=rel_tab[d]["percent"]) for d, c in sorted(grel.items())}
RES["leg2_gas"] = dict(torus=24, chronons=72, ticks=40000, seed=2149, meetings_of_exactly_two=sum(sum(c.values()) for c in gmeet.values()),
                       pixels_with_three_or_more_pair_counts=gmulti, by_relative_drift=gas_rel, fires_observed=obs_f,
                       fires_expected_from_uniform_hidden_given_the_class_pairs_met=round(exp_f, 1),
                       binomial_sigma=round(math.sqrt(var_f), 1))
stage("leg2 random gas", RES["leg2_gas"])

# ============================================================================================== LEG 3
# (i) the map on a firing pair
fset = [(a, b) for a in range(N) for b in range(N) if BIT[a] + BIT[b] == 0 and abs(BIT[a]) == 1]
img = {(int(STH[a]), int(STH[b])) for a, b in fset}
invol = img == set(fset) and all(STH[STH[a]] == a for a in range(N))
nplus, nminus = int((BIT == 1).sum()), int((BIT == -1).sum())
# what the visible outcome leaves open about the new root: per chronon, class X, parity, bit g
left = defaultdict(list)
for par in (0, 1):
    for a in range(N):
        if abs(BIT[a]) != 1:
            continue
        a0 = a if par == 0 else int(WINV[a])          # frame of tick 0 for parity: W^(-t) with t odd changes sigma's sign only
        cls_in = (int(SIG[a]) * (-1) ** par, int(FSUM[a]))
        b = int(STH[a])
        cls_out = (int(SIG[b]) * (-1) ** par, int(FSUM[b]))
        left[(cls_in, par, int(BIT[a]), cls_out)].append((a, b))
left_rows = [dict(class_in=k[0], parity=k[1], bit=k[2], class_out=k[3], roots=len(v), bits_still_hidden=round(math.log2(len(v)), 3),
                  rings_out=len({int(RING2[b]) for _, b in v}))
             for k, v in sorted(left.items())]
one_out_class = all(len({kk[3] for kk in left if kk[:3] == k[:3]}) == 1 for k in left)
RES["leg3_map"] = dict(firing_ordered_pairs_of_current_roots=len(fset), roots_with_bit_plus1=nplus, roots_with_bit_minus1=nminus,
                       map_is_an_involution_of_the_firing_pairs=invol,
                       per_chronon="a -> s_theta a = a - g theta swaps the roots of bit +1 with those of bit -1, one to one",
                       visible_out_class_is_fixed_by_visible_in_class_parity_and_bit=one_out_class,
                       new_root_given_visible_in_and_out=left_rows,
                       mean_bits_still_hidden_after_a_firing=round(sum(len(v) * math.log2(len(v)) for v in left.values()) / sum(len(v) for v in left.values()), 4))
stage("leg3 map on phases", {k: v for k, v in RES["leg3_map"].items() if k != "new_root_given_visible_in_and_out"}
      | {"rows": [(r["class_in"], r["parity"], r["bit"], r["class_out"], r["roots"]) for r in left_rows[:12]]})

# (ii) small closed systems: an ensemble = one visible start, every (or a sample of) hidden roots
CIDT = np.stack([CID, CID[WINV]])                      # class id in the frame of tick 0, by tick parity
MULT = np.uint64(1000003)


def closed(classes, pix0, L, ticks, seed=0, sample=None, cell=3):
    n = len(classes)
    mems = [[a for a in range(N) if (int(SIG[a]), int(FSUM[a])) == c] for c in classes]
    full = int(np.prod([len(m) for m in mems]))
    if sample is None or sample >= full:
        grids = np.meshgrid(*[np.array(m) for m in mems], indexing="ij")
        root = np.stack([g.ravel() for g in grids], 1)
    else:
        rng = np.random.default_rng(seed)
        root = np.unique(np.stack([rng.choice(np.array(m), sample) for m in mems], 1), axis=0)
    E = len(root)
    root0 = root.copy()
    px = np.tile(np.array(pix0, dtype=np.int64)[None], (E, 1, 1))
    levels = ("classes_only", "classes_and_coarse_place", "exact_pixels", "exact_pixels_and_kinds")
    h = {lv: np.zeros(E, dtype=np.uint64) for lv in levels}
    nfire = np.zeros(E, dtype=np.int64)
    nmeet = np.zeros(E, dtype=np.int64)
    D = {lv: [] for lv in levels}
    last_split = {lv: 0 for lv in levels}
    prevD = {lv: 1 for lv in levels}
    uniq_at = {lv: np.full(E, -1, dtype=np.int64) for lv in levels}
    fires_at_uniq = {lv: np.full(E, -1, dtype=np.int64) for lv in levels}
    marks = sorted(set([1, 2, 3, 4, 6, 8, 12, 15, 20, 30, 45, 60, 120, 240, 480, 1000, 2000, 4000, 8000, 16000, ticks]))
    curve = {lv: {} for lv in levels}
    split_ticks = {lv: 0 for lv in levels}
    with np.errstate(over="ignore"):
        for t in range(ticks):
            px = (px + HOPG[root][:, :, None] * LAYOUT_II[t % 4][None, None, :]) % L
            root = WPERM[root]
            tc = t + 1
            pid = px[:, :, 0] * L + px[:, :, 1]
            eq = pid[:, :, None] == pid[:, None, :]
            occ = eq.sum(2)
            for i in range(n):
                for j in range(i + 1, n):
                    m = eq[:, i, j] & (occ[:, i] == 2)
                    if not m.any():
                        continue
                    nmeet += m
                    ri, rj = root[:, i], root[:, j]
                    f = m & (BIT[ri] + BIT[rj] == 0) & (np.abs(BIT[ri]) == 1)
                    if f.any():
                        root[f, i], root[f, j] = STH[ri[f]], STH[rj[f]]
                        nfire += f
            cls = CIDT[tc % 2][root]                                # (E, n)
            sym = dict(classes_only=cls, classes_and_coarse_place=cls * 64 + (px[:, :, 0] // cell) * 8 + px[:, :, 1] // cell,
                       exact_pixels=pid, exact_pixels_and_kinds=pid * 256 + KID[root])
            for lv in levels:
                s = sym[lv].astype(np.uint64)
                for i in range(n):
                    h[lv] = h[lv] * MULT + s[:, i] + np.uint64(17)
                if prevD[lv] < E:
                    u, inv, cnts = np.unique(h[lv], return_inverse=True, return_counts=True)
                    d = len(u)
                    if d > prevD[lv]:
                        last_split[lv] = tc
                        split_ticks[lv] += 1
                    prevD[lv] = d
                    newly = (cnts[inv] == 1) & (uniq_at[lv] < 0)
                    uniq_at[lv][newly] = tc
                    fires_at_uniq[lv][newly] = nfire[newly]
                if tc in marks:
                    cnts = np.unique(h[lv], return_counts=True)[1]
                    curve[lv][tc] = dict(distinct_records=int(len(cnts)), bits_learnt=round(math.log2(E) - float((cnts * np.log2(cnts)).sum()) / E, 3),
                                         states_told_apart=int((cnts == 1).sum()))
    out = dict(classes=classes, pixels_at_start=pix0, torus=L, ticks=ticks, hidden_states=E, of_all=full, hidden_bits=round(math.log2(E), 3),
               meetings_per_member=round(float(nmeet.mean()), 2), firings_per_member=round(float(nfire.mean()), 2),
               members_that_never_fire=int((nfire == 0).sum()))
    for lv in levels:
        cnts = np.unique(h[lv], return_counts=True)[1]
        ua = uniq_at[lv]
        out[lv] = dict(curve=curve[lv], last_tick_at_which_a_record_class_split=last_split[lv], ticks_with_a_split=split_ticks[lv],
                       states_told_apart_at_end=int((cnts == 1).sum()), largest_class_left=int(cnts.max()),
                       bits_learnt_at_end=round(math.log2(E) - float((cnts * np.log2(cnts)).sum()) / E, 3),
                       median_tick_told_apart=(int(np.median(ua[ua >= 0])) if (ua >= 0).any() else None),
                       max_tick_told_apart=(int(ua.max()) if (ua >= 0).any() else None),
                       median_firings_seen_before_told_apart=(float(np.median(fires_at_uniq[lv][ua >= 0])) if (ua >= 0).any() else None))
    return out


SYS = [
    dict(name="two resting, (0,2) and (0,-2)", classes=[(0, 2), (0, -2)], pix0=[[0, 0], [2, 3]], L=6, ticks=16000),
    dict(name="two movers head on, (1,1) and (-1,-1)", classes=[(1, 1), (-1, -1)], pix0=[[0, 0], [2, 3]], L=6, ticks=16000),
    dict(name="two resting f = 0 (pure tones)", classes=[(0, 0), (0, 0)], pix0=[[0, 0], [2, 3]], L=6, ticks=16000),
    dict(name="a mover and a rester, (1,1) and (0,2)", classes=[(1, 1), (0, 2)], pix0=[[0, 0], [2, 3]], L=6, ticks=16000),
    dict(name="four: (0,2) (0,-2) (1,1) (-1,-1)", classes=[(0, 2), (0, -2), (1, 1), (-1, -1)], pix0=[[0, 0], [2, 3], [4, 1], [1, 5]], L=6, ticks=8000,
         sample=3000),
    dict(name="six: + (0,4) (0,-4)", classes=[(0, 2), (0, -2), (1, 1), (-1, -1), (0, 4), (0, -4)],
         pix0=[[0, 0], [2, 3], [4, 1], [1, 5], [5, 4], [3, 2]], L=6, ticks=4000, sample=3000),
]
RES["leg3_closed"] = []
for s in SYS:
    o = closed(s["classes"], s["pix0"], s["L"], s["ticks"], seed=2149, sample=s.get("sample"))
    o["name"] = s["name"]
    RES["leg3_closed"].append(o)
    stage("leg3 closed: " + s["name"], {k: (v if not isinstance(v, dict) else {kk: vv for kk, vv in v.items() if kk != "curve"} |
                                             {"curve": {t: (c["distinct_records"], c["bits_learnt"]) for t, c in v["curve"].items()}})
                                         for k, v in o.items()})

# ============================================================================================== LEG 4
# class level: shares of bit +1, -1, +-2 among the current roots of class X at tick parity par
def shares(ci, par):
    mem = [a for a in range(N) if CID[a] == ci]
    curr = [a if par == 0 else int(WPERM[a]) for a in mem]
    n = len(mem)
    b = Counter(int(BIT[a]) for a in curr)
    return Fr(b[1], n), Fr(b[-1], n), Fr(b[2], n), Fr(b[-2], n)


SH = {(ci, par): shares(ci, par) for ci in range(NC) for par in (0, 1)}
prod_ok = True
for (x, y, par), p in PF.items():
    px_, mx, _, _ = SH[(x, par)]
    py_, my, _, _ = SH[(y, par)]
    prod_ok &= p == px_ * my + mx * py_
mform = {}
m_ok = {"+": True, "-": True}
share_rows = []
for (ci, par), (pp, pm, p2p, p2m) in sorted(SH.items()):
    s, f = CLS[ci]
    om, m = pp + pm, pp - pm
    mfull = m + 2 * (p2p - p2m)
    for sgn, name in ((1, "+"), (-1, "-")):
        m_ok[name] &= mfull == Fr(f + sgn * (-1) ** par * 15 * s, 30)
    share_rows.append(dict(cls=(s, f), parity=par, p_plus=str(pp), p_minus=str(pm), omega=str(om), m=str(m), mean_bit=str(mfull),
                           share_bit_pm2=str(p2p + p2m)))
# is omega a function of (sigma, f, parity)?  (it is by construction of a class average); is it one value over the rings of a class?
omega_by_ring = defaultdict(set)
for a in range(N):
    for par in (0, 1):
        ring = [x for x in range(N) if RING2[x] == RING2[a]]
        curr = [x if par == 0 else int(WPERM[x]) for x in ring]
        omega_by_ring[(int(CID[a]), par)].add(Fr(sum(1 for x in curr if abs(BIT[x]) == 1), len(ring)))
omega_one_value = {str((CLS[k[0]], k[1])): sorted(str(x) for x in v) for k, v in omega_by_ring.items() if len(v) > 1}
dens = Counter(p.denominator for p in PF.values())
vals = sorted(set(PF.values()))
cos2 = {Fr(0), Fr(1, 4), Fr(1, 2), Fr(3, 4), Fr(1)}                      # the only rational cos^2 of rational multiples of pi (Niven)
n_cos2 = sum(1 for p in PF.values() if p in cos2)
n_cos2_nontrivial = sum(1 for p in PF.values() if p in cos2 and p not in (0, 1))
# square of a sum: psi_X = +-sqrt(P_XX)/2; is P_XY = (psi_X + psi_Y)^2 for some signs?
born_hits = born_tot = 0
born_examples = []
for (x, y, par), p in PF.items():
    if x >= y:
        continue
    born_tot += 1
    a, b = float(PF[(x, x, par)]), float(PF[(y, y, par)])
    cands = [(math.sqrt(a) / 2 + math.sqrt(b) / 2) ** 2, (math.sqrt(a) / 2 - math.sqrt(b) / 2) ** 2]
    hit = any(abs(float(p) - c) < 1e-12 for c in cands)
    born_hits += hit
    if hit and len(born_examples) < 6:
        born_examples.append((CLS[x], CLS[y], par, str(p)))
# rank and signature of the matrix P_XY (per parity)
rank_sig = {}
for par in (0, 1):
    M = np.array([[float(PF[(x, y, par)]) for y in range(NC)] for x in range(NC)])
    ev = np.linalg.eigvalsh(M)
    rank_sig[par] = dict(rank=int((np.abs(ev) > 1e-12).sum()), positive=int((ev > 1e-12).sum()), negative=int((ev < -1e-12).sum()))
# against the product of the bit shares Q/30 and the plain 'opposite bits' share
cmp_rows = []
for (x, y, par), p in sorted(PF.items()):
    if x > y:
        continue
    ox, oy = SH[(x, par)][0] + SH[(x, par)][1], SH[(y, par)][0] + SH[(y, par)][1]
    mx, my = SH[(x, par)][0] - SH[(x, par)][1], SH[(y, par)][0] - SH[(y, par)][1]
    cmp_rows.append(dict(X=CLS[x], Y=CLS[y], parity=par, P_fire=str(p), omega_x_omega=str(ox * oy), half_omega_omega=str(ox * oy / 2),
                         m_x_m=str(mx * my), ratio_to_half_omega_omega=(str(p / (ox * oy / 2)) if ox * oy else None)))
RES["leg4_class"] = dict(
    exact_formula="P(fire | X, Y, parity) = p+_X p-_Y + p-_X p+_Y = (omega_X omega_Y - m_X m_Y) / 2",
    formula_holds_for_every_class_pair_and_parity=prod_ok,
    mean_bit_is_f_plus_15_sigma_sign_over_30={"sign +(-1)^parity": m_ok["+"], "sign -(-1)^parity": m_ok["-"]},
    shares=share_rows, classes_where_omega_differs_between_rings=omega_one_value,
    denominators_of_P_fire={str(k): v for k, v in sorted(dens.items())}, distinct_values=len(vals),
    values=[str(v) for v in vals],
    values_equal_to_a_rational_cos2=n_cos2, of_them_not_0_or_1=n_cos2_nontrivial, of=len(PF),
    square_of_a_sum_test=dict(pairs_X_lt_Y=born_tot, pairs_fitting=born_hits, examples=born_examples),
    matrix_P_XY_rank_and_signature=rank_sig, comparison=cmp_rows)
stage("leg4 class level", {k: v for k, v in RES["leg4_class"].items() if k not in ("shares", "comparison")}
      | {"shares": [(r["cls"], r["parity"], r["p_plus"], r["p_minus"], r["share_bit_pm2"]) for r in share_rows]})

# fixed pair of roots at a common phase: P_ab = share of the day's 30 phases at which they fire
Gc = np.where(np.abs(G) == 1, G, 0)                  # bits +-2 (the roots +-theta) do not fire
NAB = (np.abs(Gc) @ np.abs(Gc).T)                    # 30 x share of ticks both carry a bit +-1
CAB1 = Gc @ Gc.T
FAB = (NAB - CAB1) // 2                              # 30 P_ab
chk = np.zeros((N, N), dtype=np.int64)
for t in range(30):
    ga, gb = G[:, t][:, None], G[:, t][None, :]
    chk += ((ga + gb == 0) & (np.abs(ga) == 1))
assert (chk == FAB).all()
CAB = G @ G.T                                        # 30 x correlation of the true bits
# exact projections on the tick's blocks
Ws = sp.Matrix(W.tolist())
Cs = sp.Matrix(C.tolist())
th = sp.Matrix(list(e8.THETA))
pw = [sp.eye(8)]
for t in range(1, 30):
    pw.append(Ws * pw[-1])
assert Ws * pw[-1] == sp.eye(8)
chi = {1: lambda t: 1, 2: lambda t: (-1) ** t, 3: lambda t: 2 if t % 3 == 0 else -1, 5: lambda t: 4 if t % 5 == 0 else -1}
P = {k: sum((chi[k](t) * pw[t] for t in range(30)), sp.zeros(8, 8)) / 30 for k in chi}
assert sum(P.values(), sp.zeros(8, 8)) == sp.eye(8) and all(P[k] * P[k] == P[k] for k in P)
ranks = {k: P[k].rank() for k in P}
Mform = sum(((pw[t].T * Cs * th) * (pw[t].T * Cs * th).T for t in range(30)), sp.zeros(8, 8))     # sum_t g_t(a) g_t(b) = a^T Mform b
Rm = sp.Matrix(R.tolist())
assert (np.array((Rm * Mform * Rm.T).tolist(), dtype=np.int64) == CAB).all()
lam = {}
blockM = {}
for k in P:
    Mk = P[k].T * Mform * P[k]
    Ck = P[k].T * Cs * P[k]
    blockM[k] = Mk
    # proportional?
    ratio = None
    for i in range(8):
        for j in range(8):
            if Ck[i, j] != 0:
                ratio = Mk[i, j] / Ck[i, j]
                break
        if ratio is not None:
            break
    lam[k] = ratio if (Mk - ratio * Ck) == sp.zeros(8, 8) else None
cross_zero = all((P[k].T * Mform * P[l]) == sp.zeros(8, 8) for k in P for l in P if k != l)
# the period-5 block: two planes (turns by 2 pi/5 and 4 pi/5) split by S = W + W^-1 with values 1/phi and -phi
lam5 = None
if lam[5] is None:
    phi = (1 + sp.sqrt(5)) / 2
    S = Ws + pw[29]
    P5a = (P[5] * (S + phi * sp.eye(8)) / (2 * phi - 1)).applyfunc(sp.simplify)       # S = 1/phi = phi - 1
    P5b = (P[5] - P5a).applyfunc(sp.simplify)
    out5 = {}
    for nm, Pp in (("turn 2pi/5", P5a), ("turn 4pi/5", P5b)):
        Mk = (Pp.T * Mform * Pp).applyfunc(sp.simplify)
        Ck = (Pp.T * Cs * Pp).applyfunc(sp.simplify)
        ratio = None
        for i in range(8):
            for j in range(8):
                if sp.simplify(Ck[i, j]) != 0:
                    ratio = sp.simplify(Mk[i, j] / Ck[i, j])
                    break
            if ratio is not None:
                break
        ok = (Mk - ratio * Ck).applyfunc(sp.simplify) == sp.zeros(8, 8)
        out5[nm] = dict(lambda_=str(sp.nsimplify(sp.simplify(ratio))), in_phi=str(sp.simplify(ratio.subs(sp.sqrt(5), 2 * sp.Symbol("phi") - 1))),
                        proportional=bool(ok), float=float(ratio))
    lam5 = out5
# block contributions to the correlation for every pair (integers: 30 x share), and how P_ab splits
blk = {k: np.array((Rm * blockM[k] * Rm.T * 30).tolist(), dtype=object) for k in P}           # 30 x contribution, Fractions as sympy
blk_i = {k: np.array([[int(x) for x in row] for row in (Rm * blockM[k] * Rm.T * 30).tolist()], dtype=np.int64) for k in P}
assert (sum(blk_i.values()) == 30 * CAB).all()
steady_ok = (blk_i[1] == np.outer(FSUM, FSUM)).all()                     # 30*sum = f_a f_b  -> share f_a f_b / 900
p2_coef = {Fr(int(blk_i[2][a, b]), int(SIG[a] * SIG[b])) for a in range(N) for b in range(N) if SIG[a] * SIG[b] != 0}
# distribution of P_ab
dist_P = Counter(FAB.ravel().tolist())
# P_ab against the independent-phase formula with the two roots' own rings
ring_sh = {}
for a in range(N):
    ring = [x for x in range(N) if RING[x] == RING[a]]
    ring_sh[a] = (Fr(sum(1 for x in ring if BIT[x] == 1), len(ring)), Fr(sum(1 for x in ring if BIT[x] == -1), len(ring)))
indep = np.array([[float(ring_sh[a][0] * ring_sh[b][1] + ring_sh[a][1] * ring_sh[b][0]) for b in range(N)] for a in range(N)])
diff = FAB / 30 - indep
# example pairs: opposite pair, same root, electron pair
ex_pairs = []
for a in list(range(0, N, 37)):
    for b in (int(NEG[a]), int(WPERM[a]), (a * 7 + 11) % N):
        ex_pairs.append(dict(a=KIND[a], b=KIND[b], sigma=(int(SIG[a]), int(SIG[b])), f=(int(FSUM[a]), int(FSUM[b])),
                             P_fire=str(Fr(int(FAB[a, b]), 30)), both_carry_a_bit=str(Fr(int(NAB[a, b]), 30)),
                             correlation=str(Fr(int(CAB[a, b]), 30)),
                             steady=str(Fr(int(blk_i[1][a, b]), 900)), period2=str(Fr(int(blk_i[2][a, b]), 900)),
                             period3=str(Fr(int(blk_i[3][a, b]), 900)), period5=str(Fr(int(blk_i[5][a, b]), 900))))
opp = [Fr(int(FAB[a, NEG[a]]), 30) for a in range(N)]
RES["leg4_pair"] = dict(
    exact_formula="P_ab = (1/30) #{t: g_t(a) = -g_t(b) = +-1} = (N_ab - C_ab)/2, N_ab = <|g_a| |g_b|>, C_ab = <g_a g_b> (bits +-2 set to 0)",
    checked_all_57600_pairs=True,
    correlation="<g_a g_b> = sum_k lambda_k <P_k a, P_k b> over the tick's blocks (steady, period 2, 3, 5); cross terms vanish: %s" % cross_zero,
    block_ranks=ranks, lambda_={str(k): (str(v) if v is not None else "not one number") for k, v in lam.items()}, period5_planes=lam5,
    steady_term_is_fa_fb_over_900=bool(steady_ok), period2_term_over_sigma_a_sigma_b=[str(x / 900) for x in p2_coef],
    P_ab_values_thirtieths={str(k): v for k, v in sorted(dist_P.items())},
    opposite_pair_P_values={str(k): v for k, v in sorted(Counter(opp).items())},
    common_phase_minus_independent_phase=dict(max_abs=round(float(np.abs(diff).max()), 4), rms=round(float(np.sqrt((diff ** 2).mean())), 4),
                                              pairs_equal=int((np.abs(diff) < 1e-12).sum())),
    examples=ex_pairs)
stage("leg4 fixed pair", {k: v for k, v in RES["leg4_pair"].items() if k != "examples"} | {"examples": ex_pairs[:6]})

RES["runtime_seconds"] = round(time.time() - T0, 1)
json.dump(RES, open(os.path.join(HERE, "results.json"), "w"), indent=1, default=str)
PROG["done"] = True
stage("done", dict(runtime_seconds=RES["runtime_seconds"]))
