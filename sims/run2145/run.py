"""run2145: (Part 1) which pure-tone roots a resting opposite pair reaches by reflections that keep the sum;
(Part 2) the ladder of 'passing the bit' and whether the rung depends on the relative drift.
Exact integers on src/python/physics/.  The meeting rule is a PUT-IN from the discussion (src/python/physics/engine.py, Plate.meet = 'pass'),
re-coded here:  one tick = hop by g = <W a, theta> along link t mod 4, a -> W a, t -> t + 1, then two on one pixel with
<a, theta> = -<b, theta> = +-1 (the bit just hopped on, in the turning frame) are both reflected in theta.
In the frame of tick 0 (a0 = W^(-t) a) that is the reflection in c = W^(-t) theta, t the tick count AFTER the hop.
"""
from __future__ import annotations

import json
import os
import sys
import time
from collections import Counter, defaultdict, deque
from fractions import Fraction as Fr

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
from physics import e8, tick, labels  # noqa: E402

T0 = time.time()
RES: dict = {}
PROG = {"stages": [], "done": False}


def stage(name, summary):
    PROG["stages"].append({"stage": name, "seconds": round(time.time() - T0, 1), "summary": summary})
    json.dump(PROG, open(os.path.join(HERE, "progress.json"), "w"), indent=1)
    rows = "".join(f"<tr><td>{s['stage']}</td><td>{s['seconds']}</td><td><pre>{json.dumps(s['summary'], indent=1)}</pre></td></tr>"
                   for s in PROG["stages"])
    refresh = "" if PROG["done"] else '<meta http-equiv="refresh" content="3">'
    open(os.path.join(HERE, "dashboard.html"), "w").write(
        f"<!doctype html><html><head><meta charset='utf-8'>{refresh}<title>run2145</title>"
        "<style>body{font:14px system-ui;margin:2em;background:#111;color:#ddd}td{vertical-align:top;padding:4px 10px;"
        "border-top:1px solid #333}pre{margin:0;white-space:pre-wrap}</style></head><body>"
        f"<h2>run2145: resting pairs to pure tones; the ladder ({'done' if PROG['done'] else 'running'})</h2>"
        "<p>Fed by progress.json (same content). Exact integers; the meeting rule is a put-in.</p>"
        f"<table><tr><th>stage</th><th>s</th><th>summary</th></tr>{rows}</table></body></html>")
    print(f"[{time.time() - T0:6.1f}s] {name}: {json.dumps(summary)[:1500]}", flush=True)


# ---------------------------------------------------------------------------------------------- tables
R = np.array(e8.ROOTS, dtype=np.int64)
C = np.array(e8.CARTAN, dtype=np.int64)
N = 240
IDX = e8.INDEX
W = tick.tick_matrix()
WPERM = np.array([IDX[tuple(int(v) for v in W @ R[i])] for i in range(N)])
WPOW = np.zeros((30, N), dtype=np.int64)
WPOW[0] = np.arange(N)
for t in range(1, 30):
    WPOW[t] = WPERM[WPOW[t - 1]]
assert (WPERM[WPOW[29]] == np.arange(N)).all()
PROD = R @ C @ R.T
NEG = np.array([IDX[tuple(int(-v) for v in r)] for r in R])
REFL = np.array([[IDX[tuple(int(v) for v in R[a] - PROD[a, c] * R[c])] for a in range(N)] for c in range(N)])  # REFL[c,a]=s_c a
TH = IDX[tuple(e8.THETA)]
BIT = PROD[:, TH]                                   # <a, theta>
U2 = (1, 2, 2, 3, 2, 2, 1, 1)
IU2 = IDX[U2]
assert WPERM[IU2] == NEG[IU2]
SIG = PROD[:, IU2]                                  # sigma(a) = <a, u2>
DAYV = np.array(tick.day_vector(), dtype=np.int64)
FSUM = R @ C @ DAYV                                 # day sum f(a)
LAB = [labels.old_label(r) for r in e8.ROOTS]
KIND = [l.kind + (f" {abs(l.generation)}" if l.generation else "") for l in LAB]
KIND0 = [l.kind for l in LAB]
KIND[IU2], KIND[NEG[IU2]] = "light(+u2)", "light(-u2)"
KIND0[IU2] = KIND0[NEG[IU2]] = "light"
CHG = [l.charge for l in LAB]
G = np.array([BIT[WPOW[t]] for t in range(30)]).T   # G[a, t] = g_t(a) = <W^t a, theta>
CNT = [(int((G[a] == 0).sum()), int((G[a] != 0).sum())) for a in range(N)]
assert all(CNT[a] == tick.counts(e8.ROOTS[a]) for a in range(0, N, 17))
assert Counter(SIG.tolist()) == {0: 126, 1: 56, -1: 56, 2: 1, -2: 1}

# ---------------------------------------------------------------------------------------------- Part 0: pure tones
def parts(g):
    """Exact split of thirty bits into mean, period 2, period 3, period 5 parts and a remainder (Fractions)."""
    g = [Fr(int(x)) for x in g]
    mean = sum(g) / 30
    p2 = [sum(g[t] * (-1) ** t for t in range(30)) / 30 * (-1) ** t for t in range(30)]
    m3 = [sum(g[t] for t in range(30) if t % 3 == r) / 10 - mean for r in range(3)]
    m5 = [sum(g[t] for t in range(30) if t % 5 == r) / 6 - mean for r in range(5)]
    p3 = [m3[t % 3] for t in range(30)]
    p5 = [m5[t % 5] for t in range(30)]
    rem = [g[t] - mean - p2[t] - p3[t] - p5[t] for t in range(30)]
    return mean, p2, p3, p5, rem


PURE = np.zeros(N, dtype=np.int64)
content = Counter()
for a in range(N):
    mean, p2, p3, p5, rem = parts(G[a])
    assert all(x == 0 for x in rem), "a component outside periods 1, 2, 3, 5"
    has = (mean != 0, any(p2), any(p3), any(p5))
    content[has] += 1
    if has == (False, True, False, False):
        PURE[a] = 2
    elif has == (False, False, True, False):
        PURE[a] = 3
    elif has == (False, False, False, True):
        PURE[a] = 5
    elif has == (True, False, False, False):
        PURE[a] = 1
npure = {p: int((PURE == p).sum()) for p in (1, 2, 3, 5)}
assert npure == {1: 0, 2: 2, 3: 6, 5: 20}
assert set(np.nonzero(PURE == 2)[0]) == {IU2, NEG[IU2]}
rest = [a for a in range(N) if SIG[a] == 0]
pure35 = [a for a in range(N) if PURE[a] in (3, 5)]
RES["part0"] = dict(
    pure_counts=npure, zero_remainder_all_240=True,
    pure3=dict(counts=sorted({CNT[a] for a in range(N) if PURE[a] == 3}), kinds=dict(Counter(KIND0[a] for a in range(N) if PURE[a] == 3)),
               daysum=sorted({int(FSUM[a]) for a in range(N) if PURE[a] == 3}), sigma=sorted({int(SIG[a]) for a in range(N) if PURE[a] == 3})),
    pure5=dict(counts=sorted({CNT[a] for a in range(N) if PURE[a] == 5}), kinds=dict(Counter(KIND0[a] for a in range(N) if PURE[a] == 5)),
               daysum=sorted({int(FSUM[a]) for a in range(N) if PURE[a] == 5}), sigma=sorted({int(SIG[a]) for a in range(N) if PURE[a] == 5})),
    pure2=dict(counts=sorted({CNT[a] for a in range(N) if PURE[a] == 2}), sigma=[2, -2], daysum=int(FSUM[IU2])),
    wave_content_classes={str(k): v for k, v in sorted(content.items())},
    resting_roots=len(rest), resting_lines=len(rest) // 2,
    pure35_all_resting=all(SIG[a] == 0 for a in pure35),
    resting_nonpure_roots=len([a for a in rest if PURE[a] == 0]))
stage("part0 pure tones", RES["part0"])

# ---------------------------------------------------------------------------------------------- Part 1
line_rep = [a for a in range(N) if a < NEG[a]]
assert len(line_rep) == 120
LINE = {a: (a if a < NEG[a] else int(NEG[a])) for a in range(N)}
rest_lines = [a for a in line_rep if SIG[a] == 0]
pure_lines = [a for a in line_rep if PURE[a] > 0]
assert len(rest_lines) == 63 and len(pure_lines) == 14
rest_np_lines = [a for a in rest_lines if PURE[a] == 0]

# (a) one reflection: s_c a for every resting a and every line c
one = {}
by_class = defaultdict(lambda: Counter())
by_class_n = Counter()
thring = sorted({int(WPOW[t][TH]) for t in range(30)} | {int(NEG[WPOW[t][TH]]) for t in range(30)})
for a in rest:
    hit = Counter()
    hit_th = Counter()
    for c in line_rep:
        b = REFL[c, a]
        if LINE[b] == LINE[a]:
            continue
        hit[int(PURE[b])] += 1
        if c in thring or NEG[c] in thring:
            if PROD[a, c] != 0:
                hit_th[int(PURE[b])] += 1
    one[a] = hit
    key = (KIND0[a].lstrip("-"), CNT[a], int(PURE[a]), abs(int(FSUM[a])))
    by_class_n[key] += 1
    by_class[key][(hit[2], hit[3], hit[5], hit_th[3], hit_th[5])] += 1
tab_a = []
for key in sorted(by_class, key=str):
    for (h2, h3, h5, t3, t5), n in sorted(by_class[key].items()):
        tab_a.append(dict(kind=key[0], counts=list(key[1]), own_pure=key[2], abs_daysum=key[3], roots=n,
                          lines_c_to_light=h2, lines_c_to_pure3=h3, lines_c_to_pure5=h5,
                          via_theta_ring_to_pure3=t3, via_theta_ring_to_pure5=t5))
# exact statement for light
sig_of_images_of_u2 = sorted({int(SIG[REFL[c, IU2]]) for c in range(N)})
# BFS over roots: neighbours of a under one reflection are the b with <a,b> = +-1 (b = s_c a, c = a -+ b) and -a
def bfs(sources):
    d = {s: 0 for s in sources}
    q = deque(sources)
    while q:
        x = q.popleft()
        for y in np.nonzero(np.abs(PROD[x]) == 1)[0].tolist() + [int(NEG[x])]:
            if y not in d:
                d[y] = d[x] + 1
                q.append(y)
    return d


d_light = bfs([IU2, int(NEG[IU2])])
d_pure = bfs([a for a in range(N) if PURE[a] > 0])
d_pure3 = bfs([a for a in range(N) if PURE[a] == 3])
d_pure5 = bfs([a for a in range(N) if PURE[a] == 5])
RES["part1a"] = dict(
    table=tab_a,
    sigma_of_one_reflection_images_of_u2=sig_of_images_of_u2,
    resting_roots_reaching_light_in_one=sum(1 for a in rest if one[a][2] > 0),
    reflections_to_light_line=dict(Counter(d_light[a] for a in rest)),
    reflections_to_nearest_pure_line_nonpure_resting=dict(Counter(d_pure[a] for a in rest if PURE[a] == 0)),
    reflections_to_period3_nonpure_resting=dict(Counter(d_pure3[a] for a in rest if PURE[a] == 0)),
    reflections_to_period5_nonpure_resting=dict(Counter(d_pure5[a] for a in rest if PURE[a] == 0)),
    nonpure_resting_roots_reaching_pure3_in_one=sum(1 for a in rest if PURE[a] == 0 and one[a][3] > 0),
    nonpure_resting_roots_reaching_pure5_in_one=sum(1 for a in rest if PURE[a] == 0 and one[a][5] > 0),
    nonpure_resting_roots_reaching_pure_via_theta_ring=sum(
        1 for a in rest if PURE[a] == 0 and any(PURE[REFL[c, a]] > 0 for c in thring if PROD[a, c] != 0)),
    all_roots_reflections_to_light=dict(Counter(d_light[a] for a in range(N))))
stage("part1a one reflection", {k: v for k, v in RES["part1a"].items() if k != "table"} | {"table_rows": len(tab_a)})

# (b) one fixed reflection on the 120 lines
best = []
for c in line_rep:
    img = {a: LINE[int(REFL[c, a])] for a in line_rep}
    assert all(img[img[a]] == a for a in line_rep)
    n_np_to_pure = sum(1 for a in rest_np_lines if PURE[img[a]] > 0)
    n_by = Counter(int(PURE[img[a]]) for a in rest_np_lines if PURE[img[a]] > 0)
    n_rest_to_pure_moved = sum(1 for a in rest_lines if PURE[img[a]] > 0 and img[a] != a)
    n_rest_stay_rest = sum(1 for a in rest_lines if SIG[img[a]] == 0)
    best.append(dict(c=int(c), kind=KIND[c], sigma=int(SIG[c]), pure=int(PURE[c]), counts=list(CNT[c]),
                     nonpure_resting_to_pure=n_np_to_pure, by_period={str(k): v for k, v in n_by.items()},
                     resting_moved_onto_pure=n_rest_to_pure_moved, resting_kept_resting=n_rest_stay_rest))
mx = max(b["nonpure_resting_to_pure"] for b in best)
dist_b = Counter(b["nonpure_resting_to_pure"] for b in best)
arg = [b for b in best if b["nonpure_resting_to_pure"] == mx]
# the elements of E8's Weyl group that commute with W: +-1 on each of W's four eigen-blocks times powers of the turns
Wp = [np.linalg.matrix_power(W, t) for t in range(30)]
P1 = sum(Wp)
P2 = sum((-1) ** t * Wp[t] for t in range(30))
P3 = sum((2 if t % 3 == 0 else -1) * Wp[t] for t in range(30))
P5 = sum((4 if t % 5 == 0 else -1) * Wp[t] for t in range(30))
assert ((P1 + P2 + P3 + P5) == 30 * np.eye(8, dtype=np.int64)).all()        # the four blocks are all of the space
ranks = [int(np.linalg.matrix_rank(P)) for P in (P1, P2, P3, P5)]
rootset = set(e8.ROOTS)
cent = []
for e1 in (1, -1):
    for e2 in (1, -1):
        for e3 in (1, -1):
            for j in range(3):
                for e5 in (1, -1):
                    for i in range(5):
                        M30 = e1 * P1 + e2 * P2 + e3 * Wp[10 * j] @ P3 + e5 * Wp[6 * i] @ P5
                        if (M30 % 30).any():
                            continue
                        M = M30 // 30
                        if all(tuple(int(v) for v in M @ r) in rootset for r in R):
                            cent.append((e1, e2, e3, j, e5, i, M))
cent_inv = [x for x in cent if (x[6] @ x[6] == np.eye(8, dtype=np.int64)).all()]
moves_nonpure_to_pure = 0
for x in cent:
    perm = [IDX[tuple(int(v) for v in x[6] @ r)] for r in R]
    assert all(PURE[perm[a]] == PURE[a] for a in range(N))
    assert all(abs(SIG[perm[a]]) == abs(SIG[a]) for a in range(N))
    moves_nonpure_to_pure += sum(1 for a in range(N) if PURE[a] == 0 and PURE[perm[a]] > 0)
RES["part1b"] = dict(
    lines=dict(resting=63, of_which_pure=len(rest_lines) - len(rest_np_lines), resting_nonpure=len(rest_np_lines),
               pure=14, light=1),
    max_nonpure_resting_lines_sent_to_pure_by_one_reflection=mx,
    distribution_over_the_120_reflections={str(k): v for k, v in sorted(dist_b.items())},
    best_reflections=arg[:12], number_of_best=len(arg),
    best_c_classes=dict(Counter((b["kind"].split(" ")[0].lstrip("-"), b["sigma"] and abs(b["sigma"]), b["pure"]) .__str__() for b in arg)),
    eigen_block_ranks_1_2_3_5=ranks,
    centraliser_of_W_order=len(cent), centraliser_involutions=len(cent_inv),
    centraliser_involution_signs=[(x[0], x[1], x[2], x[4]) for x in cent_inv],
    centraliser_moves_nonpure_to_pure=moves_nonpure_to_pure,
    centraliser_keeps_pure_period_and_abs_sigma=True)
stage("part1b one fixed reflection; centraliser", RES["part1b"])

# ---------------------------------------------------------------------------------------------- Part 2: the held ladder
# s_theta W is E8's own Coxeter element
Cox = e8.S[0] @ W
cox_order = e8.matrix_order(Cox)
cox15_is_minus1 = bool((np.linalg.matrix_power(Cox, 15) == -np.eye(8, dtype=np.int64)).all())
simple_word = e8.word((4, 2, 3, 5, 1, 6, 7, 8))
cox_is_simple_product = bool((Cox == simple_word).all())
F_single = np.array([REFL[TH, WPERM[a]] if abs(BIT[WPERM[a]]) == 1 else WPERM[a] for a in range(N)])   # one tick, opposite pair
COXPERM = np.array([IDX[tuple(int(v) for v in Cox @ r)] for r in R])
diff_F_Cox = [int(a) for a in range(N) if F_single[a] != COXPERM[a]]


def held_step(a, b):
    a, b = int(WPERM[a]), int(WPERM[b])
    fired = False
    if BIT[a] + BIT[b] == 0 and abs(BIT[a]) == 1:
        a, b = int(REFL[TH, a]), int(REFL[TH, b])
        fired = True
    return a, b, fired


def held_ladder(a, b, cap=100000):
    """Follow (a, b) held on one pixel.  Returns the tick-0-frame sequence, firing ticks, period."""
    seq0 = [(a, b)]                     # read at tick 0: W^(-t) of the current roots
    fires = []
    x, y = a, b
    t = 0
    while True:
        x, y, f = held_step(x, y)
        t += 1
        if f:
            fires.append(t)
        r0 = (int(WPOW[(-t) % 30][x]), int(WPOW[(-t) % 30][y]))
        if t % 30 == 0 and (x, y) == (a, b):
            break
        seq0.append(r0)
        assert t < cap
    return seq0, fires, t


def ladder_summary(a, b):
    seq0, fires, period = held_ladder(a, b)
    rungs = []
    for p in seq0:
        if not rungs or rungs[-1] != p:
            rungs.append(p)
    if len(rungs) > 1 and rungs[-1] == rungs[0]:
        rungs = rungs[:-1]
    distinct = set(seq0)
    first_swap = next((t for t, p in enumerate(seq0) if p == (b, a) and t > 0), None)
    first_split = next((t for t, p in enumerate(seq0) if SIG[p[0]] != SIG[a]), None)
    return dict(period=period, reflections_per_period=len(fires), fires=fires, rungs=rungs, distinct=len(distinct),
                pure_rungs=sorted({(int(PURE[p[0]]), int(PURE[p[1]])) for p in distinct if PURE[p[0]] or PURE[p[1]]}),
                sigmas=sorted({(int(SIG[p[0]]), int(SIG[p[1]])) for p in distinct}),
                first_swap=first_swap, first_tick_drifts_change=first_split,
                max_abs_daysum=max(abs(int(FSUM[p[0]])) for p in distinct))


# the check: DECK-PLAN's chain from e 1 and -e 1
ie = [i for i in range(N) if LAB[i].kind == "e" and LAB[i].generation == 1]
assert len(ie) == 1
ie = ie[0]
s = ladder_summary(ie, int(NEG[ie]))
chain = [dict(a=KIND[p[0]], b=KIND[p[1]], sigma=[int(SIG[p[0]]), int(SIG[p[1]])], daysum=[int(FSUM[p[0]]), int(FSUM[p[1]])],
              charge=[str(CHG[p[0]]), str(CHG[p[1]])], pure=[int(PURE[p[0]]), int(PURE[p[1]])], counts=[list(CNT[p[0]]), list(CNT[p[1]])])
         for p in s["rungs"]]
RES["part2_electron_chain"] = dict(start="e 1 + -e 1", period_ticks=s["period"], reflections=s["reflections_per_period"],
                                   fire_ticks=s["fires"], rungs=len(s["rungs"]), distinct_pairs=s["distinct"], chain=chain,
                                   electron=dict(bits=G[ie].tolist(), counts=list(CNT[ie]), daysum=int(FSUM[ie]), sigma=int(SIG[ie])))
stage("part2 electron chain (check against DECK-PLAN)", dict(period=s["period"], fire_ticks=s["fires"],
      chain=[f"{c['a']} + {c['b']}  sig{c['sigma']} f{c['daysum']}" for c in chain]))

# all opposite pairs
opp = {}
for a in line_rep:
    opp[a] = ladder_summary(a, int(NEG[a]))
rest_opp = {a: opp[a] for a in rest_lines}


def tally(d, key):
    return {str(k): v for k, v in sorted(Counter(str(x[key]) for x in d.values()).items())}


def kinds_chain(s):
    return " -> ".join(f"{KIND[p[0]]}|{KIND[p[1]]}" for p in s["rungs"])


examples = {}
for a in rest_lines:
    k = KIND0[a].lstrip("-")
    if k not in examples:
        examples[k] = dict(start=KIND[a], period=opp[a]["period"], fire_ticks=opp[a]["fires"], chain=kinds_chain(opp[a]),
                           sigmas=[[int(SIG[p[0]]), int(SIG[p[1]])] for p in opp[a]["rungs"]])
RES["part2_held_opposite"] = dict(
    coxeter=dict(s_theta_W_order=cox_order, is_product_of_the_eight_simple_reflections=cox_is_simple_product,
                 power15_is_minus_one=cox15_is_minus1, roots_where_one_tick_differs_from_it=[KIND[a] for a in diff_F_Cox],
                 they_are_W_inverse_of_plus_minus_theta=sorted(diff_F_Cox) == sorted([int(WPOW[29][TH]), int(NEG[WPOW[29][TH]])])),
    resting_63=dict(period=tally(rest_opp, "period"), reflections_per_period=tally(rest_opp, "reflections_per_period"),
                    rungs=dict(Counter(len(x["rungs"]) for x in rest_opp.values())),
                    distinct_pairs=tally(rest_opp, "distinct"), first_swap=tally(rest_opp, "first_swap"),
                    first_tick_drifts_change=tally(rest_opp, "first_tick_drifts_change"),
                    sigma_sets=tally(rest_opp, "sigmas"), pure_rungs=tally(rest_opp, "pure_rungs"),
                    ladders_touching_light=sum(1 for x in rest_opp.values() if any(2 in p for p in x["pure_rungs"])),
                    ladders_touching_pure3=sum(1 for x in rest_opp.values() if any(3 in p for p in x["pure_rungs"])),
                    ladders_touching_pure5=sum(1 for x in rest_opp.values() if any(5 in p for p in x["pure_rungs"])),
                    max_abs_daysum=tally(rest_opp, "max_abs_daysum")),
    all_120=dict(period=tally(opp, "period"), reflections_per_period=tally(opp, "reflections_per_period"),
                 distinct_pairs=tally(opp, "distinct"), sigma_sets=tally(opp, "sigmas"), pure_rungs=tally(opp, "pure_rungs")),
    examples_by_kind=examples)
stage("part2 held ladder, opposite pairs", {k: v for k, v in RES["part2_held_opposite"].items() if k != "examples_by_kind"})

# the held map on ALL ordered pairs: a permutation; its cycles
perm_ok = len({held_step(a, b)[:2] for a in range(N) for b in range(N)}) == N * N
seen = np.zeros((N, N), dtype=bool)
cyc = Counter()
cyc_sub = Counter()          # pairs with sigma(a) = -sigma(b)
cyc_detail = defaultdict(Counter)
for a in range(N):
    for b in range(N):
        if seen[a, b]:
            continue
        x, y, L, nf = a, b, 0, 0
        members = []
        while True:
            seen[x, y] = True
            members.append((x, y))
            x, y, f = held_step(x, y)
            nf += f
            L += 1
            if (x, y) == (a, b):
                break
        cyc[(L, nf)] += 1
        nsub = sum(1 for (p, q) in members if SIG[p] + SIG[q] == 0)
        if nsub:
            assert nsub == len(members)                      # |sigma_a + sigma_b| is kept in the turning frame too
            cyc_sub[(L, nf)] += 1
# period in the frame of tick 0 for the asked set: sigma(a) = -sigma(b), not opposite
sub = [(a, b) for a in range(N) for b in range(N) if SIG[a] + SIG[b] == 0 and b != NEG[a]]
sub_stats = Counter()
sub_never = 0
sub_pure = Counter()
sub_height = Counter()
sub_examples = {}
done = set()
for (a, b) in sub:
    if (a, b) in done:
        continue
    seq0, fires, period = held_ladder(a, b)
    distinct = set(seq0)
    key = (period, len(fires), len(distinct))
    sub_stats[key] += 1
    if not fires:
        sub_never += 1
    pr = sorted({int(PURE[x]) for p in distinct for x in p if PURE[x]})
    sub_pure[str(pr)] += 1
    sub_height[max(abs(int(SIG[p[0]]) - int(SIG[p[1]])) for p in distinct)] += 1
    sumroot = tuple(int(v) for v in R[a] + R[b])
    cls = "sum_is_root" if sumroot in rootset else ("sum_norm_%d" % int(2 + 2 + 2 * PROD[a, b]))
    if cls not in sub_examples and fires:
        rg = []
        for p in seq0:
            if not rg or rg[-1] != p:
                rg.append(p)
        sub_examples[cls] = dict(start=f"{KIND[a]}|{KIND[b]}", period=period, fire_ticks=fires[:40],
                                 chain=" -> ".join(f"{KIND[p[0]]}|{KIND[p[1]]}" for p in rg[:14]) + (" ..." if len(rg) > 14 else ""))
    done.add((a, b))
RES["part2_held_all_pairs"] = dict(
    is_a_permutation_of_the_57600_ordered_pairs=perm_ok,
    cycles_turning_frame_length_fires={str(k): v for k, v in sorted(cyc.items())},
    max_cycle_length=max(k[0] for k in cyc),
    pairs_with_opposite_sigma=dict(ordered_pairs_not_opposite=len(sub), never_fire=sub_never,
                                   period_fires_distinct={str(k): v for k, v in sorted(sub_stats.items())},
                                   pure_rungs=dict(sub_pure), max_relative_drift_on_ladder={str(k): v for k, v in sorted(sub_height.items())},
                                   examples=sub_examples))
stage("part2 held ladder, all pairs", {k: v for k, v in RES["part2_held_all_pairs"].items()})

# ---------------------------------------------------------------------------------------------- Part 2: with the hop
LAYOUT_II = np.array([[1, 0], [-1, 0], [0, 1], [0, -1]], dtype=np.int64)
HOPG = BIT[WPERM]                                   # g(a) = <W a, theta>
# check the hop against run 2139's saved paths (layout ii, start tick 0)
npz = np.load(os.path.join(HERE, "..", "run2139", "hop_paths.npz"))
assert (npz["roots"] == R).all()
pos = np.zeros((N, 4), dtype=np.int64)
cur = np.arange(N)
ok_paths = True
for t in range(240):
    pos[np.arange(N), t % 4] += HOPG[cur]
    cur = WPERM[cur]
    ok_paths &= bool((pos == npz["D"][:, t + 1]).all()) and bool((cur == npz["root_index"][:, t + 1]).all())


def hop_run(a, b, t0, ticks, first_meeting=False):
    """Vector run: chronons a[i], b[i] (current-frame roots) on one pixel at tick t0.  If first_meeting, the meeting of
    tick t0 is applied first (they have just hopped onto the pixel).  Returns per pair: reflections, last tick together,
    reflections in the last half, current roots, relative place."""
    a, b = a.copy(), b.copy()
    n = len(a)
    rel = np.zeros((n, 2), dtype=np.int64)
    nref = np.zeros(n, dtype=np.int64)
    nlate = np.zeros(n, dtype=np.int64)
    ntog = np.zeros(n, dtype=np.int64)
    last_ref = np.full(n, -1, dtype=np.int64)
    maxd = np.zeros(n, dtype=np.int64)
    if first_meeting:
        f = (BIT[a] + BIT[b] == 0) & (np.abs(BIT[a]) == 1)
        a[f], b[f] = REFL[TH, a[f]], REFL[TH, b[f]]
        nref += f
        last_ref[f] = 0
    first = nref.copy()
    after_first = (a.copy(), b.copy())
    for s in range(ticks):
        t = t0 + s
        d = LAYOUT_II[t % 4]
        rel += ((HOPG[a] - HOPG[b])[:, None]) * d[None, :]
        a, b = WPERM[a], WPERM[b]
        tog = (rel == 0).all(1)
        ntog += tog
        f = tog & (BIT[a] + BIT[b] == 0) & (np.abs(BIT[a]) == 1)
        a[f], b[f] = REFL[TH, a[f]], REFL[TH, b[f]]
        nref += f
        last_ref[f] = s + 1
        if s >= ticks // 2:
            nlate += f
        maxd = np.maximum(maxd, np.abs(rel).sum(1))
    return dict(nref=nref, nlate=nlate, ntog=ntog, last_ref=last_ref, a=a, b=b, rel=rel, first=first, after_first=after_first, maxd=maxd)


# an isolated pair starting on one pixel at tick 0, all four link phases
TICKS = 1200
iso = {}
for ph in range(4):
    aa = np.array(rest_lines)
    r = hop_run(aa, NEG[aa], ph, TICKS)
    iso[ph] = dict(reflections=dict(Counter(r["nref"].tolist())), reflections_in_last_half=dict(Counter(r["nlate"].tolist())),
                   ticks_together_after_start=dict(Counter(r["ntog"].tolist())),
                   last_reflection_tick=dict(Counter(r["last_ref"].tolist())),
                   end_sigma=dict(Counter((int((-1) ** ((ph + TICKS) % 2) * SIG[x])) for x in r["a"].tolist())),
                   final_separation=dict(Counter(np.abs(r["rel"]).sum(1).tolist())))
# every pair with sigma(a) = -sigma(b)
A_all, B_all = np.meshgrid(np.arange(N), np.arange(N), indexing="ij")
A_all, B_all = A_all.ravel(), B_all.ravel()
m = (SIG[A_all] + SIG[B_all] == 0)
iso_sub = {}
for ph in range(4):
    r = hop_run(A_all[m], B_all[m], ph, TICKS)
    key = np.abs(SIG[A_all[m]])
    iso_sub[ph] = {f"|sigma|={k}": dict(pairs=int((key == k).sum()), reflections=dict(sorted(Counter(r["nref"][key == k].tolist()).items())),
                                        recurring=int((r["nlate"][key == k] > 0).sum())) for k in (0, 1, 2)}
RES["part2_hop_isolated"] = dict(hop_reproduces_run2139_paths=ok_paths, ticks=TICKS, layout="ii",
                                 resting_opposite_pairs_by_link_phase=iso, pairs_sigma_a_eq_minus_sigma_b_by_link_phase=iso_sub)
stage("part2 isolated pair with the hop", RES["part2_hop_isolated"])

# a uniform sheet: an (a, b) on every pixel of a small torus; the claim: identical to the held ladder
def sheet_check(a, b, L=8, ticks=60):
    xs, ys = np.meshgrid(np.arange(L), np.arange(L), indexing="ij")
    px = np.concatenate([np.stack([xs.ravel(), ys.ravel()], 1)] * 2)
    root = np.concatenate([np.full(L * L, a), np.full(L * L, b)])
    ha, hb = a, b
    for t in range(ticks):
        px = (px + HOPG[root][:, None] * LAYOUT_II[t % 4][None, :]) % L
        root = WPERM[root]
        pid = px[:, 0] * L + px[:, 1]
        o = np.argsort(pid, kind="stable")
        sp = pid[o]
        if not (len(sp) == 2 * L * L and (sp[0::2] == sp[1::2]).all() and (sp[0::2] == np.arange(L * L)).all()):
            return False                                         # not exactly two a pixel
        i1, i2 = o[0::2], o[1::2]
        f = (BIT[root[i1]] + BIT[root[i2]] == 0) & (np.abs(BIT[root[i1]]) == 1)
        root[i1[f]], root[i2[f]] = REFL[TH, root[i1[f]]], REFL[TH, root[i2[f]]]
        ha, hb, _ = held_step(ha, hb)
        if set(root.tolist()) != {ha, hb}:
            return False
    return True


sheet_ok = all(sheet_check(a, int(NEG[a])) for a in rest_lines)
rng = np.random.default_rng(2145)
sheet_ok_general = all(sheet_check(int(a), int(b)) for a, b in rng.integers(0, N, (60, 2)) if a != b)
RES["part2_sheet"] = dict(uniform_sheet_equals_held_ladder_63_resting_pairs=sheet_ok, and_60_random_pairs=sheet_ok_general)
stage("part2 uniform sheet", RES["part2_sheet"])

# ---------------------------------------------------------------------------------------------- the drift question
# roots a0, b0 named in the frame of tick 0; on one pixel just after the hop of tick t0 - 1, i.e. at tick count t0
single = defaultdict(Counter)        # (s1, s2) -> Counter of outcome (s1', s2') or 'pass'
single_kinds = defaultdict(Counter)
reason = defaultdict(Counter)
follow = defaultdict(Counter)
height = defaultdict(Counter)
daych = Counter()
cnt_out = defaultdict(Counter)
F_TH = int(FSUM[TH])
for t0 in range(60):
    w, wi = WPOW[t0 % 30], WPOW[(-t0) % 30]
    ca, cb = w[A_all], w[B_all]
    ga, gb = BIT[ca], BIT[cb]
    fire = (ga + gb == 0) & (np.abs(ga) == 1) & (A_all != B_all)
    s1, s2 = SIG[A_all], SIG[B_all]
    na, nb = np.where(fire, REFL[TH, ca], ca), np.where(fire, REFL[TH, cb], cb)
    o1, o2 = SIG[wi[na]], SIG[wi[nb]]
    assert (o1 + o2 == s1 + s2).all()
    assert (FSUM[wi[na]] + FSUM[wi[nb]] == FSUM[A_all] + FSUM[B_all]).all()
    # by hand: sigma_1' = sigma_1 - g (-1)^t0, day sum f_1' = f_1 - g f(theta)
    assert (o1[fire] == s1[fire] - ga[fire] * (-1) ** t0).all()
    assert (FSUM[wi[na]][fire] == FSUM[A_all][fire] - ga[fire] * F_TH).all()
    why = np.where(A_all == B_all, 0, np.where(fire, 1, np.where((ga == 0) & (gb == 0), 2, np.where(ga + gb != 0, 3, 4))))
    code = (s1 + 2) * 5 ** 4 + (s2 + 2) * 5 ** 3 + np.where(fire, 1, 0) * 5 ** 2 + (o1 + 2) * 5 + (o2 + 2)
    for c, n in zip(*np.unique(code, return_counts=True)):
        c = int(c)
        k = (c // 625 - 2, c // 125 % 5 - 2)
        out = ((c // 5 % 5 - 2, c % 5 - 2) if c // 25 % 5 else "pass")
        single[k][out] += int(n)
    code2 = (s1 + 2) * 50 + (s2 + 2) * 10 + why
    for c, n in zip(*np.unique(code2, return_counts=True)):
        c = int(c)
        reason[(c // 50 - 2, c // 10 % 5 - 2)][("same root", "fires", "both bits 0", "bits not opposite", "bits +-2")[c % 10]] += int(n)
    if t0 < 30:
        fi = np.nonzero(fire)[0]
        for i in fi[:: max(1, len(fi) // 4000)]:
            dsg = abs(int(s1[i]) - int(s2[i]))
            single_kinds[dsg][(KIND0[A_all[i]].lstrip("-"), KIND0[B_all[i]].lstrip("-"), "->", KIND0[wi[na[i]]].lstrip("-"), KIND0[wi[nb[i]]].lstrip("-"))] += 1
    # follow each firing pair on with the hop, as an isolated pair
    fi = np.nonzero(fire)[0]
    r = hop_run(na[fi], nb[fi], t0, 360)
    tot = 1 + r["nref"]
    ds = np.abs(s1[fi] - s2[fi])
    for d_ in range(5):
        mm = ds == d_
        for v, n in zip(*np.unique(tot[mm], return_counts=True)):
            follow[d_][int(v)] += int(n)
        endrel = np.abs((-1) ** ((t0 + 360) % 2) * (SIG[r["a"][mm]] - SIG[r["b"][mm]]))
        for v, n in zip(*np.unique(endrel, return_counts=True)):
            height[d_][int(v)] += int(n)
    for d_ in range(5):
        mm = fire & (np.abs(s1 - s2) == d_)
        for v, n in zip(*np.unique(np.abs(FSUM[wi[na]][mm]) * 100 + np.abs(FSUM[wi[nb]][mm]), return_counts=True)):
            cnt_out[d_][(int(v) // 100, int(v) % 100)] += int(n)

tab = []
for k in sorted(single):
    tot = sum(single[k].values())
    fired = tot - single[k].get("pass", 0)
    tab.append(dict(sigma_in=list(k), relative=k[0] - k[1], cases=tot, fires=fired, share=str(Fr(fired, tot)),
                    outcomes={str(o): n for o, n in sorted(single[k].items(), key=str) if o != "pass"},
                    why_not={kk: v for kk, v in reason[k].items()}))
by_rel = defaultdict(lambda: dict(cases=0, fires=0, out=Counter()))
for row in tab:
    d_ = abs(row["relative"])
    by_rel[d_]["cases"] += row["cases"]
    by_rel[d_]["fires"] += row["fires"]
    for o, n in single[tuple(row["sigma_in"])].items():
        if o != "pass":
            by_rel[d_]["out"][abs(o[0] - o[1])] += n
rel_tab = [dict(abs_relative_drift=d_, cases=v["cases"], fires=v["fires"], share=str(Fr(v["fires"], v["cases"])),
                share_float=round(v["fires"] / v["cases"], 5),
                outcome_abs_relative_drift={str(k): n for k, n in sorted(v["out"].items())},
                reflections_in_chain_isolated_with_hop={str(k): n for k, n in sorted(follow[d_].items())},
                abs_relative_drift_after_360_ticks={str(k): n for k, n in sorted(height[d_].items())},
                max_abs_daysum_of_an_outgoing_root=max(max(k) for k in cnt_out[d_]) if cnt_out[d_] else None,
                top_kinds_sampled=[(" ".join(k), n) for k, n in single_kinds[d_].most_common(6)],
                outcome_kind_classes_sampled=len(single_kinds[d_]))
           for d_, v in sorted(by_rel.items())]
RES["drift"] = dict(phases=60, ordered_pairs=N * N, f_theta=F_TH, sigma_theta=int(SIG[TH]),
                    rule_by_hand="sigma_1' = sigma_1 - g (-1)^t0, sigma_2' = sigma_2 + g (-1)^t0; f_1' = f_1 - g f(theta); checked on every firing",
                    by_sigma_pair=tab, by_relative_drift=rel_tab)
stage("drift question", dict(by_relative_drift=[{k: v for k, v in r.items() if k != "top_kinds_sampled"} for r in rel_tab],
                             by_sigma_pair=[dict(s=r["sigma_in"], share=r["share"], out=r["outcomes"]) for r in tab]))

RES["runtime_seconds"] = round(time.time() - T0, 1)
json.dump(RES, open(os.path.join(HERE, "results.json"), "w"), indent=1, default=str)
PROG["done"] = True
stage("done", dict(runtime_seconds=RES["runtime_seconds"]))
