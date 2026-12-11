"""run2228: equal weight from one orbit?

Does the one start (run 2227: all 240 roots of E8 on one pixel at tick 0, one of each) give the equal weight over the
meeting's hidden ripples that Born's Z0 needs (run 2225)?

Machine: run 2227's, unchanged (no firings). Chronon alpha has four renderings C4^i alpha; its place at tick t is
c_i(t) = sum_{s<t} g_s(C4^i alpha), g_s(x) = <W^s x, theta>; two chronons meet at tick t when c_a(t) = c_b(t).
Reading (run 2225 / CRY-1829): the current root r = W^t alpha, its coarse class (sigma(r), f(r)), its hidden part = which
root of that fibre (equivalently its ripples p3, p5 at tick t). Firing test at a meeting: <r_a, theta> = -<r_b, theta>
= +-1. Equal weight: (r_a, r_b) uniform on fibre X x fibre Y, giving P_eq(X, Y) (CRY-1829, CRY-2045).

(1) the hidden law over the meetings the one start makes; (2) the (0, 0) fibre and the symmetries; (3) typicality;
(4) the joint law of a setting chronon's hidden part and the pair's.
Exact integers and fractions throughout; floats only to print.
Usage: .venv/bin/python sims/run2228/run.py > sims/run2228/out.txt
"""
from __future__ import annotations

import itertools
import json
import math
import sys
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.dont_write_bytecode = True
from physics import e8, tick  # noqa: E402

OUT = {}


def say(key, val):
    OUT[key] = val
    print(f"{key}: {json.dumps(val, default=str)}", flush=True)


def hdr(s):
    print(f"\n=== {s}", flush=True)


# ------------------------------------------------------------------ tables (as runs 2225 and 2227)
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
PROD = R @ C @ R.T
TH = IDX[tuple(e8.THETA)]
BIT = PROD[:, TH]                                      # <r, theta>
U2 = np.array((1, 2, 2, 3, 2, 2, 1, 1), dtype=np.int64)
SIG = R @ C @ U2                                       # sigma(r) = <r, u2>
DAYV = np.array(tick.day_vector(), dtype=np.int64)
FSUM = R @ C @ DAYV                                    # f(r) = <r, d>
CLS = sorted({(int(SIG[a]), int(FSUM[a])) for a in range(N)})
NC = len(CLS)
CID = np.array([CLS.index((int(SIG[a]), int(FSUM[a]))) for a in range(N)])
FIB = [np.nonzero(CID == X)[0] for X in range(NC)]
NX = np.array([len(f) for f in FIB])
G = np.array([BIT[WPOW[t]] for t in range(30)]).T     # G[a, t] = <W^t a, theta>
assert all(tuple(G[a]) == tick.bits(e8.ROOTS[a]) for a in range(N))      # one convention with run 2227
say("0_classes_(sigma,f)_and_fibre_sizes", {str(CLS[X]): int(NX[X]) for X in range(NC)})
say("0_sigma(Wa)=-sigma(a)_and_f(Wa)=f(a)", bool((SIG[WPERM] == -SIG).all() and (FSUM[WPERM] == FSUM).all()))

# ripples: g_t = f/30 + (sigma/2)(-1)^t + p3(t mod 3) + p5(t mod 5)   (CRY-1829), exactly in fractions
P3 = [[Fr(int(sum(G[a, t] for t in range(j, 30, 3))), 10) - Fr(int(FSUM[a]), 30) for j in range(3)] for a in range(N)]
P5 = [[Fr(int(sum(G[a, t] for t in range(j, 30, 5))), 6) - Fr(int(FSUM[a]), 30) for j in range(5)] for a in range(N)]
ok = all(Fr(int(G[a, t])) == Fr(int(FSUM[a]), 30) + Fr(int(SIG[a]), 2) * (-1) ** t + P3[a][t % 3] + P5[a][t % 5]
         for a in range(N) for t in range(30))
say("0_ripple_decomposition_exact_all_roots", ok)
hid_inj = all(len({(tuple(P3[a]), tuple(P5[a])) for a in FIB[X]}) == NX[X] for X in range(NC))
say("0_hidden_part_(p3,p5)_tells_the_roots_of_each_fibre_apart", hid_inj)

# equal-weight firing law on current roots (snapshot): P_eq(X, Y) = share of X x Y with opposite +-1 bits
NPLUS = np.array([int((BIT[FIB[X]] == 1).sum()) for X in range(NC)])
NMIN = np.array([int((BIT[FIB[X]] == -1).sum()) for X in range(NC)])
PEQ = [[Fr(int(NPLUS[X] * NMIN[Y] + NMIN[X] * NPLUS[Y]), int(NX[X] * NX[Y])) for Y in range(NC)] for X in range(NC)]


def fires(ra, rb):
    return (BIT[ra] == -BIT[rb]) & (np.abs(BIT[ra]) == 1)


# ------------------------------------------------------------------ places (run 2227's dictionary)
C4 = tick.turn_of_four()
bits4 = np.zeros((N, 4, 30), dtype=np.int64)
for a, r in enumerate(e8.ROOTS):
    x = r
    for i in range(4):
        bits4[a, i] = tick.bits(x)
        x = e8.act(C4, x)
cum = np.concatenate([np.zeros((N, 4, 1), dtype=np.int64), np.cumsum(bits4, axis=2)], axis=2)
vday = cum[:, :, 30]


def places(t):
    k, r = divmod(t, 30)
    return k * vday + cum[:, :, r]


comoving = np.array([[bool((vday[a] == vday[b]).all()) for b in range(N)] for a in range(N)])
np.fill_diagonal(comoving, False)
say("0_comoving_pairs_(equal_day_vectors)", int(comoving.sum() // 2))

# meeting events: (a, b, t) with a < b. Tick 0 (the start); ticks 1..89 for the other pairs (they last meet by 62);
# ticks 1..30 for the co-moving pairs (one day: their meetings repeat with period 30, and so do their current roots).
EV = {"start": [], "later": [], "comoving_day": []}
occupancy = {}
for t in range(0, 90):
    P = places(t)
    key = defaultdict(list)
    for a in range(N):
        key[tuple(P[a].tolist())].append(a)
    for grp in key.values():
        for a, b in itertools.combinations(grp, 2):
            if t == 0:
                EV["start"].append((a, b, t, len(grp)))
            elif comoving[a, b]:
                if t <= 30:
                    EV["comoving_day"].append((a, b, t, len(grp)))
            else:
                EV["later"].append((a, b, t, len(grp)))
say("0_meeting_events", {k: len(v) for k, v in EV.items()})
say("0_latest_later_meeting_tick", max(e[2] for e in EV["later"]))
say("0_pixel_occupancy_at_meetings_(group_size:events)",
    {k: dict(sorted(Counter(e[3] for e in v).items())) for k, v in EV.items()})

# ================================================================== (1) and (3): the hidden law over the meetings
hdr("(1)/(3) The hidden law over the meetings the one start makes, against equal weight")


def analyse(events, label, only_two=False):
    """per ordered class pair (X, Y): hidden law over X x Y (current roots) vs uniform; fires vs P_eq."""
    cells = defaultdict(Counter)
    obs = defaultdict(int)
    for (a, b, t, occ) in events:
        if only_two and occ != 2:
            continue
        ra, rb = int(WPOW[t % 30][a]), int(WPOW[t % 30][b])
        for (x, y) in ((ra, rb), (rb, ra)):                    # both orders
            X, Y = int(CID[x]), int(CID[y])
            cells[(X, Y)][(x, y)] += 1
            obs[(X, Y)] += int(fires(np.array([x]), np.array([y]))[0])
    tot_ev = sum(sum(c.values()) for c in cells.values())
    if tot_ev == 0:
        say(f"1_{label}", "no events")
        return None
    tv_w = Fr(0)
    tv_max = Fr(0)
    n_exact = 0
    nfire_obs = 0
    nfire_eq = Fr(0)
    same_cls = Counter()
    per_same = []
    for (X, Y), c in cells.items():
        n = sum(c.values())
        size = int(NX[X] * NX[Y])
        tv = Fr(0)
        for x in FIB[X]:
            for y in FIB[Y]:
                tv += abs(Fr(c.get((int(x), int(y)), 0), n) - Fr(1, size))
        tv /= 2
        tv_w += tv * n
        tv_max = max(tv_max, tv)
        n_exact += tv == 0
        nfire_obs += obs[(X, Y)]
        nfire_eq += PEQ[X][Y] * n
        if X == Y:
            same_cls[X] = (n, obs[(X, Y)], PEQ[X][Y] * n, tv)
    dep = (nfire_obs - nfire_eq) / nfire_eq if nfire_eq else None
    say(f"1_{label}", {
        "ordered_events": tot_ev, "class_pairs_seen": len(cells), "class_pairs_with_exactly_uniform_hidden_law": n_exact,
        "mean_TV_from_uniform(event-weighted)": float(tv_w / tot_ev), "max_TV": float(tv_max),
        "fires_observed": nfire_obs, "fires_equal_weight": str(nfire_eq), "fires_equal_weight_float": float(nfire_eq),
        "relative_departure": (str(dep), float(dep)) if dep is not None else None})
    return cells, obs, same_cls


res_start = analyse(EV["start"], "start_tick0_all_pairs")
cells0, obs0, same0 = res_start
# tick 0 exactly: X != Y uniform; X = Y uniform on X x X minus the diagonal, TV = 1/n, fires = P_eq n/(n-1)
ok_off = all(len(c) == NX[X] * NX[Y] and len(set(c.values())) == 1 for (X, Y), c in cells0.items() if X != Y)
say("1a_tick0_X!=Y_hidden_law_is_the_full_product_uniform", ok_off)
rows = []
ok_same = True
for X in range(NC):
    n = int(NX[X])
    if n < 2:
        continue
    nev, fo, fe, tv = same0[X]
    pred_f = fe * Fr(n, n - 1)
    ok_same &= (tv == Fr(1, n)) and (Fr(fo) == pred_f)
    rows.append((str(CLS[X]), n, fo, str(fe), str(Fr(fo) / fe) if fe else "P_eq = 0"))
say("1b_tick0_X=Y_TV=1/n_and_fires=P_eq*n/(n-1)_all_classes", ok_same)
say("1b_tick0_same_class_rows_(class,n,fires_obs,fires_eq,ratio)", rows)
# the total tick-0 departure in closed form: sum_X P_eq(X,X) n_X^2/(n_X - 1) ... (printed by analyse)
single = [str(CLS[X]) for X in range(NC) if NX[X] == 1]
say("1b_singleton_fibres_(never_meet_their_own_class)", single)

for lab, ev in (("later_ticks_1to62_non_comoving", EV["later"]), ("comoving_123_pairs_one_day", EV["comoving_day"]),
                ("later_plus_comoving", EV["later"] + EV["comoving_day"]),
                ("everything_one_day_of_history", EV["start"] + EV["later"] + EV["comoving_day"])):
    analyse(ev, lab)
analyse(EV["later"] + EV["comoving_day"], "later_plus_comoving_exactly_two_on_the_pixel", only_two=True)

# by tick: later meetings, fires vs equal weight
bytick = defaultdict(lambda: [0, Fr(0), 0])
for (a, b, t, occ) in EV["later"] + EV["comoving_day"]:
    ra, rb = int(WPOW[t % 30][a]), int(WPOW[t % 30][b])
    bytick[t][0] += 1
    bytick[t][1] += PEQ[CID[ra]][CID[rb]]
    bytick[t][2] += int(fires(np.array([ra]), np.array([rb]))[0])
say("1c_later_meetings_by_tick_(t:events,fires_obs,fires_eq)",
    {t: (v[0], v[2], round(float(v[1]), 2)) for t, v in sorted(bytick.items()) if v[0]})

# why later meetings are selected: same four places means sum_{s<t} g_s(C4^i a) = same for b; the bits of the pair
# at the meeting tick: correlation of g_t(a) and g_t(b) over later meetings vs equal weight
cg = Counter()
for (a, b, t, occ) in EV["later"] + EV["comoving_day"]:
    cg[(int(G[a, t % 30]), int(G[b, t % 30]))] += 1
say("1d_later_meetings_joint_bits_at_the_meeting_tick", {str(k): v for k, v in sorted(cg.items())})

# ================================================================== (2) the (0, 0) fibre and the symmetries
hdr("(2) The (0, 0) fibre: its root system and what could join 6 and 20")
X00 = CLS.index((0, 0))
F00 = FIB[X00]
say("2a_fibre_(0,0)_size", len(F00))
Gram = PROD[np.ix_(F00, F00)]
adj = (Gram != 0)
comp = []
seen = set()
for s in range(len(F00)):
    if s in seen:
        continue
    st, cc = [s], []
    seen.add(s)
    while st:
        u = st.pop()
        cc.append(u)
        for v in np.nonzero(adj[u])[0]:
            if int(v) not in seen:
                seen.add(int(v))
                st.append(int(v))
    comp.append(sorted(cc))
info = []
for cc in comp:
    vecs = R[F00[cc]].astype(float)
    rk = int(np.linalg.matrix_rank(vecs))
    p5zero = all(all(x == 0 for x in P5[int(F00[i])]) for i in cc)
    p3zero = all(all(x == 0 for x in P3[int(F00[i])]) for i in cc)
    info.append({"roots": len(cc), "rank": rk, "type": {(20, 4): "A4", (6, 2): "A2"}.get((len(cc), rk), "?"),
                 "pure_period_3_(p5=0)": p5zero, "pure_period_5_(p3=0)": p3zero})
say("2a_(0,0)_is_a_root_system:_components", info)
# the (0,0) fibre is exactly the roots orthogonal to u2 and to d
say("2a_(0,0)_=_roots_orthogonal_to_u2_and_d", bool(set(F00.tolist()) == {a for a in range(N) if SIG[a] == 0 and FSUM[a] == 0}))
# reading-keeping subgroup of the whole W(E8): pointwise stabiliser of u2 and d = W(roots orthogonal to both) (Steinberg)
REFL = []
for a in F00:
    REFL.append(np.array([IDX[tuple(int(v) for v in R[b] - PROD[b, a] * R[a])] for b in range(N)]))
# group closure as permutations of the 240 roots
ident = tuple(range(N))
grp = {ident}
frontier = [ident]
while frontier:
    nxt = []
    for g in frontier:
        ga = np.array(g)
        for p in REFL:
            h = tuple(p[ga].tolist())
            if h not in grp:
                grp.add(h)
                nxt.append(h)
    frontier = nxt
say("2b_reading-keeping_subgroup_of_W(E8)_=_W(A4)xW(A2):_order", len(grp))
keeps = all(all(SIG[np.array(g)] == SIG) and all(FSUM[np.array(g)] == FSUM) for g in grp)
say("2b_every_element_keeps_(sigma,f)_on_every_root", keeps)


def orbits(perms):
    lab = list(range(N))

    def find(x):
        while lab[x] != x:
            lab[x] = lab[lab[x]]
            x = lab[x]
        return x
    for p in perms:
        for a in range(N):
            ra, rb = find(a), find(int(p[a]))
            if ra != rb:
                lab[ra] = rb
    g = defaultdict(list)
    for a in range(N):
        g[find(a)].append(a)
    return list(g.values())


orbs = orbits(REFL)
trans = []
for X in range(NC):
    parts = sorted(len(set(o) & set(FIB[X].tolist())) for o in orbs if set(o) & set(FIB[X].tolist()))
    trans.append((str(CLS[X]), int(NX[X]), parts))
say("2b_W(A4)xW(A2)_orbits_on_each_fibre_(class,size,orbit_sizes)", trans)
say("2b_commutes_with_the_tick_(elements)", sum(1 for g in grp if (np.array(g)[WPERM] == WPERM[np.array(g)]).all()))

# the normaliser of <W> in W(E8) (run 2225's method, exact integer check)
r0 = None
for a in range(N):
    B = np.array([R[WPOW[j][a]] for j in range(8)]).T
    if round(abs(np.linalg.det(B))) != 0:
        r0, B0 = a, B
        break
B0inv = np.linalg.inv(B0.astype(float))
NORM = []
units = [k for k in range(1, 30) if math.gcd(k, 30) == 1]
for k in units:
    for s in range(N):
        img = np.array([R[WPOW[(k * j) % 30][s]] for j in range(8)]).T
        Mf = img @ B0inv
        Mi = np.rint(Mf).astype(np.int64)
        if not (Mi @ B0 == img).all():
            continue
        if not (Mi.T @ C @ Mi == C).all():
            continue
        if not (Mi @ W == np.linalg.matrix_power(W, k) @ Mi).all():
            continue
        perm = np.array([IDX[tuple(int(v) for v in Mi @ R[i])] for i in range(N)])
        NORM.append((k, Mi, perm))
say("2c_normaliser_order", len(NORM))
GSET = grp
rk = [p for k, M, p in NORM if (SIG[p] == SIG).all() and (FSUM[p] == FSUM).all()]
say("2c_normaliser_elements_keeping_(sigma,f)_and_all_inside_W(A4)xW(A2)", (len(rk), all(tuple(p.tolist()) in GSET for p in rk)))
# at every tick the current roots W^t a are again all 240 roots, one of each (W is a bijection): one chronon's
# hidden part is exactly uniform on its fibre at every tick, over the start's chronons
say("2c_every_tick_current_roots_are_all_240_once", all(sorted(WPOW[t].tolist()) == list(range(N)) for t in range(30)))
n00 = [p for k, M, p in NORM if set(p[F00].tolist()) == set(F00.tolist())]
say("2c_normaliser_elements_keeping_(0,0)_as_a_set", len(n00))
joins = any(set(p[F00[comp[0]]].tolist()) & set(F00[comp[1]].tolist()) for p in n00)
say("2c_any_of_them_joins_the_6_and_the_20", joins)
# by hand: an isometry keeping the 26 as a set is an automorphism of the root system A4 + A2, which keeps components.

# the start's own symmetry with the dynamics: permutations of the 240 chronons that keep the meeting partition at every
# tick (the whole one-start history). Upper bound by colour refinement on the edge-labelled meeting graph; lower bound by
# exhibiting C4 (cyclic relabelling of the four links) and -1.
TMAX = 90
PL = np.stack([places(t) for t in range(TMAX)])        # (t, a, 4)
lab_edge = {}
for a in range(N):
    eq = (PL[:, a, None, :] == PL[:, :, :]).all(axis=2)  # (t, b)
    for b in range(N):
        lab_edge[(a, b)] = tuple(np.nonzero(eq[:, b])[0].tolist())
col = [0] * N
for it in range(20):
    sig = [(col[a], tuple(sorted(Counter((lab_edge[(a, b)], col[b]) for b in range(N) if b != a).items())))
           for a in range(N)]
    keys = {s: i for i, s in enumerate(sorted(set(sig), key=str))}
    new = [keys[s] for s in sig]
    if len(set(new)) == len(set(col)):
        col = new
        break
    col = new
csz = Counter(Counter(col).values())
say("2d_colour_refinement_classes_of_chronons_(class_size:count)", dict(sorted(csz.items())))


def keeps_history(p):
    return all(lab_edge[(a, b)] == lab_edge[(int(p[a]), int(p[b]))] for a in range(N) for b in range(a + 1, N))


C4P = np.array([IDX[tuple(int(v) for v in C4 @ R[i])] for i in range(N)])
NEG = np.array([IDX[tuple(int(-v) for v in R[i])] for i in range(N)])
say("2d_C4_(cyclic_relabel_of_links)_keeps_the_history", keeps_history(C4P))
say("2d_-1_keeps_the_history", keeps_history(NEG))
hgrp = orbits([C4P, NEG])
say("2d_orbit_sizes_of_<C4,-1>", dict(Counter(len(o) for o in hgrp)))
same_part = sorted(map(sorted, hgrp)) == sorted(map(sorted, [[a for a in range(N) if col[a] == c] for c in set(col)]))
say("2d_refinement_classes_equal_<C4,-1>_orbits_(so_Aut_orbits_are_these)", same_part)
nh = [k for k, M, p in NORM if keeps_history(p)]
say("2d_normaliser_elements_keeping_the_history_(by_k)", dict(Counter(nh)))
# do the history's symmetries keep the reading? (they act on classes how?)
say("2d_C4_keeps_(sigma,f)", bool((SIG[C4P] == SIG).all() and (FSUM[C4P] == FSUM).all()))
say("2d_-1_maps_(sigma,f)_to_(-sigma,-f)", bool((SIG[NEG] == -SIG).all() and (FSUM[NEG] == -FSUM).all()))
fixes00 = [set(o) & set(F00.tolist()) for o in hgrp if set(o) & set(F00.tolist())]
say("2d_<C4,-1>_orbits_meeting_(0,0)_(sizes_inside_the_fibre)", sorted(len(x) for x in fixes00))

# share of Born's readings that touch (0,0): pairs at the start, equal-weight fires, later meetings
pairs00 = sum(1 for (a, b, t, o) in EV["start"] if CID[a] == X00 or CID[b] == X00)
fire_obs_00 = 0
fire_obs_all = 0
for (a, b, t, o) in EV["start"]:
    f = int(fires(np.array([a]), np.array([b]))[0])
    fire_obs_all += f
    if CID[a] == X00 or CID[b] == X00:
        fire_obs_00 += f
say("2e_start_pairs_touching_(0,0)", (pairs00, len(EV["start"]), float(pairs00 / len(EV["start"]))))
say("2e_start_fires_touching_(0,0)", (fire_obs_00, fire_obs_all, float(fire_obs_00 / fire_obs_all)))
pairs6 = sum(1 for (a, b, t, o) in EV["start"] if a in set(F00[comp[0]].tolist()) | set(F00[comp[1]].tolist())
             or b in set(F00[comp[0]].tolist()) | set(F00[comp[1]].tolist()))
lat00 = sum(1 for (a, b, t, o) in EV["later"] + EV["comoving_day"]
            if CID[WPOW[t % 30][a]] == X00 or CID[WPOW[t % 30][b]] == X00)
say("2e_later_meetings_touching_(0,0)", (lat00, len(EV["later"]) + len(EV["comoving_day"])))
# bits of the (0,0) roots: do they ever carry +-1? (if they never fire, the split does not touch Born's firing readings)
say("2e_(0,0)_roots:_values_of_<r,theta>", dict(Counter(int(BIT[a]) for a in F00)))
# would the split matter? equal weight over the 26 vs any other weight on (6, 20): P(fire | (0,0), Y) for 6 vs 20
p6 = [Fr(int(sum((BIT[a] == 1) for a in F00[comp[i]])), len(comp[i])) for i in range(2)]
m6 = [Fr(int(sum((BIT[a] == -1) for a in F00[comp[i]])), len(comp[i])) for i in range(2)]
say("2e_share_of_bit_+1_and_-1_in_each_part_of_(0,0)", {f"part_{len(comp[i])}": (str(p6[i]), str(m6[i])) for i in range(2)})

# ================================================================== (4) the setting chronon and the pair
hdr("(4) The joint law of a setting chronon's hidden part and the pair's, over distinct triples of the one start")


def H2(ps):
    return -sum(float(p) * math.log2(float(p)) for p in ps if p > 0)


# closed forms checked by enumeration on small fibres
def mi_exclusion(n, m, same_sa, same_sb, same_ab):
    """I(s; (a,b)) for (s, a, b) uniform on distinct triples with s in Z, a in X, b in Y; same_* say which fibres
    coincide. Enumerated exactly (fibres of sizes n for all coinciding ones; m for a non-coinciding pair fibre)."""
    # build fibres
    Z = list(range(n))
    X = Z if same_sa else list(range(100, 100 + n))
    if same_sb:
        Y = Z
    elif same_ab:
        Y = X
    else:
        Y = list(range(200, 200 + m))
    trip = [(s, a, b) for s in Z for a in X for b in Y if len({s, a, b}) == 3]
    T = len(trip)
    ps = Counter(s for s, a, b in trip)
    pab = Counter((a, b) for s, a, b in trip)
    pj = Counter(trip)
    return H2([Fr(v, T) for v in ps.values()]) + H2([Fr(v, T) for v in pab.values()]) - H2([Fr(v, T) for v in pj.values()])


for n in (2, 3, 6, 20, 26, 30):
    say(f"4a_I(s;pair)_bits_n={n}", {"s_shares_a's_fibre_only": round(mi_exclusion(n, 30, True, False, False), 6),
                                     "closed_form_log2(n/(n-1))": round(math.log2(n / (n - 1)), 6),
                                     "s,a,b_all_one_fibre": round(mi_exclusion(n, 30, True, False, True), 6) if n > 2 else None,
                                     "closed_form_log2(n/(n-2))": round(math.log2(n / (n - 2)), 6) if n > 2 else None,
                                     "different_fibres": round(mi_exclusion(n, 30, False, False, False), 6)})

# averaged over all ordered distinct triples of the one start (s any chronon, (a, b) any pair), current roots at tick 0
tot = 0
acc = 0.0
coinc = 0
for Z in range(NC):
    for X in range(NC):
        for Y in range(NC):
            nz, nx, ny = int(NX[Z]), int(NX[X]), int(NX[Y])
            # number of distinct triples in Z x X x Y
            cnt = nz * nx * ny - (nz * ny if Z == X else 0) - (nz * nx if Z == Y else 0) - (nx * nz if X == Y else 0) \
                + (2 * nz if Z == X == Y else 0)
            if cnt <= 0:
                continue
            if Z == X == Y:
                I_ = math.log2(nz / (nz - 2)) if nz > 2 else 0.0
            elif Z == X or Z == Y:
                I_ = math.log2(nz / (nz - 1)) if nz > 1 else 0.0
            else:
                I_ = 0.0
            # (when X == Y != Z, s is independent of the pair: I = 0)
            tot += cnt
            acc += cnt * I_
            coinc += cnt if (Z == X or Z == Y) else 0
say("4b_triples_total_(ordered,distinct)", tot)
say("4b_share_of_triples_where_the_setting_shares_a_fibre_with_the_pair", round(coinc / tot, 6))
say("4b_mean_I(s;pair|classes)_bits_over_all_triples", round(acc / tot, 6))


# Hall's measurement dependence and the best local CHSH when both setting chronons and the pair are in one fibre of
# size n (the worst case): x = fA(sA), y = fB(sB) balanced, lambda = (a, b); (sA, sB, a, b) uniform on distinct 4-tuples.
def hall(n, fA, fB):
    lam = [(a, b) for a in range(n) for b in range(n) if a != b]
    cnt = {(x, y): Counter() for x in (0, 1) for y in (0, 1)}
    for sA in range(n):
        for sB in range(n):
            if sA == sB:
                continue
            for (a, b) in lam:
                if a in (sA, sB) or b in (sA, sB):
                    continue
                cnt[(fA[sA], fB[sB])][(a, b)] += 1
    p = {xy: {l: Fr(c[l], sum(c.values())) for l in lam} for xy, c in cnt.items()}
    overlap = sum(min(p[xy][l] for xy in p) for l in lam)
    M = 1 - overlap
    sgn = {(0, 0): 1, (0, 1): 1, (1, 0): 1, (1, 1): -1}
    S = Fr(0)
    for l in lam:
        best = None
        for A in itertools.product((1, -1), repeat=2):
            for B in itertools.product((1, -1), repeat=2):
                v = sum(sgn[(x, y)] * p[(x, y)][l] * A[x] * B[y] for x in (0, 1) for y in (0, 1))
                best = v if best is None or v > best else best
        S += best
    ps = Fr(1, len(lam))
    mi = 0.0
    for xy in p:
        for l in lam:
            if p[xy][l] > 0:
                mi += 0.25 * float(p[xy][l]) * math.log2(float(p[xy][l] / ps))
    return M, S, mi


rng = np.random.default_rng(2228)
for n in (4, 6, 10, 20, 26, 30):
    best = None
    trials = [([1 if i < n // 2 else 0 for i in range(n)], [1 if i % 2 else 0 for i in range(n)]),
              ([1 if i < n // 2 else 0 for i in range(n)], [1 if i < n // 2 else 0 for i in range(n)])]
    for _ in range(4 if n > 20 else 10):
        trials.append((rng.permutation([1] * (n // 2) + [0] * (n - n // 2)).tolist(),
                       rng.permutation([1] * (n // 2) + [0] * (n - n // 2)).tolist()))
    for fA, fB in trials:
        M, S, mi = hall(n, fA, fB)
        if best is None or S > best[1]:
            best = (M, S, mi)
    say(f"4c_one_fibre_n={n}:_worst_of_{len(trials)}_balanced_settings_(M,S_best,I(xy;lambda)_bits)",
        (round(float(best[0]), 6), round(float(best[1]), 6), round(best[2], 6)))

# over the meetings that occur after the start: s any chronon other than the pair; the pair any later-meeting pair.
# I(s; (a,b)) with (a, b) drawn from the later meeting events (ordered, current roots) and s uniform on the rest
lat = [(int(WPOW[t % 30][a]), int(WPOW[t % 30][b]), t) for (a, b, t, o) in EV["later"] + EV["comoving_day"]]
# s is a chronon (tick-0 label); compare current roots at the same tick: s's current root uniform on the 238 others
nlat = len(lat)
# exact: given (a, b), s uniform on the other 238 chronons; class-conditioned I as above, averaged over s's class
acc = 0.0
for (ra, rb, t) in lat:
    for Z in range(NC):
        nz = int(NX[Z]) - int(CID[ra] == Z) - int(CID[rb] == Z)
        if nz <= 0:
            continue
        w = nz / 238
        k = int(CID[ra] == Z) + int(CID[rb] == Z)
        acc += w * (math.log2(NX[Z] / (NX[Z] - k)) if k else 0.0)
say("4d_later_meetings:_s_uniform_on_the_other_238,_mean_exclusion_information_bits_(upper_estimate)",
    round(acc / max(nlat, 1), 6))
# and the pair's own two hidden parts at later meetings: I(a;b | classes) (the meeting's selection)
pairsel = defaultdict(Counter)
for (ra, rb, t) in lat:
    pairsel[(int(CID[ra]), int(CID[rb]))][(ra, rb)] += 1
Iab = 0.0
nn = 0
for (X, Y), c in pairsel.items():
    n = sum(c.values())
    pa = Counter()
    pb = Counter()
    for (x, y), v in c.items():
        pa[x] += v
        pb[y] += v
    Iab += n * (H2([Fr(v, n) for v in pa.values()]) + H2([Fr(v, n) for v in pb.values()])
                - H2([Fr(v, n) for v in c.values()]))
    nn += n
say("4e_later_meetings:_I(a_hidden;b_hidden|classes)_bits_(event-weighted;_finite-sample_bias_included)", round(Iab / nn, 4))

Path(__file__).with_name("results.json").write_text(json.dumps(OUT, indent=1, default=str))
