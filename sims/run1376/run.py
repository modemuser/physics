"""run1376: lining up through the slabs. Exact (integers), no Lean. From repo root:
.venv/bin/python sims/run1376/run.py
Every form is a GUESS at our picture (CRY-223), not his words. PUT IN: the node order of tower/e8.py, the turn of storey n
(mirrors of nodes 1..n, node 1 first), ticks 0..359, seed 1376 for the random starts."""
import sys, json, random, itertools
from collections import Counter, defaultdict
from math import gcd
import numpy as np
sys.path.insert(0, '.')
from tower import e8, standard_model as sm

R = e8.ROOTS; N = 240; IDX = e8.INDEX; RS = e8.ROOTSET; P = e8.pair
rows = {r['i']: r for r in sm.page_data()['rows']}
def nm(i):
    r = rows[i]
    s = r['g']
    if r['mem']: s = r['mem'] + ' ' + str(tuple(r['cp']) if r['cp'] else '') 
    return '%s [s%d]%s' % (s, r['st'], ' ' + r['col'] if r.get('col') else '')
def full(i): return rows[i]['name']
SLAB = {n: [IDX[v] for v in e8.slab(n)] for n in range(1, 9)}
STOR = {n: [IDX[v] for v in e8.storey(n)] for n in range(1, 9)}
out = {"run": 1376}

def cut(v, n): return tuple(v[:n]) + (0,) * (8 - n)
# cutidx[n][i]: index of the cut-off at storey n of root i; -1 not a root and not nought; -2 nought
cutidx = {n: [] for n in range(1, 9)}
for v in R:
    for n in range(1, 9):
        c = cut(v, n)
        cutidx[n].append(-2 if not any(c) else (IDX[c] if c in RS else -1))

# ---------------- Form A
strict = [i for i in range(N) if all(cutidx[n][i] >= 0 for n in range(1, 9))]
weak = [i for i in range(N) if all(cutidx[n][i] != -1 for n in range(1, 9))]
def brk(idxs):
    return {"count": len(idxs),
            "by_slab": dict(sorted(Counter(e8.top(R[i]) for i in idxs).items())),
            "by_kind": dict(Counter(rows[i]['g'] for i in idxs)),
            "by_copy": dict(Counter(str(tuple(rows[i]['cp'])) for i in idxs if rows[i]['cp'])),
            "by_member": dict(Counter(rows[i]['mem'] for i in idxs if rows[i]['mem'])),
            "roots": [{"coeffs": list(R[i]), "slab": e8.top(R[i]), "name": nm(i)} for i in idxs]}
A = {"strict": brk(strict), "weak": brk(weak)}
A["all_coefficients_0_or_pm1"] = sum(1 for v in R if all(abs(x) <= 1 for x in v))
A["weak_family_equals_roots_with_coeffs_0_pm1_and_one_string_of_the_diagram"] = None
# is the weak family exactly the roots whose coefficients are 0/+-1 and whose support is a path of the diagram?
adj = {frozenset(e) for e in e8.EDGES}
def is_path(sup):  # support (node numbers) is a connected path (a line in the diagram)
    sup = list(sup)
    deg = {s: sum(1 for t in sup if frozenset((s, t)) in adj) for s in sup}
    conn = True
    seen = {sup[0]}; todo = [sup[0]]
    while todo:
        s = todo.pop()
        for t in sup:
            if t not in seen and frozenset((s, t)) in adj: seen.add(t); todo.append(t)
    return len(seen) == len(sup) and all(d <= 2 for d in deg.values()) and sum(deg.values()) == 2 * (len(sup) - 1)
pathroots = [i for i, v in enumerate(R) if all(abs(x) <= 1 for x in v) and len({1 if x > 0 else -1 for x in v if x}) == 1 and is_path([j + 1 for j in range(8) if v[j]])]
A["roots_that_are_one_straight_string_of_the_diagram_with_coeffs_1"] = len(pathroots)
A["weak_equals_strings"] = sorted(pathroots) == sorted(weak)
A["weak_minus_strings"] = [list(R[i]) for i in weak if i not in set(pathroots)]
A["strings_minus_weak"] = [list(R[i]) for i in pathroots if i not in set(weak)]
# kinds present / absent
allk = Counter(rows[i]['g'] for i in range(N))
A["kinds_total"] = dict(allk)
A["kinds_missing_from_weak"] = [k for k in allk if k not in {rows[i]['g'] for i in weak}]
mem_all = Counter(rows[i]['mem'] for i in range(N) if rows[i]['mem'])
A["members_missing_from_weak"] = [m for m in mem_all if m not in {rows[i]['mem'] for i in weak}]
A["matter_in_weak"] = sum(1 for i in weak if rows[i]['g'] == 'matter')
# weak family closed under minus?
A["weak_closed_under_negation"] = all(IDX[e8.neg(R[i])] in set(weak) for i in weak)
# the roof ends: how many weak roots sit in slab 8, and which are in each slab's apex
out["form_A"] = A

# ---------------- Form B: chains one root per slab
def relf(kind):
    if kind == 'diff':   return lambda a, b: P(R[a], R[b]) == 1      # b - a is a root
    if kind == 'sum':    return lambda a, b: P(R[a], R[b]) == -1     # a + b is a root
    if kind == 'either': return lambda a, b: abs(P(R[a], R[b])) == 1
    if kind == 'loose':  return lambda a, b: abs(P(R[a], R[b])) <= 1  # root, or orthogonal
PM = np.array([[P(R[a], R[b]) for b in range(N)] for a in range(N)], dtype=np.int64)
def chains(kind, first, pool):
    """ways[n][i]: number of chains first..n ending at root i. pool(n) -> candidate indices."""
    if kind == 'diff': M = (PM == 1)
    elif kind == 'sum': M = (PM == -1)
    elif kind == 'either': M = (np.abs(PM) == 1)
    else: M = (np.abs(PM) <= 1)
    ways = {first: {i: 1 for i in pool(first)}}
    for n in range(first + 1, 9):
        w = {}
        for j in pool(n):
            s = sum(c for i, c in ways[n - 1].items() if M[i, j])
            if s: w[j] = s
        ways[n] = w
    return ways
Bres = {}
for pname, pool in (("slab", lambda n: SLAB[n]), ("storey", lambda n: STOR[n])):
    for kind in ('diff', 'sum', 'either', 'loose'):
        rec = {}
        for first in range(1, 8):
            w = chains(kind, first, pool)
            last = w[8]
            rec["from_%d" % first] = {"full_chains_to_8": int(sum(last.values())), "roof_roots_reached": len(last),
                                      "roof_roots_not_reached_of_the_240": N - len(last),
                                      "reached_by_slab_of_roof_root": dict(sorted(Counter(e8.top(R[i]) for i in last).items())),
                                      "longest_reach": max(n for n in w if w[n])}
        Bres["%s/%s" % (pname, kind)] = rec
out["form_B"] = {"variants": Bres}
# detail for the first variant that works from slab 3 (diff, slab pool): ends, ways, names
wB = chains('diff', 3, lambda n: SLAB[n])
endsB = sorted(wB[8].items(), key=lambda kv: -kv[1])
out["form_B"]["detail_diff_slab_from_3"] = {
    "total": int(sum(wB[8].values())), "ends": len(endsB),
    "ways_histogram": dict(Counter(c for _, c in endsB)),
    "ends_by_kind": dict(Counter(rows[i]['g'] for i, _ in endsB)),
    "ends_by_member": dict(Counter(rows[i]['mem'] for i, _ in endsB if rows[i]['mem'])),
    "ends_by_copy": dict(Counter(str(tuple(rows[i]['cp'])) for i, _ in endsB if rows[i]['cp'])),
    "unreached_roof_roots_by_kind": dict(Counter(rows[i]['g'] for i in SLAB[8] if i not in wB[8])),
    "ends": [{"coeffs": list(R[i]), "name": nm(i), "ways": int(c)} for i, c in endsB]}
# 2->... and 1->2 orthogonality, by hand and by computation
out["form_B"]["slab1_slab2_pairings"] = sorted({int(PM[a, b]) for a in SLAB[1] for b in SLAB[2]})
out["form_B"]["slab2_slab3_pairings"] = sorted({int(PM[a, b]) for a in SLAB[2] for b in SLAB[3]})
out["form_B"]["pairings_between_consecutive_slabs"] = {"%d-%d" % (n, n + 1): sorted({int(PM[a, b]) for a in SLAB[n] for b in SLAB[n + 1]}) for n in range(1, 8)}

# ---------------- the clocks
def Tn_apply(n, v):
    for j in range(n): v = e8.mirror_node(j, v)
    return v
Tperm = {}
for n in range(1, 9):
    Tperm[n] = np.array([IDX[Tn_apply(n, R[i])] for i in range(N)] + [-1, -2], dtype=np.int64)  # -1, -2 map to themselves (last two slots)
    Tperm[n][N] = -1  # placeholder (index N means -1 pointer, N+1 means -2)
def tstep(n, p):
    if p == -1 or p == -2: return p
    return int(Tperm[n][p])
def orbit_of(n, p, T=360):
    o = [p]
    for _ in range(T - 1): o.append(tstep(n, o[-1]))
    return o
orders = []
for n in range(1, 9):
    p = IDX[R[SLAB[n][0]]]; q = tstep(n, p); k = 1
    ords = []
    for i in range(N):
        q = i; k = 0
        while True:
            q = tstep(n, q); k += 1
            if q == i: break
        ords.append(k)
    ord_all = 1
    for k in ords: ord_all = ord_all * k // gcd(ord_all, k)
    orders.append(ord_all)
out["storey_turn_orders_on_all_240"] = orders
# do the turns keep the storey's roots in the storey? the slab?
out["T_n_keeps_storey_n"] = [all(e8.top(R[tstep(n, i)]) <= n for i in STOR[n]) for n in range(1, 9)]
out["T_n_keeps_slab_n"] = [all(e8.top(R[tstep(n, i)]) == n for i in SLAB[n]) for n in range(1, 9)]
out["T_n_slab_n_leaks_count"] = [sum(1 for i in SLAB[n] if e8.top(R[tstep(n, i)]) != n) for n in range(1, 9)]

# ---------------- Form C: pointers p_n in storey n, lined up when p_n(t) = cut-off_n(p_{n+1}(t)) for all n
TT = 360
def cut_of(n, p):
    if p < 0: return p
    return cutidx[n][p]
def lined_links(ptrs):
    """ptrs: list p_1..p_8 -> list of 7 booleans for links n = 1..7 (p_n == cut_n(p_(n+1)))."""
    return [ptrs[n - 1] != -1 and ptrs[n - 1] == cut_of(n, ptrs[n]) for n in range(1, 8)]
def run_C(start):  # start: list p_1..p_8 (indices, -1 broken, -2 nought)
    orb = [orbit_of(n, start[n - 1], TT) for n in range(1, 9)]
    ticks = []
    for t in range(TT):
        ticks.append([orb[n][t] for n in range(8)])
    return ticks
def summarise(start, label):
    ticks = run_C(start)
    L = [lined_links(p) for p in ticks]
    allT = [t for t in range(TT) if all(L[t])]
    low = [t for t in range(TT) if all(L[t][0:3])]      # storeys 1..4 fit together
    up = [t for t in range(TT) if all(L[t][4:7])]       # storeys 5..8 fit together
    deg = [sum(l) for l in L]
    lines = {tuple(ticks[t]) for t in allT}
    return {"label": label, "sharp_ticks": allT, "lower_1_4": low, "upper_5_8": up,
            "best_links_of_7": max(deg), "ticks_with_best": [t for t in range(TT) if deg[t] == max(deg)][:40],
            "rendered_at_sharp": {str(t): nm(ticks[t][7]) for t in allT[:12]},
            "rendered_kinds_over_sharp": dict(Counter(nm(ticks[t][7]) for t in allT)),
            "distinct_lines_over_sharp": len(lines)}
def per(S):
    d = sorted(set(b - a for a, b in zip(S, S[1:])))
    return d
def start_from_root(r):
    return [cutidx[n][r] for n in range(1, 9)]
C = {"definition": "p_n(0) = cut-off at n of a roof root R; p_n(t) = T_n^t p_n(0); sharp when p_n(t) = cut-off at n of p_(n+1)(t) for n = 1..7"}
res_all = {}
for r in range(N):
    st = start_from_root(r)
    if -1 in st: continue
    res_all[r] = summarise(st, nm(r))
fam = res_all  # = the weak Form A family
C["starts_in_weak_A_family"] = len(fam)
sets = Counter(tuple(v["sharp_ticks"]) for v in fam.values())
C["distinct_sharp_tick_sets"] = len(sets)
C["sharp_set_sizes"] = dict(Counter(len(v["sharp_ticks"]) for v in fam.values()))
C["sets_with_counts"] = [{"ticks": list(k)[:60], "n_ticks": len(k), "n_starts": c} for k, c in sets.most_common(12)]
C["lower_sets"] = dict(Counter(len(v["lower_1_4"]) for v in fam.values()))
C["upper_sets"] = dict(Counter(len(v["upper_5_8"]) for v in fam.values()))
C["lower_distinct"] = len({tuple(v["lower_1_4"]) for v in fam.values()})
C["upper_distinct"] = len({tuple(v["upper_5_8"]) for v in fam.values()})
C["per_start"] = {str(r): {"coeffs": list(R[r]), "name": v["label"], "sharp": v["sharp_ticks"], "lower_1_4_n": len(v["lower_1_4"]),
                           "lower_1_4_first": v["lower_1_4"][:24], "upper_5_8_n": len(v["upper_5_8"]), "upper_5_8_first": v["upper_5_8"][:24],
                           "rendered": v["rendered_at_sharp"], "distinct_lines": v["distinct_lines_over_sharp"]} for r, v in fam.items()}
# gaps / periods of sharp sets
C["gaps_of_sharp_sets"] = sorted({tuple(per(list(k))) for k in sets})[:20]
# for ALL 240 roof roots as starts (also those with a broken cut-off): the best number of links that hold, over ticks, at t = 0 and the best
allbest = {}
for r in range(N):
    st = start_from_root(r)
    # replace a broken pointer by -1 (never matches): degree counts only intact links
    ticks = run_C(st)
    deg = [sum(lined_links(p)) for p in ticks]
    allbest[r] = (max(deg), deg[0], [t for t in range(TT) if deg[t] == 7])
C["roots_not_in_family_with_all_7_links_at_some_tick"] = sum(1 for r, (m, d0, s) in allbest.items() if r not in fam and m == 7)
C["max_links_for_roots_outside_family"] = dict(Counter(m for r, (m, d0, s) in allbest.items() if r not in fam))
# named starts
def find(mem, cp=None, col=None, g='matter'):
    return [i for i in range(N) if rows[i]['g'] == g and rows[i]['mem'] == mem and (cp is None or rows[i]['cp'] == list(cp)) and (col is None or rows[i]['col'] == col)]
named = {}
def add_named(label, idxs):
    for i in idxs:
        st = start_from_root(i)
        s = summarise(st, nm(i))
        s["start_in_family"] = i in fam; s["links_at_tick0"] = allbest[i][1]; s["coeffs"] = list(R[i])
        named.setdefault(label, []).append(s)
add_named("electron e (any copy)", find('e'))
add_named("neutrino nu (any copy)", find('nu'))
add_named("down quark d (any copy/colour)", find('d'))
add_named("carriers", [i for i in range(N) if rows[i]['g'] == 'carriers'])
nam_out = {}
for lab, lst in named.items():
    inf = [s for s in lst if s["start_in_family"]]
    nam_out[lab] = {"n_roots": len(lst), "n_in_family": len(inf),
                    "best_links_over_ticks": dict(Counter(s["best_links_of_7"] for s in lst)),
                    "links_at_tick0": dict(Counter(s["links_at_tick0"] for s in lst)),
                    "family_members": [{"name": s["label"], "sharp": s["sharp_ticks"]} for s in inf][:30]}
C["named_starts"] = nam_out
# twenty random starts: random roots of the roof (seed), and random pointer sets (storey n each) with seed
rnd = random.Random(1376)
rr = [rnd.randrange(N) for _ in range(20)]
C["twenty_random_roof_roots"] = [{"coeffs": list(R[r]), "name": nm(r), "in_family": r in fam, "links_tick0": allbest[r][1],
                                 "best_links": allbest[r][0], "sharp": allbest[r][2][:30]} for r in rr]
rp = []
rcount = Counter()
for _ in range(20):
    st = [rnd.choice(STOR[n]) for n in range(1, 9)]
    s = summarise(st, "random pointers")
    rp.append({"start_lines_links0": sum(lined_links(st)), "best_links": s["best_links_of_7"], "sharp": s["sharp_ticks"]})
C["twenty_random_pointer_sets"] = rp
# a deep check: random pointer sets, many more (seeded) -- how often is the set all-7 at all?
many = Counter()
for _ in range(3000):
    st = [rnd.choice(STOR[n]) for n in range(1, 9)]
    s = summarise(st, "")
    many[len(s["sharp_ticks"])] += 1
C["3000_random_pointer_sets_number_of_sharp_ticks_histogram"] = dict(sorted(many.items()))
out["form_C"] = C

# ---------------- Form C2: pointers from B chains, relation 'diff' (pair = 1) between consecutive pointers, slabs 3..8, ticks 0..359
# enumerate all chains r3..r8, with r_n in slab n
Mdiff = (PM == 1)
chs = [[a] for a in SLAB[3]]
for n in range(4, 9):
    chs = [c + [j] for c in chs for j in SLAB[n] if Mdiff[c[-1], j]]
C2 = {"n_chains_slab3_to_8": len(chs)}
def c2_links(ptrs):  # ptrs for storeys 3..8: links 3-4, ..., 7-8 (5 links), pair == 1
    return [ptrs[k] >= 0 and ptrs[k + 1] >= 0 and PM[ptrs[k], ptrs[k + 1]] == 1 for k in range(5)]
orbs = {}
def orbit_cached(n, p):
    key = (n, p)
    if key not in orbs: orbs[key] = orbit_of(n, p, TT)
    return orbs[key]
sharpsets = Counter(); by_end = defaultdict(set); lowers = Counter(); uppers = Counter()
nonzero = 0
for c in chs:
    o = [orbit_cached(n, c[n - 3]) for n in range(3, 9)]
    sh = []; lo = []; up = []
    for t in range(TT):
        L = c2_links([o[k][t] for k in range(6)])
        if all(L): sh.append(t)
        if all(L[0:1]): lo.append(t)     # storeys 3,4
        if all(L[2:5]): up.append(t)     # storeys 5..8
    sharpsets[tuple(sh)] += 1; by_end[c[-1]].add(tuple(sh)); lowers[len(lo)] += 1; uppers[len(up)] += 1
C2["distinct_sharp_sets"] = len(sharpsets)
C2["sets_top"] = [{"n_ticks": len(k), "ticks": list(k)[:40], "n_chains": c} for k, c in sharpsets.most_common(10)]
C2["sizes"] = dict(sorted(Counter(len(k) for k in sharpsets.elements()).items()))
C2["chains_with_sharp_ticks_other_than_0"] = sum(c for k, c in sharpsets.items() if any(t != 0 for t in k))
C2["chains_sharp_at_0"] = sum(c for k, c in sharpsets.items() if 0 in k)
C2["gaps_seen"] = sorted({tuple(per(list(k))) for k in sharpsets})[:20]
C2["lower_3_4_sharp_count_hist"] = dict(sorted(lowers.items()))
C2["upper_5_8_sharp_count_hist"] = dict(sorted(uppers.items()))
# by named end
ends = {}
for lab, idxs in (("electron e", find('e')), ("neutrino nu", find('nu')), ("down quark d", find('d')),
                  ("carrier-like no-charge", [i for i in SLAB[8] if rows[i]['g'] == 'nocharge']),
                  ("slab 8 other", [i for i in SLAB[8] if rows[i]['g'] not in ('matter', 'nocharge')])):
    idxs = [i for i in idxs if e8.top(R[i]) == 8]
    cs = [c for c in chs if c[-1] in idxs]
    ss = Counter(tuple(sh) for sh in [[t for t in range(TT) if all(c2_links([orbit_cached(n, c[n - 3])[t] for n in range(3, 9)]))] for c in cs])
    ends[lab] = {"roof_roots": len(idxs), "chains": len(cs), "distinct_sharp_sets": len(ss),
                 "sets": [{"n_ticks": len(k), "ticks": list(k)[:30], "n_chains": c} for k, c in ss.most_common(4)]}
C2["by_named_end"] = ends
out["form_C2"] = C2

# ---------------- Form D
h = tuple(sum(int(x) for x in [0]) for _ in range(8))
Cm = np.array(e8.CARTAN, dtype=object)
# hub direction: h with pair(h, v) = v[3]  -> h = C^-1 e_4 (whole numbers, E8 has determinant 1)
import sympy
Cinv = sympy.Matrix(e8.CARTAN).inv()
hvec = tuple(int(Cinv[i, 3]) for i in range(8))
assert all(P(hvec, R[i]) == R[i][3] for i in range(N)) and P(hvec, hvec) == 30
beta = (-7, -9, -12, -15, -10, -6, -3, -1)
D = {"hub_direction_h": list(hvec), "h_square": P(hvec, hvec), "beta": list(beta), "beta_square": P(beta, beta)}
# collinear triples among the 240 (exact)
A_ = np.array(R, dtype=np.int64)
coll = 0
for a in range(N):
    for b in range(a + 1, N):
        d = A_[b] - A_[a]; k = int(np.nonzero(d)[0][0])
        X = A_ - A_[a]
        ok = (X * d[k] == np.outer(X[:, k], d)).all(axis=1)
        ok[[a, b]] = False
        coll += int(ok.sum())
D["collinear_triples_of_distinct_roots_incl_negatives"] = coll // 1
# distinct slabs: any two roots in different slabs parallel?
D["parallel_pairs_in_different_slabs"] = sum(1 for a in range(N) for b in range(a + 1, N) if e8.top(R[a]) != e8.top(R[b]) and (R[a] == e8.neg(R[b])))
# values per slab
hv = {n: sorted(Counter(P(hvec, R[i]) for i in SLAB[n]).items()) for n in range(1, 9)}
bv = {n: sorted(Counter(P(beta, R[i]) for i in SLAB[n]).items()) for n in range(1, 9)}
D["h_values_by_slab"] = {str(n): [[k, c] for k, c in v] for n, v in hv.items()}
D["beta_values_by_slab"] = {str(n): [[k, c] for k, c in v] for n, v in bv.items()}
def runs(vals_by_slab, d_allowed):
    """number of one-per-slab choices whose values step by a constant d (value counts = root counts)."""
    res = {}
    for d in d_allowed:
        tot = 0
        starts = vals_by_slab[1]
        ways = dict(starts) if isinstance(starts, dict) else {k: c for k, c in starts}
        for n in range(2, 9):
            nxt = {k: c for k, c in vals_by_slab[n]}
            ways = {k: ways.get(k - d, 0) * c for k, c in nxt.items() if ways.get(k - d, 0)}
            if not ways: break
        res[d] = int(sum(ways.values()))
    return res
D["even_run_h_by_step"] = runs({n: v for n, v in hv.items()}, range(-6, 7))
D["even_run_beta_by_step"] = runs({n: v for n, v in bv.items()}, range(-6, 7))
# the same value in every slab (a level that crosses all eight slabs)
D["h_levels_present_in_every_slab"] = [k for k in range(-6, 7) if all(any(v == k for v, _ in hv[n]) for n in range(1, 9))]
D["beta_levels_present_in_every_slab"] = [k for k in range(-6, 7) if all(any(v == k for v, _ in bv[n]) for n in range(1, 9))]
D["h_levels_present_in_slabs_1_to_8"] = {str(k): [n for n in range(1, 9) if any(v == k for v, _ in hv[n])] for k in range(-6, 7)}
D["beta_levels_present_in_slabs"] = {str(k): [n for n in range(1, 9) if any(v == k for v, _ in bv[n])] for k in range(-6, 7)}
# do the clocks keep h-level and beta-level of a root of storey n?
D["T_n_keeps_hub_level_on_storey_n"] = [all(R[tstep(n, i)][3] == R[i][3] for i in STOR[n]) for n in range(1, 9)]
D["T_n_keeps_beta_value_on_storey_n"] = [all(P(beta, R[tstep(n, i)]) == P(beta, R[i]) for i in STOR[n]) for n in range(1, 9)]
D["T_n_hub_level_changes_count_on_storey_n"] = [sum(1 for i in STOR[n] if R[tstep(n, i)][3] != R[i][3]) for n in range(1, 9)]
# the weak A family against h and beta
D["weak_family_h_levels"] = dict(sorted(Counter(R[i][3] for i in weak).items()))
D["weak_family_beta_values"] = dict(sorted(Counter(P(beta, R[i]) for i in weak).items()))
# a line = the same slab's roots by h: roots of the 68 with h-level 1 (a straight run up the diagram)
out["form_D"] = D
json.dump(out, open('sims/run1376/results.json', 'w'), indent=1, default=int)
print(json.dumps({k: out[k] for k in ("storey_turn_orders_on_all_240", "T_n_keeps_storey_n", "T_n_keeps_slab_n", "T_n_slab_n_leaks_count")}))
print("A", A["strict"]["count"], A["weak"]["count"], A["weak_equals_strings"], A["kinds_missing_from_weak"], A["members_missing_from_weak"])
print("B", json.dumps({k: {f: v[f] for f in ("from_1", "from_2", "from_3")} for k, v in out["form_B"]["variants"].items()})[:1800])
print("C", json.dumps({k: C[k] for k in C if k not in ("per_start", "named_starts", "sets_with_counts", "twenty_random_roof_roots", "twenty_random_pointer_sets")})[:2500])
print("C2", json.dumps({k: C2[k] for k in C2 if k not in ("by_named_end",)})[:2500])
print("D", json.dumps({k: D[k] for k in D if k not in ("h_values_by_slab", "beta_values_by_slab")})[:3000])
