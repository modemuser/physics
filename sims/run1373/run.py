"""run1373: all the clocks of the diagram at once. Exact (integers). Run from repo root:
.venv/bin/python sims/run1373/run.py
PUT IN: the turn of storey n = mirrors of nodes 1..n, node 1 first (StoreyTurns); the 24 = nodes 1-5,7,8
(node 6 out); closing node = node 9 of C9 (tower/stack.py). Nothing derived from bits and ticks."""
import sys, json, itertools
from math import gcd
from fractions import Fraction as F
from collections import Counter, defaultdict
import numpy as np
sys.path.insert(0, '.')
from tower import e8, stack, charges
R = e8.ROOTS; IDX = e8.INDEX; P = e8.pair
def lcm(a, b): return a * b // gcd(a, b)
def lcmL(xs):
    r = 1
    for x in xs: r = lcm(r, x)
    return r
out = {"run": 1373}

# ---------- 9x9 integer matrices of the mirrors of C9 (nodes 0..8) ----------
C9 = np.array(stack.C9, dtype=np.int64)
def mirror9(i):
    M = np.eye(9, dtype=np.int64)
    # v -> v - (C9 v)_i e_i : row i of result = v_i - sum_k C9[i][k] v_k
    M[i, :] -= C9[i, :]
    return M
S9 = [mirror9(i) for i in range(9)]
def word(nodes):          # nodes listed in application order: first applied first
    M = np.eye(9, dtype=np.int64)
    for i in nodes: M = S9[i] @ M
    return M
I9 = np.eye(9, dtype=np.int64)
DELTA = np.array(stack.DELTA, dtype=np.int64)
def order(M, lim=5000):
    X = M.copy()
    for k in range(1, lim + 1):
        if np.array_equal(X, I9): return k
        X = M @ X
    return None
# E8 part of a 9-matrix: the 8x8 block acts on root vectors (frame 0), kept
def perm_of(M):
    p = np.empty(240, dtype=np.int64)
    for i, v in enumerate(R):
        w = M @ np.array(tuple(v) + (0,), dtype=np.int64)
        assert w[8] == 0
        p[i] = IDX[tuple(int(x) for x in w[:8])]
    return p
def perm_order(p):
    ids = np.arange(240); q = p.copy(); k = 1
    while not np.array_equal(q, ids):
        q = p[q]; k += 1
    return k
def cycles(p):
    seen = np.zeros(240, bool); cs = []
    for i in range(240):
        if not seen[i]:
            j = i; n = 0
            while not seen[j]: seen[j] = True; j = p[j]; n += 1
            cs.append(n)
    return cs
def cyc_type(p): return dict(sorted(Counter(cycles(p)).items()))

TW = {n: word(range(n)) for n in range(1, 9)}               # T_n, node 1 first
TP = {n: perm_of(TW[n]) for n in TW}
orders = {n: perm_order(TP[n]) for n in TP}
print("storey orders", orders); assert [orders[n] for n in range(1, 9)] == [2, 2, 6, 5, 8, 12, 18, 30]
ORD = [orders[n] for n in range(1, 9)]
P24w = word([0, 1, 2, 3, 4, 6, 7]); P24 = perm_of(P24w)
A78w = word([6, 7]); T5w = TW[5]
assert perm_order(P24) == 24 and perm_order(perm_of(A78w)) == 3
hub_arms = [2, 3, 5]

# ---------- predictions saved in lab_notes before; A ----------
A = {}
A["clocks"] = ORD
A["joint_period_all8"] = lcmL(ORD)
subs = {"forces_storeys_1_to_4": ORD[:4], "forces_storeys_1_to_5": ORD[:5], "matter_storeys_6_to_8": ORD[5:],
        "storeys_5_to_8": ORD[4:], "hub_arms_2_3_5": hub_arms, "the_two_that_give_24_(8,3)": [8, 3],
        "roof_and_triangle_30_6": [30, 6], "two_fours_6_6": [6, 6], "storey_3_and_5_(6,8)": [6, 8],
        "all_plus_24_and_30": ORD + [24, 30], "all_distinct_periods_incl_3_24": sorted(set(ORD + [3, 24, 30]))}
A["joint_periods_of_subsets"] = {k: lcmL(v) for k, v in subs.items()}
# every pair: ticks per period at which both strike; strike together every lcm
per = sorted(set(ORD + [3, 24, 30]))
A["pairs_strike_together_every"] = {"%d,%d" % (p, q): lcm(p, q) for p, q in itertools.combinations(per, 2)}
A["pairs_strikes_together_in_360"] = {"%d,%d" % (p, q): 360 // lcm(p, q) for p, q in itertools.combinations(per, 2)}
# which ticks 1..360 are struck by all eight storey clocks together: multiples of 360 only
A["all_eight_together_ticks_in_0_to_360"] = [t for t in range(0, 361) if all(t % p == 0 for p in ORD)]
# clocks striking together by how many at each tick of 0..359 (histogram)
cnt = Counter(sum(1 for p in set(ORD) if t % p == 0) for t in range(360))
A["number_of_distinct_clocks_striking_at_a_tick_(in_one_360)"] = dict(sorted(cnt.items()))
A["distinct_clock_periods_here"] = sorted(set(ORD))
# three pulses: p strikes exactly three times, evenly spaced, in one period q of another: q = 3p
tri = []
for p in per:
    for q in per:
        if q == 3 * p: tri.append([p, q])
A["three_evenly_spaced_strikes_of_p_in_one_period_q_(q=3p)"] = tri
# among the storey clocks alone
A["three_pulses_among_storey_clocks_only"] = [[p, q] for p, q in tri if p in ORD and q in ORD]
A["three_pulses_when_24_and_30_added"] = [[p, q] for p, q in tri if p in ORD + [24, 30] and q in ORD + [24, 30]]
# phases of the 8-beat inside the 24: strikes of 8 at 0, 8, 16 (mod 24) and what the other clocks read there
A["clock_8_strikes_in_a_24_read_by_the_clock_6_12_3"] = {"strike_ticks": [0, 8, 16], "mod6": [0, 2, 4], "mod12": [0, 8, 4], "mod3": [0, 2, 1]}
A["old_tower_beat_every_8_lands_on_three_phases_of_6"] = "8 mod 6 = 2: strikes at 0,8,16 read 0,2,4 of the clock of 6, three distinct phases (computed, trivial)"
out["A_side_by_side"] = A

# ---------- B ----------
B = {}
fwd = np.arange(240)
for n in range(1, 9): fwd = TP[n][fwd]          # T1 first, ..., T8 last : x -> T8(...T1(x))
bwd = np.arange(240)
for n in range(8, 0, -1): bwd = TP[n][bwd]      # T8 first, ..., T1 last
B["T8_after_..._after_T1"] = {"order": perm_order(fwd), "cycle_type": cyc_type(fwd)}
B["T1_after_..._after_T8"] = {"order": perm_order(bwd), "cycle_type": cyc_type(bwd)}
# 9x9 version with the closing mirror at the end of the tick
Mf9 = np.eye(9, dtype=np.int64)
for n in range(1, 9): Mf9 = TW[n] @ Mf9
B["composite_matrix_order_E8_part_(9x9 incl. frame kept)"] = order(Mf9)
# copies and charges
n1, n2, n3 = e8.node(0), e8.node(1), e8.node(2)
colour = lambda v: (P(v, n1), P(v, n3)); weak2 = lambda v: P(v, n2)
hy = charges.hyper_A; el = charges.electric
trip = lambda v: (v[5], v[6], v[7])
cnt3 = Counter(trip(v) for v in R)
copies = sorted(t for t, c in cnt3.items() if c == 16)
LAB = [(1, 0, 0), (1, 1, 0), (1, 1, 1), (-3, -2, -1)]
def tags(v):
    t = []
    if trip(v) in copies:
        t.append("copy%s" % (str(trip(v)),) if False else ("sixteen%d" % LAB.index(trip(v)) if trip(v) in LAB else "mirror_copy"))
    if trip(v) == (0, 0, 0): t.append("storey5")
    if e8.top(v) <= 4 and v[3] == 0: t.append("carrier")
    if colour(v) == (0, 0) and abs(weak2(v)) == 1 and el(v) == 0: t.append("twenty")
    return t
TAGS = [tags(v) for v in R]
tagcount = Counter(t for ts in TAGS for t in ts)
print("tag counts", dict(tagcount))
out["labels"] = {"counts": dict(tagcount), "note": "sixteen0..2 = the three copies (1,0,0),(1,1,0),(1,1,1); sixteen3 = the fourth (-3,-2,-1); mirror_copy = the other four copies; carrier = storey 4 at hub level 0; twenty = colourless, |weak2|=1, electric 0 (reading A); labels are PUT IN readings (run 1369)"}
def what_moves(p):
    res = {}
    classes = sorted(tagcount)
    for c in classes:
        idx = [i for i in range(240) if c in TAGS[i]]
        fixed = sum(1 for i in idx if p[i] == i)
        stay_in = sum(1 for i in idx if c in TAGS[p[i]])
        res[c] = {"n": len(idx), "fixed": fixed, "image_stays_in_class": stay_in}
    # copy structure: where do the 16 of each copy go (set of source copies of images)
    dest = {}
    for t in copies:
        idx = [i for i in range(240) if trip(R[i]) == t]
        dest["copy" + str(t)] = dict(Counter(("copy" + str(trip(R[p[i]]))) if trip(R[p[i]]) in copies else "other_" + ("s5" if trip(R[p[i]]) == (0, 0, 0) else "ten_or_one") for i in idx))
    res["_copy_destinations"] = dest
    # does it permute copies as blocks?
    res["_copies_as_blocks"] = all(len(set(trip(R[p[i]]) for i in range(240) if trip(R[i]) == t)) == 1 for t in copies)
    res["_charge_kept_(elec)"] = sum(1 for i in range(240) if el(R[p[i]]) == el(R[i]))
    res["_colour_kept"] = sum(1 for i in range(240) if colour(R[p[i]]) == colour(R[i]))
    res["_weak2_kept"] = sum(1 for i in range(240) if weak2(R[p[i]]) == weak2(R[i]))
    res["_storey_kept_(top)"] = sum(1 for i in range(240) if e8.top(R[p[i]]) == e8.top(R[i]))
    return res
B["what_T8..T1_does_to_copies_and_charges"] = what_moves(fwd)
B["what_T1..T8_does_to_copies_and_charges"] = what_moves(bwd)
# 24 and 30
T30 = TP[8]
x = P24[T30]; y = T30[P24]        # 24 after 30 ; 30 after 24 (x -> P24(T30(x)))
B["T24_T30"] = {"order_24_after_30": perm_order(x), "order_30_after_24": perm_order(y),
                "commute": bool(np.array_equal(x, y)), "cycle_type_24_after_30": cyc_type(x), "cycle_type_30_after_24": cyc_type(y)}
# group sizes by sympy
try:
    from sympy.combinatorics import Permutation, PermutationGroup
    def grp(gs):
        return PermutationGroup([Permutation([int(z) for z in g]) for g in gs]).order()
    B["group_generated_by_T24_and_T30_order"] = int(grp([P24, T30]))
    B["group_generated_by_T1..T8_order"] = int(grp([TP[n] for n in range(1, 9)]))
    B["group_generated_by_T5_and_A78_(24 = their product)"] = int(grp([perm_of(T5w), perm_of(A78w)]))
    B["group_generated_by_T1..T8_and_T24"] = int(grp([TP[n] for n in range(1, 9)] + [P24]))
    B["W_E8_order_for_reference"] = 696729600
    B["group_generated_by_the_composite_T8..T1_alone_order"] = perm_order(fwd)
    # the full Weyl group acts on 240 faithfully mod nothing (-1 acts): order check by generating set of node mirrors
    B["group_generated_by_the_8_node_mirrors"] = int(grp([perm_of(S9[i]) for i in range(8)]))
except Exception as ex:
    B["group_order_error"] = repr(ex)
out["B_composite"] = B

# ---------- C: nested ----------
def restricted(n):
    p = np.arange(240)
    for i, v in enumerate(R):
        if e8.top(v) <= n: p[i] = TP[n][i]
    assert sorted(p) == list(range(240))      # a permutation: storey n goes to itself
    return p
RP = {n: restricted(n) for n in range(1, 9)}
def simulate(perms, ords, fastest_first_index):
    """perms[n] for n=1..8; the clock that ticks every tick is `fastest`; the next advances when the
    previous completes a round. order list = storeys from fastest to slowest."""
    seq = fastest_first_index
    L = [ords[n - 1] for n in seq]
    # every tick apply perms[seq[0]]; at tick t, if t % L0 == 0 also perms[seq[1]]; if t % (L0 L1) == 0 also perms[seq[2]] ...
    periods_div = []
    d = 1
    for l in L:
        d *= l; periods_div.append(d)
    Ptot = periods_div[-1]
    s = np.arange(240); ids = s.copy(); first = np.zeros(240, np.int64)
    ps = [perms[n] for n in seq]
    for t in range(1, Ptot + 1):
        s = ps[0][s]
        for k in range(1, len(ps)):
            if t % periods_div[k - 1] == 0: s = ps[k][s]
            else: break
        eq = (s == ids)
        if eq.any():
            m = eq & (first == 0)
            first[m] = t
    return first, Ptot, s
ids0 = np.arange(240)
C = {}
Ctbl = {}
for variant, perms in (("full_action", TP), ("restricted_to_own_storey", RP)):
    for dirname, seq in (("roof_fastest", list(range(8, 0, -1))), ("storey1_fastest", list(range(1, 9)))):
        first, Ptot, Q = simulate(perms, ORD, seq)
        qo = [0]*240
        for i in range(240):
            j=i;n=0
            while True:
                j=int(Q[j]);n+=1
                if j==i: break
            qo[i]=n
        c = Counter(first.tolist())
        byclass = {}
        for cl in sorted(tagcount):
            vals = [int(first[i]) for i in range(240) if cl in TAGS[i]]
            byclass[cl] = {"periods_seen": dict(sorted(Counter(vals).items())), "lcm": lcmL([v for v in vals if v > 0]) if all(v > 0 for v in vals) else "some never return"}
        C["%s_%s" % (variant, dirname)] = {"period_of_odometer_ticks": Ptot, "first_return_per_root_counts": dict(sorted(c.items())),
                                       "Q_after_one_full_period_order_on_each_root_(period of the root's whole process = Ptot * this)": dict(sorted(Counter(qo).items())), "Q_is_identity": bool(np.array_equal(Q, ids0)), "never_returns_within_period": int(c.get(0, 0)), "whole_240_period": (lcmL(list(c.keys())) if 0 not in c else "some never"),
                                       "by_class": byclass}
        print(variant, dirname, "done", dict(sorted(c.items())), flush=True)
out["C_nested"] = C

# ---------- D: the stack ----------
CART = np.array(e8.CARTAN, dtype=float)
CARTI = np.rint(np.linalg.inv(CART)).astype(np.int64)
assert np.allclose(CARTI @ np.array(e8.CARTAN), np.eye(8))
def pure_shift(M):
    """M = I + delta (x) r ? returns the functional c (length 9) or None."""
    D = M - I9
    c = []
    for j in range(9):
        col = D[:, j]
        if not col.any(): c.append(0); continue
        # col = c_j delta
        k = int(col[0] // DELTA[0]) if DELTA[0] else 0
        if not np.array_equal(col, k * DELTA): return None
        c.append(k)
    return c
def beta_of(c):
    beta = CARTI @ np.array(c[:8], dtype=np.int64)       # pair(e_j, beta) = c_j for j < 8
    # check the ninth: c_8 = pair(w_of(e_8), beta) = -pair(delta8, beta)
    d8 = np.array(stack.DELTA[:8], dtype=np.int64)
    ok = (c[8] == -int(d8 @ np.array(e8.CARTAN) @ beta))
    return tuple(int(b) for b in beta), ok
def nrm(beta): return int(np.array(beta) @ np.array(e8.CARTAN) @ np.array(beta))
CL = S9[8]
def shifts_of(Mturn, kmax=720):
    """with the closing mirror after the turn: first k that is a pure shift and nonzero, and list of such k up to kmax"""
    M = CL @ Mturn
    X = M.copy(); res = []
    for k in range(1, kmax + 1):
        c = pure_shift(X)
        if c is not None and any(c):
            b, ok = beta_of(c)
            res.append((k, b, nrm(b), ok))
        X = M @ X
    return M, res
def moved(beta):
    cl = {}
    fr = [P(R[i], beta) for i in range(240)]
    allc = Counter(fr)
    cl["all240_frames_moved_histogram"] = dict(sorted(allc.items()))
    for c in sorted(tagcount):
        cl[c] = dict(sorted(Counter(fr[i] for i in range(240) if c in TAGS[i]).items()))
    return cl
D = {"convention": "frame move of a root by a shift beta = pair(root, beta) (stack.frame_move); closing mirror = node 9 of C9 after the turn; kmax 720"}
words = {"T%d" % n: TW[n] for n in range(1, 9)}
words["-T%d" % 8] = -TW[8][:, :]  # placeholder replaced below
del words["-T8"]
words["P24 (nodes 1-5,7,8)"] = P24w
words["T5"] = TW[5]; words["A78 (nodes 7,8)"] = A78w
words["both_fours_TF*TB_(nodes 2-5 then b0..b3 not built here)"] = None
del words["both_fours_TF*TB_(nodes 2-5 then b0..b3 not built here)"]
shift_table = {}
for name, Mt in words.items():
    M, res = shifts_of(Mt)
    ordM = order(M)
    shift_table[name] = {"order_of_closing*turn_(9x9)": ordM, "pure_shift_periods_up_to_720": [r[0] for r in res][:12],
                         "first_shift": ({"k": res[0][0], "beta": res[0][1], "length_squared": res[0][2], "ninth_check": res[0][3]} if res else None)}
    print(name, shift_table[name]["order_of_closing*turn_(9x9)"], shift_table[name]["pure_shift_periods_up_to_720"][:5], flush=True)
D["closing_mirror_after_each_turn"] = shift_table
# the same with the sign turned: -1 on the E8 part (an element of W(E8): -1 = product of 120 mirrors; as a 9x9 map: v -> -w_of + frame delta)
MINUS = np.zeros((9, 9), dtype=np.int64)
for j in range(9):
    e = np.zeros(9, dtype=np.int64); e[j] = 1
    w = e.copy(); w[:8] -= e[8] * DELTA[:8]; w[8] = 0       # w_of
    out_v = -w[:8]; res9 = np.concatenate([out_v, [0]]) + e[8] * DELTA
    MINUS[:, j] = res9
assert np.array_equal(MINUS @ MINUS, I9)
assert all(np.array_equal(MINUS @ S9[i], S9[i] @ MINUS) for i in range(8))       # commutes with E8 mirrors
sign = {}
SIGNED_BETAS = {}
for name in list(words):
    Mt = words[name]
    M, res = shifts_of(MINUS @ Mt)
    SIGNED_BETAS[name] = {r[0]: r[1] for r in res}
    sign[name] = {"order": order(M), "pure_shift_periods_up_to_720": [r[0] for r in res][:12],
                  "first_shift": ({"k": res[0][0], "beta": res[0][1], "length_squared": res[0][2]} if res else None)}
D["closing_mirror_after_minus_turn"] = sign
# sums of shifts: plain T8 at 30 with signed words; common period
def beta_at(name, k, signed):
    if signed: return SIGNED_BETAS[name].get(k)
    r = shifts_of(words[name], k)[1]
    return next((x[1] for x in r if x[0] == k), None)
sumsS = {}
def addsum(label, items):
    ks = [k for _, k in items]; L = lcmL(ks)
    tot = np.zeros(8, dtype=np.int64)
    for b, k in items: tot += (L // k) * np.array(b)
    tot = tuple(int(z) for z in tot)
    sumsS[label] = {"common_period": L, "total_shift": tot, "length_squared": nrm(tot), "frames_moved": moved(tot)}
b24s = SIGNED_BETAS["P24 (nodes 1-5,7,8)"].get(24); b30 = beta_at("T8", 30, False); b30s = SIGNED_BETAS["T8"].get(30)
b8s = SIGNED_BETAS["P24 (nodes 1-5,7,8)"].get(8)
if b24s and b30: addsum("24 (sign turned, k=24) + 30 (plain nine-turn)", [(b24s, 24), (b30, 30)])
if b24s and b30s: addsum("24 (sign turned) + 30 (sign turned)", [(b24s, 24), (b30s, 30)])
if b8s and b30: addsum("24-word at its own first shift k=8 (sign turned) + 30 plain", [(b8s, 8), (b30, 30)])
D["sums_with_the_24_word_sign_turned"] = {k: {a: b for a, b in v.items() if a != "frames_moved"} for k, v in sumsS.items()}
D["sums_with_the_24_word_sign_turned_frames_moved"] = {k: v["frames_moved"] for k, v in sumsS.items()}
D["shift_beta_24word_signed_k24"] = b24s; D["shift_beta_24word_signed_k8"] = b8s; D["shift_beta_T8_plain_k30"] = b30; D["shift_beta_T8_signed_k30"] = b30s
D["length_squared_per_step_for_each_signed_word_(first shift beta len2 / k)"] = {n: (SIGNED_BETAS[n] and {k: F(nrm(b), k) for k, b in list(SIGNED_BETAS[n].items())[:1]}) for n in SIGNED_BETAS}
# does the translation of (closing x signed turn) at k=24 equal the sum of its parts, T5-signed (k=8) and A78 (no shift)?
D["_beta_T5_signed_k8"] = SIGNED_BETAS["T5"].get(8)
# the shift of 30 (T8)
s30 = shift_table["T8"]["first_shift"]
D["roof_30"] = s30
# both days at once: use what exists
def total_shift(items):
    """items: list of (beta, k) per word; common period L = lcm of k; total = sum (L/k) beta"""
    L = lcmL([k for _, k in items])
    tot = tuple(sum((L // k) * np.array(b) for b, k in items))
    return L, tuple(int(z) for z in tot)
sums = {}
cands = {}
for name in shift_table:
    fs = shift_table[name]["first_shift"]
    if fs: cands[name] = (tuple(fs["beta"]), fs["k"])
D["words_with_a_pure_shift"] = {k: {"k": v[1], "beta": v[0], "length_squared": nrm(v[0])} for k, v in cands.items()}
for a, b in itertools.combinations(sorted(cands), 2):
    L, tot = total_shift([(cands[a][0], cands[a][1]), (cands[b][0], cands[b][1])])
    sums["%s + %s" % (a, b)] = {"common_period": L, "total_shift": tot, "length_squared": nrm(tot), "frames_moved": moved(tot)}
D["sums_of_shifts_of_pairs"] = {k: {kk: vv for kk, vv in v.items() if kk != "frames_moved"} for k, v in sums.items()}
if "T8" in cands:
    D["T8_shift_frames_moved"] = moved(cands["T8"][0])
    D["roof_30_shift_x_period_check_that_shifts_commute"] = "all shifts commute as translations: sum is order independent (by construction); the group of pure shifts is the translation lattice"
D["sums_frames_moved_for_pairs_with_T8"] = {k: v["frames_moved"] for k, v in sums.items() if "T8" in k}
out["D_in_the_stack"] = D

# ---------- E: every period, subsets of node mirrors ----------
E = {}
subset_orders = defaultdict(list)
for r in range(1, 9):
    for sub in itertools.combinations(range(8), r):
        M = word(sub)
        o = order(M)
        subset_orders[o].append([s + 1 for s in sub])
E["orders_of_products_of_distinct_node_mirrors_in_diagram_order_(subsets of nodes 1..8)"] = {k: len(v) for k, v in sorted(subset_orders.items())}
E["subsets_giving_24"] = subset_orders.get(24, [])
E["subsets_giving_30"] = subset_orders.get(30, [])
E["subsets_giving_18"] = subset_orders.get(18, [])
E["subsets_giving_12"] = subset_orders.get(12, [])
# with the closing node (9): subsets that include node 9 (index 8) and not all nine: finite part order, and pure shift?
sub9 = defaultdict(list)
for r in range(1, 9):
    for sub in itertools.combinations(range(8), r):
        M9 = word(list(sub) + [8])
        # pure shift period: smallest k with M9^k a nonzero pure shift
        X = M9.copy(); k_found = None; info = None
        for k in range(1, 361):
            c = pure_shift(X)
            if c is not None and any(c):
                b, ok = beta_of(c); k_found = k; info = (b, nrm(b)); break
            X = M9 @ X
        sub9[k_found].append({"nodes": [s + 1 for s in sub] + [9], "beta_len2": (info[1] if info else None), "order_in_9": order(M9, 1000)})
E["subset_plus_closing_node_(ascending, closing last): first pure-shift period k (None = no pure shift up to 360)"] = {str(k): len(v) for k, v in sorted(sub9.items(), key=lambda kv: (kv[0] is None, kv[0] or 0))}
E["storey_prefix_plus_closing_(T_n then closing): first pure shift"] = {"T%d" % n: shift_table["T%d" % n]["first_shift"] and shift_table["T%d" % n]["first_shift"]["k"] for n in range(1, 9)}
# the diagram's full affine Coxeter element (all nine mirrors): not a shift of finite part? order
E["all_nine_mirrors_order"] = order(word(list(range(9))), 1000)
# which numbers appear
nums = set(ORD) | {3, 24, 30} | set(subset_orders.keys())
E["every_period_seen_(storey turns, arms, 24, 30, subset products)"] = sorted(nums)
shift_ks = sorted({k for k in sub9 if k})
E["periods_at_which_a_node_subset_with_closing_node_is_a_pure_shift"] = shift_ks
E["subset_pure_shift_listing_for_k_in_(24,30,18,12,8)"] = {str(k): sub9.get(k, [])[:6] for k in (8, 12, 18, 24, 30)}
sub9s = defaultdict(list)
for r in range(1, 9):
    for sub in itertools.combinations(range(8), r):
        M9 = MINUS @ word(list(sub) + [8])
        X = M9.copy(); k_found = None; info = None
        for k in range(1, 361):
            c = pure_shift(X)
            if c is not None and any(c):
                b, ok = beta_of(c); k_found = k; info = (b, nrm(b)); break
            X = M9 @ X
        sub9s[k_found].append({"nodes": [s_ + 1 for s_ in sub] + [9], "len2": (info[1] if info else None)})
E["sign_turned: node subset (ascending) then closing node: first pure-shift period k and how many subsets (of 255 with the closing node, not all nine counted at r=8)"] = {str(k): len(v) for k, v in sorted(sub9s.items(), key=lambda kv: (kv[0] is None, kv[0] or 0))}
E["sign_turned_storey_prefixes_(T_n then closing, sign turned): first pure shift k and length squared"] = {"T%d" % n: ([ (k, nrm(b)) for k, b in list(SIGNED_BETAS["T%d" % n].items())[:1]] if SIGNED_BETAS["T%d" % n] else None) for n in range(1, 9)}
E["sign_turned_24word_and_pieces"] = {n: (list(SIGNED_BETAS[n].items())[:1]) for n in ("P24 (nodes 1-5,7,8)", "T5", "A78 (nodes 7,8)")}
E["sign_turned_subsets_listing_by_k"] = {str(k): [x["nodes"] for x in v][:8] for k, v in sub9s.items() if k}
E["sign_turned_extra_periods"] = sorted(k for k in sub9s if k)
out["E_third_number"] = E
json.dump(out, open('sims/run1373/results.json', 'w'), indent=1, default=str)
print("done")
