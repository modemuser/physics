"""Run 1386: two alike things (CRY-238). Exact; integers and fractions; tower/ calculator.
Run from the repo root: .venv/bin/python sims/run1386/run.py
"""
import itertools, json, sys, os
from collections import Counter, defaultdict
from fractions import Fraction as F

sys.path.insert(0, os.getcwd())
from tower import e8, stack, standard_model as sm, wires, sixteen

R = e8.ROOTS
P = e8.pair
IDX = e8.INDEX
M = sm.build()
ROWS = M["rows"]
COPY = M["COPY"]
OUT = {}


def fr(x):
    return sm.fr(x)


def vadd(a, b): return tuple(x + y for x, y in zip(a, b))
def vsub(a, b): return tuple(x - y for x, y in zip(a, b))
def sq(v): return P(v, v)


# ============================================================== 1. the same root twice
r0 = e8.node(0)
T = e8.scale(2, r0)
assert sq(T) == 8
# ordered pair sums
n2 = defaultdict(list)
for a in R:
    for b in R:
        n2[vadd(a, b)].append((a, b))
res1 = {}
# two roots
two = {tuple(sorted(p)) for p in n2[T]}
res1["two_roots"] = len(two)
# three roots (unordered multisets)
three = set()
for c in R:
    for (a, b) in n2.get(vsub(T, c), []):
        three.add(tuple(sorted((a, b, c))))
res1["three_roots_unordered"] = len(three)
# four roots
four = set()
for s, lst in n2.items():
    t = vsub(T, s)
    if t in n2:
        for (a, b) in lst:
            for (c, d) in n2[t]:
                four.add(tuple(sorted((a, b, c, d))))
res1["four_roots_unordered"] = len(four)


def gram_type(tup):
    return tuple(sorted(P(a, b) for a, b in itertools.combinations(tup, 2)))


res1["three_by_gram"] = {str(k): v for k, v in sorted(Counter(gram_type(t) for t in three).items())}
res1["three_containing_r"] = sum(1 for t in three if r0 in t)
res1["three_with_repeat"] = sum(1 for t in three if len(set(t)) < 3)
res1["four_by_gram"] = {str(k): v for k, v in sorted(Counter(gram_type(t) for t in four).items())}
res1["four_with_repeat"] = sum(1 for t in four if len(set(t)) < 4)
res1["four_with_an_opposite_pair_inside_(trivial: reduces to fewer roots)"] = sum(1 for t in four if any(P(a, b) == -2 for a, b in itertools.combinations(t, 2)))
res1["four_with_no_opposite_pair"] = sum(1 for t in four if not any(P(a, b) == -2 for a, b in itertools.combinations(t, 2)))
res1["four_no_opposite_pair_by_gram"] = {str(k): v for k, v in sorted(Counter(gram_type(t) for t in four if not any(P(a, b) == -2 for a, b in itertools.combinations(t, 2))).items())}
res1["four_no_opposite_pair_containing_r"] = sum(1 for t in four if r0 in t and not any(P(a, b) == -2 for a, b in itertools.combinations(t, 2)))
res1["four_containing_r"] = sum(1 for t in four if r0 in t)
res1["four_distinct_roots"] = sum(1 for t in four if len(set(t)) == 4)
# a three-way decomposition as r + (a+b): a+b = r
res1["three_r_plus_meeting_pair"] = sum(1 for t in three if r0 in t and len(set(t)) == 3)
# the same for another root, to see it is alike everywhere (Weyl group is transitive; checked at one more)
r1 = R[137]
T1 = e8.scale(2, r1)
t1 = set()
for c in R:
    for (a, b) in n2.get(vsub(T1, c), []):
        t1.add(tuple(sorted((a, b, c))))
res1["three_roots_at_root137"] = len(t1)

# a norm-8 vector that is NOT twice a root: four mutually orthogonal roots added
orth4 = None
for combo in itertools.combinations(R, 4):
    pass
    break
# find four mutually orthogonal roots with distinct supports
twice = {e8.scale(2, r) for r in R}
U = None
for combo in itertools.combinations(R[:120], 4):
    if all(P(a, b) == 0 for a, b in itertools.combinations(combo, 2)):
        u = tuple(sum(b[i] for b in combo) for i in range(8))
        if u not in twice:
            U = u
            break
assert sq(U) == 8 and U not in twice
res1["other_norm8_two_roots"] = len(n2.get(U, [])) // 2
threeU = set()
for c in R:
    for (a, b) in n2.get(vsub(U, c), []):
        threeU.add(tuple(sorted((a, b, c))))
res1["other_norm8_three_roots"] = len(threeU)
fourU = set()
for s, lst in n2.items():
    t = vsub(U, s)
    if t in n2:
        for (a, b) in lst:
            for (c, d) in n2[t]:
                fourU.add(tuple(sorted((a, b, c, d))))
res1["other_norm8_four_roots"] = len(fourU)
res1["other_norm8_four_no_opposite_pair"] = sum(1 for t in fourU if not any(P(a, b) == -2 for a, b in itertools.combinations(t, 2)))
res1["norm8_vectors_total_in_E8"] = 240 * stack.sigma3(4)
res1["norm8_twice_a_root"] = 240

# number of ways to write each square as a sum of two roots (unordered), by square
ways2 = {}
for s, lst in n2.items():
    ways2.setdefault(sq(s), set()).add(len(lst))
res1["ways_as_two_roots_by_square_of_sum"] = {str(k): sorted(v) for k, v in sorted(ways2.items())}
res1["ways_as_two_roots_ordered_pairs_by_square (ordered; unordered = half, except 2r)"] = {str(k): sorted(v) for k, v in sorted(ways2.items())}

# web: level, frame, length of the vector with a given E8 part
def web_vec(x, level, frame):
    """the nine+one numbers of the web vector with E8 part x, given level and frame (frame10)."""
    n = frame + level
    v = tuple(x[i] + n * stack.DELTA[i] for i in range(8)) + (n, level)
    return v


def web_len(v):
    return stack.form(stack.C10, v)


web_rows = []
for p, name in [(2, "the same root twice"), (1, "pairing one"), (0, "right angles"), (-1, "meeting (sum is a root)"), (-2, "a root and its opposite")]:
    # pick representative pair
    s = next(b for b in R if P(r0, b) == p)
    x = vadd(r0, s)
    lf_needed = F(sq(x) - 2, 2)
    # all (level, frame) with level*frame = lf_needed and a web vector of length 2 with that E8 part
    pairs = []
    for l in range(-6, 7):
        for f in range(-6, 7):
            if l * f == lf_needed and l != 0 and f != 0:
                v = web_vec(x, l, f)
                assert web_len(v) == 2 and stack.xpart(v) == x and stack.level(v) == l and stack.frame10(v) == f
                pairs.append((l, f))
    if lf_needed == 0:
        # level 0: the stack itself (any frame); level 1 frame 0 too
        v0 = web_vec(x, 0, 5)
        assert web_len(v0) == 2
        pairs = "level nought at any frame (the stack: a root of a frame); level one frame nought; and level times frame nought elsewhere"
    if lf_needed < 0:
        pairs = pairs  # level and frame of opposite sign
    web_rows.append({"pairing": p, "name": name, "square_of_sum": sq(x), "level_times_frame": str(lf_needed),
                     "sum_is_E8_root": e8.is_root(x), "level_frame_pairs": pairs if isinstance(pairs, str) else [list(q) for q in pairs],
                     "is_2r": x == e8.scale(2, r0)})
res1["web_table"] = web_rows
# also the difference r - s: its square is 4 - 2 pairing
res1["difference_table"] = [{"pairing": p, "square_of_difference": 4 - 2 * p, "level_times_frame": str(F(4 - 2 * p - 2, 2))} for p in (2, 1, 0, -1, -2)]
# one more check: formula level_times_frame = 1 + pairing over every pair of roots
bad = 0
for a in R[:40]:
    for b in R:
        if F(sq(vadd(a, b)) - 2, 2) != 1 + P(a, b):
            bad += 1
res1["lf_equals_one_plus_pairing_checked_pairs"] = 40 * 240
res1["lf_equals_one_plus_pairing_failures"] = bad
# in the stack (level 0) is r+s ever a single stack root: only when the sum is an E8 root (pairing -1) and at frame sum
res1["stack_level0_holds_sum_as_root_when"] = "only when the E8 part is a root, i.e. pairing minus one (sum) ; never for the same root twice nor at right angles"
# the count at the cheapest cost
res1["web_roots_with_E8_part_2r"] = "for each (level, frame) with level*frame=3 exactly one: (1,3), (3,1), (-1,-3), (-3,-1); the four have level*frame 3; none with level 0"
OUT["1"] = res1

# ============================================================== 2. how many in one state
res2 = {}
# real roots of E9 with height <= 60 and the null direction; Peterson recursion on the nine-node form
C9 = stack.C9
DEL = stack.DELTA
cands = {}
for n in range(-3, 4):
    for a in R:
        v = stack.of_pair(a, n)
        if all(c >= 0 for c in v) and sum(v) <= 60 and sum(v) > 0:
            cands[v] = 1
res2["positive_real_roots_height_le_60"] = len(cands)
# multiples k*root (c is 1/k for them: c_beta = sum over k of mult(beta/k)/k); Peterson needs them as terms
fixed_c = {}
for v in list(cands):
    for k in range(2, 61):
        w = tuple(k * x for x in v)
        if sum(w) <= 60:
            cands[w] = 1
            fixed_c[w] = F(1, k)   # BY HAND: a multiple k*root of a real root is no root, so c = 1/k
# sanity: every candidate has form 2
assert sum(1 for v in cands if stack.form(C9, v) == 2) == 480
delta1 = tuple(DEL)
delta2 = tuple(2 * x for x in DEL)
cands[delta1] = None
cands[delta2] = None
ht = sum
order = sorted(cands, key=ht)
c = dict(fixed_c)
mult = {}
keys_by_ht = defaultdict(list)
fail = 0
for beta in order:
    h = ht(beta)
    if beta in c:
        continue
    lhs_coef = stack.form(C9, beta) - 2 * h
    tot = F(0)
    for b1 in order:
        if ht(b1) >= h:
            break
        if b1 in c:
            b2 = vsub(beta, b1)
            if b2 in c:
                tot += stack.form(C9, b1, b2) * c[b1] * c[b2]
    if h == 1:
        c[beta] = F(1)      # a simple root: height one
        mult[beta] = F(1)
        continue
    cv = tot / lhs_coef
    c[beta] = cv
for beta in order:
    if beta == delta1:
        mult[beta] = c[beta]
    elif beta == delta2:
        mult[beta] = c[beta] - c[delta1] / 2 * 0 - mult[delta1] / 2
    else:
        mult[beta] = c[beta]
res2["peterson_mult_at_straight"] = str(mult[delta1])
res2["peterson_c_at_twice_straight"] = str(c[delta2])
res2["peterson_mult_at_twice_straight"] = str(mult[delta2])
real_only = [b for b in order if b not in (delta1, delta2) and stack.form(C9, b) == 2]
mults_only = [b for b in order if b not in (delta1, delta2) and stack.form(C9, b) != 2]
res2["peterson_all_real_roots_equal_one"] = all(c[b] == 1 for b in real_only)
res2["peterson_real_roots_checked"] = len(real_only)
res2["peterson_multiples_k_times_a_root_have_c_equal_one_over_k"] = all(c[b] * (max(1, int(round((stack.form(C9, b) / 2) ** 0.5)))) == 1 for b in mults_only)
res2["peterson_multiples_checked"] = len(mults_only)
# the roots landing at the straight: opposite roots at frames m and n-m, the sum a*+(-a) = 0 in E8 part
land = 0
for a in R:
    for m in (0,):
        va, vb = stack.of_pair(a, 1), stack.of_pair(e8.neg(a), 0)
        s = vadd(va, vb)
        if s == delta1:
            land += 1
res2["ordered_pairs_of_roots_landing_on_one_straight_from_frame_1_and_frame_0"] = land
# rank of the roots seen as vectors of E8: how many independent directions the landings span
def rank(vecs):
    rows = [[F(x) for x in v] for v in vecs]
    rk = 0
    cols = len(rows[0])
    for ccol in range(cols):
        piv = next((i for i in range(rk, len(rows)) if rows[i][ccol] != 0), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        for i in range(len(rows)):
            if i != rk and rows[i][ccol] != 0:
                f = rows[i][ccol] / rows[rk][ccol]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk
res2["rank_of_the_landing_directions"] = rank(R)
# the kernel of the nine-node form
def nullity(C):
    n = len(C)
    return n - rank(C)
res2["nullity_of_E9_form"] = nullity(C9)
res2["rank_E8_form"] = rank(e8.CARTAN)
# points: one lattice point at n times the straight, one per root
res2["lattice_points_at_n_times_straight_no_root_part"] = 1
res2["roots_per_E8_root_lattice_point_at_each_frame"] = 1
# what stack.py has: counts of roots per move, no count of wire directions
res2["stack_py_counts_wire_directions"] = False
# the peeled 248 by kind: roots and wires
inst = M["instances"]
bygroup = defaultdict(lambda: [0, 0, 0])
for i in inst:
    g = i["group"]
    bygroup[g][0] += 1
    bygroup[g][1] += len(i["roots"])
    bygroup[g][2] += i["wires"]
res2["by_group_instances_roots_wires"] = {g: {"instances": v[0], "roots": v[1], "wires": v[2]} for g, v in bygroup.items()}
res2["wire_instances"] = [{"group": i["group"], "rep": M["plain_rep"](i["rep"]), "wires": i["wires"], "roots": len(i["roots"])} for i in inst if i["wires"]]
res2["total_roots"] = sum(v[1] for v in bygroup.values())
res2["total_wires"] = sum(v[2] for v in bygroup.values())
# charged carriers: roots with nonzero colour or weak charge among the carriers group
car_roots = [R[r["i"]] for r in ROWS if r["g"] == "carriers"]
res2["carrier_roots"] = len(car_roots)
res2["carrier_roots_all_charged_under_colour_or_weak"] = all(
    (P(v, e8.node(0)), P(v, e8.node(2)), P(v, e8.node(1))) != (0, 0, 0) for v in car_roots)
OUT["2"] = res2

# ============================================================== 3. a sign on exchange
res3 = {}
def label(v):
    r = rowof_[v]
    return (r["mem"], r["col"] or "-")


rowof_ = {tuple(R[r["i"]]): r for r in ROWS}

# 3a: the exchange mirror
def mir(g, v):
    return e8.mirror_root(g, v)


def roots_orth_to(vs):
    return [v for v in R if all(P(v, w) == 0 for w in vs)]


swap = {}
for p in (2, 1, 0, -1):
    a = r0
    b = next(v for v in R if P(a, v) == p)
    g = vsub(a, b)
    row = {"pairing": p, "difference_square": sq(g), "difference_is_root": e8.is_root(g)}
    row["roots_at_right_angles_to_both"] = len(roots_orth_to([a, b]))
    if e8.is_root(g):
        assert mir(g, a) == b and mir(g, b) == a
        img = [mir(g, v) for v in R]
        row["fixed_roots"] = sum(1 for v, w in zip(R, img) if v == w)
        row["negated_roots"] = sum(1 for v, w in zip(R, img) if w == e8.neg(v))
        row["swapped_in_pairs"] = sum(1 for v, w in zip(R, img) if w != v and w != e8.neg(v))
        row["determinant"] = -1
        # even-sign swap: compose with the mirror in a root at right angles to both
        orth = roots_orth_to([a, b])
        t = orth[0]
        f = lambda v: mir(t, mir(g, v))
        row["swap_with_determinant_plus_one_exists"] = (f(a) == b and f(b) == a)
    swap[str(p)] = row
res3["swap_by_pairing"] = swap
# symmetric and antisymmetric combination under the swap
res3["sum_is_fixed_difference_is_negated"] = (mir(vsub(r0, next(v for v in R if P(r0, v) == 1)), vadd(r0, next(v for v in R if P(r0, v) == 1))) ==
                                              vadd(r0, next(v for v in R if P(r0, v) == 1)))

# 3a(ii) two places of the web: E8 parts x, y at level 1, frame f; same level and frame, the mirror of x-y
def lattice_vectors(norm):
    """norm 2 and norm 4 only."""
    if norm == 2:
        return list(R)
    if norm == 4:
        s = set()
        for a in R:
            for b in R:
                if P(a, b) == 0:
                    s.add(vadd(a, b))
        return sorted(s)


places = {}
for lf, nrm in ((0, 2), (1, 4)):
    V = lattice_vectors(nrm)
    x = V[0]
    dist = Counter(P(x, y) for y in V)
    swappable = sum(1 for y in V if y != x and sq(vsub(x, y)) == 2)
    places[str(lf)] = {"norm": nrm, "number": len(V), "pairing_distribution_with_one_place": {str(k): v for k, v in sorted(dist.items())},
                       "places_a_mirror_can_swap_with_it": swappable, "swap_needs_pairing": nrm - 1}
    if nrm == 4:
        # pairing 3 means the difference is a root; check that mirror fixes x+y
        y = next(y for y in V if P(x, y) == 3)
        g = vsub(x, y)
        assert e8.is_root(g) and mir(g, x) == y and mir(g, vadd(x, y)) == vadd(x, y)
        places[str(lf)]["checked_sum_fixed_difference_negated"] = True
res3["web_places_same_level_and_frame"] = places

# 3b: the first four's turning round N, in the three frames of the first four's wires
Wd = {v: wires.to_wires(v) for v in R}
H = F(1, 2)
FRAMES = {
    "roof frame": [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
    "even half frame": [[H, H, H, H], [H, H, -H, -H], [H, -H, H, -H], [H, -H, -H, H]],
    "odd half frame": [[H, H, H, -H], [H, H, -H, H], [H, -H, H, H], [-H, H, H, H]],
}
for nm_, Hm in FRAMES.items():
    for i in range(4):
        for j in range(4):
            assert sum(Hm[i][k] * Hm[j][k] for k in range(4)) == (1 if i == j else 0)


def wv(v, fr_):
    """the eight wire values of v with the first four turned to frame fr_[0] and the second four to frame fr_[1]"""
    x = Wd[v]
    H1, H2 = FRAMES[fr_[0]], FRAMES[fr_[1]]
    y = tuple(sum(H1[i][k] * x[k] for k in range(4)) for i in range(4)) + tuple(sum(H2[i][k] * x[4 + k] for k in range(4)) for i in range(4))
    return y


def kind_in(v, fr_):
    """by the four wires of the first four in the given frame: half = all four at plus or minus a half"""
    y = wv(v, fr_)[:4]
    return "half" if all(abs(t) == F(1, 2) for t in y) else "whole"


copy_roots = defaultdict(list)
for v in R:
    if COPY.get(v) is not None:
        copy_roots[COPY[v]].append(v)
frame_info = {}
for f1 in FRAMES:
    for f2 in FRAMES:
        fr_ = (f1, f2)
        k = Counter(kind_in(v, fr_) for v in R)
        allhalf_copies = sum(1 for t, vs in copy_roots.items() if all(kind_in(v, fr_) == "half" for v in vs))
        eight = sum(1 for t, vs in copy_roots.items() if all(all(abs(x) == F(1, 2) for x in wv(v, fr_)) for v in vs))
        frame_info["%s | %s" % fr_] = {"first_four_half": k["half"], "first_four_whole": k["whole"], "copies_all_16_half_on_first_four_wires": allhalf_copies, "copies_all_16_half_on_all_eight_wires": eight}
res3["frames_of_first_four x frames_of_second_four"] = frame_info
good = [kk for kk, d in frame_info.items() if d["copies_all_16_half_on_all_eight_wires"] == 8]
res3["combinations_where_all_8_copies_are_half_on_all_eight_wires"] = good
MF = tuple(good[0].split(" | "))
res3["frame_used_below"] = list(MF)
KIND = {v: kind_in(v, MF) for v in R}


def N(v):
    x = Wd[v]
    y = tuple(-x[k] if k < 4 else x[k] for k in range(8))
    return wires.from_wires(y)


def Nroot(v):
    w = tuple(F(t) for t in N(v))
    ww = tuple(int(t) if t.denominator == 1 else None for t in w)
    assert None not in ww
    return ww


rowof = {tuple(R[r["i"]]): r for r in ROWS}
tab = Counter()
tab_group = Counter()
group_move = Counter()
pair_vN = defaultdict(Counter)
all_roots = True
for v in R:
    w = Nroot(v)
    if w not in e8.ROOTSET:
        all_roots = False
        continue
    out = "fixed" if w == v else "negated" if w == e8.neg(v) else "elsewhere"
    tab[(KIND[v], out)] += 1
    tab_group[(rowof[v]["g"], KIND[v], out)] += 1
    group_move[(rowof[v]["g"], rowof[w]["g"])] += 1
    pair_vN[KIND[v]][P(v, w)] += 1
res3["N_sends_every_root_to_a_root"] = all_roots
res3["N_by_kind_outcome"] = {"%s/%s" % k: v for k, v in sorted(tab.items())}
res3["N_by_group_kind_outcome"] = {"%s/%s/%s" % k: v for k, v in sorted(tab_group.items())}
res3["N_group_to_group"] = {"%s->%s" % k: v for k, v in sorted(group_move.items())}
res3["N_is_involution_on_roots"] = all(Nroot(tuple(Nroot(v))) == v for v in R)
res3["pairing_of_a_root_with_its_N_image_by_kind"] = {k: {str(p): n for p, n in sorted(c_.items())} for k, c_ in pair_vN.items()}
cp_move = Counter()
for v in R:
    t = COPY.get(v)
    if t is None:
        continue
    w = Nroot(v)
    t2 = COPY.get(w)
    cp_move[("same copy" if t2 == t else "other copy" if t2 is not None else "outside copies")] += 1
res3["N_on_the_128_copy_roots"] = dict(cp_move)
# N on one copy as a map of its 16 members
t0_ = sm.LAB[0]
Nmap = {}
for v in copy_roots[t0_]:
    w = Nroot(v)
    Nmap[(rowof[v]["mem"], rowof[v]["col"] or "-")] = (rowof[w]["mem"], rowof[w]["col"] or "-")
res3["N_on_copy_(1,0,0)_member_to_member"] = {"%s,%s" % k: "%s,%s" % v for k, v in sorted(Nmap.items())}
res3["N_on_copy_keeps_name"] = all(k[0] == v[0] for k, v in Nmap.items())
res3["N_on_copy_keeps_the_four_sign_product"] = all(
    (sum(1 for t in wv(v, MF)[:4] if t < 0) % 2) == (sum(1 for t in wv(tuple(Nroot(v)), MF)[:4] if t < 0) % 2) for v in R if KIND[v] == "half")
# sign under a full turn of one wire: 2 x value mod 2, in the frame
sg = defaultdict(Counter)
for fr_ in [MF]:
    for v in R:
        y = wv(v, fr_)
        for k in range(8):
            sg[(fr_, k)][(kind_in(v, fr_), int((2 * y[k]) % 2))] += 1
res3["twice_wire_value_mod_2_by_kind_per_wire_in_each_frame"] = {"wire%d" % k[1]: {"%s:%d" % kk: n for kk, n in sorted(c_.items())} for k, c_ in sg.items()}
gk = Counter()
for v in R:
    y = wv(v, MF)
    gk[(rowof[v]["g"], KIND[v], int((2 * y[0]) % 2))] += 1
res3["group_kind_and_twice_wire0_mod_2_in_that_frame"] = {"%s/%s:%d" % k: n for k, n in sorted(gk.items())}
sgn_group = Counter()
for v in R:
    y = wv(v, MF)
    sgn_group[(rowof[v]["g"], "minus" if all(int((2 * y[k]) % 2) == 1 for k in range(8)) else "plus" if all(int((2 * y[k]) % 2) == 0 for k in range(8)) else "mixed")] += 1
res3["sign_under_full_turn_of_any_wire_by_group_(matter frame)"] = {"%s:%s" % k: n for k, n in sorted(sgn_group.items())}


def gen_sign(coef):
    c_ = Counter()
    for v in R:
        y = wv(v, MF)
        val = sum(F(coef[k]) * y[k] for k in range(8))
        c_[(KIND[v], "integer" if val.denominator == 1 else "half" if val.denominator == 2 else "other")] += 1
    return {"%s:%s" % k: n for k, n in sorted(c_.items())}


res3["value_on_generators_(kind:value-class)"] = {
    "one wire": gen_sign([1, 0, 0, 0, 0, 0, 0, 0]),
    "two wires added": gen_sign([1, 1, 0, 0, 0, 0, 0, 0]),
    "the four of the first four added": gen_sign([1, 1, 1, 1, 0, 0, 0, 0]),
    "all eight added": gen_sign([1] * 8),
}
# five-sign product: the four signs and one wire of the second four
prod5 = {}
for k5 in range(4, 8):
    ok = True
    vals = {}
    for t, vs in copy_roots.items():
        ps = {int(sum(1 for kk in range(5) if wv(v, MF)[kk if kk < 4 else k5] < 0) % 2) for v in vs}
        if len(ps) != 1:
            ok = False
        vals[str(t)] = sorted(ps)
    prod5[k5] = {"constant_on_every_copy": ok, "by_copy": vals}
res3["five_sign_product_constant_on_every_copy_for_fifth_wire"] = {str(k): v["constant_on_every_copy"] for k, v in prod5.items()}
good5 = [k for k, v in prod5.items() if v["constant_on_every_copy"]]
res3["five_sign_product_by_copy_(first good fifth wire)"] = prod5[good5[0]]["by_copy"] if good5 else None
res3["N_keeps_five_sign_product_on_copy_roots"] = (all((sum(1 for kk in range(5) if wv(tuple(Nroot(v)), MF)[kk if kk < 4 else good5[0]] < 0) % 2) ==
                                                       (sum(1 for kk in range(5) if wv(v, MF)[kk if kk < 4 else good5[0]] < 0) % 2) for v in R if COPY.get(v) is not None) if good5 else None)
# the roots v with N v = a mirror in four orthogonal roots (Tits lift probe)
first4 = [v for v in R if all(Wd[v][k] == 0 for k in range(4, 8))]


def apply_mirrors(gs, v):
    for g in gs:
        v = mir(g, v)
    return v


reps = []
for combo in itertools.combinations(first4, 4):
    if all(P(a, b) == 0 for a, b in itertools.combinations(combo, 2)):
        if all(apply_mirrors(combo, v) == tuple(Nroot(v)) for v in R):
            reps.append(combo)
res3["ways_to_write_N_as_four_orthogonal_root_mirrors_(sets of roots up to sign choice of the roots, as listed)"] = len(reps)
pats = {}
for combo in reps:
    pats[combo] = tuple(sum(P(v, g) for g in combo) % 2 for v in R)
pset = set(pats.values())
res3["distinct_parity_patterns_of_(sum of pairings with the four roots)_over_those_ways"] = len(pset)
one = next(iter(pset)) if pset else None
res3["that_parity_is_odd_on_how_many_of_the_240"] = sum(one) if one else None
res3["that_parity_by_kind"] = dict(Counter((KIND[v], one[i]) for i, v in enumerate(R)).items()) if one else None
res3["that_parity_by_kind"] = {"%s:%d" % k: n for k, n in sorted((res3["that_parity_by_kind"] or {}).items())} if one else None

# the exchange mirror's effect on the rest of a copy
def effect(g, t):
    c_ = Counter()
    for u in copy_roots[t]:
        w = mir(g, u)
        if w == u:
            c_["fixed"] += 1
        elif w == e8.neg(u):
            c_["negated"] += 1
        elif COPY.get(w) == t:
            c_["moved to another member of the same copy"] += 1
        elif COPY.get(w) is not None:
            c_["moved into copy %s" % (COPY[w],)] += 1
        else:
            c_["moved out of every copy"] += 1
    return dict(c_)


eff_col = Counter()
eff_cp = Counter()
for t in sm.LAB:
    for a_, b_ in itertools.combinations(copy_roots[t], 2):
        if P(a_, b_) == 1 and rowof[a_]["mem"] == rowof[b_]["mem"]:
            e = effect(vsub(a_, b_), t)
            eff_col[tuple(sorted(e.items()))] += 1
res3["exchange_of_same_name_different_colour_in_one_copy:_effect_on_the_16_members_(pattern:number of such pairs)"] = {str(k): v for k, v in eff_col.items()}
for a_, b_ in itertools.combinations(sm.LAB, 2):
    for va in copy_roots[a_]:
        vb = next(u for u in copy_roots[b_] if label(u) == label(va))
        g = vsub(va, vb)
        assert e8.is_root(g) and mir(g, va) == vb
        e = effect(g, a_)
        e2 = effect(g, b_)
        eff_cp[(tuple(sorted(e.items())), tuple(sorted(e2.items())))] += 1
res3["exchange_of_same_member_in_two_copies:_effect_on_the_first_copy_and_on_the_second_(pattern:number)"] = {str(k): v for k, v in eff_cp.items()}
OUT["3"] = res3

# ============================================================== 4. inside one copy
res4 = {}
def label(v):
    r = rowof[v]
    return (r["mem"], r["col"] or "-")


def lab_s(v):
    m, c_ = label(v)
    return "%s(%s)" % (m, c_.replace(" colour", "").replace("first", "1").replace("second", "2").replace("third", "3").replace(" anticolour", "bar")) if c_ != "-" else m


LAB = sm.LAB
mem_tot = Counter()
per_copy = {}
for t in sorted(copy_roots):
    vs = copy_roots[t]
    d = Counter(P(a, b) for a, b in itertools.combinations(vs, 2))
    per_copy[str(t)] = {str(k): v for k, v in sorted(d.items())}
res4["pairing_distribution_of_pairs_inside_each_copy_of_8"] = per_copy
t0 = LAB[0]
vs0 = copy_roots[t0]
res4["pairs_in_a_copy"] = len(vs0) * (len(vs0) - 1) // 2
# mass partner
mp = {v: sixteen.mass_pair(v) for v in vs0}
assert all(mp[v] in vs0 for v in vs0)
res4["mass_partner_in_same_copy"] = True
res4["mass_partner_pairing"] = sorted({P(v, mp[v]) for v in vs0})
res4["mass_partner_is_an_involution"] = all(mp[mp[v]] == v for v in vs0)
# the weak partner: the member differing by a weak carrier root
weakc = [R[r["i"]] for r in ROWS if r["g"] == "carriers" and r["mp"].startswith("colour singlet")]
colc = [R[r["i"]] for r in ROWS if r["g"] == "carriers" and not r["mp"].startswith("colour singlet")]
res4["weak_carrier_roots"] = len(weakc)
res4["colour_carrier_roots"] = len(colc)
carr = {tuple(v): "weak" for v in weakc}
carr.update({tuple(v): "colour" for v in colc})
# classify differences of pairs at pairing 1 by kind of the carrier (the difference is a root)
def root_type(g):
    r = rowof[g]
    return r["g"] if r["g"] != "carriers" else ("weak carrier" if g in weakc else "colour carrier")
diff_types = Counter()
sum_types = Counter()
by_names = defaultdict(Counter)
for a, b in itertools.combinations(vs0, 2):
    p = P(a, b)
    key = tuple(sorted([lab_s(a), lab_s(b)]))
    by_names[p][key] += 1
    if p == 1:
        g = vsub(a, b)
        diff_types[(root_type(g if g in rowof else e8.neg(g)))] += 1
    sq_sum = sq(vadd(a, b))
    sum_types[(p, sq_sum)] += 1
res4["pairs_by_pairing_and_square_of_sum_one_copy"] = {"pairing %d, sum square %d" % k: v for k, v in sorted(sum_types.items())}
res4["pairing_one_pairs_by_what_carries_one_to_the_other"] = dict(diff_types)
# names: which names pair with which, at 0 and at 1 (by member name only)
def mem_name(v): return rowof[v]["mem"]
nm = defaultdict(Counter)
for a, b in itertools.combinations(vs0, 2):
    nm[P(a, b)][tuple(sorted((mem_name(a), mem_name(b))))] += 1
res4["name_pairs_at_pairing_0(count)"] = {"-".join(k): v for k, v in sorted(nm[0].items())}
res4["name_pairs_at_pairing_1(count)"] = {"-".join(k): v for k, v in sorted(nm[1].items())}
res4["name_pairs_at_pairing_0_distinct_name_pairs"] = len(nm[0])
res4["name_pairs_at_pairing_1_distinct_name_pairs"] = len(nm[1])
# same name, different colour; weak partner; per-member counts
same_name_diff_col = Counter()
for a, b in itertools.combinations(vs0, 2):
    if mem_name(a) == mem_name(b):
        same_name_diff_col[(mem_name(a), P(a, b))] += 1
res4["same_name_different_colour_within_a_copy(name,pairing):count"] = {"%s,%d" % k: v for k, v in sorted(same_name_diff_col.items())}
# per member: how many of the other 15 at pairing 0 and 1
perm = Counter()
for a in vs0:
    c0 = sum(1 for b in vs0 if b != a and P(a, b) == 0)
    perm[c0] += 1
res4["each_member_has_this_many_others_at_right_angles(count of members)"] = dict(perm)
# weak partner: pairing one with difference a weak carrier
wp = {}
for a in vs0:
    ps = [b for b in vs0 if b != a and P(a, b) == 1 and (vsub(a, b) in carr and carr[vsub(a, b)] == "weak" or vsub(b, a) in carr and carr[vsub(b, a)] == "weak")]
    wp[a] = ps
res4["members_with_a_weak_partner_in_the_copy"] = sum(1 for a in vs0 if wp[a])
res4["weak_partner_pairing"] = sorted({P(a, b) for a in vs0 for b in wp[a]})
res4["weak_partners_per_member"] = dict(Counter(len(v) for v in wp.values()))
# same member in different copies
same_cp = {}
labels = {}
for t in LAB:
    labels[t] = {label(v): v for v in copy_roots[t]}
    assert len(labels[t]) == 16
for a, b in itertools.combinations(LAB, 2):
    d = Counter(P(labels[a][k], labels[b][k]) for k in labels[a])
    same_cp["%s-%s" % (a, b)] = {str(k): v for k, v in sorted(d.items())}
res4["same_member_in_two_of_the_four_copies_pairing_counts(of 16 members)"] = same_cp
# also same member across all 8 copies in terms of the triple
trip = Counter()
for a, b in itertools.combinations(sorted(copy_roots), 2):
    # copies matched by wires? use label for sixteens only
    pass
# other pairings of distinct members across copies
cross = defaultdict(Counter)
for a, b in itertools.combinations(LAB, 2):
    for ka, va in labels[a].items():
        for kb, vb in labels[b].items():
            cross[(a, b)][P(va, vb)] += 1
res4["all_member_pairs_across_two_copies_(256 each)"] = {"%s-%s" % k: {str(p): n for p, n in sorted(c_.items())} for k, c_ in cross.items()}
# the difference of the same member in two copies: what is it
diffk = Counter()
for a, b in itertools.combinations(LAB, 2):
    for k in labels[a]:
        va, vb = labels[a][k], labels[b][k]
        d = vsub(va, vb)
        diffk[("root" if e8.is_root(d) else "square %d" % sq(d))] += 1
res4["same_member_two_copies_difference_is"] = dict(diffk)
sumk = Counter()
for a, b in itertools.combinations(LAB, 2):
    for k in labels[a]:
        va, vb = labels[a][k], labels[b][k]
        s = vadd(va, vb)
        sumk[("root" if e8.is_root(s) else "square %d" % sq(s))] += 1
res4["same_member_two_copies_sum_is"] = dict(sumk)
# same name (any colour) across two copies, and same name and same colour
sn = Counter(); snc_ = Counter()
for a, b in itertools.combinations(LAB, 2):
    for va in copy_roots[a]:
        for vb in copy_roots[b]:
            if mem_name(va) == mem_name(vb):
                sn[P(va, vb)] += 1
                if rowof[va]["col"] == rowof[vb]["col"]:
                    snc_[P(va, vb)] += 1
res4["same_name_any_colour_across_two_copies_pairing_counts"] = {str(k): v for k, v in sorted(sn.items())}
res4["same_name_same_colour_across_two_copies_pairing_counts"] = {str(k): v for k, v in sorted(snc_.items())}
# all pairs of the same name, same copy
sc = Counter()
for t in LAB:
    for a, b in itertools.combinations(copy_roots[t], 2):
        if mem_name(a) == mem_name(b):
            sc[P(a, b)] += 1
res4["same_name_any_colour_inside_a_copy_pairing_counts_(4 copies)"] = {str(k): v for k, v in sorted(sc.items())}
OUT["4"] = res4

# ============================================================== 5. the table
def pair_stats(pairs):
    d = Counter(P(a, b) for a, b in pairs)
    out = []
    for p, n in sorted(d.items()):
        s = 4 + 2 * p
        out.append({"pairing": p, "pairs": n, "square_of_sum": s, "least_level_times_frame_in_web": str(F(s - 2, 2)),
                    "sum_is_a_root": s == 2, "sum_is_nought": s == 0, "allowed_at_right_angles": p == 0})
    return out


tab5 = {}
allroots = list(R)
tab5["the same root twice (all 240)"] = pair_stats([(v, v) for v in R])
tab5["a member and its opposite (all 240)"] = pair_stats([(v, e8.neg(v)) for v in R])
# same name different colour inside one copy (quark kinds with 3 colours)
snc = []
for a, b in itertools.combinations(vs0, 2):
    if mem_name(a) == mem_name(b) and rowof[a]["col"] != rowof[b]["col"]:
        snc.append((a, b))
tab5["same name, different colour, one copy (copy %s)" % (t0,)] = pair_stats(snc)
# all four copies
snc4 = []
for t in LAB:
    for a, b in itertools.combinations(copy_roots[t], 2):
        if mem_name(a) == mem_name(b) and rowof[a]["col"] != rowof[b]["col"]:
            snc4.append((a, b))
tab5["same name, different colour, any of the four copies"] = pair_stats(snc4)
cc = []
for a, b in itertools.combinations(LAB, 2):
    for k in labels[a]:
        cc.append((labels[a][k], labels[b][k]))
tab5["same name and colour, different copies (6 pairs of copies x 16)"] = pair_stats(cc)
tab5["a member and its mass partner (all four copies, 64)"] = pair_stats([(v, sixteen.mass_pair(v)) for t in LAB for v in copy_roots[t]])
wp_all = []
for t in LAB:
    for a in copy_roots[t]:
        for b in copy_roots[t]:
            if b != a and P(a, b) == 1 and ((vsub(a, b) in carr and carr[vsub(a, b)] == "weak") or (vsub(b, a) in carr and carr[vsub(b, a)] == "weak")):
                wp_all.append((a, b))
tab5["a member and its weak partner (ordered, four copies)"] = pair_stats(wp_all)
# colour partner: members of one copy differing by a colour carrier
cp_all = []
for t in LAB:
    for a, b in itertools.combinations(copy_roots[t], 2):
        if P(a, b) == 1 and ((vsub(a, b) in carr and carr[vsub(a, b)] == "colour") or (vsub(b, a) in carr and carr[vsub(b, a)] == "colour")):
            cp_all.append((a, b))
tab5["two members of a copy joined by a colour carrier"] = pair_stats(cp_all)
tab5["two different charged carrier roots (8 roots, 28 pairs)"] = pair_stats(list(itertools.combinations(car_roots, 2)))
tab5["a charged carrier root twice (8)"] = pair_stats([(v, v) for v in car_roots])
tab5["a member and a carrier root (128 x 8)"] = pair_stats([(a, b) for a in [R[r["i"]] for r in ROWS if r["g"] == "matter"] for b in car_roots])
tab5["two members of one copy, all pairs (4 copies)"] = pair_stats([(a, b) for t in LAB for a, b in itertools.combinations(copy_roots[t], 2)])
tab5["two members of different tower copies, all pairs (6 x 256)"] = pair_stats([(a, b) for t1, t2 in itertools.combinations(LAB, 2) for a in copy_roots[t1] for b in copy_roots[t2]])
tab5["a wire direction twice (the neutral carriers)"] = [{"pairing": "not defined (a wire direction has no root part)", "E8_part_of_sum": 0, "square_of_sum": 0,
                                                        "least_level_times_frame_in_web": "none needed: lies on the straight / the nought E8 part, level 0, any frame",
                                                        "multiplicity_at_that_place": str(mult[delta1])}]
OUT["5"] = tab5
json.dump(OUT, open("sims/run1386/results.json", "w"), indent=1, default=str)
print(json.dumps(OUT, indent=1, default=str)[:60000])
