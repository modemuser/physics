# Run 1410: where three families could sit in E8, counted on the 240 roots.
# Exact integers and Fractions only. No random numbers.
import json, itertools
from fractions import Fraction as Fr
from collections import Counter
import numpy as np

N = 8
LINKS = [(0, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (1, 3)]   # Bourbaki, node i+1 = index i
C = [[2 if i == j else 0 for j in range(N)] for i in range(N)]
for a, b in LINKS:
    C[a][b] = C[b][a] = -1
Cn = np.array(C, dtype=np.int64)

def ip(u, v):
    return int(np.array(u) @ Cn @ np.array(v))

def unit(i):
    return tuple(1 if j == i else 0 for j in range(N))

def refl_in(r, v):          # reflection of v in the root r
    k = ip(v, r)
    return tuple(a - k * b for a, b in zip(v, r))

SIM = [unit(i) for i in range(N)]
roots = set(SIM); frontier = list(SIM)
while frontier:
    new = []
    for v in frontier:
        for s in SIM:
            w = refl_in(s, v)
            if w not in roots:
                roots.add(w); new.append(w)
    frontier = new
roots = sorted(roots)
RS = set(roots)
assert len(roots) == 240
theta = max(roots, key=sum)
assert theta == (2, 3, 4, 6, 5, 4, 3, 2)
neg = lambda v: tuple(-a for a in v)
add = lambda u, v: tuple(a + b for a, b in zip(u, v))
res = {}

# ---------------------------------------------------------------- 1. the family A2
E6 = [v for v in roots if v[6] == 0 and v[7] == 0]
fam = [v for v in roots if all(ip(v, SIM[i]) == 0 for i in range(6))]
a8 = SIM[7]
fam_expected = {a8, neg(a8), theta, neg(theta), add(theta, neg(a8)), add(a8, neg(theta))}
rest = [v for v in roots if v not in set(E6) and v not in set(fam)]
blocks = {}
for v in rest:
    blocks.setdefault((v[6], v[7]), []).append(v)
res["1"] = dict(
    E6_roots=len(E6), family_A2_roots=len(fam), family_A2_is_a8_theta=set(fam) == fam_expected,
    family_A2_list=sorted(fam),
    blocks_c7_c8={str(k): len(v) for k, v in sorted(blocks.items())},
    class_c7_mod3=dict(Counter(v[6] % 3 for v in roots)),
    split="72 + 6 + 81 + 81" if (len(E6), len(fam)) == (72, 6) else "other")
B27 = [blocks[(1, 0)], blocks[(1, 1)], blocks[(-2, -1)]]
B27bar = [blocks[(-1, 0)], blocks[(-1, -1)], blocks[(2, 1)]]
res["1"]["bars_are_negatives"] = all(set(map(neg, B27[k])) == set(B27bar[k]) for k in range(3))

def orbit(v, gens):
    seen = {v}; fr = [v]
    while fr:
        nx = []
        for x in fr:
            for g in gens:
                y = refl_in(g, x)
                if y not in seen:
                    seen.add(y); nx.append(y)
        fr = nx
    return seen
res["1"]["each_block_one_orbit_of_W_E6"] = all(orbit(b[0], SIM[:6]) == set(b) for b in B27 + B27bar)

def cfam(v):                 # s8 after s_theta
    return refl_in(a8, refl_in(theta, v))
def power(f, n, v):
    for _ in range(n):
        v = f(v)
    return v
res["1"]["turn_order_3"] = all(power(cfam, 3, v) == v for v in roots) and any(cfam(v) != v for v in roots)
res["1"]["turn_fixes_every_E6_root"] = all(cfam(v) == v for v in E6)
res["1"]["turn_fixed_roots"] = sum(cfam(v) == v for v in roots)
img = []
for k in range(3):
    im = set(map(cfam, B27[k]))
    img.append([j for j in range(3) if im == set(B27[j])])
res["1"]["turn_sends_27_k_to"] = img
res["1"]["turn_orbits"] = dict(Counter(len({v, cfam(v), cfam(cfam(v))}) for v in roots))
# pairing of each block with the triangle a8, -theta, theta - a8 (three roots adding to nothing)
tri = [a8, neg(theta), add(theta, neg(a8))]
res["1"]["triangle_sum_zero_and_pairs_minus1"] = (add(add(tri[0], tri[1]), tri[2]) == (0,) * 8 and
    all(ip(tri[i], tri[j]) == -1 for i in range(3) for j in range(3) if i != j))
res["1"]["block_pairings_with_triangle"] = {str(k): sorted({tuple(ip(v, t) for t in tri) for v in b})
                                            for k, b in sorted(blocks.items())}
res["1"]["the_three_27s"] = {str(k): sorted(blocks[k]) for k in [(1, 0), (1, 1), (-2, -1)]}

# ---------------------------------------------------------------- 2(i) BOT-275's A2 and the four A2s
a0 = neg(theta)
A8s = [SIM[0], SIM[2], SIM[3], SIM[4], SIM[5], SIM[6], SIM[7], a0]
assert all(ip(A8s[i], A8s[j]) == (2 if i == j else -1 if abs(i - j) == 1 else 0) for i in range(8) for j in range(8))
def cox(v):
    for s in A8s:
        v = refl_in(s, v)
    return v
c3 = lambda v: power(cox, 3, v)
assert all(power(cox, 9, v) == v for v in roots)
F = [v for v in roots if c3(v) == v]
comF = [v for v in roots if all(ip(v, f) == 0 for f in F)]
res["2i"] = dict(F_roots=len(F), F_list=sorted(F), F_common_with_family_A2=len(set(F) & set(fam)),
                 F_commutant_roots=len(comF), F_commutant_common_with_tower_E6=len(set(comF) & set(E6)),
                 F_in_A8=sum(1 for f in F if any(True for _ in [0]) and
                             np.allclose(np.round(np.linalg.solve(np.array(A8s, float).T, np.array(f, float))),
                                         np.linalg.solve(np.array(A8s, float).T, np.array(f, float)))),
                 family_A2_roots_in_A8=sum(1 for f in fam if np.allclose(
                     np.round(np.linalg.solve(np.array(A8s, float).T, np.array(f, float))),
                     np.linalg.solve(np.array(A8s, float).T, np.array(f, float)))),
                 cox_orbits_on_family_A2=sorted(len({power(cox, k, f) for k in range(9)}) for f in fam),
                 cox_on_F_orbits=sorted(len({power(cox, k, f) for k in range(9)}) for f in F))
# all ordered pairs at inner product -1: one Weyl orbit?
start = (SIM[6], SIM[7])
seen = {start}; fr = [start]
while fr:
    nx = []
    for (x, y) in fr:
        for s in SIM:
            p = (refl_in(s, x), refl_in(s, y))
            if p not in seen:
                seen.add(p); nx.append(p)
    fr = nx
allpairs = sum(1 for x in roots for y in roots if ip(x, y) == -1)
res["2i"].update(ordered_pairs_at_minus1=allpairs, weyl_orbit_of_one_pair=len(seen),
                 number_of_A2s=allpairs // 6, all_A2_one_orbit=len(seen) == allpairs)
# BOT-275's three other A2s: roots of A8 with (r, c^3 r) = -1
blk = [v for v in roots if v not in set(F) and ip(v, c3(v)) == -1 and all(ip(v, f) == 0 for f in F)]
comp = []
todo = set(blk)
while todo:
    x = todo.pop(); cc = {x}; fr = [x]
    while fr:
        y = fr.pop()
        for z in list(todo):
            if ip(y, z) != 0:
                todo.remove(z); cc.add(z); fr.append(z)
    comp.append(cc)
res["2i"]["cox_cube_blocks"] = sorted(len(c) for c in comp)
res["2i"]["cox_cycles_the_three_blocks"] = sorted(
    [j for j in range(len(comp)) if set(map(cox, comp[i])) == comp[j]][0] for i in range(len(comp))) == list(range(len(comp))) \
    and all(set(map(cox, comp[i])) != comp[i] for i in range(len(comp)))
res["2i"]["cox_on_F_is_a_third_turn"] = all(power(cox, 3, f) == f and cox(f) != f for f in F)

# the tower's four commuting A2s
th6 = max(E6, key=sum)
quad_simple = [(SIM[0], SIM[2]), (SIM[4], SIM[5]), (SIM[1], neg(th6)), (SIM[7], neg(theta))]
def a2roots(a, b):
    c = add(a, b)
    return [a, b, c, neg(a), neg(b), neg(c)]
quad = [a2roots(a, b) for a, b in quad_simple]
ok = all(ip(a, b) == -1 for a, b in quad_simple) and all(
    ip(x, y) == 0 for i in range(4) for j in range(4) if i != j for x in quad[i] for y in quad[j]) and all(
    x in RS for q in quad for x in q)
inquad = set(x for q in quad for x in q)
others = [v for v in roots if v not in inquad]
sig = Counter(tuple(int(any(ip(v, x) != 0 for x in q)) for q in quad) for v in others)
# finer: class in (Z3)^4 through pairings with simple roots: (v,a) - (v,b) mod 3 distinguishes 3 from 3bar
def z3(v):
    return tuple((ip(v, a) - ip(v, b)) % 3 for a, b in quad_simple)
cls = Counter(z3(v) for v in others)
res["2i"]["four_A2"] = dict(top_root_of_E6=th6, commute=ok, roots_in_the_four=len(inquad), others=len(others),
                            touched_pattern={str(k): n for k, n in sorted(sig.items())},
                            glue_classes={str(k): n for k, n in sorted(cls.items())},
                            number_of_glue_classes=len(cls))
# Weyl elements (= automorphisms of the root set) keeping the four as a set of four
Bm = np.array([x for ab in quad_simple for x in ab], dtype=np.int64).T        # columns = 8 basis roots
det = round(np.linalg.det(Bm.astype(float)))
adj = np.round(np.linalg.inv(Bm.astype(float)) * det).astype(np.int64)        # det * inverse, integer
R = np.array(roots, dtype=np.int64).T                                         # 8 x 240
coef = adj @ R                                                                # det * coordinates in basis
key = lambda M: set(map(tuple, M.T.tolist()))
pairs12 = [[(x, y) for x in q for y in q if ip(x, y) == -1] for q in quad]
assert all(len(p) == 12 for p in pairs12)
g_idx = roots.index(others[0])
count = 0; perms = Counter(); swap03 = None; fix3 = Counter(); example = {}
for pi in itertools.permutations(range(4)):
    for ch in itertools.product(range(12), repeat=4):
        cols = []
        for i in range(4):
            x, y = pairs12[pi[i]][ch[i]]
            cols += [x, y]
        Im = np.array(cols, dtype=np.int64).T
        g = Im @ coef[:, g_idx]
        if np.any(g % det):
            continue
        if tuple((g // det).tolist()) not in RS:
            continue
        allim = Im @ coef
        if np.any(allim % det):
            continue
        if key(allim // det) != RS:
            continue
        count += 1; perms[pi] += 1
        if pi[3] == 3:
            fix3[pi] += 1
        if pi not in example:
            example[pi] = [list(map(int, c)) for c in cols]
res["2i"]["four_A2"].update(
    det_of_basis=int(det), weyl_elements_keeping_the_four=count, perms_realised=len(perms),
    each_perm_count=sorted(set(perms.values())),
    perms_list=[list(p) for p in sorted(perms)],
    some_element_swaps_colour_and_family=any(p[0] == 3 and p[3] == 0 for p in perms),
    perms_fixing_family=[list(p) for p in sorted(fix3)],
    example_images_of_basis_for_swap=next((example[p] for p in sorted(perms) if p[0] == 3 and p[3] == 0), None))

# ---------------------------------------------------------------- 2(ii) slabs
def slab(v):
    return 1 + max(i for i in range(8) if v[i] != 0)
names = {(1, 0): "27_1", (1, 1): "27_2", (-2, -1): "27_3", (-1, 0): "27bar_1", (-1, -1): "27bar_2", (2, 1): "27bar_3"}
tab = {}
for k, b in blocks.items():
    tab[names[k]] = dict(Counter(slab(v) for v in b))
tab["family_A2"] = dict(Counter(slab(v) for v in fam))
tab["E6"] = dict(Counter(slab(v) for v in E6))
res["2ii"] = dict(slab_table=tab, slab_sizes=dict(sorted(Counter(slab(v) for v in roots).items())))
# the 16s of D5 (nodes 1..5); commutant A3 = nodes 7, 8 and the closing node -theta
D5 = [v for v in roots if all(v[i] == 0 for i in (5, 6, 7))]
K5 = [v for v in roots if all(ip(v, SIM[i]) == 0 for i in range(5))]
A3s = [SIM[6], SIM[7], a0]
def cls4(v):
    p = [ip(v, b) for b in A3s]
    return (p[0] + 2 * p[1] + 3 * p[2]) % 4
out5 = [v for v in roots if v not in set(D5) and v not in set(K5)]
c_a6 = cls4(SIM[5])
kind = {c_a6: "16", (-c_a6) % 4: "16bar", 2: "10"}
t16 = {}
for v in out5:
    t16.setdefault(kind[cls4(v)], Counter())[(slab(v), "+" if v[slab(v) - 1] > 0 else "-")] += 1
orb_sizes = Counter(len(orbit(v, SIM[:5])) for v in out5)
where16 = Counter()
for v in out5:
    if kind[cls4(v)] == "16":
        if v in set(E6): where16["inside E6's own roots (slab 6)"] += 1
        else: where16[names[(v[6], v[7])]] += 1
A3w = Counter(tuple(ip(v, b) for b in A3s) for v in out5 if kind[cls4(v)] == "16")
res["2ii"].update(D5_roots=len(D5), commutant_of_D5=len(K5),
                  d5_kinds={k: {str(a): n for a, n in sorted(c.items())} for k, c in t16.items()},
                  d5_kind_totals={k: sum(c.values()) for k, c in t16.items()},
                  d5_orbit_sizes=dict(orb_sizes), sixteens_sit_in=dict(where16),
                  sixteens_by_A3_weight={str(k): n for k, n in sorted(A3w.items())})
# copies per storey
cop = {}
for n in range(1, 8):
    En = [v for v in roots if all(v[i] == 0 for i in range(n, 8))]
    Kn = [v for v in roots if all(ip(v, SIM[i]) == 0 for i in range(n))]
    outn = [v for v in roots if v not in set(En) and v not in set(Kn)]
    # the grade-one piece of the next slab: roots of storey n+1 with coefficient +1 on node n+1
    piece = [v for v in roots if all(v[i] == 0 for i in range(n + 1, 8)) and v[n] == 1]
    # its copies: roots with the same pairings with the storey's nodes as some root of the piece, grouped by
    # their pairings with the commutant
    sigs = set(tuple(ip(v, SIM[i]) for i in range(n)) for v in piece)
    like = [v for v in outn if tuple(ip(v, SIM[i]) for i in range(n)) in sigs]
    byw = Counter(tuple(ip(v, k) for k in Kn) for v in like)
    cop[n] = dict(storey_roots=len(En), commutant_roots=len(Kn), slab_piece=len(piece),
                  copies=len(byw), each_copy_size=sorted(set(byw.values())), nine_minus_n=9 - n)
res["2ii"]["copies_per_storey"] = cop

# ---------------------------------------------------------------- 2(iii) ring of three NOT gates
def step(x):
    m = len(x)
    return tuple(1 - x[(i - 1) % m] for i in range(m))
def wt(x):
    s = sum(x)
    return tuple(len(x) * a - s for a in x)
ring3 = {}
for x in itertools.product((0, 1), repeat=3):
    ring3[str(x)] = dict(weight=wt(x), next=step(x), weight_next=wt(step(x)))
res["2iii"] = dict(
    ring3=ring3,
    law_w_step_is_minus_shift={m: all(wt(step(x)) == tuple(-wt(x)[(i - 1) % m] for i in range(m))
                                      for x in itertools.product((0, 1), repeat=m)) for m in range(1, 10)},
    six_states_six_weights=len({wt(x) for x in itertools.product((0, 1), repeat=3) if 0 < sum(x) < 3}) == 6)
# the family weights in three coordinates adding to nothing: pairings with the triangle give differences;
# coordinates y_i with y_i - y_{i+1} = (v, tri_i), sum y = 0, times 3
def famcoord(v):
    d = [ip(v, t) for t in tri]            # d0 + d1 + d2 = 0
    # y0 - y1 = d0, y1 - y2 = d1, y2 - y0 = d2
    y0 = Fr(d0 := d[0]) * 0
    y1 = -Fr(d[0]); y2 = y1 - d[1]
    mean = (y0 + y1 + y2) / 3
    return tuple(int(3 * (y - mean)) for y in (y0, y1, y2))
res["2iii"]["family_coordinates_times3"] = {names[k]: sorted({famcoord(v) for v in b}) for k, b in blocks.items()}
res["2iii"]["turn_shifts_coordinates"] = sorted({(famcoord(v), famcoord(cfam(v))) for v in rest})[:6]

# ---------------------------------------------------------------- 3. hands: sign tables
def signs(vals):
    c = Counter("+" if x > 0 else "-" if x < 0 else "0" for x in vals)
    return {k: c.get(k, 0) for k in "+0-"}
order = [(1, 0), (1, 1), (-2, -1), (-1, 0), (-1, -1), (2, 1)]
res["3"] = {"node_coefficient": {}, "ceiling": {}}
for n in range(8):
    res["3"]["node_coefficient"][f"c{n+1}"] = {names[k]: signs([v[n] for v in blocks[k]]) for k in order}
# ceilings: Gram-Schmidt of the nodes in the tower's order
G = []
for k in range(8):
    g = [Fr(x) for x in SIM[k]]
    for h in G:
        num = sum(g[i] * C[i][j] * h[j] for i in range(8) for j in range(8))
        den = sum(h[i] * C[i][j] * h[j] for i in range(8) for j in range(8))
        g = [a - num / den * b for a, b in zip(g, h)]
    G.append(g)
def ipf(u, v):
    return sum(Fr(u[i]) * C[i][j] * Fr(v[j]) for i in range(8) for j in range(8))
glen = [ipf(g, g) for g in G]
res["3"]["ceiling_squared_lengths"] = [str(x) for x in glen]
def ceil_charge(k, v):
    return ipf(v, G[k]) / glen[k]
for k in range(8):
    res["3"]["ceiling"][f"ceiling{k+1}"] = {names[b]: {str(val): n for val, n in sorted(Counter(ceil_charge(k, v) for v in blocks[b]).items())}
                                            for b in order}
res["3"]["ceilings_7_8_orthogonal_to_E6"] = all(ipf(v, G[k]) == 0 for k in (6, 7) for v in E6)
res["3"]["ceiling8_is_c8"] = all(ceil_charge(7, v) == v[7] for v in roots)
res["3"]["ceiling7_is_c7_minus_3half_c8"] = all(ceil_charge(6, v) == v[6] - Fr(3, 2) * v[7] for v in roots)
res["3"]["sum_of_each_27"] = [tuple(int(x) for x in np.sum(np.array(b), axis=0)) for b in B27]
res["3"]["sum_of_the_81"] = tuple(int(x) for x in np.sum(np.array(B27[0] + B27[1] + B27[2]), axis=0))
trip = next((a, b, neg(add(a, b))) for a in B27[0] for b in B27[1] if neg(add(a, b)) in set(B27[2]))
res["3"]["triple_adding_to_nothing"] = trip
res["3"]["triples_count"] = sum(1 for a in B27[0] for b in B27[1] if neg(add(a, b)) in set(B27[2]))
# every direction of the family plane: the three family weights add to nothing
fw = [sorted({(ceil_charge(6, v), ceil_charge(7, v)) for v in b})[0] for b in B27]
res["3"]["family_weights_ceiling7_ceiling8"] = [tuple(str(x) for x in w) for w in fw]
res["3"]["family_weights_add_to_nothing"] = all(sum(w[i] for w in fw) == 0 for i in (0, 1))
# slab charges on the conjugates: which blocks on the plus side
res["3"]["plus_side"] = {
    "c7 (E7 over E6, node coefficient)": [names[k] for k in order if k[0] > 0],
    "c8 (E8 over E7)": [names[k] for k in order if k[1] > 0],
    "ceiling 7 (c7 - 3/2 c8)": [names[k] for k in order if k[0] - Fr(3, 2) * k[1] > 0]}
# the 16s by sign of each grade (three 16s inside the 27s and the one in E6)
s16 = [v for v in out5 if kind[cls4(v)] == "16"]
res["3"]["the_64_roots_of_kind_16_by_sign"] = {f"c{n+1}": signs([v[n] for v in s16]) for n in (5, 6, 7)}

# ---------------------------------------------------------------- 4. the 16 and the piano
# D5 in five signs: a1 = e1-e2, a3 = e2-e3, a4 = e3-e4, a2 = e4-e5, a5 = e4+e5
h = lambda *c: [Fr(x) for x in c]
e4 = [Fr(1, 2) * (a + b) for a, b in zip(SIM[1], SIM[4])]
e5 = [Fr(1, 2) * (b - a) for a, b in zip(SIM[1], SIM[4])]
e3 = [a + b for a, b in zip(SIM[3], e4)]
e2 = [a + b for a, b in zip(SIM[2], e3)]
e1 = [a + b for a, b in zip(SIM[0], e2)]
EE = [e1, e2, e3, e4, e5]
assert all(ipf(EE[i], EE[j]) == (1 if i == j else 0) for i in range(5) for j in range(5))
def sg(v):
    return tuple(2 * ipf(v, e) for e in EE)
twoE = [[int(sum(2 * e[i] * C[i][j] for i in range(8))) for j in range(8)] for e in EE]   # s_k(v) = sum_j twoE[k][j] v_j
blk16_in27 = [v for v in roots if (v[5], v[6], v[7]) == (1, 1, 0)]
blk10_in27 = [v for v in roots if (v[5], v[6], v[7]) == (2, 1, 0)]
blk1_in27 = [v for v in roots if (v[5], v[6], v[7]) == (0, 1, 0)]
slab16 = [v for v in roots if (v[5], v[6], v[7]) == (1, 0, 0)]
q5 = [-1, -1, -1, 3, 0]                       # the map's weights in thirds (MatterNumbers / ComplementCharge)
piano = sorted([-3, 0, 0, 3] + [-2] * 3 + [-1] * 3 + [1] * 3 + [2] * 3)
def describe(block):
    S = [tuple(i for i in range(5) if s[i] == 1) for s in map(sg, block)]
    allpm = all(set(sg(v)) <= {1, -1} for v in block)
    par = sorted(set(len(s) % 2 for s in S))
    ch_plus = sorted(sum(q5[i] for i in s) for s in S)
    ch_minus = sorted(sum(q5[i] for i in range(5) if i not in s) for s in S)
    return dict(n=len(block), signs_all_pm1=allpm, parity_of_plus_set=par, distinct=len(set(S)),
                charges_of_plus_set=ch_plus, charges_of_minus_set=ch_minus,
                plus_set_is_piano=ch_plus == piano, minus_set_is_piano=ch_minus == piano)
res["4"] = dict(inside_27_1=dict(c6_0=len(blk1_in27), c6_1=len(blk16_in27), c6_2=len(blk10_in27)),
                sixteen_in_27_1=describe(blk16_in27), sixteen_of_slab_6=describe(slab16),
                two_e_rows=twoE, piano_multiset_thirds=piano)
# the charge as a linear form in the SU(5) part: Q(v) = sum_i q_i (v, e_i)
def Qsu5(v):
    return sum(Fr(q5[i], 3) * ipf(v, EE[i]) for i in range(5))
res["4"]["Q_on_simple_roots_times3"] = [str(3 * Qsu5(s)) for s in SIM]
res["4"]["Q_su5_on_sixteen_in_27_1_times3"] = sorted(str(3 * Qsu5(v)) for v in blk16_in27)
res["4"]["Q_su5_on_slab16_times3"] = sorted(str(3 * Qsu5(v)) for v in slab16)
# how many linear forms on a grid of thirds give the piano's multiset (colour nodes 1, 3 set to nought)
def grid_count(block, free):
    M = np.array(block, dtype=np.int64)
    sols = []
    rng = range(-6, 7)
    for t in itertools.product(rng, repeat=len(free)):
        w = np.zeros(8, dtype=np.int64)
        for i, x in zip(free, t):
            w[i] = x
        if sorted((M @ w).tolist()) == piano:
            sols.append(tuple(int(x) for x in w))
    return sols
sol_slab = grid_count(slab16, [1, 3, 4, 5])
sol_27 = grid_count(blk16_in27, [1, 3, 4, 5, 6])
res["4"]["forms_on_grid_slab16"] = dict(count=len(sol_slab), forms=sol_slab)
res["4"]["forms_on_grid_16_in_27_1"] = dict(count=len(sol_27), distinct_on_nodes_2_4_5=len({(s[1], s[3], s[4]) for s in sol_27}),
                                           sample=sol_27[:12])
# with colour not put in: forms on all of nodes 1..6, smaller range, slab16
def grid_count_all(block):
    M = np.array(block, dtype=np.int64)
    n = 0; colourblind = 0
    for t in itertools.product(range(-4, 5), repeat=6):
        w = np.array(list(t) + [0, 0], dtype=np.int64)
        if sorted((M @ w).tolist()) == piano:
            n += 1
            colourblind += (t[0] == 0 and t[2] == 0)
    return n, colourblind
na, nc = grid_count_all(slab16)
res["4"]["forms_all_six_nodes_range4_slab16"] = dict(count=na, of_which_nought_on_nodes_1_3=nc)
# the eight slots: the eight of the sixteen whose weak pair (signs 4, 5) is split
def split(v):
    s = sg(v); return s[3] != s[4]
def chg(v):
    s = sg(v); par = sum(1 for x in s if x == 1) % 2
    S = [i for i in range(5) if s[i] == (1 if par == 0 else -1)]
    return sum(q5[i] for i in S)
slots = sorted([2, 2, 0, 2, -1, -1, -3, -1])
res["4"]["eight_with_weak_pair_split"] = {nm: dict(n=sum(map(split, b)), charges=sorted(chg(v) for v in b if split(v)),
                                                    is_the_eight_slots=sorted(chg(v) for v in b if split(v)) == slots,
                                                    other_eight=sorted(chg(v) for v in b if not split(v)))
                                           for nm, b in (("in_27_1", blk16_in27), ("slab_6", slab16))}
# four key bits: drop the fifth sign
res["4"]["drop_fifth_gives_all_16_subsets_of_four"] = {
    nm: len({tuple(s[:4]) for s in map(sg, b)}) == 16 for nm, b in (("in_27_1", blk16_in27), ("slab_6", slab16))}

# ---------------------------------------------------------------- 5. rings of NOT gates
rings = {}
for m in range(1, 10):
    seen = set(); cyc = Counter(); nonconst_cycles = 0
    for x in itertools.product((0, 1), repeat=m):
        if x in seen:
            continue
        o = [x]; y = step(x)
        while y != x:
            o.append(y); y = step(y)
        seen.update(o); cyc[len(o)] += 1
        if 0 < sum(x) < m:
            nonconst_cycles += 1
    rings[m] = dict(cycles_by_length=dict(sorted(cyc.items())), cycles_of_nonconstant_states=nonconst_cycles,
                    nonconstant_states=2 ** m - 2, twice_m=2 * m)
res["5"] = dict(rings_of_NOT=rings,
                single_cycle_of_all_nonconstant_starts=[m for m in rings if rings[m]["cycles_of_nonconstant_states"] == 1],
                loops_2_3_5_that_tick_longer_than_2=[m for m in (2, 3, 5) if max(rings[m]["cycles_by_length"]) > 2])

def clean(o):
    if isinstance(o, dict):
        return {str(k): clean(v) for k, v in o.items()}
    if isinstance(o, (list, tuple, set)):
        return [clean(x) for x in o]
    if isinstance(o, (np.integer,)):
        return int(o)
    if isinstance(o, Fr):
        return str(o)
    if isinstance(o, (bool, np.bool_)):
        return bool(o)
    return o
import os
json.dump(clean(res), open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "results.json"), "w"), indent=1)
small = clean(res)
small["1"].pop("the_three_27s"); small["2i"]["four_A2"].pop("perms_list", None)
print(json.dumps(small, indent=None)[:200])
print("done")

# ================================================================ part 6 (added after the first pass; predictions in lab_notes)
res6 = {}
kind.setdefault(0, "none")
A8mat = np.array(A8s, float).T
def inA8(v):
    s = np.linalg.solve(A8mat, np.array(v, float))
    return bool(np.allclose(s, np.round(s)))
blk = [v for v in roots if inA8(v) and all(ip(v, f) == 0 for f in F)]
comp = []; todo = set(blk)
while todo:
    x = todo.pop(); cc = {x}; fr = [x]
    while fr:
        y = fr.pop()
        for z in list(todo):
            if ip(y, z) != 0:
                todo.remove(z); cc.add(z); fr.append(z)
    comp.append(cc)
res6["A8_roots_orthogonal_to_F"] = len(blk)
res6["their_pieces"] = sorted(len(c) for c in comp)
res6["cox_carries_the_pieces_round"] = (len(comp) == 3 and all(set(map(cox, c)) in comp and set(map(cox, c)) != c for c in comp))
res6["cox_cube_turns_each_piece_by_a_third"] = all(all(c3(v) != v and c3(v) in c for v in c) for c in comp)
res6["pieces_and_F_commute"] = all(ip(x, y) == 0 for i in range(len(comp)) for j in range(len(comp)) if i != j for x in comp[i] for y in comp[j])
res6["tower_E6_and_F_commutant_share"] = len(set(comF) & set(E6))

# the A2 on the plain nodes 7, 8
a7 = SIM[6]
A2p = a2roots(a7, a8)
E6p = [v for v in roots if ip(v, a7) == 0 and ip(v, a8) == 0]
restp = [v for v in roots if v not in set(E6p) and v not in set(A2p)]
def turnp(v):                       # s7 after s8
    return refl_in(a7, refl_in(a8, v))
# blocks by pairings with a7, a8
bp = {}
for v in restp:
    bp.setdefault((ip(v, a7), ip(v, a8)), []).append(v)
res6["plain_A2"] = dict(commutant_roots=len(E6p), commutant_holds_D5=set(D5) <= set(E6p),
                        commutant_common_with_sixth_storey=len(set(E6p) & set(E6)),
                        commutant_beyond_D5_by_slab_and_sign=dict(Counter(
                            str((slab(v), "+" if v[slab(v) - 1] > 0 else "-")) for v in E6p if v not in set(D5))),
                        blocks={str(k): len(b) for k, b in sorted(bp.items())})
# which blocks are the 27s (class of a6: pairings (-1, 0)) and where their 16s sit
def kind16(v):
    return kind[cls4(v)] == "16"
tab6 = {}
for k, b in sorted(bp.items()):
    tab6[str(k)] = dict(n=len(b), sixteens=dict(Counter(str((slab(v), "+" if v[slab(v) - 1] > 0 else "-")) for v in b if kind16(v))),
                        sixteen_bars=sum(1 for v in b if kind[cls4(v)] == "16bar"),
                        tens=sum(1 for v in b if kind[cls4(v)] == "10"),
                        by_slab=dict(Counter(slab(v) for v in b)),
                        turn_goes_to=[str(k2) for k2, b2 in bp.items() if set(map(turnp, b)) == set(b2)])
res6["plain_A2"]["blocks_detail"] = tab6
res6["plain_A2"]["turn_order_3_fixing_commutant"] = all(power(turnp, 3, v) == v for v in roots) and all(turnp(v) == v for v in E6p)
s6 = [v for v in roots if (v[5], v[6], v[7]) == (1, 0, 0)]
s7 = [v for v in roots if (v[5], v[6], v[7]) == (1, 1, 0)]
s8 = [v for v in roots if (v[5], v[6], v[7]) == (1, 1, 1)]
res6["three_sixteens_c6_c7_c8"] = dict(sizes=[len(s6), len(s7), len(s8)],
    all_kind_16=all(kind16(v) for v in s6 + s7 + s8),
    turn_slab6_to=("slab7" if set(map(turnp, s6)) == set(s7) else "slab8" if set(map(turnp, s6)) == set(s8) else "?"),
    turn_slab7_to=("slab8" if set(map(turnp, s7)) == set(s8) else "slab6" if set(map(turnp, s7)) == set(s6) else "?"),
    turn_slab8_to=("slab6" if set(map(turnp, s8)) == set(s6) else "slab7" if set(map(turnp, s8)) == set(s7) else "?"),
    s7_takes_slab6_to_slab7=set(refl_in(a7, v) for v in s6) == set(s7),
    s8_takes_slab7_to_slab8=set(refl_in(a8, v) for v in s7) == set(s8),
    add_a7_then_a8=all(add(v, a7) in set(s7) and add(add(v, a7), a8) in set(s8) for v in s6))
fourth = [v for v in roots if kind16(v) and v not in set(s6 + s7 + s8)]
res6["fourth_sixteen"] = dict(n=len(fourth), c6_c7_c8=sorted({(v[5], v[6], v[7]) for v in fourth}),
                              in_plain_A2_commutant=all(v in set(E6p) for v in fourth))
# sub-A2s of the A3 = {7, 8, closing node}: each leaves one 16 out
A3roots = K5
subs = []
seenA2 = set()
for x in A3roots:
    for y in A3roots:
        if ip(x, y) == -1:
            fs = frozenset(a2roots(x, y))
            if fs not in seenA2:
                seenA2.add(fs)
                left = [nm for nm, blk_ in (("slab6+", s6), ("slab7+", s7), ("slab8+", s8), ("slab8-", fourth))
                        if all(ip(v, r) == 0 for v in blk_ for r in fs)]
                subs.append(dict(has_a7=a7 in fs, has_a8=a8 in fs, has_theta=theta in fs, leaves_out=left))
res6["A2s_inside_the_A3"] = subs
# c6 on the four 16s and four 16bars
res6["c6_on_kind16"] = dict(Counter(v[5] for v in roots if kind16(v)))
res6["c6_on_kind16bar"] = dict(Counter(v[5] for v in roots if kind[cls4(v)] == "16bar" if v in set(out5)))
res["6"] = res6
json.dump(clean(res), open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "results.json"), "w"), indent=1)
print(json.dumps(clean(res6), indent=1))
