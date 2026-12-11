"""run1381: (Q10) which pair of places a shift picks; (Q11) the day's image under an exchange of the two fives;
(Q12) what the web holds above the frames. Exact (integers and Fractions; numpy only on integers).
Run from the repo root: .venv/bin/python sims/run1381/run.py   (writes sims/run1381/results.json)
Uses tower/standard_model.py for every label (colour, weak, hypercharge, copies, the two addresses FL/RL), tower/e8.py, tower/wires.py,
tower/stack.py. The forces' wires FW and the room's wires RWS (arrival order) are rebuilt as in sims/run1374 (checked against its table).
PUT IN: the namings of notes/ATLAS.md section 5. Nothing else. Computed, one round, not read hostile."""
import json, sys, itertools
from fractions import Fraction as F
from collections import Counter, defaultdict
import numpy as np
sys.path.insert(0, '.')
from tower import e8, wires, stack, standard_model as sm

R = e8.ROOTS
RS = set(R)
P = e8.pair
M = sm.build()
FL, RL, COPY, member = M['FL'], M['RL'], M['COPY'], M['member']
LAB = sm.LAB
OUT = {}
Cm = np.array(e8.CARTAN, dtype=np.int64)
def fr(x):
    x = F(x); return str(x.numerator) if x.denominator == 1 else "%d/%d" % (x.numerator, x.denominator)

# ---------------- the two fives (as run 1374) ----------------
Fn = [e8.node(0), e8.node(2), e8.node(3), e8.node(1)]
FW = sm._traceless_wires(Fn)
room = M['room']
simple = sm._chain_simple_roots(room)
RW0 = sm._traceless_wires(simple)
RWold = [tuple(M['sign'] * x for x in w) for w in RW0]
order_places = sorted(range(5), key=lambda i: (M['first_storey'][i], tuple(-P(RWold[i], e8.node(j)) for j in range(8))))
RWS = [RWold[o] for o in order_places]
def wv(d, WS): return tuple(F(P(d, w)) for w in WS)
BETA = (-7, -9, -12, -15, -10, -6, -3, -1)
assert [str(x) for x in wv(BETA, FW)] == ['-3', '-1', '1', '0', '3'] and [str(x) for x in wv(BETA, RWS)] == ['-2', '-1', '0', '1', '2'], "wires do not match run 1374"
# the labels of all 240 roots agree with the wires: set label = indicator
def z5(x):
    k = int((-5 * x[0]) % 5); ints = tuple(xi + F(k, 5) for xi in x); assert all(t.denominator == 1 for t in ints); return k, tuple(int(t) for t in ints)
for v in R:
    for WS, LABS in ((FW, FL), (RWS, RL)):
        k, ints = z5(wv(v, WS)); kind, t = LABS[v][1]
        if kind == 'set': assert tuple(i for i in range(5) if ints[i] == 1) == t and k == len(t)
        elif kind == 'pair': assert ints[t[0]] == 1 and ints[t[1]] == -1
OUT['wires_checked'] = "the ten wires reproduce run 1374's beta row and every FL/RL label of the 240 roots"

def neg(v): return tuple(-x for x in v)
def root_with(fkind, fplaces, rkind, rplaces):
    out = [v for v in R if FL[v][1] == (fkind, fplaces) and RL[v][1] == (rkind, rplaces)]
    assert len(out) == 1, (fkind, fplaces, rkind, rplaces, len(out)); return out[0]

# ================= Q10 =================
PLACES14 = [(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
NEUT = {pr: root_with('set', (0, 1, 2, 3), 'set', pr) for pr in itertools.combinations(range(5), 2)}   # slot 4 left out: the twenty (ten chi)
CHRG = {pr: root_with('set', (0, 1, 2, 4), 'set', pr) for pr in PLACES14}                              # slot 3 left out: the charged member of the Higgs-shaped pair
for k in range(1, 5):
    assert member(NEUT[(0, k)]) == 'nu' and COPY[NEUT[(0, k)]] == LAB[k - 1]
NUC = {}
for k in range(1, 5):
    cand = [v for v in R if COPY.get(v) == LAB[k - 1] and member(v) == 'nu^c']
    assert len(cand) == 1; NUC[k] = cand[0]
    assert RL[cand[0]][1][0] == 'pair' and set(RL[cand[0]][1][1]) == {0, k}
CAR = {}
for pr in PLACES14:
    j, k = pr
    CAR[pr] = root_with('zero', (), 'pair', (j, k))      # the carrier from place k to place j (e_j - e_k on the room's five)
OUT['objects'] = {'higgs_neutral(slot4 left out; pair of places)': {str(p): list(NEUT[p]) for p in PLACES14},
                  'higgs_charged(slot3 left out)': {str(p): list(CHRG[p]) for p in PLACES14},
                  'neutrinos(copy k)': {str(k): list(NEUT[(0, k)]) for k in range(1, 5)},
                  'nu_c(copy k)': {str(k): list(NUC[k]) for k in range(1, 5)},
                  'carriers(j,k) = e_j - e_k on the room': {str(p): list(CAR[p]) for p in PLACES14}}

# the shifts tied to a step of the machine by a proven theorem
rOne = (0, 1, 0, 0, 0, 0, 0, 0)
def hlf(x, y, z): return (0, (1 + z) // 2, (x + z) // 2, z, (z - y) // 2, 0, 0, 0)
arms = [tuple(a - b for a, b in zip(hlf(*s), rOne)) for s in ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))]
for a in arms: assert a in RS
SHIFTS = [('beta: the day of thirty', BETA), ('theta: the top root (closing node as a step)', e8.THETA), ('rho: the place rule root', e8.RHO)] + \
         [('arm%d of rOne' % (i + 1), arms[i]) for i in range(4)] + [('-2 rOne = sum of the four arms', tuple(-2 * x for x in rOne))]
assert tuple(sum(a[i] for a in arms) for i in range(8)) == tuple(-2 * x for x in rOne)
def moves(beta):
    d = {}
    d['higgs_neutral (slot 4 out)'] = {str(p): P(NEUT[p], beta) for p in PLACES14}
    d['higgs_charged (slot 3 out)'] = {str(p): P(CHRG[p], beta) for p in PLACES14}
    d['twenty: the four neutrinos {0,k}'] = {str((0, k)): P(NEUT[(0, k)], beta) for k in range(1, 5)}
    d['nu_c of copy k (root e_0 - e_k or its opposite as stored)'] = {str(k): P(NUC[k], beta) for k in range(1, 5)}
    d['carriers e_j - e_k (the opposite moves the other way)'] = {str(p): P(CAR[p], beta) for p in PLACES14}
    return d
def formula_check(beta):
    b = wv(beta, FW); c = wv(beta, RWS)
    ok = True
    for p in PLACES14:
        ok &= P(NEUT[p], beta) == sum(b[i] for i in range(4)) + c[p[0]] + c[p[1]]
        ok &= P(CHRG[p], beta) == b[0] + b[1] + b[2] + b[4] + c[p[0]] + c[p[1]]
    for k in range(1, 5):
        ok &= P(NEUT[(0, k)], beta) == sum(b[i] for i in range(4)) + c[0] + c[k]
    return ok
def singled(vals):
    """vals: dict pair->move. Returns the pair that is singled out (one differs, the other five alike), or None; also the groups."""
    c = Counter(vals.values())
    groups = defaultdict(list)
    for p, v in vals.items(): groups[v].append(p)
    one = [g[0] for g in groups.values() if len(g) == 1]
    single = None
    if len(groups) == 2 and len(one) == 1: single = one[0]
    return single, {str(v): [list(p) for p in g] for v, g in sorted(groups.items())}
T10 = {}
for name, beta in SHIFTS:
    mv = moves(beta)
    T10[name] = {'vector': list(beta), 'ten_wires': {'forces': [fr(x) for x in wv(beta, FW)], 'room': [fr(x) for x in wv(beta, RWS)]},
                 'formula_move_equals_sum_of_four_slots_plus_two_places_holds': formula_check(beta), 'moves': mv}
    for key in ('higgs_neutral (slot 4 out)', 'higgs_charged (slot 3 out)'):
        vals = {tuple(int(x) for x in k.strip('()').split(',')): v for k, v in mv[key].items()}
        s, g = singled(vals)
        T10[name]['pair_singled_out_by_' + key.split()[0] + key.split()[1]] = {'pair': s, 'groups_of_pairs_by_move': g}
    # moves of ten chi of the twenty by place pair {x,y} (x<y)
    T10[name]['twenty_by_pair_of_places'] = {str(p): P(NEUT[p], beta) for p in sorted(NEUT)}
OUT['Q10_named_shifts'] = T10
# the shift by each root's own: scan, which single out a pair of the six
scan = Counter(); scan_ex = {}
for g in R:
    vals = {p: P(NEUT[p], g) for p in PLACES14}
    s, grp = singled(vals)
    only = [p for p, v in vals.items() if v != 0]
    key = ('single:%s' % (s,)) if s else ('one pair moves:%s' % (only[0],) if len(only) == 1 else ('none moves' if not only else 'no single pair'))
    scan[key] += 1
    if key not in scan_ex: scan_ex[key] = list(g)
vals_c = Counter()
for g in R:
    for pr in PLACES14: vals_c[(P(NEUT[pr], g))] += 1
OUT['Q10_scan_over_240_roots_own_shifts'] = {'by_outcome': dict(scan), 'example_root_for_each_outcome': scan_ex}
# the roots whose shift moves exactly one pair: list them with the pair, and the pair moved
only_one = defaultdict(list)
for g in R:
    mvp = {p: P(NEUT[p], g) for p in PLACES14}
    nz = [p for p, v in mvp.items() if v != 0]
    if len(nz) == 1: only_one[str(nz[0])].append((list(g), mvp[nz[0]], member(g) or '', str(RL[g][1]), str(FL[g][1])))
OUT['Q10_roots_whose_shift_moves_exactly_one_of_the_six_neutral_higgs_members'] = {k: {'count': len(v), 'first_three': v[:3]} for k, v in only_one.items()}
# the same for the top root: which of the 240 states move (for the 'only third and fourth copy' statement)
OUT['Q10_theta_moves_by_copy'] = {str(t): sorted(Counter(P(v, e8.THETA) for v in R if COPY.get(v) == t).items()) for t in LAB}
# the room wires of each named shift against the single-pair test in words
for name, beta in SHIFTS:
    pass
# which room-wire vectors c (sum 0) make the six sums c_j+c_k (j<k in 1..4) all different / single a pair: a general remark via formula
# (moves of neutral member on {j,k} = const + c_j + c_k)

# ================= Q11 =================
def mirror_mat(r):
    cols = [e8.mirror_root(r, e8.node(j)) for j in range(8)]
    return np.array([[cols[j][i] for j in range(8)] for i in range(8)], dtype=np.int64)
ex1371 = json.load(open('sims/run1371/results.json'))['exchange']['explicit_example']['root_mirrors_product']
X = np.eye(8, dtype=np.int64)
for r in ex1371['roots_node_coeffs']: X = X @ mirror_mat(tuple(r))
# the exchange of 1371 (column matrices: image = X @ v)
S2 = mirror_mat(e8.node(1))
def apply_col(Mx, v): return tuple(int(x) for x in Mx @ np.array(v, dtype=np.int64))
def maps_roots(Mx): return all(apply_col(Mx, v) in RS for v in R)
# search all exchanges: g(FW_i) = e1 RWS[pi(i)], g(RWS_j) = e2 FW[rho(j)]
FWa = np.array([[float(x) for x in w] for w in FW]); RWa = np.array([[float(x) for x in w] for w in RWS])
Bm = np.vstack([FWa[:4], RWa[:4]])              # rows: basis vectors in node coordinates
Binv = np.linalg.inv(Bm)
perms = list(itertools.permutations(range(5)))
A1 = {}; A2 = {}
for pi in perms:
    for e1 in (1, -1):
        D1 = np.array([e1 * RWa[pi[i]] for i in range(4)]); A1[(pi, e1)] = Binv[:, :4] @ D1
        D2 = np.array([e1 * FWa[pi[i]] for i in range(4)]); A2[(pi, e1)] = Binv[:, 4:] @ D2
valid = []
Rarr = np.array(R)
rootset_int = RS
for k1, a1 in A1.items():
    for k2, a2 in A2.items():
        G = a1 + a2          # row j = g(e_j) in node coordinates
        Gi = np.rint(G).astype(np.int64)
        if np.abs(G - Gi).max() > 1e-8: continue
        if all(tuple(r) in rootset_int for r in Gi):
            valid.append((k1, k2, Gi))
OUT['Q11_exchanges_found'] = len(valid)
assert len(valid) == 28800, len(valid)
# row convention: g(u) = u @ Gi ; column matrices Mg = Gi.T
def exact_maps_roots(Gi): return all(tuple(int(x) for x in (np.array(v) @ Gi)) in RS for v in R)
# sample exactness check on 40 exchanges
import random
random.seed(11)
for (k1, k2, Gi) in random.sample(valid, 40): assert exact_maps_roots(Gi)
OUT['Q11_exact_check'] = 'g(node_j) integer roots for all 28800; 40 random ones checked to send all 240 roots to roots exactly (fixed seed 11)'
# directions
CIN = np.array([[F(x) for x in row] for row in e8.CARTAN])
import sympy
Cs = sympy.Matrix(e8.CARTAN); Ci = Cs.inv()
def fund(j): return tuple(int(Ci[i, j]) for i in range(8))
fch = [0, 1, 0, F(-4, 3), 1, 0, 0, 0]       # electric charge as a form on node coefficients (charges.electric)
chv = [sum(F(int(Ci[i, j]) if False else 0) for j in range(1)) for i in range(8)]
chv = tuple(sum(F(Ci[i, j].p, Ci[i, j].q) * F(fch[j]) for j in range(8)) for i in range(8))     # the vector c with P(v,c) = Q(v)
for v in R: assert P(v, chv) == sm.charges.electric(v)
DIRS = {'the day (beta)': tuple(F(x) for x in BETA), 'the hub (omega 4)': tuple(F(x) for x in fund(3)), 'the charge direction (Q)': chv,
        "node 6's direction (omega 6)": tuple(F(x) for x in fund(5)), 'the hypercharge direction (hyper_A)': None}
fh = [0, 0, 0, F(-5, 6), 1, 0, 0, 0]
hv = tuple(sum(F(Ci[i, j].p, Ci[i, j].q) * F(fh[j]) for j in range(8)) for i in range(8))
for v in R: assert P(v, hv) == sm.charges.hyper_A(v)
DIRS['the hypercharge direction (hyper_A)'] = hv
def vscale(c, v): return tuple(c * x for x in v)
def tenw(d): return (tuple(fr(P(d, w)) for w in FW), tuple(fr(P(d, w)) for w in RWS))
# integer scaled versions for fast work: 30 * direction is an integer vector
SC = 30
Wint = np.array([[int(x * 5) for x in w] for w in FW + RWS], dtype=np.int64)         # 5*wires, integer vectors, 10 x 8
WM = Cm @ Wint.T                                                                       # 8 x 10: P(u, 5 w) = u @ WM
def tenw_int(u_int):                                                                   # u_int = SC * direction: returns 5*SC * wire values
    return tuple(int(x) for x in (np.array(u_int, dtype=np.int64) @ WM))
dir_int = {k: tuple(int(x * SC) for x in v) for k, v in DIRS.items()}
for k, v in DIRS.items(): assert all((x * SC).denominator == 1 for x in v), k
OUT['Q11_directions'] = {k: {'vector': [fr(x) for x in v], 'ten_wires': {'forces': list(tenw(v)[0]), 'room': list(tenw(v)[1])}} for k, v in DIRS.items()}
# check my directions against the atlas's table (day, hub as run 1374; node 6 is the room 0,1,1,1,-3; charge forces -1/3,-1/3,-1/3,1,0)
# the images under every exchange: the ten wires of g(d) (up to scale); keyed by exchange
def img_wires(Gi, d_int): return tenw_int(np.array(d_int) @ Gi)
allimg = {k: Counter() for k in DIRS}
rho_of = {}
for (k1, k2, Gi) in valid:
    for k, d in dir_int.items(): allimg[k][img_wires(Gi, d)] += 1
def wires_str(t, scale): return [fr(F(x, scale)) for x in t]
SCALE = 5 * SC
OUT['Q11_over_all_28800'] = {k: {'distinct_images_on_ten_wires': len(c), 'most_common_count': c.most_common(1)[0][1],
                                 'multiset_of_the_ten_values_same_for_all': len({tuple(sorted(t)) for t in c}) == 1,
                                 'multiset_of_forces_values_same_for_all': len({tuple(sorted(t[:5])) for t in c}) == 1,
                                 'multiset_of_room_values_same_for_all': len({tuple(sorted(t[5:])) for t in c}) == 1}
                              for k, c in allimg.items()}
# the atlas's exchange: reconstruct. Try g0 (1371's), s2 after g0, s2 before g0.
def matched(Mx):
    """Mx a column matrix. returns True if it is an exchange (maps roots to roots), and its action on the wires and on the two fives."""
    return maps_roots(Mx)
cands = {'g0 (run 1371 example)': X, 'mirror of node 2 after g0': S2 @ X, 'g0 after mirror of node 2': X @ S2}
def action_on_wires(Mx):
    """slot -> (sign, place) and place -> (sign, slot); wires as vectors; g(FW_i) and g(RWS_j) in terms of the other five."""
    out = {'slot_to_place': [], 'place_to_slot': []}
    for i in range(5):
        im = tuple(sum(F(int(Mx[a][b])) * FW[i][b] for b in range(8)) for a in range(8))
        hit = None
        for j in range(5):
            if im == RWS[j]: hit = ('+', j)
            if im == tuple(-x for x in RWS[j]): hit = ('-', j)
        out['slot_to_place'].append(hit)
    for j in range(5):
        im = tuple(sum(F(int(Mx[a][b])) * RWS[j][b] for b in range(8)) for a in range(8))
        hit = None
        for i in range(5):
            if im == FW[i]: hit = ('+', i)
            if im == tuple(-x for x in FW[i]): hit = ('-', i)
        out['place_to_slot'].append(hit)
    return out
ATLAS_P2S = [4, 2, 1, 0, 3]       # atlas 2.4: place 0 -> slot 4; places 1,2,3 -> slots 2,1,0; place 4 -> slot 3
STOREY5 = set(e8.storey(5))
SF = {v for v in R if (FL[v][1][0] == 'zero') or (FL[v][1] == ('set', (0, 1, 2, 3)) and RL[v][1][0] == 'set' and len(RL[v][1][1]) == 2)}
SF |= {neg(v) for v in list(SF)}
assert len(SF) == 40
OUT['Q11_second_forty_size'] = len(SF)
CAND = {}
for nm, Mx in cands.items():
    if not maps_roots(Mx): CAND[nm] = {'is_exchange': False}; continue
    a = action_on_wires(Mx)
    img5 = {apply_col(Mx, v) for v in STOREY5}
    CAND[nm] = {'is_exchange': True, 'action': {k: [list(x) if x else None for x in v] for k, v in a.items()}, 'storey5_goes_onto_second_forty': img5 == SF}
OUT['Q11_candidates_for_the_atlas_exchange'] = CAND
# all exchanges that match the atlas table (place j -> slot ATLAS_P2S[j] with any signs) and carry storey 5 onto the second forty
def row_to_col(Gi): return Gi.T
match = []
for (k1, k2, Gi) in valid:
    Mg = row_to_col(Gi)
    # g(RWS_j) = e2 FW[rho(j)]: the A2 key is (rho, e2)
    rho, e2 = k2
    if list(rho) == ATLAS_P2S:
        if {apply_col(Mg, v) for v in STOREY5} == SF: match.append((k1, k2, Gi))
OUT['Q11_exchanges_matching_atlas_table_and_storey5_onto_second_forty'] = len(match)
# pick the atlas's: the first of CAND that is an exchange with matching place_to_slot and storey5->SF; else the first of match
ATL = None; atl_name = None
for nm, Mx in cands.items():
    if CAND[nm].get('is_exchange') and CAND[nm]['storey5_goes_onto_second_forty'] and [x[1] for x in action_on_wires(Mx)['place_to_slot']] == ATLAS_P2S:
        ATL = Mx; atl_name = nm; break
if ATL is None and match:
    ATL = row_to_col(match[0][2]); atl_name = 'first of the matching exchanges in the search order (run 1371 combos do not reproduce the atlas table)'
OUT['Q11_atlas_exchange_used'] = atl_name
# its action and a few checks; the mirror (g is an involution?)
if ATL is not None:
    OUT['Q11_atlas_exchange_action_on_wires'] = {k: [list(x) for x in v] for k, v in action_on_wires(ATL).items()}
    OUT['Q11_atlas_exchange_is_involution'] = bool(np.array_equal(ATL @ ATL, np.eye(8, dtype=np.int64)))
    OUT['Q11_atlas_exchange_order'] = next(k for k in range(1, 20) if np.array_equal(np.linalg.matrix_power(ATL, k), np.eye(8, dtype=np.int64)))
    imgs = {}
    for k, d in DIRS.items():
        im = tuple(sum(F(int(ATL[a][b])) * d[b] for b in range(8)) for a in range(8))
        imgs[k] = {'image_vector': [fr(x) for x in im], 'ten_wires': {'forces': list(tenw(im)[0]), 'room': list(tenw(im)[1])}}
        # proportional to which known direction?
        prop = []
        for k2, d2 in DIRS.items():
            for c in sorted({F(1)}):
                pass
            # ratio test
            nz = [i for i in range(8) if d2[i] != 0]
            if im == tuple(F(0) for _ in range(8)): continue
            r = im[nz[0]] / d2[nz[0]] if nz else None
            if r is not None and all(im[i] == r * d2[i] for i in range(8)): prop.append((k2, fr(r)))
        imgs[k]['proportional_to'] = prop
    OUT['Q11_atlas_exchange_images'] = imgs
    # the rest: all matching exchanges give which images?
    alt = {k: Counter() for k in DIRS}
    for (k1, k2, Gi) in match:
        for k, d in dir_int.items(): alt[k][img_wires(Gi, d)] += 1
    OUT['Q11_over_exchanges_matching_atlas'] = {k: {'distinct_images': len(c), 'images': [{'forces': wires_str(t[:5], SCALE), 'room': wires_str(t[5:], SCALE), 'n': n} for t, n in c.most_common(6)]} for k, c in alt.items()}
# how the whole 28800 images the day: summary of the structure: for the day, the distinct images; count where the day's image has forces values a permutation of the room's ladder
OUT['Q11_day_image_examples_first_6_over_all_28800'] = [{'forces': wires_str(t[:5], SCALE), 'room': wires_str(t[5:], SCALE), 'n': n} for t, n in allimg['the day (beta)'].most_common(6)]
OUT['Q11_hub_image_examples_over_all_28800'] = [{'forces': wires_str(t[:5], SCALE), 'room': wires_str(t[5:], SCALE), 'n': n} for t, n in allimg['the hub (omega 4)'].most_common(6)]
# relation of the day to the hub through the exchanges: is the day's image, for every exchange, proportional to a direction?  no need.

# ================= Q12 =================
Rn = np.array(R, dtype=np.int64)
def Nrm(V): return np.einsum('ij,jk,ik->i', V, Cm, V)
def uniq(V): return np.unique(V, axis=0)
S0 = np.zeros((1, 8), dtype=np.int64)
S2 = Rn
S4 = uniq((Rn[:, None, :] + Rn[None, :, :]).reshape(-1, 8)); S4 = S4[Nrm(S4) == 4]
S6 = uniq((S4[:, None, :] + Rn[None, :, :]).reshape(-1, 8)); S6 = S6[Nrm(S6) == 6]
S8 = uniq((S6[:, None, :] + Rn[None, :, :]).reshape(-1, 8)); S8 = S8[Nrm(S8) == 8]
OUT['Q12_counts_of_E8_vectors_by_square'] = {'0': 1, '2': len(S2), '4': len(S4), '6': len(S6), '8': len(S8)}
assert (len(S4), len(S6), len(S8)) == (2160, 6720, 17520)
# in the web: level l frame a needs E8 part of square 2 + 2 l a ; check with the stack's own form on ten-vectors
def ten_vec(x, a, l):
    v8 = a + l
    return tuple(int(x[i]) + v8 * stack.DELTA[i] for i in range(8)) + (v8, l)
chk = 0
for x in S4[:50]:
    v = ten_vec(x, 1, 1); assert stack.form(stack.C10, v) == 2 and stack.level(v) == 1 and stack.frame10(v) == 1 and stack.xpart(v) == tuple(int(t) for t in x); chk += 1
for x in S6[:50]:
    v = ten_vec(x, 2, 1); assert stack.form(stack.C10, v) == 2; chk += 1
for x in S2[:50]:
    v = ten_vec(x, 0, 1); assert stack.form(stack.C10, v) == 2; chk += 1
t10 = (0,) * 9 + (1,)
assert stack.form(stack.C10, t10) == 2 and stack.level(t10) == 1 and stack.frame10(t10) == -1 and stack.xpart(t10) == (0,) * 8
OUT['Q12_web_form_checks'] = "%d ten-vectors built from (x, frame, level) have the web's length 2 by stack.form; the tenth node's own root is (x=0, frame -1, level 1)" % chk
# decompositions
def decomp(S, pairing, name):
    PR = S @ Cm @ Rn.T
    cnt = (PR == pairing).sum(axis=1)
    return Counter(int(c) for c in cnt)
d4 = decomp(S4, 2, 'S4'); d6 = decomp(S6, 3, 'S6')
# S4: x = a + b with a,b roots, (a,b)=0, from roots a with (x,a)=2: ordered count, unordered half
PR4 = S4 @ Cm @ Rn.T; PR6 = S6 @ Cm @ Rn.T; PR8 = S8 @ Cm @ Rn.T
RR = Rn @ Cm @ Rn.T
def triples_orth(S, PR):
    out = Counter()
    for i in range(len(S)):
        A = np.nonzero(PR[i] == 2)[0]
        sub = RR[np.ix_(A, A)]
        out[int((sub == 0).sum()) // 6] += 1
    return out
tr6 = triples_orth(S6, PR6)
OUT['Q12_decompositions'] = {'square 4 as a sum of two roots (necessarily orthogonal): number of unordered pairs per vector': {str(k // 2): n for k, n in sorted(Counter(int(c) for c in (PR4 == 2).sum(axis=1)).items())},
    'square 6 as a sum of two roots (pairing 1): unordered pairs per vector': {str(k // 2): n for k, n in sorted(Counter(int(c) for c in (PR6 == 3).sum(axis=1)).items())},
    'square 6 as a sum of three mutually orthogonal roots: triples per vector': {str(k): n for k, n in sorted(tr6.items())},
    'square 8: vectors that are twice a root': int(sum(1 for x in S8 if tuple(int(t) // 2 for t in x) in RS and all(int(t) % 2 == 0 for t in x))),
    'square 8 as a sum of two roots (they must be equal: twice a root)': int(((PR8 == 4).sum(axis=1) > 0).sum())}
# the square 8 vectors that are not twice a root: sums of four mutually orthogonal roots? count with a search over a root with pairing 2
def has_four_orth(S, PR, limit=None):
    c = 0; tot = 0
    for i in range(len(S) if limit is None else limit):
        A = np.nonzero(PR[i] == 2)[0]
        sub = RR[np.ix_(A, A)]
        ok = False
        # need three more orthogonal roots from A: a triple mutually orthogonal in A summing with first to x: check sum
        for a in A:
            for b in A:
                if b <= a or RR[a, b] != 0: continue
                rest = S[i] - Rn[a] - Rn[b]
                if int(rest @ Cm @ rest) == 4 and tuple(rest) not in () and (PR[i][a] == 2):
                    ok = True; break
            if ok: break
        c += ok; tot += 1
    return c, tot
dbl = [i for i in range(len(S8)) if all(int(t) % 2 == 0 for t in S8[i]) and tuple(int(t) // 2 for t in S8[i]) in RS]
OUT['Q12_decompositions']['square 8: twice a root (list size)'] = len(dbl)
# wire shapes
Bw = np.array(wires.B, dtype=np.int64)          # doubled wires of the nodes; wire values (true) = x @ B / 2
def wire_shapes(S):
    W2 = S @ Bw          # doubled wires
    c = Counter(tuple(sorted(int(abs(t)) for t in row)) for row in W2)
    return {'/'.join(str(t) for t in k): n for k, n in sorted(c.items())}
OUT['Q12_wire_shapes (sorted absolute values of the eight roof wires, doubled)'] = {'2 (roots)': wire_shapes(S2), '4': wire_shapes(S4), '6': wire_shapes(S6), '8': wire_shapes(S8)}
# labels as linear forms
def labels(S):
    PRn = S @ Cm
    c1, c2, c3 = PRn[:, 0], PRn[:, 1], PRn[:, 2]       # colour (c1,c3), weak2 = pairing with node 2
    q3 = 3 * S[:, 1] - 4 * S[:, 3] + 3 * S[:, 4]       # 3 Q (electric, reading A)
    y6 = 6 * S[:, 4] - 5 * S[:, 3]                      # 6 Y (hypercharge reading A)
    hub = S[:, 3]
    trip = [tuple(int(t) for t in r) for r in S[:, 5:8]]
    return c1, c3, c2, q3, y6, hub, trip
def dominant(a, b):
    while True:
        if a < 0: a, b = -a, a + b; continue
        if b < 0: a, b = a + b, -b; continue
        return a, b
def cdim(a, b): return (a + 1) * (b + 1) * (a + b + 2) // 2
def cname(a, b):
    d = cdim(a, b)
    base = {1: '1', 3: '3' if (a, b) == (1, 0) else '3bar', 8: '8', 6: '6' if (a, b) == (2, 0) else '6bar', 10: '10' if (a, b) == (3, 0) else '10bar', 15: '15' if (a, b) == (2, 1) else "15'", 27: '27'}.get(d)
    return base or '%d(%d,%d)' % (d, a, b)
def census(S, nm):
    c1, c3, c2, q3, y6, hub, trip = labels(S)
    colour = Counter(cname(*dominant(int(a), int(b))) for a, b in zip(c1, c3))
    colw = Counter((int(a), int(b)) for a, b in zip(c1, c3))
    charge = Counter(fr(F(int(q), 3)) for q in q3)
    weak = Counter('%s' % int(w) for w in c2)
    hyper = Counter(fr(F(int(y), 6)) for y in y6)
    hubc = Counter(int(h) for h in hub)
    combos = Counter((cname(*dominant(int(a), int(b))), fr(F(int(q), 3))) for a, b, q in zip(c1, c3, q3))
    return {'charge Q': dict(sorted(charge.items(), key=lambda kv: F(kv[0]))), 'colour size (the smallest colour multiplet holding the weight)': dict(sorted(colour.items())),
            'weak2 (twice T3)': dict(sorted(weak.items(), key=lambda kv: int(kv[0]))), 'hypercharge Y': dict(sorted(hyper.items(), key=lambda kv: F(kv[0]))),
            'hub level': dict(sorted(hubc.items())), 'colour size x charge': {'%s | Q=%s' % k: n for k, n in sorted(combos.items(), key=lambda kv: (kv[0][0], F(kv[0][1])))}}
CEN = {'roots (square 2)': census(S2, 'S2'), 'square 4': census(S4, 'S4'), 'square 6': census(S6, 'S6'), 'square 8': census(S8, 'S8')}
OUT['Q12_label_census'] = CEN
# new kinds: values that appear in S4/S6/S8 and in no root
def kinds(cen, key): return set(cen[key])
NEW = {}
for key in ('charge Q', 'colour size (the smallest colour multiplet holding the weight)', 'weak2 (twice T3)', 'hypercharge Y', 'hub level'):
    base = kinds(CEN['roots (square 2)'], key)
    NEW[key] = {'in_roots': sorted(base, key=lambda s: (len(str(s)), str(s))), 'new_in_square_4': sorted(kinds(CEN['square 4'], key) - base, key=lambda s: (len(str(s)), str(s))),
                'new_in_square_6': sorted(kinds(CEN['square 6'], key) - base, key=lambda s: (len(str(s)), str(s))), 'new_in_square_8': sorted(kinds(CEN['square 8'], key) - base, key=lambda s: (len(str(s)), str(s)))}
base = set(CEN['roots (square 2)']['colour size x charge'])
NEW['colour size x charge (pairs)'] = {k: sorted(set(CEN[s]['colour size x charge']) - base) for k, s in (('new_in_square_4', 'square 4'), ('new_in_square_6', 'square 6'), ('new_in_square_8', 'square 8'))}
OUT['Q12_new_kinds'] = NEW
# the copies: which triples on nodes 6,7,8 (the copy/ten/one address) the sums carry
def triple_census(S):
    c = Counter(tuple(int(t) for t in r) for r in S[:, 5:8]); return len(c)
OUT['Q12_triples_on_nodes_678_distinct'] = {'2': triple_census(S2), '4': triple_census(S4), '6': triple_census(S6), '8': triple_census(S8)}
# the two addresses: forces' five and room's five on the sums: classes mod 5 (kf,kr), and the shapes of the integer parts
FWa5 = np.array([[int(x * 5) for x in w] for w in FW], dtype=np.int64); RWa5 = np.array([[int(x * 5) for x in w] for w in RWS], dtype=np.int64)
def addresses(S):
    fw = (S @ Cm @ FWa5.T)       # 5 x wire value
    rw = (S @ Cm @ RWa5.T)
    kf = Counter(); shapes_f = Counter(); shapes_r = Counter(); kfkr = Counter(); maxf = 0; maxr = 0
    for a, b in zip(fw, rw):
        kfv = int((-a[0]) % 5); krv = int((-b[0]) % 5)
        ia = tuple(int((x + kfv) // 5) for x in a); ib = tuple(int((x + krv) // 5) for x in b)
        assert all((x + kfv) % 5 == 0 for x in a) and all((x + krv) % 5 == 0 for x in b)
        kfkr[(kfv, krv)] += 1
        shapes_f[tuple(sorted(ia))] += 1; shapes_r[tuple(sorted(ib))] += 1
        maxf = max(maxf, max(abs(x) for x in ia)); maxr = max(maxr, max(abs(x) for x in ib))
    return {'class (k on forces, k on room) -> count': {str(k): n for k, n in sorted(kfkr.items())}, 'distinct shapes of the forces five (sorted integer parts)': len(shapes_f),
            'distinct shapes of the room five': len(shapes_r), 'largest wire entry forces/room': [maxf, maxr],
            'forces shapes (first 8 by count)': [[list(k), n] for k, n in shapes_f.most_common(8)]}
OUT['Q12_addresses'] = {'roots': addresses(S2), 'square 4': addresses(S4), 'square 6': addresses(S6), 'square 8': addresses(S8)}
# how a square-4 vector's two roots sit on the labels: pairs of roots that sum to it: charge of the two (sum), colour of the two: kinds of pairs
def pair_kinds_S4():
    cnt = Counter()
    for a in R:
        for b in R:
            if a < b and P(a, b) == 0:
                s = tuple(x + y for x, y in zip(a, b))
                qa = sm.charges.electric(a); qb = sm.charges.electric(b)
                cnt[(tuple(sorted([(cname(*dominant(*sm.charges.colour(a)))), cname(*dominant(*sm.charges.colour(b)))])), tuple(sorted([fr(qa), fr(qb)])))] += 1
    return cnt
pk = pair_kinds_S4()
OUT['Q12_square4_as_pairs_of_roots_unordered_pairs_by_colour_sizes_and_charges'] = {'%s | Q=%s' % k: n for k, n in sorted(pk.items(), key=lambda kv: (-kv[1], str(kv[0])))}
OUT['Q12_square4_pairs_total'] = sum(pk.values())
# charge 2 and colour six: example decompositions
ex = {}
c1, c3, c2, q3, y6, hub, trip = labels(S4)
for i in range(len(S4)):
    q = F(int(q3[i]), 3); cn = cname(*dominant(int(c1[i]), int(c3[i])))
    if q == 2 and 'q2' not in ex:
        a = [r for r in R if P(S4[i], r) == 2][0]
        ex['q2'] = {'vector': [int(t) for t in S4[i]], 'roots': [list(a), [int(t) - u for t, u in zip(S4[i], a)]]}
    if cn == '6' and 'six' not in ex:
        a = [r for r in R if P(S4[i], r) == 2][0]
        ex['six'] = {'vector': [int(t) for t in S4[i]], 'roots': [list(a), [int(t) - u for t, u in zip(S4[i], a)]], 'colour_weight': [int(c1[i]), int(c3[i])]}
OUT['Q12_examples'] = ex
# which colours of the two roots make a colour six: (3,3) with same colour; and what charge 2 needs: two charge-1 roots
# the frame structure of the web by (level, frame): counts, from the E8 squares, versus the formula
rows = {}
for l in range(0, 4):
    for a in range(-2, 4):
        n = 2 + 2 * l * a
        cnt = None
        if n == 0: cnt = 1
        elif n > 0 and n <= 8: cnt = {2: 240, 4: 2160, 6: 6720, 8: 17520}.get(n)
        rows['level %d frame %d' % (l, a)] = {'E8 part square': n, 'roots': cnt if n >= 0 else 0, 'formula': stack.roots_at(l, a)}
OUT['Q12_web_counts_by_level_and_frame'] = rows
assert all((r['roots'] == r['formula']) for r in rows.values() if r['roots'] is not None)

# ================= half-way =================
# web form: (v,w) = (x,y) - (a_v l_w + a_w l_v); vectors (x, frame, level)
def wf(v, w): return P(v[0], w[0]) - (v[1] * w[2] + w[1] * v[2])
DEL = ((0,) * 8, 1, 0); TEN = ((0,) * 8, -1, 1)
assert wf(TEN, TEN) == 2 and wf(DEL, DEL) == 0 and wf(DEL, TEN) == -1
lvl1_f0 = [(r, 0, 1) for r in R]
lvl0 = lambda n: [(r, n, 0) for r in R]
def refl(t, v):
    c = wf(v, t); return (tuple(a - c * b for a, b in zip(v[0], t[0])), v[1] - c * t[1], v[2] - c * t[2])
img = {refl(TEN, v) for v in lvl0(1)}
HW = {}
HW['level 1 frame 0 (240) = the mirror in the tenth root of the 240 at level 0 frame 1'] = (img == set(lvl1_f0))
HW['each level 0 root at frame n pairs 0 with the null direction (a frame line); each level 1 root pairs -1; level l pairs -l'] = all(wf(v, DEL) == -v[2] for v in lvl1_f0 + lvl0(3))
HW['tenth root = the level 1 frame -1 root: its sum with a frame-1 root (alpha, 1, 0) is the level 1 frame 0 root (alpha, 0, 1)'] = all((tuple(a + b for a, b in zip(r, TEN[0])), 1 + TEN[1], TEN[2]) == (r, 0, 1) for r in R)
# incidence: pairings of a level-1 frame-0 root with the 240 at level 0, frames -1, 0, 1, 2
INC = {}
r0 = (R[0], 0, 1)
for n in (-2, -1, 0, 1, 2, 3):
    INC['frame %d' % n] = dict(sorted(Counter(wf(r0, v) for v in lvl0(n)).items()))
HW['pairings of one level-1 frame-0 root with the 240 at level 0 frame n'] = INC
# the midpoint of a root at frame n and one at frame n+1: is it ever a lattice vector? (v1+v2) in 2*lattice requires x1+x2 even in the E8 lattice and (2n+1) even: never.
def in_2E8(x):
    # x in 2*E8 lattice iff x/2 has integer node coordinates (E8 lattice = root lattice = integer node coordinates)
    return all(t % 2 == 0 for t in x)
mid = 0
for a in R:
    for b in R:
        if in_2E8(tuple(x + y for x, y in zip(a, b))): mid += 1
HW['pairs (root at frame n, root at frame n+1) whose half-sum has whole E8 part'] = mid      # these are b = -a and b = a: 480
HW['of them with whole frame (2n+1 even)'] = 0
HW['reading'] = 'the frame of a web vector is a whole number; the half-sum of two vectors at neighbouring frames has frame n + 1/2 and is never a lattice vector'
# what sits at a distance of one frame step: roots at level 1 frame -1,0,1,2 and their counts; relation to level 0: the sum of two level-0 roots at frames n, m with pairing -1 is a root at frame n+m (level 0)
# the sum of a level-0 root at frame n and one at frame n+1: how many are roots, how many are of each length
lens = Counter()
for a in R:
    for b in R:
        lens[P(a, b)] += 1
HW['sum of a root at frame n and a root at frame n+1 (level 0): length 4+2(a,b) by pairing (a,b): number of ordered pairs'] = {str(k): v for k, v in sorted(lens.items())}
OUT['Q12_between_frames'] = {k: (v if not isinstance(v, dict) else v) for k, v in HW.items()}
# level-1 vectors as the tenth root plus level-0 vectors: level 1 frame a (x,a,1) = TEN + (x, a+1, 0): a level-0 vector of square N(x) at frame a+1
OUT['Q12_level1_is_tenth_root_plus_level0_vector'] = 'by the form: (x, a, 1) = (x, a+1, 0) + (0, -1, 1); the level-0 vector (x, a+1, 0) has length N(x) and is a sum of two (square 4) or two/three (square 6) level-0 roots at any frames adding to a+1'

# ================= additions (same round) =================
# (a) scans for the ten chi of the twenty and the six carriers: does any root's own shift single out one pair?
def singled_general(vals):
    groups = defaultdict(list)
    for p, v in vals.items(): groups[v].append(p)
    one = [g[0] for g in groups.values() if len(g) == 1]
    return (one[0] if (len(groups) == 2 and len(one) == 1) else None), sorted(len(g) for g in groups.values())
sc20 = Counter(); scCar = Counter()
for g in R:
    s1, shape = singled_general({p: P(NEUT[p], g) for p in NEUT}); sc20[(str(s1), tuple(shape))] += 1
    s2, shape2 = singled_general({p: P(CAR[p], g) for p in PLACES14}); scCar[(str(s2), tuple(shape2))] += 1
OUT['Q10_scan_twenty_ten_pairs_by_group_sizes_of_equal_moves'] = {'%s | group sizes %s' % k: n for k, n in sorted(sc20.items(), key=lambda kv: -kv[1])}
OUT['Q10_scan_carriers_by_group_sizes_of_equal_moves'] = {'%s | group sizes %s' % k: n for k, n in sorted(scCar.items(), key=lambda kv: -kv[1])}
# (b) by hand, checked: for ANY shift, the six neutral moves are K + c_j + c_k (j<k in 1..4); a single pair differing from five alike is impossible
# exhaustive check on small room wires c (sum zero over the five places, entries -6..6) that no c singles out a pair of {1..4}
imp = 0; tested = 0
rng = range(-6, 7)
for c1 in rng:
    for c2 in rng:
        for c3 in rng:
            for c4 in rng:
                c0 = -(c1 + c2 + c3 + c4)
                if abs(c0) > 12: continue
                tested += 1
                s1, sh = singled_general({p: c1 * (p[0] == 1) + c2 * (p[0] == 2) + c3 * (p[0] == 3) + 0 for p in PLACES14}) if False else (None, None)
                cc = {1: c1, 2: c2, 3: c3, 4: c4}
                s1, sh = singled_general({p: cc[p[0]] + cc[p[1]] for p in PLACES14})
                if s1 is not None: imp += 1
OUT['Q10_no_room_wires_single_out_a_pair'] = {'tested_room_wire_vectors (entries -6..6 on places 1..4)': tested, 'singling_out_one_pair_of_places_1_to_4': imp,
    'by hand': 'if c_j+c_k is alike on five of the six pairs then the five equations force all c alike among places 1..4 (c_1+c_2=c_1+c_3=c_1+c_4 gives c_2=c_3=c_4, then c_1+c_2=c_2+c_3 gives c_1=c_3), so the sixth pair is alike too'}
# which matchings (the three splits of four places in two pairs) a shift can tell apart from the rest: theta does (12|34 moved by 0, 13,23 by +1, 14,24 by -1)
# (c) the atlas exchange g, its inverse, and the swap through the table
if ATL is not None:
    Gm = np.array(ATL, dtype=np.int64)
    Ginv = np.rint(np.linalg.inv(Gm.astype(float))).astype(np.int64)
    assert np.array_equal(Gm @ Ginv, np.eye(8, dtype=np.int64))
    rho_t = [4, 2, 1, 0, 3]      # place j -> slot rho(j), sign minus (checked in the action table above)
    act = action_on_wires(ATL)
    assert [x[1] for x in act['place_to_slot']] == rho_t and all(x[0] == '-' for x in act['place_to_slot']) and all(x == ('+', i) for i, x in enumerate(act['slot_to_place']))
    def vec_of_wires(f, r):
        return tuple(sum(F(f[i]) * FW[i][a] for i in range(5)) + sum(F(r[i]) * RWS[i][a] for i in range(5)) for a in range(8))
    def swap_through_table(f, r):
        f2 = [None] * 5; r2 = [None] * 5
        for j in range(5):
            f2[rho_t[j]] = -F(r[j])          # slot rho(j) receives minus the room's place j
            r2[j] = -F(f[rho_t[j]])          # place j receives minus the forces' slot rho(j)
        return tuple(f2), tuple(r2)
    TAB = {}
    for k, d in DIRS.items():
        f = tuple(F(P(d, w)) for w in FW); r = tuple(F(P(d, w)) for w in RWS)
        gd = tuple(sum(F(int(Gm[a][b])) * d[b] for b in range(8)) for a in range(8))
        gid = tuple(sum(F(int(Ginv[a][b])) * d[b] for b in range(8)) for a in range(8))
        f2, r2 = swap_through_table(f, r)
        sw = vec_of_wires(f2, r2)
        def descr(u): return {'ten_wires': {'forces': [fr(P(u, w)) for w in FW], 'room': [fr(P(u, w)) for w in RWS]}, 'length_squared': fr(P(u, u)), 'is_E8_lattice_vector': all(F(x).denominator == 1 for x in u),
                              'dynkin_labels': [fr(P(u, e8.node(j))) for j in range(8)]}
        TAB[k] = {'the direction': descr(d), 'g (room to forces by the atlas table; forces slot i to place i)': descr(gd), 'g inverse (forces to room by the atlas table)': descr(gid),
                  'swap through the table (both fives exchanged by place j <-> slot rho(j), minus sign)': descr(sw)}
    OUT['Q11_table_atlas_exchange'] = TAB
    OUT['Q11_atlas_exchange_matrix_rows_g(node_j)'] = [[int(x) for x in row] for row in Gm.T]
# (d) over all 28800: the images up to a sign on each five: how many distinct shapes
sig = {k: Counter() for k in DIRS}
for (k1, k2, Gi) in valid:
    for k, d in dir_int.items():
        t = img_wires(Gi, d); f = tuple(sorted(abs(x) for x in t[:5])); r = tuple(sorted(abs(x) for x in t[5:]))
        sig[k][(f, r)] += 1
OUT['Q11_shapes_over_all_28800_up_to_sign_and_order_of_each_five'] = {k: {'distinct': len(c), 'examples': [{'forces_abs_sorted': wires_str(f, SCALE), 'room_abs_sorted': wires_str(r, SCALE), 'n': n} for (f, r), n in c.most_common(3)]} for k, c in sig.items()}
# (e) full check of the web counts
for x in S4: 
    v = ten_vec(x, 1, 1); assert stack.form(stack.C10, v) == 2
for x in S6:
    v = ten_vec(x, 2, 1); assert stack.form(stack.C10, v) == 2
    v = ten_vec(x, 1, 2); assert stack.form(stack.C10, v) == 2
OUT['Q12_full_check'] = 'all 2160 square-4 vectors at (frame 1, level 1) and all 6720 square-6 vectors at (frame 2, level 1) and (frame 1, level 2) have the web length 2 by stack.form'
json.dump(OUT, open('sims/run1381/results.json', 'w'), indent=1, default=str)
print('done')
