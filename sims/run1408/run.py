"""run1408: a read-off: what is kept and what persists. An atlas run, exact, seconds.
Run from the repo root:  .venv/bin/python sims/run1408/run.py   (writes sims/run1408/results.json)
PUT IN: E8 and the tower's order of its nodes; the closing node as the ninth, the tenth on the ninth;
coordinates of tower/stack.py (E8 part x, frame = count on the closing node less count on the tenth,
level = count on the tenth); the names of the labels (tower/charges.py: colour, weak, hypercharge
reading A, the charge); the copies as tower/standard_model.LAB; the step as the uncut half-steps, F first
(run 1404). Whole numbers and fractions only. No gates, no lattice, no measurements."""
import sys, json, random
sys.path.insert(0, '.')
from fractions import Fraction as Fr
from collections import Counter
import sympy as sp
from tower import e8, stack, charges

random.seed(1408)
C10, C9, MARKS, TH = stack.C10, stack.C9, stack.DELTA, e8.THETA
OUT = {}
ROOTS = list(e8.ROOTS)
ZERO = (0,) * 8


def pr(a, b): return sum(a[i] * e8.CARTAN[i][j] * b[j] for i in range(8) for j in range(8))
def q(x): return pr(x, x)
def add(a, b): return tuple(p + r for p, r in zip(a, b))
def sub(a, b): return tuple(p - r for p, r in zip(a, b))
def scl(c, a): return tuple(c * p for p in a)
def form(v, w=None): return stack.form(C10, v, w)
def vec(x, n, l):
    c = n + l
    return tuple(x[i] + c * MARKS[i] for i in range(8)) + (c, l)
def xnl(v): return (stack.xpart(v), stack.frame10(v), stack.level(v))
def mir(i, v): return stack.mirror(C10, i, v)
def mir_root(r, v):
    p = form(v, r)
    return tuple(a - p * b for a, b in zip(v, r))
def place(x): return vec(x, q(x) // 2 - 1, 1)
def fs(x): return str(x)


N4 = sorted({add(r, s) for r in ROOTS for s in ROOTS if pr(r, s) == 0})
N6 = sorted({add(r, s) for r in ROOTS[:60] for s in N4[:400] if q(add(r, s)) == 6})
assert len(N4) == 2160

# ============================================================== 1. THE LABELS AS DIRECTIONS (P1)
o = OUT['1_labels'] = {}
Cm = sp.Matrix(e8.CARTAN)
Ci = Cm.inv()
def dual(f):                      # the vector D with  pair(D, v) = sum f_i v_i
    return tuple(Ci * sp.Matrix([sp.Rational(Fr(a).numerator, Fr(a).denominator) for a in f]))
def prq(a, b): return sum(sp.Rational(a[i]) * e8.CARTAN[i][j] * sp.Rational(b[j]) for i in range(8) for j in range(8))
N = [e8.node(j) for j in range(8)]
LAB = {
    'colour (node 1)': tuple(N[0]),
    'colour (node 3)': tuple(N[2]),
    'weak': dual(charges.FORMS['weak'][1]),
    'hypercharge': dual(charges.FORMS['hyper_A'][1]),
    'room (node 6)': tuple(N[5]),
    'room (node 7)': tuple(N[6]),
    'room (node 8)': tuple(N[7]),
    'room (closing node)': tuple(-c for c in TH),
}
DQ = dual(charges.FORMS['electric'][1])
assert all(prq(DQ, r) == charges.electric(r) for r in ROOTS)
assert all(prq(LAB['weak'], r) == charges.weak(r) and prq(LAB['hypercharge'], r) == charges.hyper_A(r) for r in ROOTS)
names = list(LAB)
G = sp.Matrix(8, 8, lambda i, j: prq(LAB[names[i]], LAB[names[j]]))
o['gram_of_the_eight_labels'] = [[fs(G[i, j]) for j in range(8)] for i in range(8)]
o['eight_labels_independent'] = G.det() != 0
o['forces_four_at_right_angles_to_rooms_four'] = all(G[i, j] == 0 for i in range(4) for j in range(4, 8))
o['label_vectors'] = {k: [fs(c) for c in v] for k, v in LAB.items()}
o['charge_vector'] = [fs(c) for c in DQ]
o['charge_is_weak_plus_hypercharge'] = all(DQ[i] == LAB['weak'][i] + LAB['hypercharge'][i] for i in range(8))
EXTRA = {'the charge (weak + hypercharge)': DQ}

# ---- which of the ten mirrors keep which number, for one thing (P2)
mirror_roots_x = N + [tuple(-c for c in TH)]            # E8 parts of the nine roots
def kept_by(D):
    return [bool(prq(D, r) == 0) for r in mirror_roots_x]
tab = {}
for k, D in list(LAB.items()) + list(EXTRA.items()):
    tab[k] = {'kept_by_mirrors_of_nodes_1_to_8_then_closing': kept_by(D), 'kept_by_tenth': True}
# sample check on web roots: the formula against the mirrors themselves
SAMP = [vec(r, m, 0) for r in random.sample(ROOTS, 20) for m in (-1, 0, 2)] + [place(x) for x in [ZERO] + random.sample(ROOTS, 10) + random.sample(N4, 10)] \
     + [vec(r, 0, 2) for r in random.sample(ROOTS, 6)] + [vec(r, 0, -1) for r in random.sample(ROOTS, 6)]
assert all(form(v) == 2 for v in SAMP)
ok = True
for k, D in list(LAB.items()) + list(EXTRA.items()):
    for i in range(10):
        kept = all(prq(D, xnl(mir(i, v))[0]) == prq(D, xnl(v)[0]) for v in SAMP)
        want = tab[k]['kept_by_mirrors_of_nodes_1_to_8_then_closing'][i] if i < 9 else True
        ok = ok and (kept == want)
o['label_kept_iff_mirror_root_at_right_angles__checked_on_samples'] = ok
tab['frame'] = {'kept_by_mirrors_of_nodes_1_to_8_then_closing':
                [all(xnl(mir(i, v))[1] == xnl(v)[1] for v in SAMP) for i in range(9)],
                'kept_by_tenth': all(xnl(mir(9, v))[1] == xnl(v)[1] for v in SAMP)}
tab['level'] = {'kept_by_mirrors_of_nodes_1_to_8_then_closing':
                [all(xnl(mir(i, v))[2] == xnl(v)[2] for v in SAMP) for i in range(9)],
                'kept_by_tenth': all(xnl(mir(9, v))[2] == xnl(v)[2] for v in SAMP)}
o['closing_mirror_frame_rule__frame_plus_x_theta_plus_level'] = all(
    xnl(mir(8, v))[1] == xnl(v)[1] + pr(xnl(v)[0], TH) + xnl(v)[2] for v in SAMP)
o['tenth_swaps_level_and_frame_keeps_x'] = all(
    xnl(mir(9, v)) == (xnl(v)[0], xnl(v)[2], xnl(v)[1]) for v in SAMP)
o['which_mirror_keeps_which'] = tab

# ---- every coordinate adds in a meeting
cnt = 0; allsum = True
for a in ROOTS:
    for b in ROOTS:
        if pr(a, b) == -1:
            cnt += 1
            s = add(vec(a, 2, 0), vec(b, -5, 0))
            allsum = allsum and form(s) == 2 and xnl(s) == (add(a, b), -3, 0)
o['stack_meetings_ordered_pairs_a_frame_pair'] = cnt
o['stack_meeting_sum_is_a_thing_with_all_ten_numbers_added'] = allsum
# web: a meeting of two roots at any levels: the sum is a root and the ten numbers add
webroots = SAMP + [place(x) for x in N6[:40]]
wm = 0; wok = True
for v in webroots:
    for w in webroots:
        if form(v, w) == -1:
            wm += 1
            s = add(v, w)
            wok = wok and form(s) == 2 and xnl(s) == (add(xnl(v)[0], xnl(w)[0]), xnl(v)[1] + xnl(w)[1], xnl(v)[2] + xnl(w)[2])
o['web_meetings_checked'] = wm
o['web_meeting_sum_is_a_root_with_all_ten_numbers_added'] = wok
# a mirror in a thing g changes v by (pairing) times g: left alone exactly at pairing nought
o['mirror_in_a_thing_adds_minus_pairing_times_it'] = all(
    mir_root(g, v) == sub(v, scl(form(v, g), g)) for v in webroots[:30] for g in webroots[:30])
alone = Counter()
v0 = vec(TH, 0, 0)
for r in ROOTS:
    alone[form(v0, vec(r, 0, 0))] += 1
o['stack_thing_against_the_240_of_a_frame__pairing_counts'] = {str(k): alone[k] for k in sorted(alone)}

# ============================================================== 2. HEAVY AND LIGHT COUNTS (P3)
o = OUT['2_counts_of_heavy_and_light'] = {}
COP = [(1, 0, 0), (1, 1, 0), (1, 1, 1), (-3, -2, -1)]
copies = [[r for r in ROOTS if (r[5], r[6], r[7]) == t] for t in COP]
o['copy_sizes'] = [len(c) for c in copies]
def kind(r):
    col = charges.colour(r) != (0, 0)
    wk = charges.weak(r) != 0
    return ('quark' if wk else 'quark conjugate') if col else ('lepton' if wk else 'lepton conjugate')
o['kinds_in_each_copy'] = [dict(Counter(kind(r) for r in c)) for c in copies]
o['charges_in_first_copy'] = sorted([(kind(r), fs(charges.electric(r))) for r in copies[0]])
Bv = {'quark': sp.Rational(1, 3), 'quark conjugate': sp.Rational(-1, 3), 'lepton': 0, 'lepton conjugate': 0}
Lv = {'quark': 0, 'quark conjugate': 0, 'lepton': 1, 'lepton conjugate': -1}
def solvable(rootsel, val):
    A = sp.Matrix([list(r) for r in rootsel]); b = sp.Matrix([val(r) for r in rootsel])
    return A.rank() == A.row_join(b).rank()
for nm, sel in (('one copy', copies[0]), ('the three copies', copies[0] + copies[1] + copies[2]), ('all four copies', sum(copies, []))):
    o[nm] = {
        'heavy count alone is a direction': solvable(sel, lambda r: Bv[kind(r)]),
        'light count alone is a direction': solvable(sel, lambda r: Lv[kind(r)]),
        'heavy less light is a direction': solvable(sel, lambda r: Bv[kind(r)] - Lv[kind(r)]),
        'heavy plus light is a direction': solvable(sel, lambda r: Bv[kind(r)] + Lv[kind(r)]),
        'three heavy plus light is a direction': solvable(sel, lambda r: 3 * Bv[kind(r)] + Lv[kind(r)]),
        'one on every member (a count of members) is a direction': solvable(sel, lambda r: 1),
    }
o['bl3_reads_three_times_heavy_less_light_on_the_copies'] = {
    'three copies': all(charges.bl3(r) == 3 * (Bv[kind(r)] - Lv[kind(r)]) for c in copies[:3] for r in c),
    'fourth copy': all(charges.bl3(r) == 3 * (Bv[kind(r)] - Lv[kind(r)]) for r in copies[3])}
o['bl3_values_by_kind'] = {str(i): sorted({(kind(r), int(charges.bl3(r))) for r in copies[i]}) for i in range(4)}
n6dir = dual((0, 0, 0, 0, 0, 1, 0, 0))    # reads the count on node 6
o['count_on_node_6__values_on_copies'] = [sorted({r[5] for r in c}) for c in copies]

# ============================================================== 3. SHIFTS ON THE WEB (P4, P8)
o = OUT['3_shifts'] = {}
def shift_root(b, v):            # mirror in (b, level 0, frame 0), then in (b, level 0, frame 1)   (CRY-049)
    return mir_root(vec(b, 1, 0), mir_root(vec(b, 0, 0), v))
def shift(u_roots, v):
    for b in u_roots: v = shift_root(b, v)
    return v
def rule(u, v, sg):
    x, n, l = xnl(v)
    return (add(x, scl(sg * l, u)), n + sg * pr(x, u) + l * q(u) // 2, l)
sgs = {sg for sg in (1, -1) if all(xnl(shift_root(b, v)) == rule(b, v, sg) for b in ROOTS[:40] for v in SAMP)}
o['shift_by_a_root_rule__x_plus_s_level_u__frame_plus_s_x_u_plus_level_half_square'] = sorted(sgs)
sg = sorted(sgs)[0] if sgs else None
a_, b_ = ROOTS[3], ROOTS[77]
o['two_shifts_add'] = all(xnl(shift([a_, b_], v)) == rule(add(a_, b_), v, sg) for v in SAMP) if sg else None
o['two_shifts_commute'] = all(shift([a_, b_], v) == shift([b_, a_], v) for v in SAMP)
o['shift_keeps_level'] = all(xnl(shift_root(b, v))[2] == xnl(v)[2] for b in ROOTS[:40] for v in SAMP)
o['shift_keeps_the_frame_step'] = all(shift_root(b, vec(ZERO, 1, 0)) == vec(ZERO, 1, 0) for b in ROOTS)
o['shift_moves_the_level_step_to'] = [list(map(int, xnl(shift_root(ROOTS[0], vec(ZERO, 0, 1)))[0])), xnl(shift_root(ROOTS[0], vec(ZERO, 0, 1)))[1:]]
def swapped(b, v): return mir(9, shift_root(b, mir(9, v)))
o['swapped_shift_rule__x_plus_s_frame_u__level_plus_s_x_u_plus_frame_half_square__frame_kept'] = all(
    xnl(swapped(b, v)) == (add(xnl(v)[0], scl(sg * xnl(v)[1], b)), xnl(v)[1], xnl(v)[2] + sg * pr(xnl(v)[0], b) + xnl(v)[1]) for b in ROOTS[:40] for v in SAMP) if sg else None
# pairings with the two steps: level and frame as pairings
FS, LS = vec(ZERO, 1, 0), vec(ZERO, 0, 1)
o['level_is_minus_pairing_with_the_frame_step'] = all(form(v, FS) == -xnl(v)[2] for v in SAMP)
o['frame_is_minus_pairing_with_the_level_step'] = all(form(v, LS) == -xnl(v)[1] for v in SAMP)
# on the stack: the frames a shift by u moves a thing = its pairing with u = the label along u
o['on_the_stack_shift_by_u_moves_frames_by_s_x_u_and_keeps_x'] = all(
    xnl(shift_root(b, vec(r, 0, 0))) == (r, sg * pr(r, b), 0) for b in ROOTS[:40] for r in ROOTS) if sg else None
# tilts
def tilt(v):
    x, n, l = xnl(v); return tuple(Fr(c, l) for c in x)
offs = [v for v in SAMP if xnl(v)[2] != 0]
o['shift_adds_the_same_u_to_every_tilt'] = all(tilt(shift_root(b_, v)) == tuple(t + sg * c for t, c in zip(tilt(v), b_)) for v in offs) if sg else None
o['one_frame_on_for_all__keeps_stack_pairings'] = all(form(add(v, FS), add(w, FS)) == form(v, w) for v in SAMP[:60] for w in SAMP[:60])
o['one_frame_on_for_all__keeps_web_pairings'] = all(form(add(v, FS), add(w, FS)) == form(v, w) for v in SAMP for w in SAMP)

# ============================================================== 4. FREQUENCY (P5, P6)
o = OUT['4_frequency'] = {}
def nine(v, order):
    for i in order: v = stack.mirror(C9, i, v)
    return v
ORDERS = {'the tower numbering (1 to 8, then the closing node)': [0, 1, 2, 3, 4, 5, 6, 7, 8],
          'out from the hub': [3, 2, 1, 4, 0, 5, 6, 7, 8],
          'the half-steps, F first (closing, 7, 5, 2, 3; then 8, 6, 4, 1)': [8, 6, 4, 1, 2, 7, 5, 3, 0]}
for nm, order in ORDERS.items():
    d = {}
    fday = {}
    rate_ok = True
    rings = Counter()
    for r in ROOTS:
        v = stack.of_pair(r, 0)
        k = 0; w = v
        while True:
            w = nine(w, order); k += 1
            if stack.w_of(w) == r: break
        ell, drift = k, stack.frame_of(w)
        w = v
        for _ in range(30): w = nine(w, order)
        assert stack.w_of(w) == r
        fday[r] = stack.frame_of(w)
        rate_ok = rate_ok and (Fr(30 * drift, ell) == fday[r])
        rings[(ell, drift)] += 1
    beta = tuple(Ci * sp.Matrix([fday[tuple(n)] for n in N]))
    d['day_vector'] = [fs(c) for c in beta]
    d['day_vector_square'] = fs(prq(beta, beta))
    d['frames_a_day_is_the_pairing_with_it_for_all_240'] = all(prq(beta, r) == fday[r] for r in ROOTS)
    d['thirty_times_frames_a_turn_is_frames_a_day_for_all_240'] = rate_ok
    d['names_by_ring_length_and_drift'] = {f'{k[0]},{k[1]}': v for k, v in sorted(rings.items())}
    d['frames_a_day_counts'] = {str(k): v for k, v in sorted(Counter(fday.values()).items())}
    d['frames_a_day_adds_in_every_meeting'] = all(fday[add(a, b)] == fday[a] + fday[b] for a in ROOTS for b in ROOTS if pr(a, b) == -1)
    d['a_thing_and_its_opposite_have_opposite_rates'] = all(fday[tuple(-c for c in r)] == -fday[r] for r in ROOTS)
    # decompose: charge part + colour part + room part + what is left
    colv = [LAB['colour (node 1)'], LAB['colour (node 3)']]
    roomv = [LAB[k] for k in names[4:]]
    def project(vs, b):
        Gm = sp.Matrix(len(vs), len(vs), lambda i, j: prq(vs[i], vs[j]))
        co = Gm.inv() * sp.Matrix([prq(v, b) for v in vs])
        return tuple(sum(co[i] * vs[i][k] for i in range(len(vs))) for k in range(8))
    cpart, rpart = project(colv, beta), project(roomv, beta)
    for cname, Dq in (('the put-in charge', DQ), ('the other charge-shaped direction (node 2 mirror of it)', tuple(sp.Rational(c) for c in e8.mirror_node(1, tuple(DQ))) if False else None)):
        if Dq is None:
            # mirror of node 2 on a fractional vector
            p = prq(DQ, N[1]); Dq = tuple(DQ[i] - p * N[1][i] for i in range(8))
        a = prq(beta, Dq) / prq(Dq, Dq)
        left = tuple(beta[i] - a * Dq[i] - cpart[i] - rpart[i] for i in range(8))
        d[cname] = {'coefficient_on_its_direction': fs(a), 'times_square_of_direction': fs(a * prq(Dq, Dq)),
                    'left_over_square': fs(prq(left, left)),
                    'frames_a_day_as_multiple_of_this_charge': fs(a) if prq(left, left) == 0 else None}
        if prq(left, left) == 0:
            mult = a
            d[cname]['formula_holds_for_all_240__fday_eq_mult_charge_plus_colour_rung_plus_room_rung'] = all(
                fday[r] == mult * prq(Dq, r) + prq(cpart, r) + prq(rpart, r) for r in ROOTS)
            d[cname]['colour_rungs'] = sorted({fs(prq(cpart, r)) for r in ROOTS}, key=lambda s: Fr(s))
            d[cname]['room_rungs'] = sorted({fs(prq(rpart, r)) for r in ROOTS}, key=lambda s: Fr(s))
    d['squares_charge_colour_room'] = [fs(prq(cpart, cpart)), fs(prq(rpart, rpart))]
    o[nm] = d
# off the stack: frames a day is not kept; it grows by thirty times the level a day
T = (1, 0, 0, 3, 0, 2, 0, 1)
def half(nodes, v):
    for i in nodes: v = mir(i, v)
    return v
def D9(v): return half([7, 5, 3, 0], half([8, 6, 4, 1, 2], v))
def day(v):
    for _ in range(30): v = D9(v)
    return v
sT = {s for s in (1, -1) if all(xnl(day(v)) == (add(xnl(v)[0], scl(s * xnl(v)[2], T)), xnl(v)[1] + s * pr(xnl(v)[0], T) + 15 * xnl(v)[2], xnl(v)[2]) for v in SAMP)}
o['web_day_rule__x_plus_s_level_T__frame_plus_s_xT_plus_15_level'] = sorted(sT)
o['day_is_the_shift_by_T'] = all(xnl(day(v)) == rule(T, v, sg) for v in SAMP) if (sg and sT == {sg}) else ('sign differs' if sT else None)
o['x_along_T_grows_by_thirty_levels_a_day'] = all(pr(xnl(day(v))[0], T) == pr(xnl(v)[0], T) + sorted(sT)[0] * 30 * xnl(v)[2] for v in SAMP)
o['kept_by_a_day_off_the_stack__the_form'] = all(form(day(v)) == form(v) for v in SAMP)
o['day_adds_T_to_every_tilt'] = all(tilt(day(v)) == tuple(t + sorted(sT)[0] * c for t, c in zip(tilt(v), T)) for v in offs)
ex = place(N4[5]); ey = vec(ROOTS[9], 0, 2)
o['difference_of_two_tilts_kept_by_a_day'] = tuple(a - b for a, b in zip(tilt(day(ex)), tilt(day(ey)))) == tuple(a - b for a, b in zip(tilt(ex), tilt(ey)))
o['labels_of_T'] = {k: fs(prq(D, T)) for k, D in list(LAB.items()) + list(EXTRA.items())}

# ============================================================== 5. INERTIA AS RESISTANCE (P7)
o = OUT['5_resistance'] = {}
def meeters(v):
    """Stack things (root a, frame m) that meet v: pairing -1. For each root at most one frame when level != 0."""
    x, n, l = xnl(v)
    out = []
    for a in ROOTS:
        # pairing = x.a - l*m ; want -1
        num = pr(x, a) + 1
        if l != 0 and num % l == 0:
            out.append((a, num // l))
    return out
exs = {'the nought place (level 1)': place(ZERO), 'a place of square 2 (level 1)': place(ROOTS[7]),
       'a place of square 6 (level 1)': place(N6[3]),
       'level 2, a root at frame 0': vec(ROOTS[7], 0, 2), 'level 2, half-square 3 at frame 1': None,
       'level 3, a root at frame 0': vec(ROOTS[7], 0, 3), 'level 3, half-square 4 at frame 1': None,
       'level 5, a root at frame 0': vec(ROOTS[7], 0, 5)}
exs['level 2, half-square 3 at frame 1'] = vec(N6[3], 1, 2)
x8 = next(add(a, b) for a in N4 for b in N4 if q(add(a, b)) == 8 and add(a, b) not in {scl(2, r) for r in ROOTS})
exs['level 3, half-square 4 at frame 1'] = vec(x8, 1, 3)
for nm, v in exs.items():
    assert form(v) == 2, nm
    ms = meeters(v)
    okk = True
    for a, m in ms:
        g = vec(a, m, 0); s = add(v, g)
        okk = okk and form(v, g) == -1 and form(s) == 2 and xnl(s)[2] == xnl(v)[2] \
            and tuple(p - r for p, r in zip(tilt(s), tilt(v))) == tuple(Fr(c, xnl(v)[2]) for c in a)
    o[nm] = {'roots_of_the_240_that_can_meet_it_at_some_frame': len(ms),
             'tilt_changes_by_the_root_over_the_level': okk,
             'frames_of_the_meeting_things': {str(k): c for k, c in sorted(Counter(m for a, m in ms).items())}}
# two off-stack things meeting: levels add, E8 parts add, tilt of the sum is the level-weighted mean
p1, p2 = place(ZERO), place(N6[3])
assert form(p1, p2) == -1
s = add(p1, p2)
o['two_places_meeting'] = {'levels': [1, 1, xnl(s)[2]], 'tilt_of_sum_is_the_mean_of_the_two_tilts': tilt(s) == tuple((a + b) / 2 for a, b in zip(tilt(p1), tilt(p2)))}
l2 = vec(ROOTS[7], 0, 2)
pm = next(place(x) for x in [ZERO] + ROOTS + N4 if form(place(x), l2) == -1)
s = add(pm, l2)
o['a_place_meeting_a_level_two_thing'] = {'level_of_sum': xnl(s)[2],
    'tilt_of_sum_is_the_level_weighted_mean': tilt(s) == tuple((a + 2 * b) / 3 for a, b in zip(tilt(pm), tilt(l2)))}
# frame over level against the tilt: frame/level = half square of the tilt - 1/level^2
o['frame_over_level_is_half_square_of_tilt_less_one_over_level_squared'] = all(
    Fr(xnl(v)[1], xnl(v)[2]) == sum(tilt(v)[i] * e8.CARTAN[i][j] * tilt(v)[j] for i in range(8) for j in range(8)) / 2 - Fr(1, xnl(v)[2] ** 2) for v in offs)

json.dump(OUT, open('sims/run1408/results.json', 'w'), indent=1, default=str)
def show(d, ind=0):
    for k, v in d.items():
        if isinstance(v, dict) and any(isinstance(x, (dict, list)) for x in v.values()) and ind < 4:
            print(' ' * ind + str(k) + ':'); show(v, ind + 2)
        else:
            print(' ' * ind + f'{k}: {v}')
show(OUT)

# ============================================================== 6. ADDED AFTER THE FIRST RUN: the direction that reads heavy less light
o = OUT['6_heavy_less_light_direction'] = {}
sel = sum(copies, [])
A = sp.Matrix([list(r) for r in sel]); bb = sp.Matrix([Bv[kind(r)] - Lv[kind(r)] for r in sel])
o['rank_of_the_four_copies'] = A.rank()
f = (A.T * A).inv() * A.T * bb                      # the one linear form on the eight counts
assert A * f == bb
o['form_on_the_eight_node_counts'] = [fs(c) for c in f]
Dbl = tuple(Ci * f)
o['as_a_vector'] = [fs(c) for c in Dbl]
o['square'] = fs(prq(Dbl, Dbl))
o['pairings_with_the_eight_labels'] = {k: fs(prq(Dbl, D)) for k, D in LAB.items()}
o['at_right_angles_to_the_charge'] = bool(prq(Dbl, DQ) == 0)
o['kept_by_mirrors_of_nodes_1_to_8_then_closing'] = kept_by(Dbl)
o['values_on_the_240'] = {fs(k): v for k, v in sorted(Counter(prq(Dbl, r) for r in ROOTS).items())}
A3 = sp.Matrix([list(r) for r in copies[0] + copies[1] + copies[2]])
o['rank_of_the_three_copies'] = A3.rank()
json.dump(OUT, open('sims/run1408/results.json', 'w'), indent=1, default=str)
show({'6': OUT['6_heavy_less_light_direction']})
