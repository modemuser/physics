"""run1411: a read-off: the quantum side on the frame, the stack and the web. An atlas run, exact.
Run from the repo root:  .venv/bin/python sims/run1411/run.py   (writes sims/run1411/results.json)
PUT IN: coordinates as tower/stack.py (E8 part x, frame, level); the shift by u (CRY-241);
the step as two half-steps, F (closing node, nodes 7, 5, 2, 3) first, then G (nodes 8, 6, 4, 1);
for one table the tower's numbering as the turn. No gates, no lattice, no measurements."""
import sys, json, random
sys.path.insert(0, '.')
from fractions import Fraction as Fr
from collections import Counter, defaultdict
import sympy as sp
from tower import e8, stack

C10, MARKS = stack.C10, stack.DELTA
TH = e8.THETA
T = (1, 0, 0, 3, 0, 2, 0, 1)
F_NODES = [8, 6, 4, 1, 2]
G9_NODES = [7, 5, 3, 0]
G10_NODES = [9, 7, 5, 3, 0]
OUT = {}
random.seed(1411)

def mir(i, v): return stack.mirror(C10, i, v)
def half(nodes, v):
    for i in nodes: v = mir(i, v)
    return v
def Fh(v): return half(F_NODES, v)
def G9(v): return half(G9_NODES, v)
def G10(v): return half(G10_NODES, v)
def D9(v): return G9(Fh(v))
def tenth(v): return mir(9, v)
def xnl(v): return (stack.xpart(v), stack.frame10(v), stack.level(v))
def vec(x, n, l):
    c = n + l
    return tuple(x[i] + c * MARKS[i] for i in range(8)) + (c, l)
def pr(a, b): return sum(a[i] * e8.CARTAN[i][j] * b[j] for i in range(8) for j in range(8))
def q(x): return pr(x, x)
def form(v, w=None): return stack.form(C10, v, w)
def add(a, b): return tuple(p + r for p, r in zip(a, b))
def sub(a, b): return tuple(p - r for p, r in zip(a, b))
def scl(c, a): return tuple(c * p for p in a)
def neg(a): return tuple(-p for p in a)
def place(x): return vec(x, q(x) // 2 - 1, 1)
def power(f, k, v):
    for _ in range(k): v = f(v)
    return v
def shift(u, v):
    x, n, l = xnl(v)
    return vec(add(x, scl(l, u)), n + pr(x, u) + l * (q(u) // 2), l)
def mroot(r, v):
    c = form(v, r)
    return tuple(a - c * b for a, b in zip(v, r))

ZERO = (0,) * 8
ROOTS = list(e8.ROOTS)
RS = set(ROOTS)
DELTA = vec(ZERO, 1, 0)                 # one frame on, nothing else
assert form(DELTA) == 0

# the whole vectors of E8 up to half-square 4, by layers
LAYER = {0: {ZERO}}
allv = {ZERO: 0}
front = [ZERO]
while front:
    new = []
    for x in front:
        for a in ROOTS:
            y = add(x, a)
            if y not in allv:
                h = q(y) // 2
                if h <= 4:
                    allv[y] = h; new.append(y)
    front = new
BYH = defaultdict(list)
for x, h in allv.items(): BYH[h].append(x)
for h in BYH: BYH[h].sort()
OUT['0_counts_by_half_square'] = {h: len(BYH[h]) for h in sorted(BYH)}
assert [len(BYH[h]) for h in range(5)] == [1, 240, 2160, 6720, 17520]
def r(k): return 1 if k == 0 else 240 * stack.sigma3(k)

SAMPLES = [vec(x, n, l) for x in (ZERO, TH, ROOTS[5], BYH[2][7], scl(3, TH), BYH[3][11]) for n in (-2, 0, 3) for l in (-2, -1, 0, 1, 2, 3)]
US = [ROOTS[3], ROOTS[77], TH, BYH[2][5], BYH[3][100], scl(2, ROOTS[9]), T]

# ============================================================ 1. WHOLE COUNTS AGAINST TILTS
o = OUT['1_whole_against_ratios'] = {}
rows = []
for L in range(1, 9):
    hs = [h for h in range(0, L * L + 1) if (h - 1) % L == 0]
    rows.append({'level': L, 'least_tilt_change_squared': str(Fr(2, L * L)),
                 'least_change_of_frame_over_level': str(Fr(1, L)),
                 'bottom_of_bowl_frame_over_level': str(Fr(-1, L * L)),
                 'tilts_of_square_at_most_2': sum(r(h) for h in hs),
                 'a_root_with_whole_tilt': (L == 1)})
o['by_level'] = rows
# checks on what is listed: at levels 1..3 the 240 (root, L, 0) are roots; two of them one root apart exist;
# frames 0 and 1 both occur
chk = {}
for L in (1, 2, 3):
    f0 = [vec(a, 0, L) for a in ROOTS]
    ok0 = all(form(v) == 2 for v in f0)
    h1 = 1 + L
    ok1 = h1 <= 4 and all(form(vec(x, 1, L)) == 2 for x in BYH[h1][:50])
    # no whole tilt above level one: x = L y never has half-square 1 mod L
    whole = [x for h in range(5) for x in BYH[h] if (h - 1) % L == 0 and all(c % L == 0 for c in x)]
    chk[L] = {'the_240_at_frame_nought_are_roots': ok0, 'frame_one_occurs': ok1,
              'roots_with_whole_tilt_among_half_square_up_to_4': len(whole)}
o['checks'] = chk
# the set of tilts at level 2, frame 0 and 1: are any two nearer than one root over the level
o['quantities'] = {
    'whole_and_kept': ['the ten counts on the nodes', 'the level', 'the frame', 'the E8 part (eight whole numbers)',
                       'every pairing of two things', 'the form (x squared less twice level times frame)',
                       'frames a day of a stack thing (x along T)', 'the whole number for how far from a root (level*frame - half-square + 1)',
                       'the frame moved by a shift (pairing with the shift vector)'],
    'ratios': ['frames a turn of a ring of names on the stack (1/30 .. 1/5): a ratio at level nought, in time only',
               'tilts read off the shifts on the stack (1/2, 2/3, 1, 3/2, 2, 3): ratios of two counts of a move',
               'the tilt: E8 part over level (first not whole at level two: halves)',
               'frame over level = half the tilt squared less 1 / level squared',
               'the three squared radii about the centre line (1/8, 2/9, 2/5 for the nought place; 1/2, 2/3, 4/5 on the stack)',
               'the centre line pairings: marks over 60'],
    'not_fractions': ['with all ten on: the stretch 1.17628 and four turns that never close (what-moves 2.3)']}

# ============================================================ 2. A WAVE
o = OUT['2_wave'] = {}
ok = True
for a in ROOTS[::17]:
    for m in (-2, 0, 1, 3):
        s = vec(a, m, 0)
        for v in SAMPLES:
            x, n, l = xnl(v)
            ok &= form(s, v) == pr(a, x) - l * m
o['stack_thing_pairs_to_a_dot_x_less_level_times_frame'] = ok
# the general pairing
ok = True
for v in SAMPLES:
    for w in SAMPLES:
        x, n, l = xnl(v); y, n2, l2 = xnl(w)
        ok &= form(v, w) == pr(x, y) - l * n2 - l2 * n
o['general_pairing_x_y_less_L_n2_less_L2_n'] = ok
# under a shift of the place: changes by a.u (whole)
ok = True
for a in ROOTS[::29]:
    s = vec(a, 2, 0)
    for x in (ZERO, TH, BYH[2][3]):
        for u in US:
            ok &= form(s, place(add(x, u))) - form(s, place(x)) == pr(a, u)
            ok &= shift(u, place(x)) == place(add(x, u))
o['shift_of_place_changes_pairing_by_a_dot_u__and_shift_of_place_x_is_place_x_plus_u'] = ok
# table: one thing, places along a row
a = TH; b = next(r_ for r_ in ROOTS if pr(TH, r_) == 1)
o['example_row'] = {'thing': 'top root at frame m', 'row_of_places': 'k times a root b, k = 0..6', 'a_dot_b': pr(a, b),
                    'pairing_m0': [form(vec(a, 0, 0), place(scl(k, b))) for k in range(7)],
                    'pairing_m2': [form(vec(a, 2, 0), place(scl(k, b))) for k in range(7)],
                    'frame_of_the_place': [xnl(place(scl(k, b)))[1] for k in range(7)]}
# a root of level L' against the places: L' + 1/L' - (L'/2)|x - y/L'|^2
ok = True; ex = []
lvl_roots = [vec(x, (h - 1) // L, L) for L in (1, 2, 3) for h in range(5) if (h - 1) % L == 0 for x in BYH[h][::max(1, len(BYH[h]) // 6)]]
assert all(form(v) == 2 for v in lvl_roots)
for v in lvl_roots:
    y, n, L = xnl(v)
    for x in (ZERO, TH, BYH[2][3], BYH[3][50], scl(2, ROOTS[4])):
        d = [Fr(x[i]) - Fr(y[i], L) for i in range(8)]
        d2 = sum(d[i] * e8.CARTAN[i][j] * d[j] for i in range(8) for j in range(8))
        ok &= Fr(form(v, place(x))) == L + Fr(1, L) - Fr(L, 2) * d2
o['level_L_root_against_place_is_L_plus_1_over_L_less_half_L_times_squared_distance_to_tilt'] = ok
v2 = vec(b, 0, 2)
o['example_level_two_row'] = {'thing': '(root b, level 2, frame 0)', 'row_of_places': 'k times b, k = -2..4',
                              'pairing': [form(v2, place(scl(k, b))) for k in range(-2, 5)]}
# in time: the place carried by days of the nine, the thing left; and both carried
day = lambda v: power(D9, 30, v)
rows = []
for a in (TH, ROOTS[40], ROOTS[150]):
    f = pr(a, T)
    s = vec(a, 0, 0); p = place(BYH[2][3]); x0 = BYH[2][3]
    line = []
    sd, pd = s, p
    for d in range(4):
        xa, na, la = xnl(sd); xp, npl, lp = xnl(pd)
        line.append({'day': d, 'E8_part_of_pairing': pr(xa, xp), 'frame_part': na, 'pairing': form(sd, pd),
                     'thing_E8_part_back': xa == a, 'place_at_x0_plus_d_T': xp == add(x0, scl(d, T))})
        sd, pd = day(sd), day(pd)
    rows.append({'frames_a_day': f, 'by_day': line})
o['in_time_both_carried'] = rows
o['in_time_reads'] = 'E8 part = a.(x0 + d T) = a.x0 + d f ; frame part = m + d f ; pairing kept'
# what could carry a phase
o['carriers'] = {'a sign': 'every mirror (order two); the pairing counted modulo two',
                 'rings of names': 'lengths 2, 3, 5, 6, 10, 15, 30: n names in turn, not n numbers',
                 'planes that turn (stack, the nine)': 'exact turns by 1/2, 1/3, 1/5, 2/5 of a full turn; squared radii kept',
                 'turns that never close (all ten)': '0.17449, 0.29722, 0.38128, 0.44615 of a full turn a double half-step'}

# ============================================================ 3. WHAT DOES NOT COMMUTE
o = OUT['3_commuting'] = {}
ok_c = ok_s = True
for u in US:
    for w in US:
        for v in SAMPLES:
            a1 = shift(u, shift(w, v)); a2 = shift(w, shift(u, v))
            ok_c &= a1 == a2
            ok_s &= a1 == shift(add(u, w), v)
o['shifts_commute_on_all_samples'] = ok_c
o['shift_u_then_w_is_shift_u_plus_w'] = ok_s
o['shift_keeps_form'] = all(form(shift(u, v), shift(u, w)) == form(v, w) for u in US for v in SAMPLES[::5] for w in SAMPLES[::7])
# the shift by a root as two mirrors
a = ROOTS[77]
two_a = all(mroot(vec(a, 1, 0), mroot(vec(a, 0, 0), v)) == shift(a, v) for v in SAMPLES)
two_b = all(mroot(vec(a, 0, 0), mroot(vec(a, 1, 0), v)) == shift(a, v) for v in SAMPLES)
o['shift_by_root_is_two_mirrors'] = {'frame0_first_then_frame1': two_a, 'frame1_first_then_frame0': two_b}
# frame change of two shifts from a place: cross term
x = BYH[2][3]; u = ROOTS[3]; w = ROOTS[77]
n0 = xnl(place(x))[1]
o['cross_term_example'] = {'u_dot_w': pr(u, w), 'frame_after_u': xnl(shift(u, place(x)))[1] - n0, 'frame_after_w': xnl(shift(w, place(x)))[1] - n0,
                           'frame_after_u_then_w': xnl(shift(w, shift(u, place(x))))[1] - n0,
                           'frame_after_w_then_u': xnl(shift(u, shift(w, place(x))))[1] - n0}
o['frame_change_rule_holds'] = all(
    xnl(shift(w, shift(u, v)))[1] - xnl(v)[1] ==
    (xnl(shift(u, v))[1] - xnl(v)[1]) + (xnl(shift(w, v))[1] - xnl(v)[1]) + xnl(v)[2] * pr(u, w)
    for u in US for w in US for v in SAMPLES)
# with a pure frame step
o['shift_commutes_with_adding_frame_steps'] = all(shift(u, add(v, scl(k, DELTA))) == add(shift(u, v), scl(k, DELTA)) for u in US for v in SAMPLES for k in (1, -3))
o['shift_keeps_the_frame_step'] = all(shift(u, DELTA) == DELTA for u in US)
# shift against the mirror in a stack root (a, m): commutator = shift by c*a
res = Counter(); okc = True
for a in ROOTS[::13]:
    for m in (0, 1, -2):
        rt = vec(a, m, 0)
        for u in US:
            c = pr(a, u)
            com = lambda v: mroot(rt, shift(neg(u), mroot(rt, shift(u, v))))     # u, mirror, -u, mirror
            for sgn in (1, -1):
                if all(com(v) == shift(scl(sgn * c, a), v) for v in SAMPLES):
                    res[sgn if c else 0] += 1; break
            else:
                okc = False
            # conjugate of the mirror by the shift is the mirror in the shifted root
            okc &= all(shift(u, mroot(rt, shift(neg(u), v))) == mroot(shift(u, rt), v) for v in SAMPLES[::4])
o['shift_against_mirror_in_stack_root'] = {'difference_is_a_shift_by_pairing_times_the_root': okc, 'sign_seen': dict(res),
                                           'shifted_mirror_root': '(a, m + a.u): the mirror moved a.u frames'}
ex = vec(BYH[2][3], 1, 1)
u = ROOTS[3]; a = ROOTS[77]; rt = vec(a, 0, 0)
o['shift_mirror_example'] = {'a_dot_u': pr(a, u), 'place': list(xnl(ex)[0]),
                             'u_then_mirror': [list(xnl(mroot(rt, shift(u, ex)))[0]), xnl(mroot(rt, shift(u, ex)))[1]],
                             'mirror_then_u': [list(xnl(shift(u, mroot(rt, ex)))[0]), xnl(shift(u, mroot(rt, ex)))[1]]}
# the step and the shifts: D T_u D^-1 = T_{W u}
E8B = [tuple(1 if i == j else 0 for i in range(8)) for j in range(8)]
def lin(fn):
    cols = [xnl(fn(vec(e, 0, 0)))[0] for e in E8B]
    return lambda x: tuple(sum(cols[j][i] * x[j] for j in range(8)) for i in range(8))
Wap, Fap, Gap = lin(D9), lin(Fh), lin(G9)
o['double_half_step_carries_shift_u_to_shift_W_u'] = all(D9(shift(u, v)) == shift(Wap(u), D9(v)) for u in US for v in SAMPLES)
o['F_carries_shift_u_to_shift_F_u'] = all(Fh(shift(u, v)) == shift(Fap(u), Fh(v)) for u in US for v in SAMPLES)
o['G_carries_shift_u_to_shift_G_u'] = all(G9(shift(u, v)) == shift(Gap(u), G9(v)) for u in US for v in SAMPLES)
o['shift_by_T_commutes_with_double_half_step'] = all(D9(shift(T, v)) == shift(T, D9(v)) for v in SAMPLES)
o['day_is_shift_by_T_on_samples'] = all(day(v) == shift(T, v) for v in SAMPLES)
# the two half-steps
o['F_G_commute_on_samples'] = all(Fh(G9(v)) == G9(Fh(v)) for v in SAMPLES)
# the tenth mirror and a shift
s = vec(ROOTS[77], 0, 0); u = ROOTS[3]
o['tenth_against_shift_example'] = {'a_dot_u': pr(ROOTS[77], u),
    'shift_then_tenth (level, frame)': [xnl(tenth(shift(u, s)))[2], xnl(tenth(shift(u, s)))[1]],
    'tenth_then_shift (level, frame)': [xnl(shift(u, tenth(s)))[2], xnl(shift(u, tenth(s)))[1]]}
com10 = lambda v, u: tenth(shift(neg(u), tenth(shift(u, v))))
o['tenth_shift_commutator_keeps_level'] = all(xnl(com10(v, ROOTS[3]))[2] == xnl(v)[2] for v in SAMPLES)
o['tenth_shift_commutator_keeps_frame_step'] = com10(DELTA, ROOTS[3]) == DELTA
o['tenth_shift_commutator_on_frame_step (x squared, level, frame)'] = [q(xnl(com10(DELTA, ROOTS[3]))[0]), xnl(com10(DELTA, ROOTS[3]))[2], xnl(com10(DELTA, ROOTS[3]))[1]]

# ============================================================ 4. A THING AND ITS OPPOSITE UNDER THE TURN
o = OUT['4_opposite'] = {}
def seq_half(v, k):
    out = [v]
    for i in range(k):
        v = Fh(v) if i % 2 == 0 else G9(v)
        out.append(v)
    return out
tab = Counter(); rest = Counter(); detail = []
for a in ROOTS:
    f = pr(a, T)
    xs = [xnl(v)[0] for v in seq_half(vec(a, 0, 0), 120)]
    back = next(k for k in range(1, 121) if xs[k] == a and k % 2 == 0)        # the round, in half-steps
    back_any = next(k for k in range(1, 121) if xs[k] == a)
    opp = [k for k in range(1, back + 1) if xs[k] == neg(a)]
    key = (abs(f) if f else 0, back, tuple(opp), back_any)
    tab[key] += 1
rows = []
for (f, back, opp, back_any), c in sorted(tab.items()):
    rows.append({'frames_a_day_size': f, 'round_in_half_steps': back, 'first_back_as_itself_at_half_step': back_any,
                 'stands_as_its_opposite_at_half_steps': list(opp),
                 'opposite_at_the_middle_of_the_round': (len(opp) == 1 and 2 * opp[0] == back), 'things': c})
o['uncut_run_by_thing'] = rows
summ = Counter()
for rw in rows:
    summ[(rw['round_in_half_steps'], len(rw['stands_as_its_opposite_at_half_steps']), rw['opposite_at_the_middle_of_the_round'], rw['frames_a_day_size'] == 0)] += rw['things']
o['uncut_run_summary'] = [{'round_in_half_steps': k[0], 'times_as_its_opposite_in_a_round': k[1], 'at_the_middle': k[2], 'at_rest': k[3], 'things': c} for k, c in sorted(summ.items())]
# under double half-steps only
dd = Counter()
for a in ROOTS:
    x = a; n_ = None; op = None
    for k in range(1, 61):
        x = Wap(x)
        if op is None and x == neg(a): op = k
        if x == a: n_ = k; break
    dd[(n_, op)] += 1
o['double_half_steps_only (ring, first time as opposite)'] = [{'ring': k[0], 'opposite_at': k[1], 'things': c} for k, c in sorted(dd.items(), key=lambda t: (t[0][0], t[0][1] or 0))]
# half a day of double half-steps is one mirror: the mirror in the root of the pair at rest in the two-fold part
rest2 = [a for a in ROOTS if Wap(a) == neg(a)]
W15 = lambda x: power(Wap, 15, x)
o['half_a_day'] = {'things_turned_over_by_one_double_half_step': len(rest2),
                   'fifteen_doubles_is_the_mirror_in_that_root': all(W15(a) == e8.mirror_root(rest2[0], a) for a in ROOTS),
                   'kept_by_fifteen': sum(1 for a in ROOTS if W15(a) == a), 'moved_not_to_opposite': sum(1 for a in ROOTS if W15(a) not in (a, neg(a))),
                   'to_opposite': sum(1 for a in ROOTS if W15(a) == neg(a))}
jd = Counter()
for rw in rows:
    for j in rw['stands_as_its_opposite_at_half_steps']:
        jd[(rw['round_in_half_steps'], j)] += rw['things']
o['uncut_round_and_half_step_as_opposite'] = [{'round': k[0], 'half_step': k[1], 'things': c} for k, c in sorted(jd.items())]
# the tower's numbering: nine single mirrors in order 1..8, closing
order9 = list(range(9))
tt = Counter()
for a in ROOTS:
    v = vec(a, 0, 0); xs = [a]
    for k in range(9 * 30):
        v = mir(order9[k % 9], v); xs.append(xnl(v)[0])
    ring = next(k for k in range(1, 31) if xs[9 * k] == a)
    opp_turns = [k for k in range(1, ring + 1) if xs[9 * k] == neg(a)]
    opp_any = [k for k in range(1, 9 * ring + 1) if xs[k] == neg(a)]
    drift = xnl(power(lambda w: half(order9, w), ring, vec(a, 0, 0)))[1]
    tt[(ring, abs(drift), len(opp_turns), len(opp_any) > 0)] += 1
o['tower_numbering (ring, frames a round, opposite at whole turns, opposite at any single mirror)'] = [
    {'ring': k[0], 'frames_a_round': k[1], 'times_opposite_at_whole_turns': k[2], 'opposite_at_some_single_mirror': k[3], 'things': c} for k, c in sorted(tt.items())]
# all ten: does a thing ever stand as its own opposite
def seq10(v, k):
    out = [v]
    for i in range(k):
        v = Fh(v) if i % 2 == 0 else G10(v)
        out.append(v)
    return out
cnt = Counter()
for v in [vec(a, 0, 0) for a in ROOTS] + [place(x) for h in (0, 1) for x in BYH[h]]:
    s = seq10(v, 60)
    nv = neg(v)
    hits = [k for k in range(1, 61) if s[k] == nv]
    cnt[(xnl(v)[2], tuple(hits))] += 1
o['all_ten_sixty_half_steps (level, half-steps as own opposite)'] = [{'level': k[0], 'as_opposite_at': list(k[1]), 'things': c} for k, c in sorted(cnt.items())]
# a thing and its opposite add
o['thing_plus_opposite_on_stack'] = 'pure frame step m + n: ' + str(add(vec(TH, 2, 0), vec(neg(TH), 3, 0)) == scl(5, DELTA))
o['tenth_sends_nought_place_to_its_opposite'] = tenth(place(ZERO)) == neg(place(ZERO))

# ============================================================ 5. SHARES
o = OUT['5_shares'] = {}
A = sp.Matrix(e8.CARTAN)
Wm = sp.Matrix(8, 8, lambda i, j: Wap(E8B[j])[i])
I8 = sp.eye(8)
def proj(c):
    P = sp.zeros(8, 8); Wk = sp.eye(8)
    for k in range(30):
        P += c(k) * Wk; Wk = Wm * Wk
    return P / 30
P1 = proj(lambda k: 1); P2 = proj(lambda k: (-1) ** k)
P3 = proj(lambda k: 2 if k % 3 == 0 else -1); P5 = proj(lambda k: 4 if k % 5 == 0 else -1)
assert P1 + P2 + P3 + P5 == I8 and [P.rank() for P in (P1, P2, P3, P5)] == [1, 1, 2, 4]
def parts(x):
    y = sp.Matrix(x)
    return [Fr(str((y.T * A * P * y)[0])) for P in (P1, P2, P3, P5)]
sh = Counter()
for a in ROOTS:
    p = parts(a)
    assert p[0] == Fr(pr(a, T) ** 2, 30) and sum(p) == 2
    sh[(abs(pr(a, T)),) + tuple(str(c / 2) for c in p)] += 1
o['four_shares_of_a_thing (frames a day; share along the day; two-fold; three-fold; five-fold; things)'] = [list(k) + [c] for k, c in sorted(sh.items())]
o['four_shares_add_to_one'] = True
# resolution over the 120 root-with-opposite pairs
CHI = [a for a in ROOTS if a > neg(a)]
assert len(CHI) == 120
ok = True
for a in ROOTS[::7]:
    cs = Counter(Fr(pr(a, c) ** 2, 60) for c in CHI)
    ok &= sum(k * n for k, n in cs.items()) == 1 and cs == Counter({Fr(1, 15): 1, Fr(1, 60): 56, Fr(0): 63})
o['over_120_pairs_pairing_squared_over_60_adds_to_one (1/15 once, 1/60 for 56, 0 for 63)'] = ok
o['for_any_whole_vector_sum_of_pairing_squared_over_240_roots_is_60_times_its_square'] = all(
    sum(pr(x, a) ** 2 for a in ROOTS) == 60 * q(x) for x in (TH, T, BYH[2][3], BYH[3][8], BYH[4][99]))
# a place seen by the frame: shares of the 120 pairs for a place x: (x.c)^2 / (60 * x.x/2)... as counts
o['count_shares_of_the_240_seen_from_one_thing'] = {'same': '1/240', 'pair to 1': '7/30', 'right angles': '21/40', 'meet': '7/30', 'opposite': '1/240',
                                                    'any_a_square_of_a_fraction': False}
# time shares: at how many of a day's 30 F half-steps does a thing change frame
ts = Counter()
for a in ROOTS:
    f = pr(a, T); v = vec(a, 0, 0); steps = Counter()
    for k in range(30):
        w = Fh(v); steps[xnl(w)[1] - xnl(v)[1]] += 1; v = G9(w)
    assert xnl(v)[1] == f
    ts[(abs(f), 30 - steps[0], steps[2] + steps[-2])] += 1
o['frame_steps_in_a_day (size of frames a day; F half-steps of 30 at which the frame changes; of those by two; things)'] = [list(k) + [c] for k, c in sorted(ts.items())]
# the squares of a thing's frame steps over a day, against its four shares
okq = True; sq_by = Counter()
for a in ROOTS:
    v = vec(a, 0, 0); tot = 0
    for k in range(30):
        w = Fh(v); tot += (xnl(w)[1] - xnl(v)[1]) ** 2; v = G9(w)
    p_ = [c / 2 for c in parts(a)]
    okq &= Fr(tot) == 2 * p_[0] + 30 * p_[1] + 20 * p_[2] + 12 * p_[3]
    sq_by[(abs(pr(a, T)), tot)] += 1
o['sum_of_squared_frame_steps_in_a_day_is_2_day_share_plus_30_twofold_plus_20_threefold_plus_12_fivefold'] = okq
o['sum_of_squared_frame_steps_in_a_day (size of frames a day; sum; things)'] = [list(k) + [c] for k, c in sorted(sq_by.items())]
o['top_root_squared_parts (day, two-fold, three-fold, five-fold)'] = [str(c) for c in parts(TH)]
o['day_shares_of_the_240_by_frames_a_day'] = {str(f): str(Fr(c, 240)) for f, c in sorted(Counter(pr(a, T) for a in ROOTS).items())}
o['ring_shares'] = 'a thing in a ring of n names stands under each name for 1/n of the turns: 1/2, 1/3, 1/5, 1/6, 1/10, 1/15, 1/30'
o['member_against_mirror_member'] = 'one half, for each of the 56 moving members of the four copies (CRY-262; not recomputed here)'

# ============================================================ 6. THE SAME PLACE TWICE
o = OUT['6_same_place_twice'] = {}
def howfar(v):
    x, n, l = xnl(v)
    return l * n - q(x) // 2 + 1
rows = []
for x in (ZERO, TH, BYH[2][3], BYH[3][50], scl(3, ROOTS[9])):
    tw = scl(2, place(x))
    rows.append({'half_square_of_x': q(x) // 2, 'level': xnl(tw)[2], 'frame': xnl(tw)[1], 'square': form(tw), 'how_far_from_a_root': howfar(tw)})
o['twice_a_place'] = rows
def kind(sq): return 'a root' if sq == 2 else 'on the light line' if sq == 0 else 'inside' if sq < 0 else 'beside'
bykind = defaultdict(Counter)
for x0 in (ZERO, TH, BYH[2][3]):
    for h in range(5):
        for y in BYH[h]:
            if h <= 4:
                s = add(place(x0), place(add(x0, y)))
                bykind[2 * h][(form(s), kind(form(s)), howfar(s), form(place(x0), place(add(x0, y))))] += 1
o['sum_of_two_places_by_squared_distance (square, kind, how far from a root, pairing of the two): count over three centres'] = {
    str(d): [list(k) + [c] for k, c in sorted(v.items())] for d, v in sorted(bykind.items())}
# far examples
far = []
for k in range(0, 5):
    y = scl(k, TH); s = add(place(ZERO), place(y))
    far.append({'squared_distance': q(y), 'square_of_sum': form(s), 'kind': kind(form(s)), 'how_far': howfar(s)})
o['along_a_row'] = far
# ways a sum of two places is a sum of two places: x.(y - x) = 0, x within the vectors of half-square <= h(y)
ways = {}
for h in range(5):
    y = BYH[h][len(BYH[h]) // 3]
    n_ord = sum(1 for hh in range(h + 1) for x in BYH[hh] if pr(x, y) == q(x))
    ways[2 * h] = {'ordered': n_ord, 'pairs': (n_ord + (1 if h == 0 else 0)) // 2 if h else 1}
o['ways_a_sum_of_two_places_is_a_sum_of_two_places_by_squared_distance'] = ways
o['twice_a_stack_thing'] = {'square': form(scl(2, vec(TH, 1, 0))), 'kind': kind(form(scl(2, vec(TH, 1, 0))))}
o['three_times_a_place_square'] = form(scl(3, place(TH)))
# the mirror in a place acting on twice the place
o['mirror_in_the_place_sends_twice_the_place_to_its_opposite'] = mroot(place(TH), scl(2, place(TH))) == scl(-2, place(TH))

json.dump(OUT, open('sims/run1411/results.json', 'w'), indent=1, default=str)
print(json.dumps(OUT, indent=1, default=str))
