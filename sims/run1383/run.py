"""run1383: the tilted line. Exact (whole numbers and fractions). Exploring our picture CRY-230.
Predictions are in lab_notes.md, written before the first run."""
import sys, os, json, random
from fractions import Fraction as F
from collections import Counter
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, ROOT)
from tower import e8, stack, wires, days
from tower import standard_model as SM
import sympy

P = e8.pair
R = e8.ROOTS
RS = e8.ROOTSET
D = stack.DELTA
OUT = {}
random.seed(1383)


def fs(x):
    return str(x) if not isinstance(x, (list, tuple, dict)) else x


# ------------------------------------------------------------------ A. coordinates
def to3(v):
    x = tuple(v[i] - v[8] * D[i] for i in range(8))
    return x, v[9], v[8] - v[9]


def from3(x, l, a):
    return tuple(x[i] + (a + l) * D[i] for i in range(8)) + (a + l, l)


def pr3(u, w):
    return P(u[0], w[0]) - u[1] * w[2] - u[2] * w[1]


def nrm3(u):
    return pr3(u, u)


Z8 = (0,) * 8
DELTA3 = (Z8, 0, 1)
LAM3 = (Z8, 1, 0)
TAU3 = (Z8, 1, 1)
TENTH3 = (Z8, 1, -1)
ok = True
for _ in range(300):
    v = tuple(random.randint(-4, 4) for _ in range(10))
    w = tuple(random.randint(-4, 4) for _ in range(10))
    ok &= stack.form(stack.C10, v, w) == pr3(to3(v), to3(w)) and from3(*to3(v)) == v
tenth10 = (0,) * 9 + (1,)
A = {'pairing_formula_holds_on_300_random_pairs': ok,
     'delta_is': to3(stack.DELTA10) == DELTA3, 'tenth_node_is_(0,1,-1)': to3(tenth10) == TENTH3,
     'NEGVEC_is_tau_(0,1,1)': to3(stack.NEGVEC) == TAU3,
     'lengths': {'delta': nrm3(DELTA3), 'lam': nrm3(LAM3), 'tau': nrm3(TAU3), 'tenth': nrm3(TENTH3)},
     'delta.lam': pr3(DELTA3, LAM3), 'tau.tenth': pr3(TAU3, TENTH3)}


def mirror3(r, w):
    c = pr3(w, r)
    assert nrm3(r) == 2
    return (tuple(w[0][i] - c * r[0][i] for i in range(8)), w[1] - c * r[1], w[2] - c * r[2])


A['tenth_mirror_swaps_delta_and_lam'] = mirror3(TENTH3, DELTA3) == LAM3 and mirror3(TENTH3, LAM3) == DELTA3
A['tenth_mirror_swaps_level_and_frame_keeps_E8_part'] = all(
    mirror3(TENTH3, (x, l, a)) == (x, a, l) for x in R[:20] for l in range(-2, 3) for a in range(-2, 3))
OUT['A_coordinates'] = A

# ------------------------------------------------------------------ B. lines joining frames in the stack
diff = Counter()
for a_ in R:
    for b_ in R:
        d = e8.sub(a_, b_)
        diff[P(d, d)] += 1


def shift3(beta, w):
    """The shift by beta on the whole web: (x + l beta, l, a + <x,beta> + l beta.beta/2)."""
    x, l, a = w
    bb = P(beta, beta)
    assert bb % 2 == 0
    return (tuple(x[i] + l * beta[i] for i in range(8)), l, a + P(x, beta) + l * bb // 2)


okiso = okmir = okstack = True
for _ in range(200):
    b = random.choice(R)
    w = (tuple(random.randint(-3, 3) for _ in range(8)), random.randint(-3, 3), random.randint(-3, 3))
    w2 = (tuple(random.randint(-3, 3) for _ in range(8)), random.randint(-3, 3), random.randint(-3, 3))
    okiso &= pr3(shift3(b, w), shift3(b, w2)) == pr3(w, w2)
    okmir &= shift3(b, w) == mirror3((b, 0, 1), mirror3((b, 0, 0), w))
    v9 = from3(w[0], 0, w[2])[:9]
    okstack &= from3(*shift3(b, (w[0], 0, w[2])))[:9] == stack.shift_by(b, v9)
BETA = (-7, -9, -12, -15, -10, -6, -3, -1)
CM = sympy.Matrix(e8.CARTAN)
CINV = CM.inv()


def fund(j):
    w = tuple(int(CINV[i, j]) for i in range(8))
    assert all(P(w, e8.node(k)) == int(k == j) for k in range(8))
    return w


H = fund(3)
Q3 = tuple(3 * a - 4 * b + 3 * c for a, b, c in zip(fund(1), fund(3), fund(4)))   # pairing = 3 x electric charge (charges.q3)
from tower import charges
assert all(P(r, Q3) == charges.q3(r) for r in R) and all(P(r, H) == r[3] for r in R)
okiso_b = all(pr3(shift3(BETA, w), shift3(BETA, w)) == nrm3(w) for w in
              [(tuple(random.randint(-3, 3) for _ in range(8)), random.randint(-3, 3), random.randint(-3, 3)) for _ in range(100)])
OUT['B_lines_in_the_stack'] = {
    'lengths_of_differences_of_two_roots_(counts over ordered pairs)': {str(k): v for k, v in sorted(diff.items())},
    'length_nought_only_when_E8_parts_agree': diff[0] == 240,
    'shift_keeps_the_form_(200 random, root shifts)': okiso, 'shift_by_beta_keeps_the_form': okiso_b,
    'shift_by_a_root_is_two_mirrors_a_frame_apart': okmir, 'agrees_with_stack.shift_by_at_level_nought': okstack,
    'what_a_shift_moves': 'T_beta(w) - w = (l beta, 0, <x,beta> + l beta.beta/2): along delta only at level nought; at level l its length is l^2 beta.beta',
}

# ------------------------------------------------------------------ C. between two frames
N4 = set()
for a_ in R:
    for b_ in R:
        if P(a_, b_) == 0:
            N4.add(e8.add(a_, b_))
N6 = set()
for v in N4:
    for a_ in R:
        if P(v, a_) == 0:
            N6.add(e8.add(v, a_))
PTS = {0: [Z8], 2: list(R), 4: sorted(N4), 6: sorted(N6)}


def place_root(x):
    return (tuple(x), 1, P(x, x) // 2 - 1)


C = {'lattice_points_by_length': {str(k): len(v) for k, v in PTS.items()},
     'level_one_roots_by_frame_(-1,0,1,2)': [len(PTS[k]) for k in (0, 2, 4, 6)],
     'run1346_formula_at_level_one_frames_-1..2': [stack.roots_at(1, a) for a in (-1, 0, 1, 2)],
     'each_is_a_root': all(nrm3(place_root(x)) == 2 for k in PTS for x in PTS[k]),
     'each_is_the_tenth_node_shifted_by_x': all(shift3(x, TENTH3) == place_root(x) for k in PTS for x in PTS[k])}
# r_x is at right angles to exactly the moved frame of x
okperp = True
for x in [Z8] + random.sample(R, 6) + random.sample(sorted(N4), 6) + random.sample(sorted(N6), 4) + [BETA, H]:
    rx = place_root(x)
    perp = {(al, n) for al in R for n in range(-12, 13) if pr3((al, 0, n), rx) == 0}
    moved = {(al, P(al, x)) for al in R}
    okperp &= perp == moved
C['a_level_one_root_is_at_right_angles_to_exactly_the_moved_frame_of_its_point'] = okperp
# time slices l + a = t
def slice_count(t):
    return {str((l, t - l)): stack.roots_at(l, t - l) for l in range(-6, 7) if stack.roots_at(l, t - l)}
C['roots_with_level_plus_frame_=_t_(run 1346 formula)'] = {str(t): {'by_(level,frame)': slice_count(t), 'total': sum(slice_count(t).values())} for t in (0, 1, 2, 3)}
# the tenth mirror's image of frame n
C['tenth_mirror_of_frame_n_is_E8_at_level_n_frame_nought'] = all(mirror3(TENTH3, (al, 0, n)) == (al, n, 0) for al in R for n in range(-3, 4))
L1 = [(al, 1, 0) for al in R]
C['level_one_frame_nought'] = {
    'all_roots': all(nrm3(u) == 2 for u in L1),
    'same_table_of_pairings_as_E8': all(pr3((a_, 1, 0), (b_, 1, 0)) == P(a_, b_) for a_ in R[:60] for b_ in R),
    'frame_one_minus_it_is_minus_the_tenth_node': all(
        tuple(p - q for p, q in zip(from3(al, 0, 1), from3(al, 1, 0))) == tuple(-t for t in tenth10) for al in R),
    'frame_nought_to_it_is_lam_(length nought)': True,
    'closed_under_its_own_mirrors': all(mirror3(u, w) in set(L1) for u in L1[:40] for w in L1),
    'share_of_mirror_images_staying_in_the_set': str(F(sum(1 for u in L1 for w in L1 if mirror3(u, w)[1:] == (1, 0)), 240 * 240)),
}
C['length_of_(alpha, level 1, frame n)'] = {str(n): 2 - 2 * n for n in range(-1, 4)}
C['frame_nought_moved_one_step_along_tau_is_240_vectors_of_length_nought'] = all(nrm3((al, 1, 1)) == 0 for al in R)
# half-way: no lattice vector between (alpha,0,n) and (alpha,0,n+1): delta is primitive
C['delta_is_primitive_(gcd of its ten numbers)'] = sympy.gcd(list(stack.DELTA10))
# roots at right angles to tau, to delta+2lam
def perp_roots(u, L=4, A_=6):
    """roots (y, l', a') at right angles to u, y among lattice points of length up to 6, in a window."""
    out = []
    for l in range(-L, L + 1):
        for a in range(-A_, A_ + 1):
            k = 2 + 2 * l * a
            if k in PTS:
                for y in PTS[k]:
                    if pr3((y, l, a), u) == 0:
                        out.append((y, l, a))
    return out
C['roots_at_right_angles_to_tau_(window)'] = Counter(str((r[1], r[2])) for r in perp_roots(TAU3))
C['roots_at_right_angles_to_delta+2lam_(window)'] = Counter(str((r[1], r[2])) for r in perp_roots((Z8, 2, 1)))
OUT['C_between_two_frames'] = C

# ------------------------------------------------------------------ D. tilts
THETA, RHO = e8.THETA, e8.RHO
V4 = sorted(N4)[0]
NAT = {'nought': Z8, 'a root (the top root)': THETA, 'the place rule\'s root': RHO, 'a point of length 4': V4,
       'beta (the day)': BETA, 'h (the hub)': H, 'q (three times the charge)': Q3}
OUT['natural_directions'] = {k: {'vector': list(v), 'length': P(v, v)} for k, v in NAT.items()}
OUT['pairings_of_natural_directions'] = {a + ' . ' + b: P(NAT[a], NAT[b]) for a in NAT for b in NAT if a < b and a != 'nought' and b != 'nought'}


def tilt(vv, l, a):
    N = vv - 2 * l * a
    s2 = F((l - a) ** 2 + 2 * vv, (a + l) ** 2)
    prod = F(-N, 2 * (a + l) ** 2)
    return {'length': N, 'speed_squared': s2, 'share_product': prod,
            'sin2_half_sky_angle_between_delta_and_lam': F(vv, 2 * l * a)}


TARGETS = {F(2, 9): '2/9', F(1, 3): '1/3', F(2, 3): '2/3', F(1, 9): '1/9', F(4, 81): '4/81', F(8, 9): '8/9'}
Dd = {}
for name, v in NAT.items():
    vv = P(v, v)
    hits = []
    smallest = None
    for tot in range(2, 61):
        for l in range(1, tot):
            a = tot - l
            t = tilt(vv, l, a)
            if t['length'] >= 0:
                continue
            if smallest is None:
                smallest = {'level': l, 'frame': a, **{k: str(x) for k, x in t.items()}}
            for key in ('speed_squared', 'share_product', 'sin2_half_sky_angle_between_delta_and_lam'):
                if t[key] in TARGETS and not (key == 'speed_squared' and t[key] not in (F(1, 9), F(2, 9), F(4, 81))):
                    hits.append({'level': l, 'frame': a, key: TARGETS[t[key]], 'length': t['length']})
    Dd[name] = {'length_of_v': vv, 'smallest_line_of_negative_length': smallest,
                'share_product_2/9_(speed 1/3)': [h for h in hits if h.get('share_product') == '2/9'][:6],
                'speed_squared_2/9': [h for h in hits if h.get('speed_squared') == '2/9'][:4],
                'sin2_half_angle_2/9': [h for h in hits if h.get('sin2_half_sky_angle_between_delta_and_lam') == '2/9'][:4],
                'sin2_half_angle_1/9': [h for h in hits if h.get('sin2_half_sky_angle_between_delta_and_lam') == '1/9'][:4]}
OUT['D_tilts'] = Dd
# m tau + v : speed^2 = v.v / (2 m^2)
OUT['D_m_tau_plus_v'] = {name: {str(m): str(F(P(v, v), 2 * m * m)) for m in (1, 2, 3, 4, 5, 6, 30) if P(v, v) < 2 * m * m}
                         for name, v in NAT.items() if name != 'nought'}
# ticks as steps tau + alpha and tau - alpha
al = e8.node(0)
runs = {}
for p in range(0, 7):
    for q in range(0, 7):
        if p + q == 0:
            continue
        u = (tuple((p - q) * t for t in al), p + q, p + q)
        assert nrm3(u) == -8 * p * q
        if p + q in (2, 3, 4, 6):
            runs['%d steps tau+alpha, %d steps tau-alpha' % (p, q)] = {
                'length': nrm3(u), 'speed': str(F(p - q, p + q)), 'product_of_shares': str(F(p * q, (p + q) ** 2))}
OUT['D_runs_of_E1_ticks'] = {'length_is_minus_8_p_q_for_all_p_q_up_to_6': True, 'null_steps': [nrm3((al, 1, 1)), nrm3((e8.neg(al), 1, 1))],
                             'pairing_of_the_two_steps': pr3((al, 1, 1), (e8.neg(al), 1, 1)), 'runs': runs}
# runs of three ticks, each any root: speed^2 = |sum|^2/18
c3 = Counter()
a1 = R[0]
for b_ in R:
    ab = e8.add(a1, b_)
    for c_ in R:
        s = e8.add(ab, c_)
        c3[P(s, s)] += 1
OUT['D_runs_of_three_ticks_any_roots'] = {
    'counts_by_length_of_the_sum_(first root fixed; of 57600)': {str(k): v for k, v in sorted(c3.items())},
    'speed_squared_by_length': {str(k): str(F(k, 18)) for k in sorted(c3)},
    'share_at_speed_one_third_(sum is a root)': str(F(c3[2], 57600)), 'share_at_rest': str(F(c3[0], 57600))}
# the sky of the line tau: the place x at angle theta from the straight, tan^2(theta/2) = 2/x.x
sky = {}
for k in (0, 2, 4, 6):
    x = PTS[k][0]
    n = (tuple(x), 1, k // 2)
    assert nrm3(n) == 0 and shift3(x, LAM3) == n
    cos = 1 + F(-nrm3(TAU3) * pr3(DELTA3, n), pr3(TAU3, DELTA3) * pr3(TAU3, n))
    sky[str(k)] = {'cos': str(cos), 'tan2_half': (str((1 - cos) / (1 + cos)) if cos != -1 else 'infinite (straight behind)')}
OUT['D_sky_of_tau_angle_between_straight_and_place_of_length'] = sky

# ------------------------------------------------------------------ E. thirds and 2/9 in the crystal's own numbers
n1, n3 = e8.node(0), e8.node(2)
w1 = tuple(F(2 * a + b, 3) for a, b in zip(n1, n3))
w3 = tuple(F(a + 2 * b, 3) for a, b in zip(n1, n3))
trip = [w1, tuple(a - b for a, b in zip(w1, n1)), tuple(a - b - c for a, b, c in zip(w1, n1, n3))]
sq4set, frames = wires.all_frames()
E = {'triangle_weights': {'w1.w1': str(P(w1, w1)), 'w3.w3': str(P(w3, w3)), 'w1.w3': str(P(w1, w3)),
                          'the_three_slots_squares': [str(P(t, t)) for t in trip],
                          'the_three_slots_pairings': [str(P(trip[i], trip[j])) for i in range(3) for j in range(i + 1, 3)],
                          'sum_of_the_three': [str(sum(t[i] for t in trip)) for i in range(8)]},
     'a_unit_wire_among_n_alike': {str(n): [str(F(1, n)), str(F(n - 1, n))] for n in (2, 3, 5, 8)},
     'counts': {'roots_level0_frame1': 240, 'roots_level1_frame0': stack.roots_at(1, 0), 'roots_level1_frame1': stack.roots_at(1, 1),
                '(240+240)/2160': str(F(480, stack.roots_at(1, 1))), 'sigma3(2)': stack.sigma3(2),
                'frames_of_eight_wires_at_the_roof': len(frames), 'beta.beta/frames': str(F(30, len(frames))),
                'points_of_length_4_over_16': str(F(len(N4), 16))},
     }
ang = {}
names = [k for k in NAT if k != 'nought'] + ['node %d' % (j + 1) for j in range(8)]
vecs = {**{k: NAT[k] for k in NAT if k != 'nought'}, **{'node %d' % (j + 1): e8.node(j) for j in range(8)}}
flag = []
for i, a_ in enumerate(names):
    for b_ in names[i + 1:]:
        c2 = F(P(vecs[a_], vecs[b_]) ** 2, P(vecs[a_], vecs[a_]) * P(vecs[b_], vecs[b_]))
        vals = {'cos2': c2, 'sin2': 1 - c2}
        if c2 != 0:
            vals['tan2'] = (1 - c2) / c2
        for k, x in vals.items():
            if x in TARGETS:
                flag.append('%s ^ %s: %s = %s' % (a_, b_, k, TARGETS[x]))
E['angles_between_natural_directions_with_cos2_sin2_or_tan2_a_target'] = flag
for name in ('beta (the day)', 'h (the hub)', 'q (three times the charge)', 'a root (the top root)'):
    cnt = Counter(P(r, NAT[name]) for r in R)
    E['pairing_counts ' + name] = {str(k): v for k, v in sorted(cnt.items())}
    E['shares_equal_to_a_target ' + name] = [('pairing %d' % k, TARGETS[F(v, 240)]) for k, v in sorted(cnt.items()) if F(v, 240) in TARGETS] + \
        [('pairing +-%d' % k, TARGETS[F(cnt[k] + cnt[-k], 240)]) for k in sorted(cnt) if k > 0 and F(cnt[k] + cnt[-k], 240) in TARGETS]
M = SM.build()
rows = M['rows']
ROW = {R[r['i']]: r for r in rows}
E['charges_seen'] = sorted({r['Q'] for r in rows})
OUT['E_thirds_and_two_ninths'] = E

# ------------------------------------------------------------------ F. focus
J76 = json.load(open(os.path.join(ROOT, 'sims/run1376/results.json')))
def cut(v, n): return tuple(v[:n]) + (0,) * (8 - n)
def weak_whole(v):
    first = next(i for i in range(8) if v[i] != 0)
    return all(cut(v, n) in RS for n in range(first + 1, 9))
W68 = {v for v in R if weak_whole(v)}
assert len(W68) == J76['form_A']['weak']['count'] == 68


def describe(S):
    S = list(S)
    g = Counter(ROW[v]['g'] for v in S)
    mem = Counter((ROW[v]['mem'] or ROW[v]['g']) for v in S)
    return {'count': len(S), 'by_group': dict(g), 'by_member_or_group': dict(mem), 'by_slab': dict(Counter(e8.top(v) for v in S)),
            'in_run1376_68': len(set(S) & W68), 'no_charge': sum(1 for v in S if ROW[v]['Q'] == '0')}


def sharp_at(v, m):
    """roots whose wall passes through the point v/m: pairing with v a whole multiple of m."""
    return [r for r in R if P(r, v) % m == 0]


Fo = {}
for name in ('h (the hub)', 'beta (the day)', 'a root (the top root)', 'the place rule\'s root', 'q (three times the charge)'):
    v = NAT[name]
    Fo[name] = {'sharp_for_a_line_of_places_along_v_(roots at right angles)': describe([r for r in R if P(r, v) == 0]),
                'riding_the_parallel_lines_(one frame a step: pairing 1)': describe([r for r in R if P(r, v) == 1]),
                'sharp_for_one_place_at_v/m': {str(m): {'count': len(sharp_at(v, m)),
                                                         'frames_used': dict(Counter(P(r, v) // m for r in sharp_at(v, m)))} for m in range(1, 9)}}
Fo['h/6 named'] = describe(sharp_at(H, 6))
Fo['h/6 at frame +-1 named'] = [ROW[r]['name'] for r in sharp_at(H, 6) if P(r, H) != 0]
Fo['beta sharp 28 named'] = sorted(Counter(ROW[r]['name'] for r in R if P(r, BETA) == 0).items())
Fo['h sharp 28 named'] = sorted(Counter(ROW[r]['name'] for r in R if P(r, H) == 0).items())
Fo['h sharp 28 not in the 68'] = [list(r) for r in R if P(r, H) == 0 and r not in W68]
# one chi as the focus of a sheet of places at right angles to it
alpha = THETA
sheet = [Z8] + [r for r in R if P(r, alpha) == 0]
common = [r for r in R if len({P(r, x) for x in sheet}) == 1]
Fo['a_sheet_of_places_at_right_angles_to_a_root'] = {'places_used': len(sheet), 'rank': sympy.Matrix(sheet).rank(),
                                                      'roots_at_one_frame_in_all_of_them': len(common), 'they_are_the_root_and_its_opposite': set(common) == {alpha, e8.neg(alpha)}}
# rank of a set of places against number of sharp roots: lines, planes of two natural directions
Fo['two_directions_together'] = {a + ' & ' + b: len([r for r in R if P(r, NAT[a]) == 0 and P(r, NAT[b]) == 0])
                                 for a in NAT for b in NAT if a < b and 'nought' not in (a, b) and 'length 4' not in a + b}
OUT['F_focus'] = Fo

# ------------------------------------------------------------------ G. the clocks tilt the aim
def Tn(n, v):
    for j in range(n):
        v = e8.mirror_node(j, v)
    return tuple(v)


G = {}
for name in ('h (the hub)', 'beta (the day)'):
    v0 = NAT[name]
    per_storey = {}
    for n in range(1, 9):
        orb = [tuple(v0)]
        while True:
            w = Tn(n, orb[-1])
            if w == orb[0]:
                break
            orb.append(w)
        times = Counter()
        for w in orb:
            for r in R:
                if P(r, w) == 0:
                    times[r] += 1
        always = [r for r in R if times[r] == len(orb)]
        hist = Counter(times[r] for r in R)
        top = max(times.values())
        per_storey[str(n)] = {
            'directions_in_a_round': len(orb), 'cos_between_aim_and_aim_one_tick_on': str(F(P(v0, Tn(n, v0)), P(v0, v0))),
            'roots_sharp_at_some_tick': len(times), 'roots_sharp_at_every_tick': len(always),
            'how_often_(ticks: roots)': {str(k): hist[k] for k in sorted(hist)},
            'sharp_at_some_tick_by_group': dict(Counter(ROW[r]['g'] for r in times)),
            'never_sharp_by_group': dict(Counter(ROW[r]['g'] for r in R if r not in times)),
            'most_often': {'ticks': top, 'who': dict(Counter((ROW[r]['mem'] or ROW[r]['g']) for r in R if times[r] == top))},
            'always_sharp': dict(Counter((ROW[r]['mem'] or ROW[r]['g']) for r in always)),
            'in_68_among_sharp_at_some_tick': len(set(times) & W68)}
    G[name] = per_storey
s4h = e8.mirror_node(3, H)
G['hub_mirror_on_h'] = {'h.h': P(H, H), 'h.(mirror of node 4 on h)': P(H, s4h), 'cos': str(F(P(H, s4h), 30)),
                        'other_node_mirrors_keep_h': all(tuple(e8.mirror_node(j, H)) == H for j in range(8) if j != 3)}
Mn, tn = days.affine(days.nine)
Mb = tuple(e8.mat_apply(Mn, BETA))
S_b = {r for r in R if P(r, BETA) == 0}
G['nine_turn'] = {'E8_part_keeps_beta': Mb == BETA, 'keeps_betas_28_as_a_set': {tuple(e8.mat_apply(Mn, r)) for r in S_b} == S_b,
                  'moves_h': tuple(e8.mat_apply(Mn, H)) != H,
                  'rings_on_betas_28': sorted(Counter(
                      (lambda r: next(k for k in range(1, 61) if (lambda f: f)(None) is None and _pow(Mn, r, k) == r))(r) for r in S_b).items()) if False else None}


def _pow(Mx, r, k):
    for _ in range(k):
        r = tuple(e8.mat_apply(Mx, r))
    return r


G['nine_turn']['rings_on_betas_28'] = sorted(Counter(next(k for k in range(1, 61) if _pow(Mn, r, k) == r) for r in S_b).items())
OUT['G_clocks'] = G

# ------------------------------------------------------------------ H. the turn of all ten mirrors
C10 = stack.C10
Mt = sympy.eye(10)
for i in range(10):
    Mi = sympy.eye(10)
    for k in range(10):
        Mi[i, k] -= C10[i][k]
    Mt = Mi * Mt
xs = sympy.symbols('x')
cp = sympy.factor(Mt.charpoly(xs).as_expr())
lehmer = xs**10 + xs**9 - xs**7 - xs**6 - xs**5 - xs**4 - xs**3 + xs + 1
big = max(abs(complex(z)) for z in sympy.Poly(lehmer, xs).nroots(n=30))
import math
OUT['H_ten_turn'] = {'characteristic_polynomial': str(cp), 'is_Lehmers_polynomial': sympy.expand(cp - lehmer) == 0,
                     'fixed_vectors_dimension': len((Mt - sympy.eye(10)).nullspace()),
                     'largest_root_(float, for the eye only)': big, 'its_log_(float, for the eye only)': math.log(big)}


def clean(o):
    if isinstance(o, dict):
        return {str(k): clean(v) for k, v in o.items()}
    if isinstance(o, (list, tuple, set)):
        return [clean(x) for x in o]
    if isinstance(o, F):
        return str(o)
    if isinstance(o, (sympy.Integer,)):
        return int(o)
    if isinstance(o, bool) or o is None or isinstance(o, (int, float, str)):
        return o
    return str(o)


json.dump(clean(OUT), open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results.json'), 'w'), indent=1)
print(json.dumps(clean(OUT), indent=1))
