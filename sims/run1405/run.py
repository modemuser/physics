"""Run 1405: the first read-off: motion. Exact whole numbers and fractions.
Put in: the atlas's coordinates (x, level, frame) on the ten-node table (node 9 = the closing node, node 10
hangs on it); form = x.x - 2 level frame; the shift T_u; for 'speed' an observer = an inside vector t,
time part of P = -(P.t)/sqrt(-t.t). Predictions are in lab_notes.md, written before this ran."""
import sys, os, json, time, itertools
from fractions import Fraction as Fr
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', '..'))
from tower import e8

t0 = time.time()
C8 = np.array(e8.CARTAN, dtype=np.int64)
THETA = np.array(e8.THETA, dtype=np.int64)
C10 = np.zeros((10, 10), dtype=np.int64)
C10[:8, :8] = C8
C10[8, 8] = C10[9, 9] = 2
C10[7, 8] = C10[8, 7] = -1
C10[8, 9] = C10[9, 8] = -1
ROOTS = np.array(e8.ROOTS, dtype=np.int64)
R = {}
rng = np.random.default_rng(5)


def hs(x):
    x = np.asarray(x, dtype=np.int64)
    return int(x @ C8 @ x) // 2


def to10(P):
    x, L, n = P
    v = np.zeros(10, dtype=np.int64)
    v[:8] = np.asarray(x) + (n + L) * THETA
    v[8] = n + L
    v[9] = L
    return v


def from10(v):
    return (tuple(int(c) for c in (v[:8] - v[8] * THETA)), int(v[9]), int(v[8] - v[9]))


def pr(P, Q):
    return int(np.asarray(P[0]) @ C8 @ np.asarray(Q[0])) - (P[1] * Q[2] + Q[1] * P[2])


def add(P, Q, c=1):
    return (tuple(int(a + c * b) for a, b in zip(P[0], Q[0])), P[1] + c * Q[1], P[2] + c * Q[2])


def mirror(a, P):
    return add(P, a, -pr(P, a))


def shift(u, P):
    x, L, n = P
    u = np.asarray(u, dtype=np.int64)
    return (tuple(int(c) for c in (np.asarray(x) + L * u)), L, n + int(np.asarray(x) @ C8 @ u) + L * hs(u))


Z8 = (0,) * 8
NODES = [from10(np.eye(10, dtype=np.int64)[i]) for i in range(10)]
OBS = (Z8, 1, 1)
TENTH = NODES[9]
assert TENTH == (Z8, 1, -1) and NODES[8] == (tuple(int(-c) for c in THETA), 0, 1)

# ---- E8's whole vectors up to half-square K (walk with the 240 roots, as run 1403)
K = 7
OFF, B = 40, 80
def keys(X):
    k = np.zeros(len(X), dtype=np.int64)
    for j in range(8):
        k = k * B + (X[:, j] + OFF)
    return k
def hh(X):
    return np.einsum('ij,jk,ik->i', X, C8, X) // 2
allv = np.zeros((1, 8), dtype=np.int64); allk = keys(allv); front = allv
while len(front):
    new = []
    for i in range(0, len(front), 4000):
        c = (front[i:i + 4000, None, :] + ROOTS[None, :, :]).reshape(-1, 8)
        c = c[hh(c) <= K]
        _, idx = np.unique(keys(c), return_index=True)
        new.append(c[idx])
    c = np.concatenate(new)
    kk, idx = np.unique(keys(c), return_index=True)
    c = c[idx]
    m = ~np.isin(kk, allk)
    front = c[m]
    allv = np.concatenate([allv, front]); allk = np.concatenate([allk, kk[m]])
H = hh(allv)
S = {k: allv[H == k] for k in range(K + 1)}
def r(k):
    if k < 0: return 0
    if k == 0: return 1
    return 240 * sum(d ** 3 for d in range(1, k + 1) if k % d == 0)
assert all(len(S[k]) == r(k) for k in range(K + 1))
print('E8 listed', round(time.time() - t0, 1))


def rand_vec():
    x = tuple(int(c) for c in rng.integers(-3, 4, 8))
    return (x, int(rng.integers(-4, 5)), int(rng.integers(-4, 5)))


def rand_inside():
    while True:
        P = rand_vec()
        if pr(P, P) < 0 and P[1] + P[2] > 0:
            return P


# ================= A. the energy law (P1)
okA = okB = True
for _ in range(3000):
    P = rand_vec(); x, L, n = P
    M2 = -pr(P, P); xx = 2 * hs(x)
    if L != 0:
        okA &= Fr(xx + M2, 2 * L) == n
    okB &= (L + n) ** 2 == 2 * xx + (L - n) ** 2 + 2 * M2
R['A_energy_law'] = {'frame_is_(xx+M2)/(2 level)_when_level_not_0': bool(okA),
                     '(level+frame)^2 = 2 xx + (level-frame)^2 + 2 M2': bool(okB),
                     'M2_of_a_root': -2, 'M2_light_line': 0, 'M2_inside': 'positive even whole numbers'}

# ================= B. shifts (P2)
ok_form = ok_comp = ok_inner = True
for _ in range(1000):
    P, Q = rand_vec(), rand_vec()
    u = tuple(int(c) for c in rng.integers(-2, 3, 8)); w = tuple(int(c) for c in rng.integers(-2, 3, 8))
    ok_form &= pr(shift(u, P), shift(u, Q)) == pr(P, Q)
    ok_comp &= shift(u, shift(w, P)) == shift(tuple(a + b for a, b in zip(u, w)), P)
    if P[1] != 0:   # Galileo's inner energy: frame - xx/(2 level)
        f = lambda V: Fr(V[2]) - Fr(2 * hs(V[0]), 2 * V[1])
        ok_inner &= f(shift(u, P)) == f(P)
# a root's shift as two mirrors in stack roots a frame apart
which = None
al = tuple(int(c) for c in ROOTS[17])
for (f1, f2) in itertools.product((-1, 0, 1), repeat=2):
    for s in (1, -1):
        good = True
        for _ in range(60):
            P = rand_vec()
            good &= mirror((al, 0, f1), mirror((al, 0, f2), P)) == shift(tuple(s * c for c in al), P)
        if good:
            which = {'first_mirror_frame': f2, 'second_mirror_frame': f1, 'shift_by': 'the root' if s == 1 else 'its opposite'}
            break
    if which: break
TDAY = (1, 0, 0, 3, 0, 2, 0, 1)
P = ((1, 2, 0, -1, 3, 0, 1, 1), 2, 5)
dayP = shift(TDAY, P)
R['B_shifts'] = {'keeps_form': bool(ok_form), 'T_u_T_w_is_T_(u+w)': bool(ok_comp),
                 'keeps_frame_less_xx_over_2level': bool(ok_inner),
                 'root_shift_is_two_stack_mirrors': which,
                 'pairing_of_those_two_mirror_roots': pr((al, 0, 0), (al, 0, 1)),
                 'day_vector_square': 2 * hs(TDAY),
                 'day_is_shift_by_T': dayP == (tuple(a + 2 * b for a, b in zip(P[0], TDAY)), 2,
                                                5 + int(np.asarray(P[0]) @ C8 @ np.asarray(TDAY)) + 15 * 2)}
print('B', R['B_shifts'])

# ================= C. speed (P3, P8)
def v2(P, t=OBS):
    """speed squared of P for the observer t (an inside vector): 1 - P.P t.t / (P.t)^2; None if P.t = 0."""
    d = pr(P, t)
    if d == 0: return None
    return 1 - Fr(pr(P, P) * pr(t, t), d * d)
ok = True
for _ in range(2000):
    P = rand_vec()
    s = P[1] + P[2]
    if s: ok &= v2(P) == 1 + Fr(2 * pr(P, P), s * s)
okinv = True; okcone = True
for _ in range(400):
    P = rand_vec(); t = rand_inside()
    P2, t2 = P, t
    for i in rng.integers(0, 10, 12):
        P2, t2 = mirror(NODES[i], P2), mirror(NODES[i], t2)
        okcone &= (t2[1] + t2[2] > 0)
    okinv &= v2(P, t) == v2(P2, t2)
root_speed = {}
for s in range(-3, 7):
    root_speed[s] = None if s == 0 else str(1 + Fr(4, s * s))
# tilt against speed along the bowl of places (level one): x.x = 2(frame+1)
tilt_speed = [{'frame': n, 'tilt_squared': 2 * (n + 1), 'speed_squared': (str(1 + Fr(4, (n + 1) ** 2)) if n != -1 else 'no time part')}
              for n in (-1, 0, 1, 2, 5, 10, 100)]
R['C_speed'] = {'formula_for_observer_(0,1,1)': 'speed squared = 1 + 2 form / (level + frame)^2', 'formula_holds': bool(ok),
                'kept_by_random_words_of_the_ten_mirrors_applied_to_thing_and_observer': bool(okinv),
                'inside_vectors_with_level+frame>0_stay_so': bool(okcone),
                'speed_squared_of_a_root_by_level+frame': root_speed,
                'places_tilt_against_speed': tilt_speed}
print('C', ok, okinv, okcone)

# ================= D. the observer (0,1,1) (P4)
moved = [i + 1 for i in range(10) if mirror(NODES[i], OBS) != OBS]
perp = sum((240 if L == 0 else r(1 - L * L)) for L in range(-3, 4))  # roots (x, L, -L): half-square 1 - L^2
R['D_observer'] = {'node_mirrors_that_move_(0,1,1)': moved,
                   'its_image_under_the_closing_mirror': mirror(NODES[8], OBS),
                   'same_as_shift_by_minus_top_root': mirror(NODES[8], OBS) == shift(tuple(int(-c) for c in THETA), OBS),
                   'roots_at_right_angles_to_it': perp,
                   'made_of': 'stack root (a,0,1) + place (-a,1,0), pairing %d' % pr((al, 0, 1), (tuple(-c for c in al), 1, 0))}
print('D', R['D_observer'])

# ================= E. families under the ten mirrors (P5)
def reduce10(V):
    V = V.copy()
    steps = 0
    while True:
        Pm = V @ C10
        mask = Pm > 0
        has = mask.any(1)
        if not has.any(): break
        idx = mask.argmax(1)
        rows = np.nonzero(has)[0]
        V[rows, idx[rows]] -= Pm[rows, idx[rows]]
        steps += 1
        assert steps < 100000
    return V
def cell_vectors(L, n, k):
    """all (x, L, n) of form -2k, as ten-vectors"""
    h = L * n - k
    if h < 0 or h > K: return np.zeros((0, 10), dtype=np.int64)
    X = S[h]
    V = np.zeros((len(X), 10), dtype=np.int64)
    V[:, :8] = X + (n + L) * THETA
    V[:, 8] = n + L; V[:, 9] = L
    return V
fam = {}
PMAX = 7
for k in range(0, 5):
    Vs = []
    for L in range(0, PMAX + 1):
        for n in range(0, PMAX + 1):
            if L + n <= 0 or L * n > PMAX: continue
            if k == 0 and (L > 4 or n > 4): continue
            Vs.append(cell_vectors(L, n, k))
    V = np.concatenate(Vs)
    g = np.gcd.reduce(V, axis=1)
    prim = V[g == 1]; nonprim = V[g > 1]
    Rd = reduce10(prim)
    uniq, inv, cnt = np.unique(Rd, axis=0, return_inverse=True, return_counts=True)
    inv = inv.ravel()
    forms = []
    for j, u in enumerate(uniq):
        x, L, n = from10(u)
        members = prim[inv == j]
        mem = [from10(m) for m in members[:20000]]
        rest_members = sorted({(m[1], m[2]) for m in mem if not any(m[0])})
        forms.append({'corner_vector': {'x': list(x), 'x_half_square': hs(x), 'level': L, 'frame': n},
                      'members_in_the_box': int(cnt[j]),
                      'members_with_E8_part_nought_(level,frame)': rest_members,
                      'cells_(level,frame)': sorted({(int(m[9]), int(m[8] - m[9])) for m in members})[:12]})
    fam[-2 * k] = {'vectors_in_box': int(len(V)), 'primitive': int(len(prim)), 'not_primitive': int(len(nonprim)),
                   'families_of_primitive_ones': len(uniq), 'families': forms}
    print('E form', -2 * k, len(V), len(prim), 'families', len(uniq), round(time.time() - t0, 1))
R['E_families'] = {'box': 'level, frame >= 0, level + frame > 0, level x frame <= %d (<= 4 each for the light line)' % PMAX,
                   'by_form': fam}

# ================= F. the interval between two things (P9)
def kind_of_gap(p):
    return 'the same' if False else ('time-like' if p > 2 else 'light-like (or the same root)' if p == 2 else 'space-like')
# from the tenth node's root (0,1,-1): pairing with (y, m, g) is m - g whatever y
rows = []
for m in range(-2, 4):
    for g in range(-2, 5):
        cnt = 240 if m == 0 else r(1 + m * g)
        if cnt == 0: continue
        p = m - g
        if (m, g) == (1, -1): note = 'itself'
        else: note = ''
        rows.append({'level': m, 'frame': g, 'roots': cnt, 'pairing': p, 'form_on_the_difference': 4 - 2 * p,
                     'apart': kind_of_gap(p) if not note else 'itself',
                     'their_sum_is': 'inside' if p < -2 else 'on the light line' if p == -2 else 'a root' if p == -1 else 'beside'})
        if m == 0 or 1 + m * g <= K:
            assert pr(TENTH, (tuple(int(c) for c in (S[1 + m * g][0] if m else ROOTS[0])), m, g)) == p
R['F_interval_from_tenth_root'] = rows
# from a stack root (a, 0, 0): pairing with (y, m, g) is a.y
a = np.asarray(al)
rows = []
for m in range(-2, 4):
    for g in range(-1, 4):
        if m == 0:
            Y = ROOTS
        else:
            h = 1 + m * g
            if h < 0 or h > K: continue
            Y = S[h]
        p = Y @ C8 @ a
        rows.append({'level': m, 'frame': g, 'roots': int(len(Y)), 'time-like (pairing > 2)': int((p > 2).sum()),
                     'light-like or same (pairing 2)': int((p == 2).sum()), 'space-like (pairing < 2)': int((p < 2).sum()),
                     'sum inside (pairing < -2)': int((p < -2).sum()), 'pairings': {int(v): int(c) for v, c in zip(*np.unique(p, return_counts=True))}})
R['F_interval_from_a_stack_root'] = rows
# two places x, y: pairing 2 - d/2
R['F_two_places'] = [{'squared_distance': 2 * h, 'pairing': 2 - h, 'how_many': r(h),
                      'apart': 'the same' if h == 0 else 'space-like', 'their_sum_is': 'inside' if 2 - h < -2 else 'on the light line' if 2 - h == -2 else 'a root' if h == 3 else 'beside'}
                     for h in range(0, 8)]
R['F_stack_alone'] = {'pairings': [-2, -1, 0, 1, 2], 'counts_per_frame': [1, 56, 126, 56, 1],
                      'time-like_pairs': 0, 'light-like_pairs': 'the same root at two frames, any gap', 'rest': 'space-like'}
print('F done')

# ================= G. mass: bodies as sums of two roots; least stretch between two bodies (P6)
def ways_two_roots(P, Bd):
    """roots a with a.P = P.P/2 (then P - a is a root too). Ordered pairs; by level of a."""
    x, L, n = P; k = -pr(P, P) // 2
    x = np.asarray(x); by = {}
    for m in range(-Bd, Bd + 1):
        for g in range(-Bd, Bd + 1):
            if m == 0: Y = ROOTS
            else:
                h = 1 + m * g
                if h < 0 or h > K: continue
                Y = S[h]
            c = int(((Y @ C8 @ x) - (L * g + m * n) == -k).sum())
            if c: by[m] = by.get(m, 0) + c
    return by
bodies = []
for k in range(1, 5):
    for f in fam[-2 * k]['families']:
        cv = f['corner_vector']; P = (tuple(cv['x']), cv['level'], cv['frame'])
        w4, w6 = ways_two_roots(P, 4), ways_two_roots(P, 6)
        bodies.append({'M2': 2 * k, 'vector': [list(P[0]), P[1], P[2]], 'x_half_square': hs(P[0]),
                       'ordered_pairs_of_roots': sum(w6.values()), 'pairs': sum(w6.values()) // 2,
                       'by_level_of_first_root': w6, 'same_in_smaller_box': w4 == w6,
                       'can_be_brought_to_E8_part_nought': bool(f['members_with_E8_part_nought_(level,frame)']),
                       'speed_squared_for_(0,1,1)': str(v2(P))})
R['G_bodies'] = bodies
R['G_smallest_inside_by_cell'] = [{'level': L, 'frame': n, 'form_-2': r(L * n - 1), 'form_-4': r(L * n - 2), 'form_-6': r(L * n - 3)}
                                  for L in range(1, 5) for n in range(1, 5) if L * n <= 6]
least = []
for k in range(1, 5):
    P = (Z8, 1, k)
    best = None; count = 0; ex = None
    for L in range(0, PMAX + 1):
        for n in range(0, PMAX + 1):
            h = L * n - k
            if L + n <= 0 or h < 0 or h > K: continue
            d = -(-(1 * n + L * k))            # -(P.Q) = n + k L, the same for every x in the cell
            g = Fr(n + k * L, 2 * k)
            if (L, n) == (1, k) and h == 0: continue
            if g <= 1: continue
            if best is None or g < best: best, count, ex = g, r(h), (L, n, h)
            elif g == best: count += r(h)
    least.append({'M2': 2 * k, 'body': '(0, 1, %d)' % k, 'least_stretch': str(best), 'bodies_at_it': count,
                  'example_cell_(level,frame,half-square)': ex, 'least_speed_squared': str(1 - 1 / (best * best)),
                  'equals_1+1/M2': best == 1 + Fr(1, 2 * k)})
R['G_least_stretch'] = least
print('G done', round(time.time() - t0, 1))

# ================= H. the three kinds of move from two mirrors (P7); clock (P6)
def mat_of(f):
    M = np.zeros((10, 10), dtype=object)
    for i in range(10):
        e = np.zeros(10, dtype=np.int64); e[i] = 1
        M[:, i] = [int(c) for c in to10(f(from10(e)))]
    return M
def gamma(P, Q):
    """stretch between two inside vectors of the same form: -(P.Q)/(-P.P)"""
    return Fr(-pr(P, Q), -pr(P, P))
def einstein_adds(g1, g2, g12):
    return (g12 - g1 * g2) ** 2 == (g1 * g1 - 1) * (g2 * g2 - 1)
mal = tuple(-c for c in al)
y6 = tuple(int(c) for c in S[6][0])
pairs = {
    'pairing 0: two stack roots at right angles': None,
    'pairing -1: two stack roots that meet': None,
    'pairing 2: a stack root at frames 0 and 1': ((al, 0, 0), (al, 0, 1)),
    'pairing -3: stack root (a,0,1) and place (-a,1,0)': ((al, 0, 1), (mal, 1, 0)),
    'pairing -4: the tenth root and a place at squared distance 12': (TENTH, (y6, 1, 5)),
}
p_arr = ROOTS @ C8 @ np.asarray(al)
pairs['pairing 0: two stack roots at right angles'] = ((al, 0, 0), (tuple(int(c) for c in ROOTS[np.nonzero(p_arr == 0)[0][0]]), 0, 0))
pairs['pairing -1: two stack roots that meet'] = ((al, 0, 0), (tuple(int(c) for c in ROOTS[np.nonzero(p_arr == -1)[0][0]]), 0, 2))
moves = []
I10 = np.eye(10, dtype=object)
for name, (ra, rb) in pairs.items():
    p = pr(ra, rb)
    M = mat_of(lambda V: mirror(ra, mirror(rb, V)))
    order = None; Pw = I10.copy()
    for j in range(1, 13):
        Pw = Pw.dot(M)
        if (Pw == I10).all(): order = j; break
    N = (M - I10)
    unip = next((j for j in range(1, 5) if (np.linalg.matrix_power(N.astype(np.int64), j) == 0).all()), None)
    fixed_dim = 10 - int(np.linalg.matrix_rank(N.astype(np.float64)))
    row = {'pair': name, 'pairing': p, 'trace': int(sum(M[i, i] for i in range(10))), 'comes_back_after': order,
           '(move - 1)^k = 0 at k': unip, 'directions_left_alone': fixed_dim,
           'kind': 'turn' if order else ('shift' if unip else 'boost')}
    if abs(p) > 2:
        Pb = add(ra, rb) if p < 0 else add(ra, rb, -1)
        gs = [Fr(1)]
        V = Pb; orbit = [Pb]
        for j in range(4):
            V = mirror(ra, mirror(rb, V)); orbit.append(V); gs.append(gamma(Pb, V))
        row.update({'body_in_the_plane': [list(Pb[0]), Pb[1], Pb[2]], 'its_form': pr(Pb, Pb),
                    'body_after_1_2_3_4_boosts_(level,frame,x_half_square)': [(V[1], V[2], hs(V[0])) for V in orbit[1:]],
                    'stretch_after_1_2_3_4': [str(g) for g in gs[1:]],
                    'stretch_formula_(p^2-2)/2': str(Fr(p * p - 2, 2)),
                    'speeds_squared': [str(1 - 1 / (g * g)) for g in gs[1:]],
                    'speeds_add_Einsteins_way_1+1=2,1+2=3,2+2=4,1+3=4': [einstein_adds(gs[1], gs[1], gs[2]), einstein_adds(gs[1], gs[2], gs[3]),
                                                                    einstein_adds(gs[2], gs[2], gs[4]), einstein_adds(gs[1], gs[3], gs[4])],
                    'stretch_factor_of_the_two_light_lines': '(%d + root of %d) / 2' % (p * p - 2, (p * p - 2) ** 2 - 4)})
    moves.append(row)
R['H_two_mirrors'] = moves
# shifts from rest
sh = []
for h in range(1, 5):
    u = tuple(int(c) for c in S[h][0])
    g1 = gamma(OBS, shift(u, OBS)); g2 = gamma(OBS, shift(u, shift(u, OBS))); g3 = gamma(OBS, shift(u, shift(u, shift(u, OBS))))
    sh.append({'square_of_u': 2 * h, 'moved_body': '(u, 1, %d)' % shift(u, OBS)[2], 'stretch': str(g1), 'is_1+uu/4': g1 == 1 + Fr(2 * h, 4),
               'speed_squared': str(1 - 1 / (g1 * g1)), 'stretch_after_two': str(g2), 'after_three': str(g3),
               'two_shifts_add_Einsteins_way': einstein_adds(g1, g1, g2),
               'Galileo_would_give_speed_squared_for_two': str(4 * (1 - 1 / (g1 * g1))), 'real_speed_squared_for_two': str(1 - 1 / (g2 * g2))})
R['H_shifts_from_rest'] = sh
gday = gamma(OBS, shift(TDAY, OBS))
R['H_day_on_the_smallest_body'] = {'body_after_a_day': '(T, 1, %d)' % shift(TDAY, OBS)[2], 'stretch': str(gday), 'speed_squared': str(1 - 1 / (gday * gday)),
                                   'stretch_after_k_days_k=1..4': [str(gamma(OBS, shift(tuple(k * c for c in TDAY), OBS))) for k in range(1, 5)]}
# fraction speeds for the observer (0,1,1): bodies with (level+frame)^2 - 4k a square
fr = []
for k in range(1, 9):
    for s in range(2, 12):
        q2 = s * s - 4 * k
        if q2 < 0: continue
        q = int(round(q2 ** 0.5))
        if q * q != q2: continue
        cells = [(L, s - L, r(L * (s - L) - k)) for L in range(0, s + 1) if L * (s - L) - k >= 0]
        fr.append({'M2': 2 * k, 'level+frame': s, 'speed': str(Fr(q, s)), 'cells_(level,frame,how_many)': cells})
R['H_bodies_at_a_fraction_of_the_top_speed'] = fr[:14]
# (0,2,2) at rest and (0,1,4) at 3/5: is there a move? one is twice a vector, the other is not
R['H_rest_to_three_fifths'] = {'at_rest': '(0,2,2), twice (0,1,1)', 'moving': '(0,1,4), not a multiple', 'speed_squared': str(v2((Z8, 1, 4))),
                               'a_move_joins_them': False, 'why': 'every move keeps "is a multiple"'}
print('H done', round(time.time() - t0, 1))

def clean(o):
    if isinstance(o, dict): return {str(k): clean(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)): return [clean(v) for v in o]
    if isinstance(o, (np.integer,)): return int(o)
    if isinstance(o, (np.bool_,)): return bool(o)
    return o

# ================= I. what stands at right angles to each body (its own "all at once"); added after the first pass
def perp_roots(P, Bd):
    x, L, n = P; x = np.asarray(x); by = {}
    for m in range(-Bd, Bd + 1):
        for g in range(-Bd, Bd + 1):
            if m == 0: Y = ROOTS
            else:
                h = 1 + m * g
                if h < 0 or h > K: continue
                Y = S[h]
            c = int(((Y @ C8 @ x) - (L * g + m * n) == 0).sum())
            if c: by[m] = by.get(m, 0) + c
    return by
for b in R['G_bodies']:
    P = (tuple(b['vector'][0]), b['vector'][1], b['vector'][2])
    w = perp_roots(P, 6)
    b['roots_at_right_angles'] = sum(w.values()); b['those_by_level'] = w; b['same_in_smaller_box_'] = perp_roots(P, 4) == w
    b['node_mirrors_that_move_it'] = [i + 1 for i in range(10) if mirror(NODES[i], P) != P]
print('I done', [(b['M2'], b['roots_at_right_angles'], b['node_mirrors_that_move_it']) for b in R['G_bodies']])

# ================= the note's tables as data
N = {'title': 'The first read-off: motion', 'run': 'sims/run1405', 'date': '28 Nov',
     'put_in': {'coordinates': '(x, level, frame) as in the-web.json', 'form': 'x.x - 2 level frame',
                'observer': 'an inside vector t; time part of P = -(P.t)/root(-t.t); speed = space part over time part',
                'first_observer': '(0, 1, 1)', 'names_tried': {'frame': 'light-front energy', 'level': 'the mass-like light-front momentum',
                'x': 'momentum across', 'minus the form': 'mass squared'}},
     'energy_law': R['A_energy_law'], 'shifts': R['B_shifts'], 'speed': R['C_speed'], 'observer': R['D_observer'],
     'families': {f: {'families': v['families_of_primitive_ones'], 'vectors_tried': v['primitive'],
                      'corner_vectors': [dict(c['corner_vector'], members_in_box=c['members_in_the_box'],
                                              members_with_E8_part_nought=c['members_with_E8_part_nought_(level,frame)']) for c in v['families']]}
                  for f, v in R['E_families']['by_form'].items()},
     'interval_from_tenth_root': R['F_interval_from_tenth_root'],
     'interval_from_a_stack_root': [{k: v for k, v in row.items() if k != 'pairings'} for row in R['F_interval_from_a_stack_root']],
     'two_places': R['F_two_places'], 'stack_alone': R['F_stack_alone'],
     'bodies': R['G_bodies'], 'smallest_inside_by_cell': R['G_smallest_inside_by_cell'], 'least_stretch': R['G_least_stretch'],
     'two_mirrors': R['H_two_mirrors'], 'shifts_from_rest': R['H_shifts_from_rest'], 'day_on_the_smallest_body': R['H_day_on_the_smallest_body'],
     'fraction_speeds': R['H_bodies_at_a_fraction_of_the_top_speed'], 'rest_to_three_fifths': R['H_rest_to_three_fifths'],
     'verdicts': [
      ['one top speed, the same for every observer', 'one cone (form nought), kept by every mirror; speed for an observer is 1 exactly on it', 'in part', 'an observer is an inside vector; speed = space part over time part', 'every single thing (root) is outside the cone, speed above one; nine space directions, not three'],
      ['rest and motion are relative', 'every body of form -2 is carried to (0,1,1) by the mirrors; a body is at rest for itself', 'in part', 'the same', 'bodies of other mass fall into families that no move joins; no small speeds'],
      ['the interval', 'the form on the difference: 4 - 2 pairing; all three kinds occur in the web; the stack has no time-like pair', 'yes (as a form)', 'that the difference of two things is a gap between two events', 'what an event is; the stack sees no gap in frames'],
      ['energy, momentum, mass', 'frame = (x.x + M2)/(2 level), and (level+frame)^2 = 2 x.x + (level-frame)^2 + 2 M2, with M2 = -form; all ten numbers add in a sum', 'yes for inside vectors; a root has M2 = -2', 'the names for frame, level, x', 'why a body; units (a root of two hangs loose)'],
      ['the slowed clock and shortened ruler', 'the stretch 1 + u.u/4 under a shift from rest; 7/2 and 7 under two-mirror boosts', 'in part', 'time part as above', 'a clock on a body; a ruler; any small speed'],
      ['adding speeds', 'tilts add plainly under shifts; two-mirror boosts (pairing beyond 2) add speeds Einstein\'s way exactly', 'yes, both', 'none beyond the observer', 'boosts by any amount: the least is fixed'],
      ['a moving observer', 'an inside vector after a move; the closing mirror is the one node mirror that moves (0,1,1)', 'in part', 'that an observer is an inside vector', 'what in the machine is an observer']]}
json.dump(clean(N), open(os.path.join(os.path.dirname(__file__), '..', '..', 'notes', 'atlas-stack-web', 'motion-read-off.json'), 'w'), indent=1)
R['seconds'] = round(time.time() - t0, 1)
json.dump(clean(R), open(os.path.join(os.path.dirname(__file__), 'results.json'), 'w'), indent=1)
print('written', R['seconds'])
