"""Run 1409: round a place. A read-off of the atlas of the stack and the web. Exact whole numbers.

Put in: E8 and the tower's order of nodes (tower/e8.py); the ten-node table of Physics/Billiard/Ten (node 9 the
closing node, on node 8 only; node 10 the tenth, on node 9 only); the coordinates of Physics/Billiard/Ten:
level = coefficient on node 10; frame = coefficient on node 9 less the level; E8 part = the first eight
coefficients less (coefficient on node 9) times the top root. A place = a root at level one (CRY-241).
The day of the nine, as what-moves.md has it: (x, level, frame) -> (x + level T, level,
frame + x.T + 15 level), T = (1,0,0,3,0,2,0,1). "A body" here = an inside vector at level one (a reading)."""
import sys, json, os, time
from fractions import Fraction as Fr
from collections import Counter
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
assert len(ROOTS) == 240
TDAY = np.array((1, 0, 0, 3, 0, 2, 0, 1), dtype=np.int64)
R = {}


def hh(X):
    X = np.atleast_2d(X)
    return np.einsum('ij,jk,ik->i', X, C8, X) // 2


def sigma3(k):
    return sum(d ** 3 for d in range(1, k + 1) if k % d == 0)


def r(k):
    return 0 if k < 0 else (1 if k == 0 else 240 * sigma3(k))


def ten(x, L, n):
    """(E8 part, level, frame) -> the ten coefficients on the ten nodes."""
    c9 = n + L
    v = np.zeros(10, dtype=np.int64)
    v[:8] = np.array(x, dtype=np.int64) + c9 * THETA
    v[8] = c9
    v[9] = L
    return v


def co(v):
    return v[:8] - v[8] * THETA, int(v[9]), int(v[8] - v[9])


def f10(v, w):
    return int(v @ C10 @ w)


def place(x):
    x = np.array(x, dtype=np.int64)
    return ten(x, 1, int(hh(x)[0]) - 1)


# ---- E8's whole vectors up to half-square K
K = 7
OFF, B = 40, 80


def keys(X):
    k = np.zeros(len(X), dtype=np.int64)
    for j in range(8):
        k = k * B + (X[:, j] + OFF)
    return k


allv = np.zeros((1, 8), dtype=np.int64)
allk = keys(allv)
front = allv
while len(front):
    new = []
    for i in range(0, len(front), 4000):
        c = (front[i:i + 4000, None, :] + ROOTS[None, :, :]).reshape(-1, 8)
        c = c[hh(c) <= K]
        kk = keys(c)
        _, idx = np.unique(kk, return_index=True)
        new.append(c[idx])
    c = np.concatenate(new)
    kk, idx = np.unique(keys(c), return_index=True)
    c = c[idx]
    m = ~np.isin(kk, allk)
    front = c[m]
    allv = np.concatenate([allv, front])
    allk = np.concatenate([allk, kk[m]])
H = hh(allv)
S = {k: allv[H == k] for k in range(K + 1)}
R['e8_counts'] = {k: int(len(S[k])) for k in range(K + 1)}
assert all(len(S[k]) == r(k) for k in range(K + 1))
print('E8 counts ok', round(time.time() - t0, 1))
rng = np.random.default_rng(1409)

# coordinates agree with the ten-node form
ok = True
for _ in range(2000):
    v = rng.integers(-5, 6, 10); w = rng.integers(-5, 6, 10)
    (x, l, f), (y, m_, g) = co(v), co(w)
    ok &= f10(v, w) == int(x @ C8 @ y) - (l * g + m_ * f)
    ok &= bool((ten(x, l, f) == v).all())
R['form_in_coordinates_ok'] = bool(ok)

# =========================================================== 1. the bowl as seen by a thing
sec1 = {}
# (a) the pairing and the meeting frame, checked with the ten-node form
ok_pair = True; ok_sum = True
for _ in range(3000):
    k = int(rng.integers(0, K + 1)); x = S[k][rng.integers(0, len(S[k]))]
    a = ROOTS[rng.integers(0, 240)]; m_ = int(rng.integers(-6, 7))
    P = place(x); Th = ten(a, 0, m_)
    ax = int(a @ C8 @ x)
    ok_pair &= f10(P, Th) == ax - m_
    Tm = ten(a, 0, ax + 1)                       # the frame at which it meets
    ok_sum &= f10(P, Tm) == -1 and bool((P + Tm == place(x + a)).all())
sec1['pairing_is_ax_minus_m'] = bool(ok_pair)
sec1['meets_at_frame_1_plus_ax_and_sum_is_place_x_plus_a'] = bool(ok_sum)
# (b) how the 240 things' meeting frames spread, for a place at each distance
rows = []
for k in range(0, K + 1):
    X = S[k]
    sub = X if len(X) <= 3000 else X[rng.choice(len(X), 3000, replace=False)]
    P_ = sub @ C8 @ ROOTS.T                      # a.x for each place (row) and root (col)
    dists = Counter()
    for row in P_:
        dists[tuple(sorted(Counter(int(v) for v in row).items()))] += 1
    kinds = []
    for dist, cnt in sorted(dists.items(), key=lambda t: -t[1]):
        d = dict(dist)
        kinds.append({'places_of_this_kind_in_sample': int(cnt),
                      'things_by_meeting_frame': {str(1 + p): int(c) for p, c in sorted(d.items())},
                      'earliest': 1 + min(d), 'latest': 1 + max(d)})
    rows.append({'square_of_x': 2 * k, 'frame_of_the_place': k - 1, 'places': int(len(X)), 'sampled': int(len(sub)),
                 'kinds': kinds})
sec1['meeting_frames_by_distance'] = rows
# (c) along one straight line of places x = j * b (b a root): the thing a = b, a at 60 degrees, at right angles
b = ROOTS[0]
pb = ROOTS @ C8 @ b
line = []
for name, sel in (('the root b itself', 2), ('a root at sixty degrees to b', 1), ('a root at right angles to b', 0),
                  ('a root at 120 degrees to b', -1), ('the opposite of b', -2)):
    a = ROOTS[np.where(pb == sel)[0][0]]
    line.append({'thing': name, 'pairing_with_b': sel,
                 'meeting_frame_at_x_equals_j_b': {str(j): int(1 + j * sel) for j in range(-3, 4)},
                 'frame_of_the_place_j_b': {str(j): int(j * j - 1) for j in range(-3, 4)}})
sec1['along_a_line'] = line
# (d) a front: the thing (a, m) meets exactly the places with a.x = m - 1; how many of them within square 2K
fr = {}
a = ROOTS[0]
for m_ in range(-3, 6):
    fr[str(m_)] = {str(2 * k): int(((S[k] @ C8 @ a) == m_ - 1).sum()) for k in range(0, K + 1)}
sec1['front_places_met_by_frame_and_square'] = fr
R['one_thing_and_the_bowl'] = sec1
print('1 done', sec1['pairing_is_ax_minus_m'], sec1['meets_at_frame_1_plus_ax_and_sum_is_place_x_plus_a'])

# =========================================================== 2. two places
sec2 = {}
ok = True
gap_by_d = {}
for _ in range(4000):
    kx = int(rng.integers(0, 6)); x = S[kx][rng.integers(0, len(S[kx]))]
    kd = int(rng.integers(1, K + 1)); dl = S[kd][rng.integers(0, len(S[kd]))]
    y = x + dl
    Px, Py = place(x), place(y)
    D = Px - Py; Sm = Px + Py
    d = 2 * kd
    ok &= f10(D, D) == d and f10(Px, Py) == 2 - d // 2 and f10(Sm, Sm) == 8 - d
    ok &= co(D)[1] == 0 and co(Sm)[1] == 2
    gap_by_d.setdefault(d, set()).add(co(D)[2])
sec2['difference_square_is_d_pairing_2_minus_half_d_sum_8_minus_d'] = bool(ok)
tab = []
for kd in range(0, K + 1):
    d = 2 * kd
    kind_sum = 'twice the place (square 8)' if d == 0 else 'beside (square %d)' % (8 - d) if d < 6 else \
        'a root of level two' if d == 6 else 'a nought-vector at level two' if d == 8 else 'inside, square %d' % (8 - d)
    kind_diff = 'nought' if d == 0 else 'a stack root' if d == 2 else 'beside, in the stack (square %d)' % d
    # frame gaps: from the centre, and over all places x of square 2 and 4
    gaps0 = sorted(set(int(v) for v in hh(S[kd])))   # from the centre: the far one is kd frames up
    g2 = sorted(set(int(v) for v in (hh((S[1][:40, None, :] + S[kd][None, :2000, :]).reshape(-1, 8)) - 1)))
    tab.append({'squared_distance': d, 'places_at_this_distance': int(len(S[kd])), 'pairing': 2 - kd,
                'square_of_the_difference': d, 'the_difference_is': kind_diff,
                'square_of_the_sum': 8 - d, 'the_sum_is': kind_sum,
                'frame_gap_seen_from_one_of_the_two': gaps0,
                'frame_gaps_seen_from_a_place_of_square_2': [g2[0], g2[-1]],
                'frame_gaps_seen_in_random_pairs': [min(gap_by_d.get(d, {0})), max(gap_by_d.get(d, {0}))]})
sec2['by_squared_distance'] = tab
# the shift changes the frame gap of a pair and nothing else: gap -> gap + u.(x - y)
x = S[2][5]; y = S[3][17]; ex = []
for u in (S[0][0], S[1][0], S[1][100], S[2][7], S[3][3]):
    ex.append({'shift_square': int(2 * hh(u)[0]), 'frame_gap': int(hh(x + u)[0] - hh(y + u)[0]),
               'squared_distance': int(2 * hh(x - y)[0])})
sec2['one_pair_under_shifts'] = ex
R['two_places'] = sec2
print('2 done', ok)

# =========================================================== 3. a clock at a place; one body
sec3 = {}


def day(v):
    x, L, n = co(v)
    return ten(x + L * TDAY, L, n + int(x @ C8 @ TDAY) + 15 * L)


# the day keeps the form (check) and what it does to the two parts of a pairing
ok = True; alike = True
for _ in range(2000):
    v = rng.integers(-4, 5, 10); w = rng.integers(-4, 5, 10)
    ok &= f10(day(v), day(w)) == f10(v, w)
sec3['day_keeps_every_pairing'] = bool(ok)
per_day = Counter()
for _ in range(3000):
    k = int(rng.integers(0, K + 1)); x = S[k][rng.integers(0, len(S[k]))]
    a = ROOTS[rng.integers(0, 240)]; m_ = int(rng.integers(-5, 6))
    P = place(x); Th = ten(a, 0, m_)
    P1, T1 = day(P), day(Th)
    x1, _, _ = co(P1); a1, _, m1 = co(T1)
    alike &= bool((a1 == a).all()) and (m1 - m_) == int(a @ C8 @ TDAY) and \
        int(a1 @ C8 @ x1) - int(a @ C8 @ x) == int(a @ C8 @ TDAY) and f10(P1, T1) == f10(P, Th)
sec3['e8_part_of_pairing_grows_by_frames_a_day_at_every_place'] = bool(alike)
fd = Counter(int(v) for v in ROOTS @ C8 @ TDAY)
sec3['things_by_frames_a_day'] = {str(k): int(v) for k, v in sorted(fd.items())}
# things met at a place, by frame (each place is met by 240 things, one for each root)
sec3['things_met_by_a_place_in_all'] = 240
# two bodies / a body: B = (b, 1, f); q = f - half-square(b) + 1 (frames above the bowl)
body_rows = []
okb = True
for q in (0, 1, 2, 3, 4):
    Bq = ten(np.zeros(8, dtype=np.int64), 1, q - 1)
    row = {'frames_above_the_bowl_q': q, 'vector': '(0, 1, %d)' % (q - 1), 'square': f10(Bq, Bq),
           'kind': 'a place (a root)' if q == 0 else 'a nought-vector' if q == 1 else 'inside',
           'pairing_with_places_by_squared_distance': {}, 'places_it_meets': None,
           'square_of_body_plus_place': {}}
    for k in range(0, K + 1):
        vals = set()
        sq = set()
        for x in S[k][:400]:
            P = place(x)
            vals.add(f10(Bq, P)); sq.add(f10(Bq + P, Bq + P))
        assert len(vals) == 1 and len(sq) == 1
        p = vals.pop()
        okb &= (p == 2 - k - q)
        row['pairing_with_places_by_squared_distance'][str(2 * k)] = p
        row['square_of_body_plus_place'][str(2 * k)] = sq.pop()
    dm = 6 - 2 * q
    row['places_it_meets'] = {'squared_distance': dm if dm >= 0 else None, 'count': r(dm // 2) if dm >= 0 else 0}
    body_rows.append(row)
sec3['body_at_the_centre'] = body_rows
sec3['body_pairing_is_2_minus_half_d_minus_q'] = bool(okb)
# a body made as the brief says: a stack root at frame m plus the centre place
made = []
for m_ in (1, 2, 3, 4, 5):
    a = ROOTS[3]
    Bm = ten(a, 0, m_) + place(np.zeros(8, dtype=np.int64))
    x, L, n = co(Bm)
    q = n - int(hh(x)[0]) + 1
    made.append({'root_at_frame': m_, 'pairing_of_root_and_centre_place': f10(ten(a, 0, m_), place(np.zeros(8, dtype=np.int64))),
                 'sum_level': L, 'sum_frame': n, 'sum_E8_part_is_the_root': bool((x == a).all()),
                 'square': f10(Bm, Bm), 'frames_above_the_bowl_q': q,
                 'sits_at': 'the place of the root (squared distance 2 from the centre)'})
sec3['root_plus_centre_place'] = made
# the body (0,1,1) as a stack root plus a place: (a, 0, 1) + place(-a)
B2 = ten(np.zeros(8, dtype=np.int64), 1, 1)
ways = sum(1 for a in ROOTS if (ten(a, 0, 1) + place(-a) == B2).all())
sec3['centre_body_as_root_at_frame_one_plus_place_of_its_opposite_ways'] = int(ways)
# what a thing of the stack sees: body against the place it sits at
same = True
for q in (1, 2, 3, 4):
    Bq = ten(np.zeros(8, dtype=np.int64), 1, q - 1)
    P0 = place(np.zeros(8, dtype=np.int64))
    for a in ROOTS:
        for m_ in range(-3, 4):
            same &= f10(Bq, ten(a, 0, m_)) == f10(P0, ten(a, 0, m_))
sec3['a_stack_thing_pairs_alike_with_body_and_with_its_place'] = bool(same)
# roots of other levels: the difference (body minus its place) pairs to -q times the level
lev = True
for _ in range(3000):
    L = int(rng.integers(-3, 4)); k = int(rng.integers(0, K + 1)); x = S[k][rng.integers(0, len(S[k]))]
    n = int(rng.integers(-4, 5)); q = int(rng.integers(1, 5))
    v = ten(x, L, n)
    Bq = ten(np.zeros(8, dtype=np.int64), 1, q - 1); P0 = place(np.zeros(8, dtype=np.int64))
    lev &= f10(Bq, v) - f10(P0, v) == -q * L
sec3['body_minus_place_pairs_to_minus_q_times_level'] = bool(lev)
# two bodies
tb = []
for q1, q2 in ((2, 2), (2, 3), (3, 3)):
    row = {'q1': q1, 'q2': q2, 'pairing_by_squared_distance': {}, 'square_of_the_two_together': {}}
    for k in range(0, 6):
        x = S[k][0]
        B1 = ten(np.zeros(8, dtype=np.int64), 1, q1 - 1)
        B2_ = ten(x, 1, k + q2 - 1)
        row['pairing_by_squared_distance'][str(2 * k)] = f10(B1, B2_)
        row['square_of_the_two_together'][str(2 * k)] = f10(B1 + B2_, B1 + B2_)
    tb.append(row)
sec3['two_bodies'] = tb
# under a day a body goes with its place
Bq = ten(S[2][3], 1, 2 + 2 - 1 + 1)   # q = f - h + 1 = 5 - 2 + 1 ... recomputed below
x, L, n = co(Bq); q0 = n - int(hh(x)[0]) + 1
x1, L1, n1 = co(day(Bq)); q1 = n1 - int(hh(x1)[0]) + 1
sec3['body_under_a_day'] = {'q_before': q0, 'q_after': q1, 'moved_by_T': bool((x1 - x == TDAY).all())}
# the frame number of a place itself, day by day: it grows by 15 + x.T; two places differ by (x - y).T a day
okg = True
for _ in range(2000):
    kx = int(rng.integers(0, 6)); x = S[kx][rng.integers(0, len(S[kx]))]
    ky = int(rng.integers(0, 6)); y = S[ky][rng.integers(0, len(S[ky]))]
    Px, Py = place(x), place(y)
    g0 = co(Px)[2] - co(Py)[2]
    Px1, Py1 = day(Px), day(Py); g1 = co(Px1)[2] - co(Py1)[2]
    Px2, Py2 = day(Px1), day(Py1); g2_ = co(Px2)[2] - co(Py2)[2]
    okg &= (g1 - g0) == int((x - y) @ C8 @ TDAY) == (g2_ - g1)
    okg &= co(Px1)[2] - co(Px)[2] == 15 + int(x @ C8 @ TDAY)
    okg &= bool((co(Px1)[0] - co(Py1)[0] == x - y).all())
sec3['frame_gap_of_two_places_grows_a_day_by_their_difference_along_T'] = bool(okg)
P0 = place(np.zeros(8, dtype=np.int64)); fr0 = []
for _ in range(6):
    fr0.append(co(P0)[2]); P0 = day(P0)
sec3['frame_of_the_centre_place_day_by_day'] = fr0
R['clock_and_body'] = sec3
print('3 done', sec3['e8_part_of_pairing_grows_by_frames_a_day_at_every_place'], okb, same, lev, ways)

# =========================================================== 4. first order and beyond
sec4 = {}
# (a) a pair of places taken together, against the level-two bowl
rows = []
for kd in range(0, K + 1):
    d = 2 * kd
    vals = set(); allowed = set()
    for _ in range(300):
        kx = int(rng.integers(0, 5)); x = S[kx][rng.integers(0, len(S[kx]))]
        y = x + S[kd][rng.integers(0, len(S[kd]))]
        z, L, n = co(place(x) + place(y))
        hz = int(hh(z)[0])
        vals.add(Fr(n) - Fr(hz - 1, 2))
        allowed.add(hz % 2)
    assert len(vals) == 1
    v = vals.pop()
    rows.append({'squared_distance': d, 'frames_above_the_level_two_bowl': str(v),
                 'formula_d_minus_6_over_4': str(Fr(d - 6, 4)),
                 'half_square_of_the_sum_E8_part_mod_2': sorted(allowed),
                 'kind': 'beside' if d < 6 else 'a root' if d == 6 else 'a nought-vector' if d == 8 else 'inside'})
sec4['pair_of_places_against_level_two_bowl'] = rows
# (b) the bowls in the tilt: frame/level - half-square(tilt) for roots at levels 1, 2, 3
bw = {}
for L in (1, 2, 3, 4):
    vals = set(); cnt = 0; steps = set()
    for k in range(0, K + 1):
        if (k - 1) % L: continue
        n = (k - 1) // L
        vals.add(Fr(n, L) - Fr(k, L * L)); cnt += len(S[k])
        # check a sample really are roots
        for x in S[k][:50]:
            v = ten(x, L, n); assert f10(v, v) == 2
    bw[str(L)] = {'frame_over_level_less_half_square_of_tilt': sorted(str(v) for v in vals),
                  'roots_checked_up_to_half_square_7': int(cnt),
                  'least_step_of_tilt': '1/%d of a root' % L,
                  'bowl_in_whole_frames': 'frame = (half-square - 1) / %d' % L}
sec4['bowl_by_level_in_the_tilt'] = bw
# (c) degree: second differences of the frame along a straight line of E8 parts, at levels 1, 2, 3
deg = {}
b = ROOTS[0]
for L in (1, 2, 3):
    # x = x0 + j * L * b stays in one family; frame = (h(x) - 1) / L
    x0 = ROOTS[5]
    fr_ = []
    for j in range(-3, 5):
        x = x0 + j * L * b
        fr_.append(Fr(int(hh(x)[0]) - 1, L))
    d1 = [fr_[i + 1] - fr_[i] for i in range(len(fr_) - 1)]
    d2 = [d1[i + 1] - d1[i] for i in range(len(d1) - 1)]
    d3 = [d2[i + 1] - d2[i] for i in range(len(d2) - 1)]
    deg[str(L)] = {'frames': [str(v) for v in fr_], 'second_differences': sorted(set(str(v) for v in d2)),
                   'third_differences': sorted(set(str(v) for v in d3))}
sec4['frames_along_a_line_second_and_third_differences'] = deg
# (d) the tenth mirror on a place: (x, 1, h-1) -> (x, h-1, 1): the tilt becomes x / (h - 1)
C = [[int(c) for c in row] for row in C10]


def mirror10(i, v):
    p = int(C10[i] @ v)
    w = v.copy(); w[i] -= p
    return w


fold = []
okf = True
for k in range(0, K + 1):
    for x in S[k][:60]:
        v = mirror10(9, place(x)); y, L, n = co(v)
        okf &= bool((y == x).all()) and L == k - 1 and n == 1
    if k >= 2:
        fold.append({'square_of_x': 2 * k, 'places': int(len(S[k])), 'level_after_the_fold': k - 1, 'frame_after': 1,
                     'tilt_after': 'x / %d' % (k - 1), 'square_of_tilt_after': str(Fr(2 * k, (k - 1) ** 2)),
                     'square_of_tilt_times_square_of_x': str(Fr(2 * k, (k - 1) ** 2) * 2 * k)})
    else:
        fold.append({'square_of_x': 2 * k, 'places': int(len(S[k])), 'level_after_the_fold': k - 1, 'frame_after': 1,
                     'tilt_after': 'none (level nought: a stack thing)' if k == 1 else 'x / -1 (the opposite place)',
                     'square_of_tilt_after': None, 'square_of_tilt_times_square_of_x': None})
sec4['tenth_mirror_on_the_tilt_of_a_place'] = fold
sec4['tenth_mirror_checked'] = bool(okf)
# (e) the mirror in ANY place: what it does to things and to places round it
okm = True
tm = Counter(); pm = Counter()
for _ in range(1500):
    k = int(rng.integers(0, 5)); x = S[k][rng.integers(0, len(S[k]))]
    P = place(x)
    a = ROOTS[rng.integers(0, 240)]; m_ = int(rng.integers(-4, 5))
    Th = ten(a, 0, m_); p = f10(Th, P)
    y, L, n = co(Th - p * P)
    okm &= L == m_ - int(a @ C8 @ x)
    kd = int(rng.integers(0, K + 1)); yv = x + S[kd][rng.integers(0, len(S[kd]))]
    Q = place(yv); p2 = f10(Q, P)
    _, L2, _ = co(Q - p2 * P)
    okm &= L2 == kd - 1
    pm[(2 * kd, L2)] += 1
sec4['mirror_in_a_place'] = {'a_thing_goes_to_level_m_minus_ax': bool(okm),
                             'a_place_at_squared_distance_d_goes_to_level': {str(d): int(L) for (d, L) in sorted(pm)}}
R['first_order_and_beyond'] = sec4
print('4 done', okf, okm)

# =========================================================== 5. three
sec5 = {}
N = S[1]                                         # the 240 nearest places of the centre
rank = int(np.linalg.matrix_rank(N.astype(float)))
sec5['nearest_places'] = 240
sec5['directions_they_span'] = rank
G = N @ C8 @ N.T
sec5['pairings_of_one_nearest_with_the_240'] = {str(k): int(v) for k, v in sorted(Counter(int(v) for v in G[0]).items())}
ev = np.linalg.eigvalsh(C10.astype(float))
sec5['signs_of_the_ten_directions'] = {'plus': int((ev > 1e-9).sum()), 'minus': int((ev < -1e-9).sum()), 'nought': int((abs(ev) <= 1e-9).sum())}
ev9 = np.linalg.eigvalsh(C10[:9, :9].astype(float))
sec5['signs_of_the_stack_nine'] = {'plus': int((ev9 > 1e-9).sum()), 'minus': int((ev9 < -1e-9).sum()), 'nought': int((abs(ev9) <= 1e-9).sum())}
# is there any set of three directions singled out by the counts round a place? sublattices spanned by
# mutually right-angled nearest neighbours: largest such set; and sets alike in threes
orth = (G[0] == 0)
sec5['nearest_at_right_angles_to_one_nearest'] = int(orth.sum())
# greedy largest right-angled frame among the 240 (textbook: eight, in pairs with opposites)
chosen = [0]
for i in range(240):
    if all(G[i, j] == 0 for j in chosen):
        chosen.append(i)
sec5['largest_right_angled_set_found'] = len(chosen)
# counts of places by squared distance (the shells) again, for the page
sec5['shells'] = {str(2 * k): int(len(S[k])) for k in range(K + 1)}
R['three'] = sec5
print('5 done', rank, sec5['signs_of_the_ten_directions'], len(chosen))


# ---- the tables as data for a page
A = {'title': 'Round a place: what a place does to the things round it (a read-off)', 'run': 1409, 'date': '2026-11-28',
     'put_in': ['E8 and the tower\'s order of its eight nodes', 'node 9 the closing node (on node 8), node 10 the tenth (on node 9)',
                'level = count on node 10; frame = count on node 9 less the level; E8 part = first eight less (count on node 9) times the top root',
                'a place = a root at level one (CRY-241); a thing = a root of the stack (level nought)',
                'the centre = the tenth node\'s own root (x = 0, frame -1)',
                'the day of the nine as in what-moves.md, T = (1,0,0,3,0,2,0,1)',
                'a reading: "a body" = an inside vector at level one; q = its frames above the bowl',
                'a reading: tilt = E8 part over level'],
     'thing_and_place': {'pairing': '(a paired with x) less m', 'meets_at_frame': '1 + (a paired with x)',
                         'checked': sec1['pairing_is_ax_minus_m'] and sec1['meets_at_frame_1_plus_ax_and_sum_is_place_x_plus_a'],
                         'meeting_frames_by_distance': sec1['meeting_frames_by_distance'],
                         'along_a_line': sec1['along_a_line'],
                         'front_places_met_by_frame_and_square': sec1['front_places_met_by_frame_and_square']},
     'two_places': [{k: v for k, v in row.items() if k != 'frame_gaps_seen_in_random_pairs'} for row in sec2['by_squared_distance']],
     'one_pair_under_shifts': sec2['one_pair_under_shifts'],
     'clock': {'alike_at_every_place': sec3['e8_part_of_pairing_grows_by_frames_a_day_at_every_place'],
               'things_by_frames_a_day': sec3['things_by_frames_a_day'],
               'frame_of_the_centre_place_day_by_day': sec3['frame_of_the_centre_place_day_by_day'],
               'frame_gap_of_two_places_grows_a_day_by': '(x - y) along T'},
     'body': {'formula': 'pairing with a place at squared distance d = 2 - d/2 - q', 'table': sec3['body_at_the_centre'],
              'root_plus_centre_place': sec3['root_plus_centre_place'], 'two_bodies': sec3['two_bodies'],
              'stack_thing_cannot_tell_body_from_place': sec3['a_stack_thing_pairs_alike_with_body_and_with_its_place'],
              'body_minus_place_pairs_to': '-q times the level of the other'},
     'beyond_the_half_square': {'pair_against_level_two_bowl': sec4['pair_of_places_against_level_two_bowl'],
                                'bowl_by_level': sec4['bowl_by_level_in_the_tilt'],
                                'along_a_line': sec4['frames_along_a_line_second_and_third_differences'],
                                'tenth_mirror_on_tilt': sec4['tenth_mirror_on_the_tilt_of_a_place'],
                                'mirror_in_a_place': sec4['mirror_in_a_place']},
     'three': sec5,
     'summary': [
         ['a delay growing with distance', 'a flat front: the thing meets the place x at frame 1 + (a paired with x)', 'in part', 'the centre; "meets"', 'a speed that is the same for all things; a half-square or any bend in the front'],
         ['an interval between two places', 'the squared distance d alone; never nought, never negative', 'no', 'none', 'any part that counts the gap of frames'],
         ['a clock slowed near a body', 'all places tick alike; a body changes no rate', 'no', 'the day; "a body" as a reading', 'anything that depends on distance from the body'],
         ['Newton\'s law (a pull falling with distance)', 'a body takes the same whole number q off every pairing with a place, at every distance; the fall with distance is the empty bowl\'s own, 2 - d/2', 'no', '"a body"', 'a term that depends on both q and d'],
         ['Schwarzschild', 'nothing', 'no', '', 'everything'],
         ['Einstein\'s equations', 'one fixed form, nine with a plus and one with a minus, the same with or without a body', 'no', '', 'a form that a body changes'],
         ['the half-square (first order)', 'exact at every level: frame over level = half the square of the tilt less 1 over level squared', 'yes, as a shape (Galileo\'s)', 'tilt as a reading', ''],
         ['beyond the half-square', 'no higher term standing still; the tenth mirror turns the tilt of a place into x over (half-square less one): about two over the distance', 'in part, as a shape', 'that the tenth mirror is used; tilt', 'what a tilt is; why this fold would be what a body does'],
         ['three directions of space', 'eight directions round every place, 240 nearest', 'no', '', 'a three']]}
with open(os.path.join(os.path.dirname(__file__), '..', '..', 'notes', 'atlas-stack-web', 'round-a-place.json'), 'w') as f:
    json.dump(A, f, indent=1)
R['seconds'] = round(time.time() - t0, 1)
with open(os.path.join(os.path.dirname(__file__), 'results.json'), 'w') as f:
    json.dump(R, f, indent=1)
print('written', R['seconds'])
