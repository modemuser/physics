"""Run 1412: the tenth mirror, the two sides, and where an observer stands. Exact integer counts.
Put in: E8 and the tower's order of nodes (tower/e8.py); the ten-node table of Physics/Billiard/Ten
(node 9 = the closing node, node 10 = the tenth); coordinates (x, level, frame):
level = coefficient on node 10; frame = coefficient on node 9 minus level;
x = first eight coefficients minus (coefficient on node 9) times the top root.
Form: (x, x) - 2 level frame."""
import sys, json, os, time, itertools
from fractions import Fraction
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', '..'))
from tower import e8

t0 = time.time()
C8 = np.array(e8.CARTAN, dtype=np.int64)
THETA = np.array(e8.THETA, dtype=np.int64)
ROOTS = np.array(e8.ROOTS, dtype=np.int64)
assert len(ROOTS) == 240
C10 = np.zeros((10, 10), dtype=np.int64)
C10[:8, :8] = C8
C10[8, 8] = C10[9, 9] = 2
C10[7, 8] = C10[8, 7] = -1
C10[8, 9] = C10[9, 8] = -1
R = {}


def hh(X):
    X = np.atleast_2d(X)
    return np.einsum('ij,jk,ik->i', X, C8, X) // 2


def to_nodes(x, L, n):
    v = np.zeros(10, dtype=np.int64)
    v[8] = n + L
    v[9] = L
    v[:8] = np.array(x) + v[8] * THETA
    return v


def to_xLn(v):
    v = np.array(v)
    return tuple(int(a) for a in (v[:8] - v[8] * THETA)), int(v[9]), int(v[8] - v[9])


def pair(a, b):
    (x, L, n), (y, M, g) = a, b
    return int(np.array(x) @ C8 @ np.array(y)) - (L * g + M * n)


def sigma3(k):
    return sum(d ** 3 for d in range(1, k + 1) if k % d == 0)


def r(k):
    if k < 0: return 0
    if k == 0: return 1
    return 240 * sigma3(k)


def mu(k):
    out, p = 1, 2
    while p * p <= k:
        if k % p == 0:
            k //= p
            if k % p == 0: return 0
            out = -out
        p += 1
    if k > 1: out = -out
    return out


# ---- E8's whole vectors up to half-square K
K = 6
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
assert all(len(S[k]) == r(k) for k in range(K + 1))
allset = set(allk.tolist())
print('E8 vectors up to half-square', K, len(allv), round(time.time() - t0, 1))
Z8 = np.zeros(8, dtype=np.int64)
ZT = tuple([0] * 8)

# ================= 1. THE SWAP
# the tenth mirror in node coordinates: v -> v - (v . a10) a10
def mirror(v, i):
    v = np.array(v).copy()
    v[i] -= int(v @ C10[:, i])
    return v
rng = np.random.default_rng(2)
ok = True
for _ in range(500):
    x = allv[rng.integers(len(allv))]; L = int(rng.integers(-4, 5)); n = int(rng.integers(-4, 5))
    y, M, g = to_xLn(mirror(to_nodes(x, L, n), 9))
    ok &= (tuple(int(a) for a in x) == y and M == n and g == L)
R['swap_checked_on_500'] = bool(ok)
a9 = np.eye(10, dtype=np.int64)[8]; a10 = np.eye(10, dtype=np.int64)[9]
R['nodes_in_coordinates'] = {'ninth': to_xLn(a9), 'tenth': to_xLn(a10),
                             'ninth_plus_tenth': to_xLn(a9 + a10),
                             'tenth_mirror_of_ninth': to_xLn(mirror(a9, 9)),
                             'tenth_mirror_of_tenth': to_xLn(mirror(a10, 9))}
# the two stacks: A = level 0 (all frames), B = frame 0 (all levels)
sw = []
for (lab, cntfun) in [('level 0, frame n (the first stack, frame n)', 240)]:
    pass
swap_rows = [
    {'thing': 'the first stack at frame n', 'count': 240, 'first_reading': '(root, 0, n)', 'second_reading': '(root, n, 0)', 'reads_as': 'level n, frame nought: the second stack at its step n'},
    {'thing': 'the 240 at frame nought, level nought', 'count': 240, 'first_reading': '(root, 0, 0)', 'second_reading': '(root, 0, 0)', 'reads_as': 'on both stacks: where they cross'},
    {'thing': 'the place of x, half-square h', 'count': 'r(h)', 'first_reading': '(x, 1, h-1)', 'second_reading': '(x, h-1, 1)', 'reads_as': 'a thing at level h-1, frame one: a place of the second stack'},
    {'thing': 'the nought place (the tenth node)', 'count': 1, 'first_reading': '(0, 1, -1)', 'second_reading': '(0, -1, 1)', 'reads_as': 'its own opposite'},
    {'thing': 'the places of square four', 'count': 2160, 'first_reading': '(x, 1, 1)', 'second_reading': '(x, 1, 1)', 'reads_as': 'themselves: places of both stacks'},
    {'thing': 'the first stack as a whole', 'count': '240 a frame', 'first_reading': 'level 0, all frames', 'second_reading': 'frame 0, all levels', 'reads_as': 'the second stack'},
    {'thing': "the first stack's light direction", 'count': 1, 'first_reading': '(0, 0, 1)', 'second_reading': '(0, 1, 0)', 'reads_as': "the second stack's light direction; the two pair to minus one"},
]
R['swap_table'] = swap_rows
# how many places of the first stack are places of the second, by frame/level
both = {}
for h in range(0, 7):
    # first places (x,1,h-1); second places (x, h'-1, 1): equal iff h-1 == 1
    both[h] = {'first_places': r(h), 'on_second_stack_sheet': h - 1, 'also_a_place_of_the_second': (r(h) if h == 2 else 0),
               'on_the_second_stack_itself': (r(h) if h == 1 else 0)}
R['places_in_second_reading'] = both
# light directions at right angles to the whole of frame nought (0, m, g) with m g = 0: primitive ones
R['stacks_through_frame_nought'] = 2

# ================= 2. THE SECOND MACHINE: nine of the ten nodes
def closure_count(nodes, cap=5000):
    """size of the set of roots generated by the mirrors of the given nodes from those nodes"""
    idx = list(nodes)
    seen = set()
    fr = [tuple(int(a) for a in np.eye(10, dtype=np.int64)[i]) for i in idx]
    seen.update(fr)
    while fr:
        nx = []
        for v in fr:
            va = np.array(v)
            for i in idx:
                w = va.copy(); w[i] -= int(va @ C10[:, i])
                t = tuple(int(a) for a in w)
                if t not in seen:
                    seen.add(t); nx.append(t)
        fr = nx
        if len(seen) > cap:
            return None
    return len(seen)

def pieces(nodes):
    nodes = list(nodes); left = set(nodes); out = []
    while left:
        s = [left.pop()]; comp = set(s)
        while s:
            a = s.pop()
            for b in list(left):
                if C10[a, b] != 0:
                    left.discard(b); comp.add(b); s.append(b)
        out.append(sorted(c + 1 for c in comp))
    return sorted(out, key=lambda c: (-len(c), c))

NAMES = {10: 'the stack (textbook: affine E8, E9)', 9: 'E8 and a lone node (A1)', 8: 'E7 and A2', 7: 'E6 and A3', 6: 'D5 and A4',
         5: 'A4 and A5', 4: 'A2, A1 and A6', 3: 'A1 and A8', 2: 'A9', 1: 'D9'}
Cinv = np.array([[Fraction(0)] * 10 for _ in range(10)])
# exact inverse of C10 (determinant -1) by fractions
def inv_frac(M):
    n = len(M); A = [[Fraction(int(M[i][j])) for j in range(n)] + [Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(i for i in range(c, n) if A[i][c] != 0)
        A[c], A[p] = A[p], A[c]
        pv = A[c][c]; A[c] = [a / pv for a in A[c]]
        for i in range(n):
            if i != c and A[i][c] != 0:
                f = A[i][c]; A[i] = [a - f * b for a, b in zip(A[i], A[c])]
    return [[A[i][n + j] for j in range(n)] for i in range(n)]
CI = inv_frac(C10)
assert all(c.denominator == 1 for row in CI for c in row)
CI = np.array([[int(c) for c in row] for row in CI], dtype=np.int64)
d_nodes = to_nodes(Z8, 0, 1)
nine = []
for out in range(10, 0, -1):
    nodes = [i for i in range(10) if i != out - 1]
    sub = C10[np.ix_(nodes, nodes)]
    det = int(round(np.linalg.det(sub)))
    cnt = closure_count(nodes)
    # the corner: the vector at right angles to the nine kept nodes, pairing -1 with the one left out
    w = -CI[:, out - 1]
    assert all(int(w @ C10[:, i]) == (0 if i != out - 1 else -1) for i in range(10))
    x, L, n = to_xLn(w)
    nine.append({'left_out': out, 'pieces': pieces(nodes), 'textbook_name': NAMES[out], 'determinant': det,
                 'things': ('endless: 240 at every frame' if cnt is None else cnt),
                 'kind': ('stack-shaped' if det == 0 else 'closed: finitely many things, no frames'),
                 'corner_vector': {'x': list(x), 'level': L, 'frame': n, 'square': int(w @ C10 @ w),
                                   'pairing_with_d': int(w @ C10 @ d_nodes), 'x_half_square': int(hh(np.array(x))[0])}})
R['nine_of_ten'] = nine
R['P1_only_the_tenth_left_out_is_a_stack'] = [row['left_out'] for row in nine if row['determinant'] == 0] == [10]
print('nine of ten', [(row['left_out'], row['determinant'], row['things']) for row in nine])

# ================= 3. LIGHT DIRECTIONS
def is_twice(x, k):
    return bool((np.array(x) % k == 0).all())  # coefficient basis is a lattice basis: divisible iff all coefficients are

def light_at(m, g):
    """primitive null vectors (y, m, g), m, g >= 1: half-square of y = m g, not all divisible by a common k"""
    Y = S[m * g]
    keep = np.ones(len(Y), dtype=bool)
    gg = np.gcd(m, g)
    for k in range(2, gg + 1):
        if gg % k == 0:
            keep &= ~((Y % k == 0).all(axis=1))
    return Y[keep]

def n_light(m, g):
    gg = int(np.gcd(m, g))
    return sum(mu(k) * r(m * g // (k * k)) for k in range(1, gg + 1) if gg % k == 0)

HMAX = 5
lights = {}
table = []
for hgt in range(1, 8):
    row = {'height': hgt, 'cells': []}
    for m in range(0, hgt + 1):
        g = hgt - m
        if m == 0 or g == 0:
            cnt = 1 if hgt == 1 else 0
        else:
            cnt = n_light(m, g)
            if m * g <= K:
                Y = light_at(m, g)
                assert len(Y) == cnt, (m, g, len(Y), cnt)
                if hgt <= HMAX:
                    lights[(m, g)] = Y
        row['cells'].append({'level_tilt_against_d': m, 'frame': g, 'count': cnt})
    row['total'] = sum(c['count'] for c in row['cells'])
    table.append(row)
R['light_directions_by_height'] = table
print('light by height', [(row['height'], row['total']) for row in table])

# every one of height up to HMAX is carried to d by the ten mirrors (reduction into the corner)
V = [np.array([to_nodes(Z8, 1, 0)])]
for (m, g), Y in lights.items():
    v = np.zeros((len(Y), 10), dtype=np.int64)
    v[:, 8] = g + m; v[:, 9] = m
    v[:, :8] = Y + (g + m) * THETA[None, :]
    V.append(v)
V = np.concatenate(V)
steps = 0
maxsteps = np.zeros(len(V), dtype=np.int64)
while True:
    P = V @ C10
    pos = P > 0
    act = pos.any(axis=1)
    if not act.any(): break
    i = pos.argmax(axis=1)
    rows = np.nonzero(act)[0]
    V[rows, i[rows]] -= P[rows, i[rows]]
    maxsteps[rows] += 1
    steps += 1
    assert steps < 5000
R['one_family'] = {'light_directions_tested': int(len(V)), 'all_carried_to_d_by_the_ten_mirrors': bool((V == d_nodes[None, :]).all()),
                   'most_mirrors_needed': int(maxsteps.max()), 'up_to_height': HMAX}
print('one family', R['one_family'], round(time.time() - t0, 1))

# what is at right angles to a light direction d' = (y, m, g): roots (x, L, n), counted modulo d' (0 <= L < m)
def stack_seen_from(y, m, g):
    y = np.array(y)
    out = []
    # L = 0
    p = ROOTS @ C8 @ y
    for a, pa in zip(ROOTS, p):
        if pa % m == 0:
            out.append((tuple(int(t) for t in a), 0, int(pa // m)))
    for L in range(1, m):
        ok = (H - 1) % L == 0
        X = allv[ok]; n = (H[ok] - 1) // L
        pp = X @ C8 @ y
        sel = pp == L * g + m * n
        for a, nn in zip(X[sel], n[sel]):
            out.append((tuple(int(t) for t in a), L, int(nn)))
    return out

def e8_check(things):
    """pairings of the first thing with all: histogram; and each thing's count of pairing -1"""
    A = np.array([to_nodes(np.array(x), L, n) for (x, L, n) in things])
    G = A @ C10 @ A.T
    hist = {int(k): int(v) for k, v in zip(*np.unique(G[0], return_counts=True))}
    nb = sorted(set(int(a) for a in (G == -1).sum(axis=1)))
    rank = int(np.linalg.matrix_rank(G.astype(float)))
    return hist, nb, rank

reps = []
def pick(m, g, twice_ok=False):
    Y = light_at(m, g)
    return Y[len(Y) // 3]
seen_rows = []
for (m, g) in [(1, 0), (1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (4, 1)]:
    y = Z8 if g == 0 else pick(m, g)
    th = stack_seen_from(y, m, g)
    hist, nb, rank = e8_check(th)
    bylev = {}
    for (_, L, _) in th: bylev[L] = bylev.get(L, 0) + 1
    seen_rows.append({'light_direction': {'y': [int(a) for a in y], 'level': m, 'frame': g}, 'tilt_against_d': m,
                      'things_at_right_angles_a_step': len(th), 'by_our_level': bylev,
                      'pairings_from_one_of_them': hist, 'neighbours_each': nb, 'directions_spanned': rank,
                      'full_E8': bool(len(th) == 240 and nb == [56] and hist == {-2: 1, -1: 56, 0: 126, 1: 56, 2: 1} and rank == 8)})
R['stack_seen_from_light_direction'] = seen_rows
print('seen from light', [(row['tilt_against_d'], row['light_direction']['frame'], row['things_at_right_angles_a_step'], row['by_our_level'], row['full_E8']) for row in seen_rows])

# what the first stack shares with the stack of d' = (y, m, g): roots a with (a, y) = 0 mod m, over ALL y at (m, g)
shared = []
for (m, g) in sorted(lights):
    Y = lights[(m, g)]
    Pm = (Y @ C8 @ ROOTS.T) % m
    cnt = (Pm == 0).sum(axis=1)
    hist = {int(k): int(v) for k, v in zip(*np.unique(cnt, return_counts=True))}
    shared.append({'level_tilt': m, 'frame': g, 'light_directions': int(len(Y)), 'shared_things_a_step__how_many_directions': hist})
R['shared_between_two_stacks'] = shared
print('shared', [(s['level_tilt'], s['frame'], s['shared_things_a_step__how_many_directions']) for s in shared])

# inside lines: the nine corners (already in nine_of_ten) and a few more: things at right angles (finite)
def perp_roots_inside(y, m, g, Kmax=K):
    """roots (x, L, n) at right angles to the inside vector (y, m, g): finitely many. Search |L| <= Lmax."""
    y = np.array(y); out = 0; byL = {}
    q = m * g - int(hh(y)[0])  # > 0
    Lmax = 6
    py = allv @ C8 @ y
    for L in range(-Lmax, Lmax + 1):
        if L == 0:
            # n free: (x,y) - m n = 0
            p = ROOTS @ C8 @ y
            c = int((p % m == 0).sum())
        else:
            ok = (H - 1) % L == 0
            n = (H[ok] - 1) // L
            c = int((py[ok] == L * g + m * n).sum())
        if c: byL[L] = c
        out += c
    return out, byL
inside_rows = []
for (lab, y, m, g) in [('the middle line', Z8, 1, 1), ('(0, 1, 2)', Z8, 1, 2), ('(0, 2, 1)', Z8, 2, 1), ('(0, 1, 3)', Z8, 1, 3),
                       ('(a root, 1, 2)', ROOTS[0], 1, 2), ('(a root, 2, 1)', ROOTS[0], 2, 1), ('(0, 2, 2) twice the middle line', Z8, 2, 2),
                       ('(a root, 2, 2)', ROOTS[0], 2, 2), ('(a root, 1, 3)', ROOTS[0], 1, 3), ('(square four, 1, 3)', S[2][0], 1, 3)]:
    c, byL = perp_roots_inside(y, m, g)
    sq = 2 * int(hh(np.array(y))[0]) - 2 * m * g
    hgt = m + g
    # speed against the middle line, squared: 1 - (-2 sq) / hgt^2  (sq < 0)
    sp2 = Fraction(1) - Fraction(-2 * sq, hgt * hgt)
    inside_rows.append({'line': lab, 'level_pairing_with_d': m, 'frame': g, 'square': sq, 'things_at_right_angles': c, 'by_level': byL,
                        'speed_squared_against_the_middle_line': str(sp2)})
R['inside_lines'] = inside_rows
print('inside', [(r_['line'], r_['square'], r_['things_at_right_angles'], r_['speed_squared_against_the_middle_line']) for r_ in inside_rows])

# ================= 4. TILT
# near set: all light directions of height up to 4
near = [((ZT), 0, 1), ((ZT), 1, 0)]
for (m, g), Y in lights.items():
    if m + g <= 4:
        near += [(tuple(int(a) for a in y), m, g) for y in Y]
NY = np.array([n_[0] for n_ in near]); NM = np.array([n_[1] for n_ in near]); NG = np.array([n_[2] for n_ in near])
def tilts_from(y, m, g):
    t = -((NY @ C8 @ np.array(y)) - (NM * g + m * NG))
    return t
tilt_tab = []
for (lab, y, m, g) in [("d, the stack's own (0, 0, 1)", Z8, 0, 1), ("the second stack's (0, 1, 0)", Z8, 1, 0),
                       ('one of height 2, (a root, 1, 1)', lights[(1, 1)][0], 1, 1),
                       ('one of height 3, (y, 1, 2)', lights[(1, 2)][0], 1, 2), ('one of height 3, (y, 2, 1)', lights[(2, 1)][0], 2, 1),
                       ('one of height 4, (y, 2, 2)', lights[(2, 2)][0], 2, 2)]:
    t = tilts_from(y, m, g)
    rows = {}
    for hgt in (1, 2, 3, 4):
        sel = (NM + NG) == hgt
        rows[hgt] = {int(k): int(v) for k, v in zip(*np.unique(t[sel], return_counts=True))}
    assert t.min() >= 0 and int((t == 0).sum()) == 1
    tilt_tab.append({'from': lab, 'tilt_to_the_light_directions_of_height': rows})
R['tilt_table'] = tilt_tab
R['near_set_size'] = len(near)
for row in tilt_tab: print('tilt', row['from'], row['tilt_to_the_light_directions_of_height'])
# the tilt as an angle seen from the middle line: cos = (g - m) / (g + m) against d
ang = []
for hgt in range(1, 7):
    for m in range(0, hgt + 1):
        g = hgt - m
        cnt = (1 if hgt == 1 else 0) if (m == 0 or g == 0) else n_light(m, g)
        if cnt:
            c = Fraction(g - m, g + m)
            ang.append({'level_tilt': m, 'frame': g, 'count': cnt, 'cosine_against_d_seen_from_the_middle_line': str(c),
                        'one_less_cos_squared_over_four': str((1 - c * c) / 4)})
R['tilt_as_angle_from_middle_line'] = ang
# a tilt of 1: the difference is a root; of d and d'_x it is the place of x
okp = True
for x in list(S[0]) + list(S[1][:5]) + list(S[2][:5]) + list(S[3][:5]):
    hx = int(hh(x)[0])
    dp = to_nodes(x, 1, hx)
    place = to_nodes(x, 1, hx - 1)
    okp &= bool((dp - d_nodes == place).all()) and int(dp @ C10 @ dp) == 0 and int(dp @ C10 @ d_nodes) == -1
    # the mirror in the place carries d to d'_x
    okp &= bool((d_nodes - int(d_nodes @ C10 @ place) * place == dp).all())
R['place_is_light_direction_less_d__mirror_in_place_carries_d_to_it'] = bool(okp)

# ================= 5. LINING UP
def place(x):
    return (tuple(int(a) for a in x), 1, int(hh(np.array(x))[0]) - 1)
cross_rows = []
formula_ok = True
for (lab, x) in [('the nought place', Z8), ('the place of node 1', np.eye(8, dtype=np.int64)[0]), ('the place of the top root', THETA),
                 ('a place of square four', S[2][0]), ('a place of square six', S[3][0])]:
    hx = int(hh(np.array(x))[0])
    Pn = to_nodes(x, 1, hx - 1)
    frames = {}
    ex = []
    roots_hit = set()
    for a in ROOTS:
        z = x + a
        b = to_nodes(z, 1, int(hh(z)[0]))
        assert int(b @ C10 @ b) == 0 and int(b @ C10 @ Pn) == 0
        c = Pn - b
        cx, cL, cn = to_xLn(c)
        rr = -a
        formula_ok &= (cL == 0 and cx == tuple(int(t) for t in rr) and cn == int(rr @ C8 @ x) - 2 and int(c @ C10 @ c) == 2)
        frames[cn] = frames.get(cn, 0) + 1
        roots_hit.add(cx)
        if len(ex) < 3: ex.append({'direction_E8_part': [int(t) for t in z], 'crosses_at_root': list(cx), 'frame': cn})
    cross_rows.append({'place': lab, 'x': [int(t) for t in x], 'place_frame': hx - 1, 'different_roots_hit': len(roots_hit),
                       'frames_of_the_240_crossings': {int(k): frames[k] for k in sorted(frames)}, 'examples': ex})
R['crossings'] = cross_rows
R['crossing_formula_holds'] = bool(formula_ok)
for row in cross_rows: print('cross', row['place'], row['different_roots_hit'], row['frames_of_the_240_crossings'])

# foci: stack things (r, f) on a light line of every place of a set = roots r with (r, x) the same for all x in the set
G = ROOTS @ C8 @ ROOTS.T
def foci(xs):
    Pm = ROOTS @ C8 @ np.array(xs).T
    return int((Pm == Pm[:, :1]).all(axis=1).sum())
focus = {}
# two places: the nought place and one at squared distance 2, 4, 6, 8, 10, 12
focus['two_places_by_squared_distance'] = {}
for k in range(1, K + 1):
    cs = sorted(set(foci([Z8, y]) for y in S[k][:: max(1, len(S[k]) // 400)]))
    focus['two_places_by_squared_distance'][2 * k] = cs
# three places among the nearest: nought place and two root places, by the pairing of the two roots
tri = {}
for j in range(1, 240):
    p = int(G[0, j])
    tri.setdefault(p, set()).add(foci([Z8, ROOTS[0], ROOTS[j]]))
focus['nought_place_and_two_root_places_by_their_pairing'] = {p: sorted(v) for p, v in sorted(tri.items())}
# chain: nought place plus the places of nodes 1..k
E = np.eye(8, dtype=np.int64)
chain = []
for k in range(0, 9):
    xs = [Z8] + [E[i] for i in range(k)]
    chain.append({'places': 'the nought place' + ('' if k == 0 else ' and the places of nodes 1 to %d' % k), 'number_of_places': k + 1, 'roots_in_focus': foci(xs)})
focus['chain'] = chain
xs7 = [Z8] + [E[i] for i in range(7)]
Pm = ROOTS @ C8 @ np.array(xs7).T
fr = ROOTS[(Pm == Pm[:, :1]).all(axis=1)]
focus['the_one_chi_of_nodes_1_to_7'] = {'roots': [[int(a) for a in v] for v in fr], 'crossing_frame': -2,
                                         'is_the_top_root_and_its_opposite': bool(any((v == THETA).all() for v in fr))}
# sheets among the 241 nearest places (nought + 240): for a root r, the places x with (r, x) = c
sheet = {}
P0 = np.concatenate([[0], G[0]])  # pairing of root 0 with nought and the 240
for c in (-2, -1, 0, 1, 2):
    sheet[c] = {'places_of_the_241_on_the_sheet': int((P0 == c).sum()), 'focus_frame': c - 2}
focus['sheets_of_one_root_among_the_241_nearest'] = sheet
focus['all_241_nearest_places'] = foci([Z8] + list(ROOTS))
# how many sets of eight (nought + 7 root places) of the simplest make have exactly one chi: nought place + 7 roots that are
# the nodes of a diagram of E7's kind: count such sub-diagrams is large; instead: for one chi, the sheet through the nought
# place holds 127 places; any eight of them spanning seven directions have that chi alone.
focus['sheets_through_the_nought_place'] = 120
# random sets of n nearest places (nought + n-1 root places): how many roots in focus
rng = np.random.default_rng(5)
rand = {}
for nplaces in range(2, 10):
    hist = {}
    for _ in range(4000):
        idx = rng.choice(240, nplaces - 1, replace=False)
        f = foci([Z8] + [ROOTS[i] for i in idx])
        hist[f] = hist.get(f, 0) + 1
    rand[nplaces] = {int(k): hist[k] for k in sorted(hist)}
focus['random_sets_of_nearest_places__roots_in_focus__how_often_of_4000'] = rand
# sets drawn inside one sheet (all at right angles to one root): how many places until the focus is one chi
perp0 = np.nonzero(G[0] == 0)[0]
ins = {}
for nplaces in range(2, 11):
    hist = {}
    for _ in range(4000):
        idx = rng.choice(perp0, nplaces - 1, replace=False)
        f = foci([Z8] + [ROOTS[i] for i in idx])
        hist[f] = hist.get(f, 0) + 1
    ins[nplaces] = {int(k): hist[k] for k in sorted(hist)}
focus['random_sets_inside_one_sheet__roots_in_focus__how_often_of_4000'] = ins
R['focus'] = focus
print('focus two', focus['two_places_by_squared_distance'])
print('focus three', focus['nought_place_and_two_root_places_by_their_pairing'])
print('focus chain', [(c['number_of_places'], c['roots_in_focus']) for c in chain], focus['the_one_chi_of_nodes_1_to_7'])
print('focus all 241', focus['all_241_nearest_places'], 'sheets', sheet)
print('random', rand)
print('inside sheet', ins)

R['seconds'] = round(time.time() - t0, 1)
def clean(o):
    if isinstance(o, dict): return {str(k): clean(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)): return [clean(v) for v in o]
    if isinstance(o, (np.integer,)): return int(o)
    if isinstance(o, (np.bool_,)): return bool(o)
    return o
json.dump(clean(R), open(os.path.join(os.path.dirname(__file__), 'results.json'), 'w'), indent=1)
print('done', R['seconds'])
