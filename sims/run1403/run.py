"""Run 1403: the web (E10) standing still, by shape. Exact integer counts.
Put in: E8 and the tower's order of nodes (tower/e8.py), the ten-node table of Physics/Billiard/Ten
(node 9 = the closing node, node 10 = the tenth), and the coordinates of Physics/Billiard/Ten:
level = coefficient on node 10; frame = coefficient on node 9 minus level;
E8 part = first eight coefficients minus (coefficient on node 9) times the top root."""
import sys, json, os, time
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
LEAN_C10 = [[2,0,-1,0,0,0,0,0,0,0],[0,2,0,-1,0,0,0,0,0,0],[-1,0,2,-1,0,0,0,0,0,0],
 [0,-1,-1,2,-1,0,0,0,0,0],[0,0,0,-1,2,-1,0,0,0,0],[0,0,0,0,-1,2,-1,0,0,0],
 [0,0,0,0,0,-1,2,-1,0,0],[0,0,0,0,0,0,-1,2,-1,0],[0,0,0,0,0,0,0,-1,2,-1],[0,0,0,0,0,0,0,0,-1,2]]
R = {}
R['c10_matches_lean'] = bool((C10 == np.array(LEAN_C10)).all())
R['det_c10'] = int(round(np.linalg.det(C10)))
ROOTS = np.array(e8.ROOTS, dtype=np.int64)
assert len(ROOTS) == 240

def hh(X):
    X = np.atleast_2d(X)
    return (np.einsum('ij,jk,ik->i', X, C8, X)) // 2

def sigma3(k):
    return sum(d ** 3 for d in range(1, k + 1) if k % d == 0)

def r(k):
    """E8's count of whole vectors of half-square k (textbook: 240 sigma_3(k)); checked below to k=7."""
    if k < 0: return 0
    if k == 0: return 1
    return 240 * sigma3(k)

# ---- E8's whole vectors up to half-square K, by walking with the 240 roots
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
    kk = keys(c)
    kk, idx = np.unique(kk, return_index=True)
    c = c[idx]
    m = ~np.isin(kk, allk)
    front = c[m]
    allv = np.concatenate([allv, front])
    allk = np.concatenate([allk, kk[m]])
H = hh(allv)
S = {k: allv[H == k] for k in range(K + 1)}
R['e8_counts'] = {k: int(len(S[k])) for k in range(K + 1)}
R['e8_counts_formula'] = {k: r(k) for k in range(K + 1)}
R['P7_ok'] = all(len(S[k]) == r(k) for k in range(K + 1))
print('E8 counts', R['e8_counts'], R['P7_ok'], round(time.time() - t0, 1))

# ---- 1. the form in the coordinates: checked on random ten-vectors
rng = np.random.default_rng(1)
ok = True
for _ in range(2000):
    v = rng.integers(-5, 6, 10); w = rng.integers(-5, 6, 10)
    def co(v):
        return v[:8] - v[8] * THETA, int(v[9]), int(v[8] - v[9])
    (x, l, f), (y, m, g) = co(v), co(w)
    ok &= int(v @ C10 @ w) == int(x @ C8 @ y) - (l * g + m * f)
R['form_is_E8_minus_level_frame_cross'] = bool(ok)

# ---- 2. level by level
levels = {}
for L in range(0, 5):
    rows = []
    cum = 0
    for n in range(-2, 9):
        if L == 0:
            cnt = 240
        else:
            cnt = r(1 + L * n)
        cum += cnt
        rows.append({'frame': n, 'half_square_of_E8_part': (1 if L == 0 else 1 + L * n), 'roots': cnt,
                     'roots_up_to_here': (None if L == 0 else cum)})
    levels[L] = rows
R['levels'] = levels
# growth: ratio cum(n)/n^4
R['growth'] = {L: [round(sum(r(1 + L * m) for m in range(-1, n + 1)) / n ** 4, 2) for n in (5, 10, 20, 40, 80)]
               for L in (1, 2, 3, 4)}

# ---- families under the shifts: classes of E8 modulo L with half-square = 1 mod L
fam = {}
for L in (1, 2, 3, 4, 5):
    grid = np.array(np.meshgrid(*[np.arange(L)] * 8, indexing='ij')).reshape(8, -1).T.astype(np.int64)
    hv = hh(grid) % L
    fam[L] = {'classes': int(L ** 8), 'by_half_square_mod_L': {int(k): int((hv == k).sum()) for k in range(L)},
              'families_at_this_level': int((hv == (1 % L)).sum())}
R['families'] = fam
print('families', {L: fam[L]['families_at_this_level'] for L in fam})
# least half-square in each family at levels 2 and 3
def cls_key(X, L):
    k = np.zeros(len(X), dtype=np.int64)
    for j in range(8):
        k = k * L + (X[:, j] % L)
    return k
least = {}
for L in (2, 3, 4):
    seen = np.array([], dtype=np.int64); out = {}
    for k in range(K + 1):
        if (k - 1) % L: continue
        ck = np.unique(cls_key(S[k], L))
        newc = ck[~np.isin(ck, seen)]
        out[k] = {'families_first_seen': int(len(newc)), 'vectors': int(len(S[k]))}
        seen = np.concatenate([seen, newc])
    least[L] = out
R['families_least_member'] = least

# ---- 3. the ten mirrors reach every square-two vector in a box
def walk(box_walk, box_count, prodmax):
    start = [tuple(int(i == j) for j in range(10)) for i in range(10)]
    seen = set(start); stack = list(start)
    C = [[int(c) for c in row] for row in C10]
    nb = [[j for j in range(10) if C[i][j] and j != i] for i in range(10)]
    while stack:
        v = stack.pop()
        for i in range(10):
            p = 2 * v[i] - sum(v[j] for j in nb[i])
            if p == 0: continue
            w = list(v); w[i] -= p
            l = w[9]; f = w[8] - w[9]
            if abs(l) > box_walk or abs(f) > box_walk or l * f > prodmax: continue
            w = tuple(w)
            if w not in seen:
                seen.add(w); stack.append(w)
    cnt = {}
    for v in seen:
        l = v[9]; f = v[8] - v[9]
        if abs(l) <= box_count and abs(f) <= box_count:
            cnt[(l, f)] = cnt.get((l, f), 0) + 1
    return cnt, len(seen)
cnt, total = walk(3, 2, 4)
exp = {(l, f): r(1 + l * f) for l in range(-2, 3) for f in range(-2, 3)}
R['mirror_walk'] = {'walked': total, 'reached_in_box': int(sum(cnt.values())), 'square_two_in_box': int(sum(exp.values())),
                    'every_cell_matches': all(cnt.get(k, 0) == exp[k] for k in exp),
                    'by_level_frame': {f'{l},{f}': [cnt.get((l, f), 0), exp[(l, f)]] for (l, f) in sorted(exp)}}
print('mirror walk', R['mirror_walk']['reached_in_box'], R['mirror_walk']['square_two_in_box'],
      R['mirror_walk']['every_cell_matches'], round(time.time() - t0, 1))

# ---- 4. the three kinds at each (level, frame)
kinds = []
for l in range(-3, 4):
    for f in range(-3, 4):
        p = l * f
        kinds.append({'level': l, 'frame': f, 'roots_square_2': r(p + 1), 'nought_square_0': r(p),
                      'inside_square_below_0': sum(r(k) for k in range(0, p)),
                      'inside_by_square': {str(-2 * (p - k)): r(k) for k in range(0, p)}})
R['kinds'] = kinds

# ---- 5. pairs of roots
# (a) seen from the tenth node's root (0, 1, -1): roots (y, m, g), pairing p = m - g, half-square 1 + m g
tab = {}
for m in range(-4, 5):
    row = {}
    for p in range(-6, 7):
        row[p] = 240 if m == 0 else r(1 + m * (m - p))
    tab[m] = row
R['pairs_from_tenth'] = tab
# checked by listing, where the E8 part is in reach
chk = True
for m in range(-3, 4):
    for p in range(-4, 5):
        g = m - p; k = 1 + m * g
        if 0 <= k <= K:
            chk &= (len(S[k]) == tab[m][p]) if m != 0 else True
R['pairs_from_tenth_checked'] = bool(chk)
# (b) seen from a stack root (alpha, 0, 0): roots (y, m, g), pairing = alpha.y
alpha = ROOTS[0]
tabs = {}
for m in range(0, 4):
    for g in range(-1, 4):
        k = 1 if m == 0 else 1 + m * g
        if k < 0 or k > K: continue
        pr = S[k] @ C8 @ alpha
        u, c = np.unique(pr, return_counts=True)
        tabs[f'{m},{g}'] = {int(a): int(b) for a, b in zip(u, c)}
R['pairs_from_stack_root'] = tabs
R['sum_of_pair'] = {p: {'square_of_sum': 4 + 2 * p, 'square_of_difference': 4 - 2 * p} for p in range(-5, 6)}

# ---- 6. sums of two roots
def roots_pool(lmax):
    for l in range(-lmax, lmax + 1):
        for f in range(-lmax - 6, lmax + 7):
            k = 1 + l * f
            if 0 <= k <= K:
                yield l, f, S[k]
def ways(z, L, n, lmax=8):
    """ordered pairs (a, b) of roots with a + b = (z, L, n), a in the pool; complete flag if no pool cell was cut"""
    sq = int(z @ C8 @ z) - 2 * L * n
    tot = 0; bylev = {}
    zc = C8 @ z
    for l, f, X in roots_pool(lmax):
        c = int(((X @ zc - l * n - L * f) * 2 == sq).sum())
        if c:
            tot += c; bylev[l] = bylev.get(l, 0) + c
    return sq, tot, bylev
reps = [S[0][0], S[1][0], S[2][0], S[3][0]]
box = []
allsum = True
for zi, z in enumerate(reps):
    for L in range(-2, 3):
        for n in range(-2, 3):
            sq, tot, bylev = ways(z, L, n, lmax=4)
            if tot == 0: allsum = False
            box.append({'half_square_of_E8_part': zi, 'level': L, 'frame': n, 'square': sq, 'ways_found_in_window': tot})
R['sum_of_two_box'] = box
R['every_small_vector_is_sum_of_two_roots'] = bool(allsum)
# inside vectors: the count is finite; exact for E8 part nought by the formula, checked by listing
def ways_z0(L, n):
    tot = 0; by = {}
    for l in range(-200, 201):
        num = n * (L - l)
        if num % L: continue
        f = num // L
        c = r(1 + l * f)
        if c: tot += c; by[l] = c
    return tot, by
ins = []
for (L, n) in [(1, 1), (1, 2), (1, 3), (1, 4), (2, 2), (2, 3), (3, 3), (2, 4)]:
    tot, by = ways_z0(L, n)
    ins.append({'vector': [0, L, n], 'square': -2 * L * n, 'ordered_pairs': tot, 'unordered_pairs': (tot + (1 if False else 0)) // 2 if tot % 2 == 0 else None,
                'first_root_by_level': by})
R['inside_as_two_roots'] = ins
# check of the orbit claim on one moved case: (alpha, 1, 2) has square -2 like (0, 1, 1)
sq, tot, bylev = ways(ROOTS[0], 1, 2, lmax=8)
R['inside_moved_check'] = {'vector': 'a root, level 1, frame 2', 'square': sq, 'ordered_pairs': tot, 'by_level': bylev}
sq, tot, bylev = ways(S[0][0], 1, 1, lmax=8)
R['inside_rest_check'] = {'vector': '(0,1,1)', 'square': sq, 'ordered_pairs': tot, 'by_level': bylev}

# ---- 7. places
pl = []
for d2 in range(0, 8):
    d = 2 * d2
    pl.append({'square_of_difference': d, 'how_many_such_places': r(d2), 'pairing': 2 - d2,
               'difference_square': d, 'sum_level': 2, 'sum_square': 8 - d,
               'what_joins': ('the same place' if d == 0 else 'difference is a stack root' if d == 2 else
                              'nothing: at right angles' if d == 4 else 'sum is a level-two root' if d == 6 else
                              'sum is a nought-vector at level two' if d == 8 else 'sum is an inside vector at level two')})
R['places_pairs'] = pl
# frame across the 240 nearest neighbours: change = 1 + alpha.x
acr = {}
for k in range(0, 5):
    x = S[k][0]
    u, c = np.unique(1 + ROOTS @ C8 @ x, return_counts=True)
    acr[k] = {'frame_here': k - 1, 'change_of_frame': {int(a): int(b) for a, b in zip(u, c)}}
R['frame_across_neighbours'] = acr
R['bowl'] = [{'frame': n, 'square_of_x': 2 * (n + 1), 'places': r(n + 1), 'places_up_to_here': sum(r(k) for k in range(0, n + 2))}
             for n in range(-1, 9)]
# a level-two root as a sum of two places: x + y = z, half-square of x - y = 3
def two_places(z, n):
    # roots a = place x with (a, v) = 1 where v = (z, 2, n): x.z - n - 2(hh x - 1) = 1
    zc = C8 @ z; tot = 0
    for k in range(K + 1):
        tot += int((S[k] @ zc - n - 2 * (k - 1) == 1).sum())
    return tot
R['level_two_root_as_two_places'] = {
    'frame 0 (E8 part a root)': two_places(S[1][0], 0) // 2,
    'frame 1 (E8 part of half-square 3)': two_places(S[3][0], 1) // 2,
    'frame 2 (half-square 5)': two_places(S[5][0], 2) // 2,
    'note': 'frames 1 and 2 are searched with E8 parts up to half-square 7 only'}
# a level-three root as a place plus a level-two root: a = place x, (a, v) = 1, v = (z, 3, n)
def place_plus_two(z, n):
    zc = C8 @ z; tot = 0
    for k in range(K + 1):
        tot += int((S[k] @ zc - n - 3 * (k - 1) == 1).sum())
    return tot
R['level_three_root_as_place_plus_level_two'] = {
    'frame 0': place_plus_two(S[1][0], 0), 'frame 1 (half-square 4, first kind found)': place_plus_two(S[4][0], 1)}
# kinds of half-square-4 vectors modulo 3 (twice a root, or not)
h4 = S[4]
is2root = np.isin(keys(h4), keys(2 * ROOTS))
R['level_three_frame_one'] = {'twice_a_root': int(is2root.sum()), 'others': int((~is2root).sum()),
    'as_place_plus_level_two: twice a root': place_plus_two(h4[is2root][0], 1),
    'as_place_plus_level_two: other': place_plus_two(h4[~is2root][0], 1)}

# ---- 8. light lines
# nought-vectors at right angles to the tenth root (0,1,-1): (y, m, m), half-square m^2
R['light_steps_through_tenth_root'] = [{'levels_a_step': m, 'directions': r(m * m),
                                        'of_them_not_a_multiple': None} for m in range(0, 4)]
# primitive ones: subtract multiples
prim = {}
for m in range(1, 4):
    c = r(m * m)
    for d in range(2, m + 1):
        if m % d == 0:
            c -= prim.get(m // d, 0) if False else 0
    prim[m] = c
# nought-vectors at right angles to a stack root (alpha,0,0): (y, m, g), hh y = m g, alpha.y = 0
ls = {}
for m in range(0, 3):
    for g in range(0, 4):
        k = m * g
        if k > K: continue
        ls[f'{m},{g}'] = int(((S[k] @ C8 @ alpha) == 0).sum())
R['light_steps_through_stack_root'] = ls
# places on a straight line of E8: frame is a parabola
x0 = S[1][0]; u = S[1][5]
R['places_on_a_line'] = {'x': x0.tolist(), 'step': u.tolist(),
                         'frames': [int(hh(x0 + k * u)[0]) - 1 for k in range(-3, 4)]}
# the light line from the tenth root along (alpha, 1, 1)
line = []
for k in range(-2, 4):
    x = k * ROOTS[0]; l = 1 + k; f = -1 + k
    line.append({'step': k, 'level': l, 'frame': f, 'half_square_of_E8_part': int(hh(x)[0]), 'square': int(2 * hh(x)[0] - 2 * l * f)})
R['light_line_example'] = line

# ---- 9. bowl at each level: frame/level = half-square of (x/level) - 1/level^2
R['bowl_by_level'] = {L: {'least_frame': (-1 if L == 1 else 0), 'offset_minus_one_over_level_squared': f'-1/{L * L}'} for L in range(1, 6)}

R['seconds'] = round(time.time() - t0, 1)
json.dump(R, open(os.path.join(os.path.dirname(__file__), 'results.json'), 'w'), indent=1, default=int)
print('done', R['seconds'])

# ---- the atlas data for a page generator: notes/atlas-stack-web/the-web.json
A = {
 'title': 'The web (E10) standing still, by shape', 'run': 'sims/run1403', 'date': '28 Nov',
 'put_in': {'ninth_node': 'the closing node (tower/e8.py CLOSING; Physics/Billiard/Ten node 9)',
            'tenth_node': 'one more node tied to the ninth only (Physics/Billiard/Ten node 10)',
            'level': 'coefficient on the tenth node', 'frame': 'coefficient on the ninth node minus the level',
            'E8_part': 'first eight coefficients minus (coefficient on the ninth node) times the top root',
            'form': 'square of (x, level, frame) = (x,x) - 2 * level * frame',
            'textbook_used': ['E8 count by half-square k is 240*sigma_3(k) (checked here to k = 7)',
                              'every vector of square two is a root (checked here by the ten mirrors for |level|,|frame| <= 2)',
                              'vectors of one square and one divisor are alike under the mirrors (used to speak of kinds)']},
 'levels': R['levels'], 'families_under_shifts': R['families'], 'families_least_member': R['families_least_member'],
 'growth_count_over_n4': R['growth'], 'kinds_by_level_frame': R['kinds'],
 'pairs_seen_from_tenth_root': R['pairs_from_tenth'], 'pairs_seen_from_stack_root': R['pairs_from_stack_root'],
 'sum_of_pair': R['sum_of_pair'], 'inside_as_two_roots': R['inside_as_two_roots'],
 'bowl': R['bowl'], 'places_pairs': R['places_pairs'], 'frame_across_neighbours': R['frame_across_neighbours'],
 'level_two_root_as_two_places': 28, 'level_three_root_as_place_plus_level_two': {'240 families (E8 part a root mod 3)': 56, '1920 families': 36},
 'light_steps_through_tenth_root': [{'levels_a_step': m, 'directions': r(m * m)} for m in range(1, 4)],
 'light_steps_through_stack_root': R['light_steps_through_stack_root'],
 'light_line_example': R['light_line_example'], 'places_on_a_line': R['places_on_a_line'],
 'mirror_walk': {k: R['mirror_walk'][k] for k in ('walked', 'reached_in_box', 'square_two_in_box', 'every_cell_matches')},
 'shapes_not_results': ['one top speed: one direction of the other sign (level plus frame) against nine',
                        'rest against moving: the shift by x adds x to the tilt (E8 part over level) and half its square to frame over level',
                        'a whole number saying how far from a root: level*frame - half-square + 1',
                        'frame over level = half-square of the tilt - 1/level^2',
                        'no one-over-distance seen; no three among directions seen'],
}
json.dump(A, open(os.path.join(os.path.dirname(__file__), '..', '..', 'notes', 'atlas-stack-web', 'the-web.json'), 'w'), indent=1, default=int)
